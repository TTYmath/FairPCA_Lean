import FairPCA.Inversions

/-!
# Feasible rotations and their two score derivatives

Conjugation by exp(tK) preserves the projector constraints for every real t.
The skew generator commutes with its exponential, allowing the two factors
to be differentiated on opposite sides without assuming P commutes with K.
-/
noncomputable section
namespace FairPCA
open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {n d : ℕ} {P : Sq ℝ n}

/-- Orthogonal conjugation along a skew generator. -/
def rotation (P : Sq ℝ n) (K : skewDirections n) (t : ℝ) : Sq ℝ n :=
  exp (t • K.val) * P * exp (t • (-K.val))

@[simp] theorem rotation_zero (P : Sq ℝ n) (K : skewDirections n) : rotation P K 0 = P := by
  simp [rotation, exp_zero]

theorem rotation_isProjector (hP : IsProjector d P) (K : skewDirections n) (t : ℝ) :
    IsProjector d (rotation P K t) := by
  have hK : K.val.transpose = -K.val := K.property
  have hT : (exp (t • K.val)).transpose = exp (t • (-K.val)) := by
    rw [← Matrix.exp_transpose, transpose_smul, hK]
  have hid : exp (t • (-K.val)) * exp (t • K.val) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • K.val)).neg_left,
      neg_add_cancel, exp_zero]
  unfold IsProjector rotation
  refine ⟨?_, ?_, ?_⟩
  · rw [← hT, transpose_mul, transpose_transpose, transpose_mul, hP.1, mul_assoc]
  · simp only [mul_assoc]
    rw [← mul_assoc (exp (t • (-K.val))), hid, one_mul, ← mul_assoc P, hP.2.1]
  · rw [trace_mul_cycle, hid, one_mul, hP.2.2]

theorem rotation_deriv (P : Sq ℝ n) (K : skewDirections n) (t : ℝ) :
    HasDerivAt (rotation P K) (K.val * rotation P K t - rotation P K t * K.val) t := by
  have h := ((hasDerivAt_exp_smul_const' K.val t).mul_const P).mul
    (hasDerivAt_exp_smul_const (-K.val) t)
  unfold rotation
  simpa only [rotation, Pi.mul_def, mul_assoc, mul_neg, sub_eq_add_neg] using! h

theorem rotation_deriv2 (P : Sq ℝ n) (K : skewDirections n) (t : ℝ) :
    HasDerivAt (fun s => K.val * rotation P K s - rotation P K s * K.val)
      (K.val * (K.val * rotation P K t - rotation P K t * K.val) -
        (K.val * rotation P K t - rotation P K t * K.val) * K.val) t :=
  ((rotation_deriv P K t).const_mul K.val).sub ((rotation_deriv P K t).mul_const K.val)

private theorem trace_deriv {f : ℝ → Sq ℝ n} {V : Sq ℝ n} {t : ℝ} (h : HasDerivAt f V t) :
    HasDerivAt (fun s => (f s).trace) V.trace t :=
  (traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

theorem rotation_score_deriv (A P : Sq ℝ n) (K : skewDirections n) (t : ℝ) :
    HasDerivAt (fun s => (A * rotation P K s).trace)
      (A * (K.val * rotation P K t - rotation P K t * K.val)).trace t :=
  trace_deriv ((rotation_deriv P K t).const_mul A)

theorem rotation_score_deriv2 (A P : Sq ℝ n) (K : skewDirections n) (t : ℝ) :
    HasDerivAt (fun s => (A * (K.val * rotation P K s - rotation P K s * K.val)).trace)
      (-secondVariation A (rotation P K t) K) t := by
  rw [secondVariation, neg_neg]
  exact trace_deriv ((rotation_deriv2 P K t).const_mul A)

end FairPCA
