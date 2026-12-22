import FairPCA.Density
import FairPCA.FilterMatrix
import FairPCA.Projectors

/-! # Projector recovery from a column residual estimate

The input from the column selection theorem is its Frobenius residual
bound. The estimates here use equal trace and orthogonal projection to
convert that input into a bound on the recovered projector itself.
-/

namespace FairPCA

open Matrix
variable {n d : ℕ} {P Q Y : Sq ℝ n}

section
open scoped Matrix.Norms.L2Operator

/-- Name the Euclidean operator norm explicitly when both matrix norms occur. -/
noncomputable def operatorNorm (X : Sq ℝ n) : ℝ := ‖X‖

private theorem trace_gram_le (X : Sq ℝ n) :
    (X * Xᵀ).trace ≤ n * operatorNorm X ^ 2 := by
  have h := abs_trace_le_of_isHermitian (Matrix.isHermitian_conjTranspose_mul_self X)
  rw [Fintype.card_fin, Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm] at h
  rw [operatorNorm, pow_two]
  exact (le_abs_self _).trans h

private theorem operatorNorm_sq_le_trace (X : Sq ℝ n) :
    operatorNorm X ^ 2 ≤ (X * Xᵀ).trace := by
  have h := Matrix.isHermitian_conjTranspose_mul_self X
  rw [operatorNorm, pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.trace_mul_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  conv_lhs => rw [← spectralHom_eigenvalues h, spectralHom_norm]
  conv_rhs => rw [← spectralHom_eigenvalues h, spectralHom_trace]
  have hnn := Matrix.eigenvalues_conjTranspose_mul_self_nonneg X
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hnn i))).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn i)]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)

private theorem operatorNorm_triangle (Y A P : Sq ℝ n) :
    operatorNorm (Y - P) ≤ operatorNorm (Y - A) + operatorNorm (A - P) :=
  norm_sub_le_norm_sub_add_norm_sub Y A P

private theorem isUnit_of_operator_error (h : operatorNorm (Y - P) < 1) :
    IsUnit (1 - (P - Y)) := by
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_sub_rev]
  exact h

private theorem operatorNorm_nonneg (X : Sq ℝ n) : 0 ≤ operatorNorm X := norm_nonneg _

end

open scoped Matrix.Norms.Frobenius

theorem frobenius_sq_trace (X : Sq ℝ n) :
    ‖X‖ ^ 2 = (X * Xᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Real.rpow_two, Real.norm_eq_abs, sq_abs, ← pow_two]

theorem operatorNorm_le_frobenius (X : Sq ℝ n) : operatorNorm X ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frobenius_sq_trace]
  exact operatorNorm_sq_le_trace X

theorem frobenius_le_sqrt_mul_operatorNorm (X : Sq ℝ n) :
    ‖X‖ ≤ Real.sqrt n * operatorNorm X := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (operatorNorm_nonneg X))
  rw [frobenius_sq_trace, mul_pow, Real.sq_sqrt (by positivity)]
  exact trace_gram_le X

theorem frobenius_of_entries {X : Sq ℝ n} {η : ℝ} (hn : 0 < n) (hη : 0 ≤ η)
    (h : ∀ i j, |X i j| ≤ η / (n : ℝ)) : ‖X‖ ≤ η := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply le_of_sq_le_sq _ hη
  rw [frobenius_sq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (η / n)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← pow_two, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = η ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- Combine the entrywise bisection error and the operator-norm spectral
filter error into the Frobenius estimate needed by column selection. -/
theorem recovery_input {A : Sq ℝ n} {η : ℝ} (hn : 0 < n) (hη : 0 ≤ η)
    (hentries : ∀ i j, |Y i j - A i j| ≤ η / (n : ℝ))
    (hop : operatorNorm (A - P) ≤ η) :
    ‖Y - P‖ ≤ 2 * Real.sqrt n * η := by
  have h₁ : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show 1 ≤ n from hn)
  have hYA : ‖Y - A‖ ≤ η := frobenius_of_entries hn hη hentries
  have hAP := (frobenius_le_sqrt_mul_operatorNorm (A - P)).trans
    (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))
  calc
    ‖Y - P‖ ≤ ‖Y - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub Y A P
    _ ≤ Real.sqrt n * η + Real.sqrt n * η :=
      add_le_add (hYA.trans (le_mul_of_one_le_left hη h₁)) hAP
    _ = _ := by ring

private theorem rank_le_of_recovery_unit (hP : IsProjector d P)
    (hu : IsUnit (1 - (P - Y))) : d ≤ Y.rank := by
  have hr := Matrix.rank_mul_eq_left_of_isUnit_det _ P
    ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, hP.2.1, sub_sub_cancel,
    hP.rank_eq] at hr
  exact hr.ge.trans (Matrix.rank_mul_le_right P Y)

/-- The sharp operator estimate also yields the required lower rank bound
under 2η < 1, without a dimension-dependent smallness condition. -/
theorem recovery_input_rank {A : Sq ℝ n} {η : ℝ} (hn : 0 < n) (hη : 0 ≤ η)
    (hentries : ∀ i j, |Y i j - A i j| ≤ η / (n : ℝ))
    (hop : operatorNorm (A - P) ≤ η) (hsmall : 2 * η < 1) (hP : IsProjector d P) :
    operatorNorm (Y - P) ≤ 2 * η ∧ d ≤ Y.rank := by
  have hYA : ‖Y - A‖ ≤ η := frobenius_of_entries hn hη hentries
  have hYP : operatorNorm (Y - P) ≤ 2 * η := by
    rw [two_mul]
    exact (operatorNorm_triangle Y A P).trans
      (add_le_add ((operatorNorm_le_frobenius _).trans hYA) hop)
  refine ⟨hYP, ?_⟩
  have hu : IsUnit (1 - (P - Y)) := by
    exact isUnit_of_operator_error (hYP.trans_lt hsmall)
  exact rank_le_of_recovery_unit hP hu

/-- The column selection routine has at least d independent columns
available. Right multiplication by the invertible matrix I − (P − Y)
takes P to PY and therefore preserves its rank. -/
theorem rank_le_of_recovery_input (hP : IsProjector d P) (hY : ‖Y - P‖ < 1) :
    d ≤ Y.rank := by
  rw [norm_sub_rev] at hY
  exact rank_le_of_recovery_unit hP (isUnit_one_sub_of_norm_lt_one hY)

private theorem projected_sq {A : Sq ℝ n} (hs : Aᵀ = A) (hi : A * A = A)
    (X : Sq ℝ n) : ‖A * X‖ ^ 2 = (A * (X * Xᵀ)).trace := by
  rw [frobenius_sq_trace, Matrix.transpose_mul, hs, ← Matrix.mul_assoc,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hi, Matrix.mul_assoc]

private theorem complement_sq (hQ : IsProjector d Q) (X : Sq ℝ n) :
    ‖(1 - Q) * X‖ ^ 2 = ‖X‖ ^ 2 - ‖Q * X‖ ^ 2 := by
  have hs : (1 - Q)ᵀ = 1 - Q := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hQ.1]
  have hi : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      hQ.2.1, sub_self, sub_zero]
  rw [projected_sq hs hi, projected_sq hQ.1 hQ.2.1, frobenius_sq_trace,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]

theorem residual_norm_le (hQ : IsProjector d Q) (X : Sq ℝ n) :
    ‖(1 - Q) * X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [complement_sq hQ]
  exact sub_le_self _ (sq_nonneg _)

/-- Equal-rank projectors have equal one-sided squared residuals. -/
theorem projector_distance (hP : IsProjector d P) (hQ : IsProjector d Q) :
    ‖Q - P‖ = Real.sqrt 2 * ‖(1 - Q) * P‖ := by
  have hs : ‖Q - P‖ ^ 2 = (Real.sqrt 2 * ‖(1 - Q) * P‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), complement_sq hQ, projected_sq hQ.1 hQ.2.1,
      frobenius_sq_trace, frobenius_sq_trace, Matrix.transpose_sub, hQ.1, hP.1, hP.2.1,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQ.2.1, hP.2.1,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hP.2.2, hQ.2.2,
      Matrix.trace_mul_comm P Q]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg (Q - P)),
    Real.sqrt_sq (show 0 ≤ Real.sqrt 2 * ‖(1 - Q) * P‖ by positivity)] using
      congrArg Real.sqrt hs

/-- Error estimate with precisely the column residual assumption used in
the paper. -/
theorem recovery_error (hP : IsProjector d P) (hQ : IsProjector d Q)
    (hres : ‖(1 - Q) * Y‖ ≤ Real.sqrt ((d : ℝ) + 1) * ‖Y - P‖) :
    ‖Q - P‖ ≤ Real.sqrt 2 * (1 + Real.sqrt ((d : ℝ) + 1)) * ‖Y - P‖ := by
  rw [projector_distance hP hQ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  calc
    ‖(1 - Q) * P‖ = ‖(1 - Q) * (P - Y) + (1 - Q) * Y‖ := by
      rw [Matrix.mul_sub, sub_add_cancel]
    _ ≤ ‖(1 - Q) * (P - Y)‖ + ‖(1 - Q) * Y‖ := norm_add_le _ _
    _ ≤ ‖P - Y‖ + Real.sqrt ((d : ℝ) + 1) * ‖Y - P‖ :=
      add_le_add (residual_norm_le hQ _) hres
    _ = _ := by rw [norm_sub_rev P Y, add_mul, one_mul]

/-- Substituting η = ε/(32nR) gives the stated recovery allowance. -/
theorem recovery_tolerance (hd : d < n) {ε R : ℝ} (_hε : 0 ≤ ε) (hR : 0 < R)
    (hP : IsProjector d P) (hQ : IsProjector d Q)
    (hres : ‖(1 - Q) * Y‖ ≤ Real.sqrt ((d : ℝ) + 1) * ‖Y - P‖)
    (hY : ‖Y - P‖ ≤ 2 * Real.sqrt n * (ε / (32 * n * R))) :
    ‖Q - P‖ ≤ ε / (4 * R) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hd)
  have h₁ : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : Real.sqrt ((d : ℝ) + 1) ≤ Real.sqrt n :=
    Real.sqrt_le_sqrt (by exact_mod_cast (show d + 1 ≤ n from hd))
  have h₃ : Real.sqrt 2 ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    ‖Q - P‖ ≤ _ := recovery_error hP hQ hres
    _ ≤ 2 * (Real.sqrt n + Real.sqrt n) * (2 * Real.sqrt n * (ε / (32 * n * R))) :=
      mul_le_mul (mul_le_mul h₃ (add_le_add h₁ h₂) (by positivity) (by norm_num))
        hY (norm_nonneg _) (mul_nonneg (by norm_num) (by positivity))
    _ = 8 * (Real.sqrt n)^2 * (ε / (32 * n * R)) := by ring
    _ = ε / (4 * R) := by
      rw [Real.sq_sqrt hn.le]
      field_simp
      ring

/-- The rational matrix returned by the frame formula is an exact projector.
Only the selected columns' independence and residual guarantee are assumed. -/
theorem rational_column_recovery (hd : d < n) {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 < R)
    (hP : IsProjector d P) (V : Matrix (Fin n) (Fin d) ℚ)
    (hind : LinearIndependent ℝ (V.map (Rat.castHom ℝ)).col)
    (hres : ‖(1 - frameProjector (V.map (Rat.castHom ℝ))) * Y‖ ≤
      Real.sqrt ((d : ℝ) + 1) * ‖Y - P‖)
    (hY : ‖Y - P‖ ≤ 2 * Real.sqrt n * (ε / (32 * n * R))) :
    IsProjector d (frameProjector V) ∧ ‖toReal (frameProjector V) - P‖ ≤ ε / (4 * R) := by
  let X := V.map (Rat.castHom ℝ)
  have hpos : (Xᵀ * X).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self X (Matrix.mulVec_injective_iff.mpr hind)
  have hdet := ((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero
  obtain ⟨hQ, heq⟩ := rational_frame_cast V hdet
  refine ⟨hQ, ?_⟩
  rw [heq]
  exact recovery_tolerance hd hε hR hP (isProjector_frameProjector X hdet) hres hY

end FairPCA
