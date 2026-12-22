import FairPCA.Basic

/-! # The compact real feasible set, rational scalar extension and rank -/

namespace FairPCA

open Matrix Finset

variable {n d : ℕ}

/-- Trace is the algebraic rank on the projector variety. -/
theorem IsProjector.rank_eq {K : Type} [Field K] [CharZero K]
    {P : Sq K n} (hp : IsProjector d P) : P.rank = d := by
  let f := Matrix.toLin' P
  have hf : IsIdempotentElem f := by
    change (Matrix.toLin' P).comp (Matrix.toLin' P) = Matrix.toLin' P
    rw [← Matrix.toLin'_mul, hp.2.1]
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))] at ht
  have hrep : LinearMap.toMatrix (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) f = P := by
    unfold f
    rw [← Matrix.toLin_eq_toLin']
    exact LinearEquiv.apply_symm_apply _ _
  rw [hrep, hp.2.2] at ht
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)),
    Matrix.toLin_eq_toLin']
  exact Nat.cast_injective (R := K) ht.symm

theorem IsProjector.real {Q : Sq ℚ n} (h : IsProjector d Q) :
    IsProjector d (toReal Q) := by
  refine ⟨?_, ?_, ?_⟩
  · change Q.transpose.map (Rat.castHom ℝ) = _
    rw [h.1]; rfl
  · unfold toReal
    rw [← Matrix.map_mul, h.2.1]
  · have ht := congrArg (Rat.castHom ℝ) h.2.2
    simpa [toReal, Matrix.trace, Matrix.diag, map_sum] using ht

/-- In particular the empty and full rank cases are included. -/
theorem feasible_nonempty (hd : d ≤ n) : ∃ P : Sq ℝ n, IsProjector d P := by
  let v : Fin n → ℝ := fun i => if i.val < d then 1 else 0
  refine ⟨diagonal v, Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [v]
  · rw [trace_diagonal]
    simp only [v, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Fin.card_filter_val_lt, min_eq_right hd]

theorem IsProjector.entry_le {P : Sq ℝ n} (hp : IsProjector d P) :
    ∀ i j, |P i j| ≤ 1 := by
  intro i j
  have hrow : ∑ k, (P i k)^2 = P i i := by
    have h : P * P.transpose = P := by rw [hp.1, hp.2.1]
    simpa [Matrix.mul_apply, sq] using congrArg (fun Q : Sq ℝ n => Q i i) h
  have hsingle (k : Fin n) : P i k ^ 2 ≤ P i i := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun a => (P i a)^2)
      (fun a _ => sq_nonneg _) (mem_univ k)
  have hii : P i i ≤ 1 := by nlinarith [hsingle i, sq_nonneg (P i i - 1)]
  rw [abs_le]
  constructor <;> nlinarith [hsingle j, sq_nonneg (P i j - 1), sq_nonneg (P i j + 1)]

def cube (n : ℕ) : Set (Sq ℝ n) := {P | ∀ i j, |P i j| ≤ 1}

theorem compact_cube (n : ℕ) : IsCompact (cube n) := by
  have e : cube n = (Set.Icc (-1 : ℝ) 1).matrix := by
    ext P
    change (∀ i j, |P i j| ≤ 1) ↔ ∀ i j, P i j ∈ Set.Icc (-1 : ℝ) 1
    simp only [abs_le, Set.mem_Icc]
  rw [e]
  exact isCompact_Icc.matrix

theorem compact_feasible (n d : ℕ) : IsCompact {P : Sq ℝ n | IsProjector d P} := by
  have h : Continuous (fun P : Sq ℝ n => P) := continuous_id
  apply (compact_cube n).of_isClosed_subset
  · exact (isClosed_eq h.matrix_transpose h).inter
      ((isClosed_eq (h.matrix_mul h) h).inter (isClosed_eq h.matrix_trace continuous_const))
  · exact fun _ hp => IsProjector.entry_le hp

theorem attained (hd : d ≤ n) {f : Sq ℝ n → ℝ} (hf : Continuous f) :
    ∃ P : Sq ℝ n, IsProjector d P ∧ ∀ X, IsProjector d X → f X ≤ f P := by
  obtain ⟨P,hP,hmax⟩ := (compact_feasible n d).exists_isMaxOn
    (feasible_nonempty hd) hf.continuousOn
  exact ⟨P, hP, fun _ hX => hmax hX⟩

end FairPCA
