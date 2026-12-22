import FairPCA.Recovery
import FairPCA.Certificate

/-! # A computable alternative for rational frame recovery

A rational search supplies the same approximation factor used by the
recovery theorem. It does not implement the polynomial-time column
selection routine. Its output frame need not consist of columns of Y.
-/

namespace FairPCA
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n d : ℕ}

private def squaredDistance (Y : Sq ℚ n) : Expr n :=
  Expr.sumFin fun i : Fin n => Expr.sumFin fun j : Fin n =>
    .square (.diff (.const (Y i j)) (.entry i j))

private theorem squaredDistance_eval (Y : Sq ℚ n) (P : Sq ℝ n) :
    (squaredDistance Y).evalR P = ‖toReal Y - P‖ ^ 2 := by
  rw [frobenius_sq_trace]
  simp only [squaredDistance, Expr.eval_sumFin, Expr.eval_square, Expr.eval_diff, Expr.evalR,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply, pow_two]
  rfl

private def distanceTest (d : ℕ) (Y Q : Sq ℚ n) : Expr n :=
  .max (residual n d)
    (.diff (.mul (.const 2) (squaredDistance Y)) (.const ((squaredDistance Y).evalQ Q)))

private theorem distanceTest_iff {Y Q : Sq ℚ n} {P : Sq ℝ n} :
    0 < (distanceTest d Y Q).evalR P ↔
      (IsProjector d P → ‖toReal Y - toReal Q‖ ^ 2 < 2 * ‖toReal Y - P‖ ^ 2) := by
  simp only [distanceTest, Expr.evalR, Expr.eval_diff, Rat.cast_ofNat, Expr.cast_eval,
    squaredDistance_eval, lt_max_iff, sub_pos]
  rw [lt_iff_le_and_ne, and_iff_right (residual_nonneg P d), ne_comm, Ne, residual_zero]
  tauto

private def passes (d : ℕ) (Y : Sq ℚ n) (z : ℕ) : Prop :=
  let Q := (candidate n z).1
  IsProjector d Q ∧ (Y = Q ∨ positiveGrid (distanceTest d Y Q) (candidate n z).2)

private instance (d : ℕ) (Y : Sq ℚ n) (z : ℕ) : Decidable (passes d Y z) := by
  unfold passes
  infer_instance

private theorem passes_exists (hd : d ≤ n) (Y : Sq ℚ n) :
    ∃ z, passes d Y z := by
  by_cases hy : IsProjector d (toReal Y)
  · have hy' : IsProjector d Y := by
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        exact Rat.cast_injective (α := ℝ) (congrArg (fun A : Sq ℝ n => A i j) hy.1)
      · have heq := hy.2.1
        unfold toReal at heq
        rw [← Matrix.map_mul] at heq
        ext i j
        exact Rat.cast_injective (α := ℝ) (congrArg (fun A : Sq ℝ n => A i j) heq)
      · apply Rat.cast_injective (α := ℝ)
        simpa [toReal, Matrix.trace, Matrix.diag, map_sum] using hy.2.2
    obtain ⟨z, hz⟩ := candidate_surj n (Y, 0)
    refine ⟨z, ?_⟩
    unfold passes
    rw [hz]
    exact ⟨hy', Or.inl rfl⟩
  have hc : Continuous (fun X : Sq ℝ n => ‖toReal Y - X‖ ^ 2) :=
    (funext (squaredDistance_eval Y) ▸ (squaredDistance Y).continuous)
  obtain ⟨P, hP, hmin⟩ := (compact_feasible n d).exists_isMinOn
    (feasible_nonempty hd) hc.continuousOn
  change IsProjector d P at hP
  have hp : 0 < ‖toReal Y - P‖ ^ 2 := by
    have hne : toReal Y ≠ P := fun he => hy (he.symm ▸ hP)
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _
  have hop : IsOpen {X : Sq ℝ n | ‖toReal Y - X‖ ^ 2 < 2 * ‖toReal Y - P‖ ^ 2} :=
    isOpen_lt hc continuous_const
  obtain ⟨_, hnear, Q, hQ, rfl⟩ := (mem_closure_iff.mp (rational_dense hP)) _ hop
    (show ‖toReal Y - P‖ ^ 2 < 2 * ‖toReal Y - P‖ ^ 2 by linarith)
  have hpos : ∀ X ∈ cube n, 0 < (distanceTest d Y Q).evalR X := by
    intro X _
    apply distanceTest_iff.mpr
    intro hX
    exact lt_of_lt_of_le hnear (mul_le_mul_of_nonneg_left (hmin hX) (by norm_num))
  obtain ⟨m, hm⟩ := positiveGrid_complete hpos
  obtain ⟨z, hz⟩ := candidate_surj n (Q, m)
  refine ⟨z, ?_⟩
  unfold passes
  rw [hz]
  exact ⟨hQ, Or.inr hm⟩

/-- A deterministic rank-d rational projector from rational data. -/
def selectProjector (hd : d ≤ n) (Y : Sq ℚ n) : Sq ℚ n :=
  (candidate n (Nat.find (passes_exists hd Y))).1

theorem selectProjector_spec (hd : d ≤ n) (Y : Sq ℚ n) :
    let Q := selectProjector hd Y
    IsProjector d Q ∧ ∀ P : Sq ℝ n, IsProjector d P →
      ‖toReal Y - toReal Q‖ ^ 2 ≤ 2 * ‖toReal Y - P‖ ^ 2 := by
  obtain ⟨hQ, h⟩ := Nat.find_spec (passes_exists hd Y)
  refine ⟨hQ, fun P hP => ?_⟩
  rcases h with h | h
  · change Y = selectProjector hd Y at h
    rw [← h, sub_self, norm_zero, zero_pow (by decide)]
    positivity
  · exact (distanceTest_iff.mp (positiveGrid_sound h (P := P) hP.entry_le) hP).le

/-- The selected projector satisfies the residual estimate against every
rank-d orthogonal projector, with no rank condition on Y. -/
theorem selectProjector_residual (hd : d ≤ n) (Y : Sq ℚ n) {P : Sq ℝ n}
    (hP : IsProjector d P) :
    ‖(1 - toReal (selectProjector hd Y)) * toReal Y‖ ≤
      Real.sqrt ((d : ℝ) + 1) * ‖toReal Y - P‖ := by
  obtain ⟨hQ, hdist⟩ := selectProjector_spec hd Y
  let Q := toReal (selectProjector hd Y)
  have hQr : IsProjector d Q := hQ.real
  have he : (1 - Q) * (toReal Y - Q) = (1 - Q) * toReal Y := by
    rw [Matrix.mul_sub, Matrix.sub_mul 1 Q Q, Matrix.one_mul, hQr.2.1, sub_self, sub_zero]
  rw [← he]
  apply (residual_norm_le hQr _).trans
  by_cases hd0 : d = 0
  · have hz {A : Sq ℝ n} (hA : IsProjector d A) : A = 0 := by
      have hsq : ‖A‖ ^ 2 = 0 := by
        rw [frobenius_sq_trace, hA.1, hA.2.1, hA.2.2, hd0, Nat.cast_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hz hP, hz hQr, hd0]
    simp
  have hd1 : (2 : ℝ) ≤ d + (1 : ℝ) := by
    exact_mod_cast (show 2 ≤ d + 1 by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (hdist P hP).trans (mul_le_mul_of_nonneg_right hd1 (sq_nonneg _))

theorem selectProjector_recovery (hd : d < n) (Y : Sq ℚ n) {P : Sq ℝ n}
    (hP : IsProjector d P) {ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 < R)
    (hY : ‖toReal Y - P‖ ≤ 2 * Real.sqrt n * (ε / (32 * n * R))) :
    IsProjector d (selectProjector hd.le Y) ∧
      ‖toReal (selectProjector hd.le Y) - P‖ ≤ ε / (4 * R) := by
  have hQ := (selectProjector_spec hd.le Y).1
  exact ⟨hQ, recovery_tolerance hd hε hR hP hQ.real (selectProjector_residual hd.le Y hP) hY⟩

end FairPCA
