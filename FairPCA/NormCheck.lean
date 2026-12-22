import FairPCA.Recovery
import FairPCA.Coordinates

/-!
# Scalar polynomial inequalities for the spectral tests

For a real symmetric matrix A, the sign test uses the coefficients of
det(X I + A). A negative eigenvalue would give a positive root, which is
impossible for a monic polynomial with nonnegative coefficients.
-/
noncomputable section
namespace FairPCA
open Matrix Polynomial Unitary
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {A : Sq ℝ n}

theorem spectralHom_posSemidef_iff (hA : A.IsHermitian) (v : Fin n → ℝ) :
    (spectralHom hA v).PosSemidef ↔ ∀ i, 0 ≤ v i := by
  rw [spectralHom_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff]

theorem operatorNorm_le_iff_psd (hA : A.IsHermitian) {R : ℝ} (hR : 0 ≤ R) :
    operatorNorm A ≤ R ↔ (R^2 • (1 : Sq ℝ n) - A^2).PosSemidef := by
  have hid : R^2 • (1 : Sq ℝ n) - A^2 =
      spectralHom hA (R^2 • (1 : Fin n → ℝ) - hA.eigenvalues ^ 2) := by
    rw [map_sub, map_pow, map_smul, map_one, spectralHom_eigenvalues]
  have hn : operatorNorm A = ‖hA.eigenvalues‖ := by
    rw [operatorNorm, ← spectralHom_norm hA, spectralHom_eigenvalues]
  rw [hid, spectralHom_posSemidef_iff, hn, pi_norm_le_iff_of_nonneg hR]
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    sub_nonneg, sq_le_sq, abs_of_nonneg hR, Real.norm_eq_abs]

def signPoly (A : Sq ℝ n) : ℝ[X] := (-1)^n * A.charpoly.comp (-X)

theorem signPoly_prod (hA : A.IsHermitian) :
    signPoly A = ∏ i, (X + C (hA.eigenvalues i)) := by
  rw [signPoly, hA.charpoly_eq, prod_comp]
  have hn : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [show (-1 : ℝ[X])^n = (-1)^(Finset.univ : Finset (Fin n)).card by rw [hn],
    ← Finset.prod_neg]
  simp only [sub_comp, X_comp, C_comp, RCLike.ofReal_real_eq_id, id_eq, neg_sub]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem signPoly_degree (hA : A.IsHermitian) : (signPoly A).natDegree = n := by
  rw [signPoly_prod hA, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp

private theorem prod_coeff_nonneg (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (s : Finset (Fin n)) (j : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (v i))).coeff j := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp only [Finset.prod_empty, coeff_one]; split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_comm, mul_add, coeff_add, coeff_mul_C]
    apply add_nonneg _ (mul_nonneg (ih j) (hv i))
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact ih j

private theorem prod_coeff_pos (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (s : Finset (Fin n)) (j : ℕ) (hj : j ≤ s.card) :
    0 < (∏ i ∈ s, (X + C (v i))).coeff j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.card_empty, Nat.le_zero] at hj
    simp [hj]
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hj
    rw [Finset.prod_insert hi, mul_comm, mul_add, coeff_add, coeff_mul_C]
    cases j with
    | zero =>
      rw [coeff_mul_X_zero, zero_add]
      exact mul_pos (ih 0 (Nat.zero_le _)) (hv i)
    | succ j =>
      rw [coeff_mul_X]
      exact add_pos_of_pos_of_nonneg (ih j (by omega))
        (mul_nonneg (prod_coeff_nonneg v (fun r => (hv r).le) _ _) (hv i).le)

private theorem signPoly_root (hA : A.IsHermitian) (i : Fin n) :
    (signPoly A).eval (-hA.eigenvalues i) = 0 := by
  rw [signPoly_prod hA, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem posSemidef_iff_coeff (hA : A.IsHermitian) :
    A.PosSemidef ↔ ∀ i : Fin (n+1), 0 ≤ (signPoly A).coeff i.val := by
  rw [hA.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro h i
    rw [signPoly_prod hA]
    exact prod_coeff_nonneg _ h _ _
  · intro h i
    change 0 ≤ hA.eigenvalues i
    by_contra! hn
    have hmon : (signPoly A).Monic := by
      rw [signPoly_prod hA]
      exact monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)
    have hm := hmon.coeff_natDegree
    rw [signPoly_degree hA] at hm
    have hpos : 0 < (signPoly A).eval (-hA.eigenvalues i) := by
      rw [eval_eq_sum_range, signPoly_degree hA]
      apply Finset.sum_pos'
      · intro j hj
        exact mul_nonneg (h ⟨j, Finset.mem_range.mp hj⟩) (pow_nonneg (neg_pos.mpr hn).le j)
      · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        rw [hm, one_mul]
        exact pow_pos (neg_pos.mpr hn) _
    exact hpos.ne' (signPoly_root hA i)

theorem posDef_iff_coeff (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i : Fin (n+1), 0 < (signPoly A).coeff i.val := by
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i
    rw [signPoly_prod hA]
    exact prod_coeff_pos _ h _ _ (by simpa using Nat.le_of_lt_succ i.isLt)
  · intro h i
    have hps := (posSemidef_iff_coeff hA).mpr fun j => (h j).le
    refine lt_of_le_of_ne (hps.eigenvalues_nonneg i) ?_
    intro hz
    have hroot := signPoly_root hA i
    rw [← hz, neg_zero, ← coeff_zero_eq_eval_zero] at hroot
    exact (h 0).ne' hroot

theorem operatorNorm_le_iff_coeff (hA : A.IsHermitian) {R : ℝ} (hR : 0 ≤ R) :
    operatorNorm A ≤ R ↔ ∀ i : Fin (n+1),
      0 ≤ (signPoly (R^2 • (1 : Sq ℝ n) - A^2)).coeff i.val := by
  rw [operatorNorm_le_iff_psd hA hR]
  exact posSemidef_iff_coeff ((isHermitian_one.smul (show IsSelfAdjoint (R^2) from rfl)).sub
    (hA.pow 2))

theorem gap_iff_coeff (hA : A.IsHermitian) (δ : ℝ) :
    (A^2 - δ^2 • (1 : Sq ℝ n)).PosDef ↔ ∀ i : Fin (n+1),
      0 < (signPoly (A^2 - δ^2 • (1 : Sq ℝ n))).coeff i.val :=
  posDef_iff_coeff ((hA.pow 2).sub
    (isHermitian_one.smul (show IsSelfAdjoint (δ^2) from rfl)))

theorem correction_iff_coeff {q : ℕ} (hA : A.IsHermitian) (μ : ℝ) (E : Matrix (Fin n) (Fin q) ℝ) :
    (correctionMatrix (A - μ • (1 : Sq ℝ n)) E).PosDef ↔ ∀ i : Fin (n+1),
      0 < (signPoly (correctionMatrix (A - μ • (1 : Sq ℝ n)) E)).coeff i.val := by
  have h := isHermitian_mul_conjTranspose_self E
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact posDef_iff_coeff (((hA.sub
    (isHermitian_one.smul (show IsSelfAdjoint μ from rfl))).pow 2).add h)

/-- One upper bound test, one gap test, and one test per correction column. -/
theorem spectral_test_count {a b k : ℕ} (hab : a+b ≤ k+1) (n : ℕ) :
    (n+1) + (n+1) + a*(n+1) + b*(n+1) ≤ (k+3)*(n+1) := by
  calc
    _ = (a+b+2)*(n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end FairPCA
