import FairPCA.MinorBound
import FairPCA.MinorHeight
import FairPCA.Volume
import FairPCA.Spectral

/-!
# Quantitative spectral windows from a dyadic principal-minor bound

Let r = n − k − 1. If k + 2 eigenvalues lie in an interval of width γ, shift
by one of them and set all shifted eigenvalues in that interval to zero.
The resulting matrix has rank strictly below r and differs entrywise from
the shift by at most nγ. A cofactor estimate bounds every principal r-minor.
A uniform lower bound on even one such minor therefore excludes the cluster.
-/

namespace FairPCA.Perturb
open Matrix Finset

variable {n k r b c : ℕ}

/-- The exponent of a uniform window. The eigenvalues are bounded by 2^b
and at least one principal r-minor of every shift is at least 2^(-c) in
absolute value. -/
def gapExponent (n b c : ℕ) : ℕ :=
  c + (n * n + (b + 1 + n) * n) + 3 * n + 1

private theorem adjugate_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hr : Fintype.card ι ≤ n)
    (ha : ∀ i j, |A i j| ≤ (2 : ℝ)^b) (i j : ι) :
    |A.adjugate i j| ≤ (2 : ℝ)^(n * n + b * n) := by
  have h1 : 1 ≤ (2 : ℝ)^b := one_le_pow₀ (by norm_num)
  have hu (l m : ι) : |A.updateRow j (Pi.single i 1) l m| ≤ (2 : ℝ)^b := by
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    · simpa using h1
    · rw [abs_zero]; positivity
    · exact ha l m
  rw [adjugate_apply]
  exact abs_det_exp hu hr

private theorem rotated_entry_bound {U : Sq ℝ n} (ho : U * U.transpose = 1)
    {v : Fin n → ℝ} {H : ℝ} (hv : ∀ i, |v i| ≤ H) (i j : Fin n) :
    |(U * diagonal v * U.transpose) i j| ≤ (n : ℝ) * H := by
  have hu := orthogonal_mem_cube ho
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _l : Fin n, H := by
      apply sum_le_sum
      intro l _
      rw [Matrix.mul_diagonal, transpose_apply, abs_mul, abs_mul]
      have hH := (abs_nonneg _).trans (hv l)
      simpa only [one_mul, mul_one] using
        mul_le_mul (mul_le_mul (hu i l) (hv l) (abs_nonneg _) zero_le_one)
          (hu j l) (abs_nonneg _) (mul_nonneg zero_le_one hH)
    _ = _ := by simp

private theorem shifted_diagonal {M U : Sq ℝ n} {β : Fin n → ℝ}
    (ho : U * U.transpose = 1) (he : M = U * diagonal β * U.transpose) (μ : ℝ) :
    M - μ • (1 : Sq ℝ n) = U * diagonal (fun i => β i - μ) * U.transpose := by
  have h : diagonal (fun i => β i - μ) = diagonal β - μ • (1 : Sq ℝ n) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    simp
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ho, he]

/-- Erasing a cluster leaves a matrix of rank below r. -/
private theorem erased_rank (U : Sq ℝ n) (v : Fin n → ℝ) (T : Finset (Fin n))
    (hsize : k + 2 + r = n + 1) (ht : k + 2 ≤ T.card) :
    (U * diagonal (fun i => if i ∈ T then 0 else v i) * U.transpose).rank < r := by
  refine lt_of_le_of_lt ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  rw [rank_diagonal, Fintype.card_subtype]
  have hcard := T.card_le_univ
  rw [Fintype.card_fin] at hcard
  have hlt : Tᶜ.card < r := by rw [card_compl, Fintype.card_fin]; omega
  refine lt_of_le_of_lt (card_le_card ?_) hlt
  intro i hi
  exact mem_compl.mpr (fun h => (mem_filter.mp hi).2 (if_pos h))

private theorem erased_error {U : Sq ℝ n} (ho : U * U.transpose = 1)
    (v : Fin n → ℝ) (T : Finset (Fin n)) {γ : ℝ} (hg : 0 ≤ γ)
    (ht : ∀ i ∈ T, |v i| ≤ γ) (i j : Fin n) :
    |(U * diagonal v * U.transpose) i j -
      (U * diagonal (fun l => if l ∈ T then 0 else v l) * U.transpose) i j| ≤ n * γ := by
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  apply rotated_entry_bound ho
  intro l
  by_cases h : l ∈ T
  · simpa [h] using ht l h
  · simpa [h] using hg

private theorem window_minor_scale (hr : r ≤ n) :
    (r : ℝ)^2 * (2 : ℝ)^(n*n + (b+1+n)*n) *
      (n * (1/2 : ℝ)^gapExponent n b c) < (1/2 : ℝ)^c := by
  let z := n*n + (b+1+n)*n
  have hr' : (r : ℝ) ≤ 2^n :=
    (Nat.cast_le.mpr hr).trans (card_le_exp n)
  calc
    _ ≤ ((2 : ℝ)^n)^2 * (2 : ℝ)^z * (2^n * (1/2 : ℝ)^gapExponent n b c) := by
      gcongr
      exact card_le_exp n
    _ = (1/2 : ℝ)^c * (1/2) := by
      rw [show gapExponent n b c = c + z + n * 3 + 1 by unfold gapExponent z; ring]
      rw [div_pow, one_pow, pow_add, pow_add, pow_add, pow_mul, div_pow, one_pow]
      field_simp
      ring
    _ < _ := by exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

/-- For a uniform minor estimate of size 2^(-c), the width 2^(-gapExponent)
is valid simultaneously for all intervals, without a compactness argument
or a priori continuity of the diagonalization. -/
theorem window_of_dyadic_minor {M U : Sq ℝ n} {β : Fin n → ℝ}
    (hsize : k + 2 + r = n + 1)
    (hminor : ∀ μ : ℝ, ∃ S : Samples n r, (1/2 : ℝ)^c ≤
      |principalMinor (M - μ • (1 : Sq ℝ n)) S|)
    (ho : U * U.transpose = 1) (he : M = U * diagonal β * U.transpose)
    (hβ : ∀ i, |β i| ≤ (2 : ℝ)^b) :
    WindowBound β ((1/2 : ℝ)^gapExponent n b c) k := by
  let γ := (1/2 : ℝ)^gapExponent n b c
  have hg : 0 < γ := by unfold γ; positivity
  intro z
  by_contra! h
  let T := window β z γ
  have hcard : k + 2 ≤ T.card := h
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < T.card by omega)
  let v := fun i => β i - β p
  have hv (i) (hi : i ∈ T) : |v i| ≤ γ := by
    obtain ⟨hi₁, hi₂⟩ := mem_window.mp hi
    obtain ⟨hp₁, hp₂⟩ := mem_window.mp hp
    unfold v
    rw [abs_sub_le_iff]
    constructor <;> linarith
  let A := U * diagonal v * U.transpose
  let E := U * diagonal (fun i => if i ∈ T then 0 else v i) * U.transpose
  have hA (i j) : |A i j| ≤ (2 : ℝ)^(b + 1 + n) := by
    have hv' (l) : |v l| ≤ (2 : ℝ)^(b + 1) := by
      refine (abs_sub _ _).trans ?_
      rw [pow_succ]
      linarith [hβ l, hβ p]
    refine (rotated_entry_bound ho hv' i j).trans ?_
    rw [pow_add 2 (b+1) n, mul_comm]
    exact mul_le_mul_of_nonneg_left (card_le_exp n) (by positivity)
  have hE : E.rank < r := erased_rank U v T hsize hcard
  obtain ⟨S, hS⟩ := hminor (β p)
  rw [shifted_diagonal ho he] at hS
  change (1/2 : ℝ)^c ≤ |principalMinor A S| at hS
  have hz : principalMinor E S = 0 := by
    by_contra hn
    exact hE.not_ge (minor_rank_le hn)
  let f := fun i : S.val => i.val
  have hr : r ≤ n := by omega
  have hs : Fintype.card ↥S.val = r := by rw [Fintype.card_coe, sample_size S]
  have ha := adjugate_bound (A := A.submatrix f f) (hs.le.trans hr)
    (fun i j => hA (f i) (f j))
  have hd := volume_det_bound (C := E.submatrix f f) hz ha (by positivity)
    (fun i j => erased_error ho v T hg.le hv (f i) (f j)) (by positivity)
  rw [hs] at hd
  exact (window_minor_scale (b := b) (c := c) hr).not_ge (hS.trans hd)

section SpectralRadius

variable {L w : ℕ}

/-- Entry and eigenvalue height exponents for the whole multiplier box.
The original data entries are at most 2^L in absolute value and the multiplier
coordinates are at most 2^w. Only the exponent is used for the size bound. -/
def pencilEntryExponent (n k L w : ℕ) : ℕ :=
  let z := L + n * (k + 2) + 1
  z + (k + (w + z)) + 1

def pencilSpectralExponent (n k L w : ℕ) : ℕ :=
  n + (n + pencilEntryExponent n k L w)

private theorem D_power_bound {m : ℕ} (hm : m ≤ k + 2) (i j : Fin n) :
    |(D n ^ m) i j| ≤ (2 : ℝ) ^ (n * (k + 2)) := by
  rw [D, diagonal_pow]
  by_cases hij : i = j
  · subst j
    have hn : |node i| ≤ (2 : ℝ)^n := by
      have h : 0 < node i := by unfold node; positivity
      rw [abs_of_pos h]
      refine le_trans ?_ (card_le_exp n)
      unfold node
      exact_mod_cast i.isLt
    rw [diagonal_apply_eq, Pi.pow_apply, abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) hn m).trans ?_
    rw [← pow_mul]
    exact exp_mono (Nat.mul_le_mul_left n hm)
  · rw [diagonal_apply_ne _ hij, abs_zero]
    positivity

theorem shifted_data_bound {A : Sq ℝ n} {u : ℝ} {m : ℕ} (hu : |u| ≤ 1)
    (hA : ∀ i j, |A i j| ≤ (2 : ℝ)^L) (hm : m ≤ k + 2) (i j : Fin n) :
    |(A + u • D n ^ m) i j| ≤ (2 : ℝ)^(L + n * (k + 2) + 1) := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply abs_add_exp (hA i j)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (D_power_bound hm i j)

theorem perturbed_entry_bound {C : Sq ℝ n} {B : Fin k → Sq ℝ n}
    {u : ℝ} {y : Fin k → ℝ} (hu : |u| ≤ 1)
    (hC : ∀ i j, |C i j| ≤ (2 : ℝ)^L) (hB : ∀ t i j, |B t i j| ≤ (2 : ℝ)^L)
    (hy : ∀ t, |y t| ≤ (2 : ℝ)^w) (i j : Fin n) :
    |perturbed C B u y i j| ≤ (2 : ℝ)^pencilEntryExponent n k L w := by
  have hc := shifted_data_bound hu hC (show 1 ≤ k+2 by omega) i j
  rw [pow_one] at hc
  rw [perturbed, Matrix.add_apply, Matrix.sum_apply]
  apply abs_add_exp hc
  apply abs_sum_exp _ (by rw [Fintype.card_fin]; exact card_le_exp k)
  intro l
  rw [Matrix.smul_apply, smul_eq_mul]
  exact abs_mul_exp (hy l) (shifted_data_bound hu (hB l) (by omega : l.val + 2 ≤ k + 2) i j)

private theorem product_entry_bound {A B : Sq ℝ n} {a b : ℕ}
    (hA : ∀ i j, |A i j| ≤ (2 : ℝ)^a)
    (hB : ∀ i j, |B i j| ≤ (2 : ℝ)^b) (i j : Fin n) :
    |(A * B) i j| ≤ (2 : ℝ)^(n + (a + b)) := by
  rw [Matrix.mul_apply]
  exact abs_sum_exp (fun l => abs_mul_exp (hA i l) (hB l j))
    (by rw [Fintype.card_fin]; exact card_le_exp n)

/-- A label-independent spectral bound from the original data heights. -/
theorem perturbed_eigenvalue_bound {C : Sq ℝ n} {B : Fin k → Sq ℝ n}
    {u : ℝ} {y : Fin k → ℝ} {U : Sq ℝ n} {β : Fin n → ℝ} (hu : |u| ≤ 1)
    (hC : ∀ i j, |C i j| ≤ (2 : ℝ)^L) (hB : ∀ t i j, |B t i j| ≤ (2 : ℝ)^L)
    (hy : ∀ t, |y t| ≤ (2 : ℝ)^w)
    (ho : U * U.transpose = 1) (he : perturbed C B u y = U * diagonal β * U.transpose)
    (i : Fin n) : |β i| ≤ (2 : ℝ)^pencilSpectralExponent n k L w := by
  have hU (l m : Fin n) : |U l m| ≤ (2 : ℝ)^0 := by
    rw [pow_zero]
    exact orthogonal_mem_cube ho l m
  have hUt (l m : Fin n) : |U.transpose l m| ≤ (2 : ℝ)^0 := hU m l
  have hb := product_entry_bound (product_entry_bound hUt (perturbed_entry_bound hu hC hB hy))
    hU i i
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp ho, Matrix.one_mul,
    Matrix.mul_assoc, mul_eq_one_comm.mp ho, Matrix.mul_one, diagonal_apply_eq] at hb
  simpa only [pencilSpectralExponent, Nat.zero_add, Nat.add_zero] using hb

end SpectralRadius

end FairPCA.Perturb
