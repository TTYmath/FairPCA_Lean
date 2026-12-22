import Mathlib

/-!
The scalar rational filter of Section 3. The polynomial can be built over ℚ or ℝ.
We use natural ceilings so the bounds also work when the argument of log₂ is below 1.
-/

noncomputable section
namespace FairPCA
open Polynomial

/-- The numerator polynomial at dyadic scales, including both endpoints. -/
def filterPoly {K : Type*} [Field K] (R : K) (m h : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (m + 1), (X + C (R / 2 ^ j)) ^ (2 * h)

theorem filterPoly_degree {K : Type*} [Field K] (R : K) (m h : ℕ) :
    (filterPoly R m h).natDegree = 2 * h * (m + 1) := by
  unfold filterPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => (monic_X_add_C _).pow _)]
  simp [natDegree_pow, Nat.mul_comm]

theorem filterPoly_cast (R : ℚ) (m h : ℕ) :
    (filterPoly R m h).map (algebraMap ℚ ℝ) = filterPoly (R : ℝ) m h := by
  simp [filterPoly, Polynomial.map_prod]

def filterProduct (R : ℝ) (m h : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range (m + 1), (x + R / 2 ^ j) ^ (2 * h)

theorem filterPoly_eval (R : ℝ) (m h : ℕ) (x : ℝ) :
    (filterPoly R m h).eval x = filterProduct R m h x := by
  simp [filterPoly, filterProduct, eval_prod]

def rationalFilter (R : ℝ) (m h : ℕ) (x : ℝ) : ℝ :=
  filterProduct R m h x / (filterProduct R m h x + filterProduct R m h (-x))

theorem filterProduct_nonneg (R : ℝ) (m h : ℕ) (x : ℝ) :
    0 ≤ filterProduct R m h x :=
  Finset.prod_nonneg fun _ _ => (even_two_mul h).pow_nonneg _

theorem filterProduct_pos {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (m h : ℕ) :
    0 < filterProduct R m h x :=
  Finset.prod_pos fun _ _ => pow_pos (by positivity) _

/-- No real pole, even inside the excluded spectral interval. -/
theorem filterDenominator_pos {R : ℝ} (hR : 0 < R) (m h : ℕ) (x : ℝ) :
    0 < filterProduct R m h x + filterProduct R m h (-x) := by
  rcases le_total 0 x with hx | hx
  · exact add_pos_of_pos_of_nonneg (filterProduct_pos hR hx m h) (filterProduct_nonneg ..)
  · exact add_pos_of_nonneg_of_pos (filterProduct_nonneg ..)
      (filterProduct_pos hR (neg_nonneg.mpr hx) m h)

theorem rationalFilter_neg {R : ℝ} (hR : 0 < R) (m h : ℕ) (x : ℝ) :
    rationalFilter R m h (-x) = 1 - rationalFilter R m h x := by
  unfold rationalFilter
  rw [neg_neg, add_comm (filterProduct R m h (-x)), eq_sub_iff_add_eq, ← add_div,
    add_comm (filterProduct R m h (-x)), div_self (filterDenominator_pos hR m h x).ne']

theorem rationalFilter_mem_Icc {R : ℝ} (hR : 0 < R) (m h : ℕ) (x : ℝ) :
    rationalFilter R m h x ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := filterDenominator_pos hR m h x
  exact ⟨div_nonneg (filterProduct_nonneg ..) hn.le,
    (div_le_one hn).mpr (le_add_of_nonneg_right (filterProduct_nonneg ..))⟩

/-- At least one scale lies in the half-interval adjacent to x. -/
theorem dyadic_cover {R x : ℝ} {m : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ R) (hm : R / 2 ^ m ≤ x) :
    ∃ j ∈ Finset.range (m + 1), x / 2 ≤ R / 2 ^ j ∧ R / 2 ^ j ≤ x := by
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_, hm⟩
    simp only [pow_zero, div_one] at hm ⊢
    linarith
  | succ m ih =>
    by_cases h : R / 2 ^ m ≤ x
    · obtain ⟨j, hj, hu⟩ := ih h
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hu⟩
    · refine ⟨m + 1, by simp, ?_, hm⟩
      rw [pow_succ, ← div_div]
      linarith

/-- Peel off the good factor. All remaining factors are at most 1. -/
theorem filterProduct_ratio_le {R x : ℝ} {m : ℕ} (hR : 0 < R) (hx : 0 ≤ x)
    (hmax : x ≤ R) (hm : R / 2 ^ m ≤ x) (h : ℕ) :
    filterProduct R m h (-x) / filterProduct R m h x ≤ (1 / 9 : ℝ) ^ h := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := dyadic_cover hx hmax hm
  let t (i : ℕ) := (-x + R / 2 ^ i) / (x + R / 2 ^ i)
  have ht (i : ℕ) : |t i| ≤ 1 := by
    have hs : 0 < R / 2 ^ i := by positivity
    unfold t
    rw [abs_div, abs_of_pos (add_pos_of_nonneg_of_pos hx hs),
      div_le_one (add_pos_of_nonneg_of_pos hx hs)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgood : |t j| ≤ 1 / 3 := by
    have hs : 0 < R / 2 ^ j := by positivity
    unfold t
    rw [abs_div, abs_of_pos (add_pos_of_nonneg_of_pos hx hs),
      div_le_iff₀ (add_pos_of_nonneg_of_pos hx hs)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let f (i : ℕ) := |t i| ^ (2 * h)
  have hf : filterProduct R m h (-x) / filterProduct R m h x =
      ∏ i ∈ Finset.range (m + 1), f i := by
    unfold filterProduct
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    unfold f t
    rw [(even_two_mul h).pow_abs, div_pow]
  rw [hf, ← Finset.mul_prod_erase _ f hj]
  have hrest : ∏ i ∈ (Finset.range (m + 1)).erase j, f i ≤ 1 :=
    Finset.prod_le_one (fun i _ => by unfold f; positivity)
      (fun i _ => pow_le_one₀ (abs_nonneg _) (ht i))
  calc
    _ ≤ f j * 1 := mul_le_mul_of_nonneg_left hrest (by unfold f; positivity)
    _ ≤ (1 / 3 : ℝ) ^ (2 * h) := by
      rw [mul_one]
      exact pow_le_pow_left₀ (abs_nonneg _) hgood _
    _ = _ := by rw [pow_mul]; norm_num

/-- Positive half of the filter estimate. -/
theorem rationalFilter_one_sub_le {R x : ℝ} {m : ℕ} (hR : 0 < R)
    (hx : 0 ≤ x) (hmax : x ≤ R) (hm : R / 2 ^ m ≤ x) (h : ℕ) :
    1 - rationalFilter R m h x ≤ (1 / 9 : ℝ) ^ h := by
  rw [← rationalFilter_neg hR]
  refine le_trans ?_ (filterProduct_ratio_le hR hx hmax hm h)
  unfold rationalFilter
  rw [neg_neg]
  exact div_le_div_of_nonneg_left (filterProduct_nonneg ..) (filterProduct_pos hR hx m h)
    (le_add_of_nonneg_left (filterProduct_nonneg ..))

/-- Indicator used for the positive spectral projector. -/
def positiveStep (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Uniform estimate on the two closed spectral bands. -/
theorem rationalFilter_error {R x : ℝ} {m : ℕ} (hR : 0 < R)
    (hmin : R / 2 ^ m ≤ |x|) (hmax : |x| ≤ R) (h : ℕ) :
    |rationalFilter R m h x - positiveStep x| ≤ (1 / 9 : ℝ) ^ h := by
  obtain ⟨h₀, h₁⟩ := rationalFilter_mem_Icc hR m h x
  have hb := rationalFilter_one_sub_le hR (abs_nonneg x) hmax hmin h
  unfold positiveStep
  split
  next hx =>
    rw [abs_of_pos hx] at hb
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact hb
  next hx =>
    rw [abs_of_nonpos (le_of_not_gt hx), rationalFilter_neg hR, sub_sub_cancel] at hb
    rw [sub_zero, abs_of_nonneg h₀]
    exact hb

def filterLog (x : ℝ) : ℕ := ⌈Real.logb 2 x⌉₊

/-- The chosen number of scales reaches the lower endpoint. -/
theorem filterLog_scale {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    R / 2 ^ filterLog (R / δ) ≤ δ := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos hR hδ)).mp
    (Nat.le_ceil (Real.logb 2 (R / δ)))
  rw [Real.rpow_natCast, div_le_iff₀ hδ, mul_comm] at h
  exact (div_le_iff₀ (by positivity)).mpr h

theorem filterLog_error {η : ℝ} (hη : 0 < η) :
    (1 / 9 : ℝ) ^ filterLog (1 / η) ≤ η := by
  refine le_trans ?_ (filterLog_scale one_pos hη)
  rw [div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- The parameters of the note attain accuracy η at both signs. -/
theorem rationalFilter_approx {R δ η x : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hmin : δ ≤ |x|) (hmax : |x| ≤ R) :
    |rationalFilter R (filterLog (R / δ)) (filterLog (1 / η)) x - positiveStep x| ≤ η :=
  (rationalFilter_error hR ((filterLog_scale hR hδ).trans hmin) hmax _).trans
    (filterLog_error hη)

end FairPCA
