import FairPCA.QuantBox

/-!
# Degree and coefficient heights of the rational spectral filter

The two real logarithms in the specification can be evaluated exactly on
positive rational inputs using natural ceilings and a binary ceiling logarithm.
The bounds include the extra precision for the local-volume recovery estimate.
-/

namespace FairPCA.Perturb
open Finset Polynomial

variable {n k d L w t A b g m h : ℕ}

/-- Executable ceiling of the base-two logarithm, truncated at zero. -/
def rationalFilterLog (x : ℚ) : ℕ := Nat.clog 2 ⌈x⌉₊

theorem filterLog_le_iff {x : ℝ} (hx : 0 < x) (a : ℕ) :
    filterLog x ≤ a ↔ x ≤ (2 : ℝ)^a := by
  rw [filterLog, Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num) hx,
    Real.rpow_natCast]

theorem rationalFilterLog_correct (x : ℚ) (hx : 0 < (x : ℝ)) :
    rationalFilterLog x = filterLog (x : ℝ) := by
  have hle (a : ℕ) : rationalFilterLog x ≤ a ↔ filterLog (x : ℝ) ≤ a := by
    rw [rationalFilterLog, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le,
      filterLog_le_iff hx]
    push_cast
    norm_cast
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Upper bound for the dyadic scale index with radius 4·2^b and width 2^(-g). -/
def scaleCap (k b g : ℕ) := b + g + 4 + (k + 2)

/-- Upper bound for the accuracy index with the precision required by
local-volume projector recovery. -/
def accuracyCap (n d t A : ℕ) :=
  t + 5 + n + A + (1 + n + (d + 1) * 2 + 1)

theorem scale_index_le (k b g : ℕ) :
    filterLog (4 * (2 : ℝ)^b / cutoffRadius ((1/2 : ℝ)^g) k) ≤ scaleCap k b g := by
  have hd := cutoffRadius_pos (show 0 < (1/2 : ℝ)^g by positivity) k
  apply (filterLog_le_iff (by positivity) _).mpr
  unfold scaleCap
  rw [pow_add]
  have hk : (k : ℝ) + 2 ≤ 2^(k + 2) := by
    simpa using card_le_exp (k+2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity))
  rw [cutoffRadius, div_pow, one_pow, pow_add, pow_add]
  apply le_of_eq
  field_simp
  ring

theorem accuracy_index_le {R : ℚ} (hn : 0 < n) (hR : 1 ≤ (R : ℝ)) (ha : RatBits A R)
    (d t : ℕ) :
    filterLog (1 / ((1/(2:ℝ)^t) / (32 * n * (R : ℝ) * (1 + 2 * n * ((d:ℝ)+1)^2)))) ≤
      accuracyCap n d t A := by
  have hr : 0 < (R : ℝ) := by linarith
  have hr' := (le_abs_self _).trans ha.abs_cast_le
  have hd : (d : ℝ) + 1 ≤ 2^(d + 1) := by simpa using card_le_exp (d + 1)
  have hb : 2 * (n : ℝ) * ((d : ℝ) + 1)^2 ≤ (2 : ℝ)^(1 + n + (d + 1) * 2) := by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (card_le_exp n) (by norm_num))
      (pow_le_pow_left₀ (by positivity) hd 2) (by positivity) (by positivity)
  have hc : 1 + 2 * (n : ℝ) * ((d : ℝ) + 1)^2 ≤ (2 : ℝ)^(1 + n + (d + 1) * 2 + 1) := by
    conv_rhs => rw [pow_succ, mul_two]
    exact add_le_add (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hb
  apply (filterLog_le_iff (by positivity) _).mpr
  calc
    _ = 2^t * 32 * (n : ℝ) * (R : ℝ) * (1 + 2 * n * ((d:ℝ)+1)^2) := by
      field_simp
    _ ≤ 2^t * 32 * (2 : ℝ)^n * 2^A * 2^(1 + n + (d + 1) * 2 + 1) := by
      gcongr
      exact card_le_exp n
    _ = _ := by
      unfold accuracyCap
      conv_rhs => rw [pow_add, pow_add, pow_add, pow_add]
      norm_num

/-- An integer polynomial clearing all dyadic denominators at once. -/
noncomputable def filterNumerator (B m h : ℕ) : ℕ[X] :=
  ∏ j ∈ range (m + 1), (C (2^m) * X + C (B * 2^(m-j))) ^ (2*h)

def filterDenExponent (m h : ℕ) : ℕ := m * (2*h) * (m+1)

def filterCoeffExponent (b m h : ℕ) : ℕ := (b+m+1) * (2*h) * (m+1)

/-- Identity of polynomials over the rationals. No numerical approximation of
a coefficient or logarithm is needed to build this numerator. -/
theorem filterNumerator_cast (B m h : ℕ) :
    (filterNumerator B m h).map (Nat.castRingHom ℚ) =
      C ((2 : ℚ)^filterDenExponent m h) * filterPoly (B : ℚ) m h := by
  have he (j : ℕ) (hj : j ∈ range (m+1)) :
      (B : ℚ) * 2^(m-j) = 2^m * ((B : ℚ) / 2^j) := by
    have hle : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← mul_div_assoc, eq_div_iff (by positivity), mul_assoc, ← pow_add,
      Nat.sub_add_cancel hle, mul_comm]
  unfold filterNumerator filterPoly
  rw [Polynomial.map_prod]
  calc
    _ = ∏ j ∈ range (m+1),
        ((C ((2 : ℚ)^m) : ℚ[X])^(2*h) * (X + C ((B : ℚ) / 2^j))^(2*h)) := by
      apply prod_congr rfl
      intro j hj
      rw [← mul_pow, mul_add, ← map_mul]
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Nat.coe_castRingHom, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, he j hj]
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, filterDenExponent]
      conv_rhs => rw [pow_mul, pow_mul, C_pow, C_pow]

private theorem nat_coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : p.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    exact Nat.zero_le _
  rw [eval_eq_sum_range]
  simpa only [one_pow, mul_one] using
    (single_le_sum (f := fun j => p.coeff j * 1^j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : i < p.natDegree + 1)))

theorem filterNumerator_coeff_le {B : ℕ} (hB : B ≤ 2^b) (m h i : ℕ) :
    (filterNumerator B m h).coeff i ≤ 2^filterCoeffExponent b m h := by
  apply (nat_coeff_le_eval_one _ _).trans
  unfold filterNumerator
  rw [eval_prod]
  calc
    _ ≤ ∏ _j ∈ range (m+1), (2^(b+m+1))^(2*h) := by
      refine prod_le_prod (fun _ _ => Nat.zero_le _) ?_
      intro j _
      rw [eval_pow, eval_add, eval_mul, eval_C, eval_C, eval_X, mul_one]
      apply Nat.pow_le_pow_left
      rw [pow_succ, mul_two, pow_add]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
        (Nat.mul_le_mul hB (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
    _ = _ := by
      rw [prod_const, card_range, filterCoeffExponent]
      conv_rhs => rw [pow_mul, pow_mul]

theorem filterPoly_coeff_integer {B : ℕ} (hB : B ≤ 2^b) (m h i : ℕ) :
    ∃ z : ℕ, z ≤ 2^filterCoeffExponent b m h ∧
      (filterPoly (B : ℚ) m h).coeff i = (z : ℚ) / 2^filterDenExponent m h := by
  refine ⟨_, filterNumerator_coeff_le hB m h i, ?_⟩
  have hc := congrArg (fun p : ℚ[X] => p.coeff i) (filterNumerator_cast B m h)
  simp only [coeff_map, Nat.coe_castRingHom, coeff_C_mul] at hc
  rw [hc, mul_div_cancel_left₀ _ (by positivity)]

/-- Reduction of a positive-denominator fraction cannot increase either
the numerator magnitude or the denominator. -/
theorem ratBits_of_nat_fraction {x y e : ℕ} (hx : x ≤ 2^e) (hy : y ≤ 2^e)
    (hy0 : 0 < y) : RatBits (e + 1) ((x : ℚ) / y) := by
  have hy' : (y : ℤ) ≠ 0 := by positivity
  obtain ⟨a, h₁, h₂⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (x : ℤ) hy'
  have ha : 0 < a.natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    rw [h, zero_mul] at h₂
    exact hy' h₂
  have hn := congrArg Int.natAbs h₁
  have hd := congrArg Int.natAbs h₂
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] at hn hd
  have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self e)
  exact ⟨Nat.size_le.mpr (((Nat.le_mul_of_pos_left _ ha).trans_eq hn.symm).trans_lt
    (hx.trans_lt hlt)), Nat.size_le.mpr (((Nat.le_mul_of_pos_left _ ha).trans_eq hd.symm).trans_lt
    (hy.trans_lt hlt))⟩

theorem filterPoly_coeff_bits {B : ℕ} (hB : B ≤ 2^b) {M H : ℕ} (hm : m ≤ M) (hh : h ≤ H)
    (i : ℕ) : RatBits (filterCoeffExponent b M H + 1) ((filterPoly (B : ℚ) m h).coeff i) := by
  obtain ⟨z, hz, he⟩ := filterPoly_coeff_integer hB m h i
  rw [he, show (2 : ℚ)^filterDenExponent m h = ((2^filterDenExponent m h : ℕ) : ℚ)
    by push_cast; rfl]
  apply ratBits_of_nat_fraction _ _ (by positivity)
  · refine hz.trans (Nat.pow_le_pow_right (by decide) ?_)
    unfold filterCoeffExponent
    gcongr
  · apply Nat.pow_le_pow_right (by decide)
    unfold filterDenExponent filterCoeffExponent
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hh)) (by omega)

/-- The actual filter parameters, degree, and heights of all rational
coefficients obey polynomial bounds in the integer exponents. -/
theorem quantitative_filter_bounds (k b g d t : ℕ) {R : ℚ}
    (hn : 0 < n) (hR : 1 ≤ (R : ℝ)) (ha : RatBits A R) :
    let m := filterLog (4 * (2 : ℝ)^b / cutoffRadius ((1/2 : ℝ)^g) k)
    let h := filterLog (1 / ((1/(2:ℝ)^t) / (32 * n * (R : ℝ) * (1 + 2 * n * ((d:ℝ)+1)^2))))
    let p := filterPoly (4 * (2 : ℚ)^b) m h
    m ≤ scaleCap k b g ∧ h ≤ accuracyCap n d t A ∧
      p.natDegree ≤ 2 * accuracyCap n d t A * (scaleCap k b g + 1) ∧
      ∀ i, RatBits (filterCoeffExponent (b+2) (scaleCap k b g) (accuracyCap n d t A) + 1)
        (p.coeff i) := by
  intro m h p
  have hm : m ≤ scaleCap k b g := scale_index_le k b g
  have hh : h ≤ accuracyCap n d t A := accuracy_index_le hn hR ha d t
  refine ⟨hm, hh, ?_, ?_⟩
  · unfold p
    rw [filterPoly_degree]
    gcongr
  · intro i
    have he : 4 * (2 : ℚ)^b = ((4 * 2^b : ℕ) : ℚ) := by push_cast; rfl
    unfold p
    rw [he]
    exact filterPoly_coeff_bits (by rw [pow_add, mul_comm]; norm_num :
      4 * 2^b ≤ 2^(b+2)) hm hh i

end FairPCA.Perturb
