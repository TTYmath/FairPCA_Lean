import FairPCA.QuantFilter
import FairPCA.FastRecovery

/-! # Exact rational parameters for the spectral query -/
namespace FairPCA.Perturb
variable {n d k A : ℕ}

/-- The gap radius is rational even when k+2 is not a power of two. -/
def cutoffRat (k g : ℕ) : ℚ := (1/2 : ℚ)^g / (4 * (k + 2 : ℚ))

theorem cutoffRat_cast (k g : ℕ) :
    (cutoffRat k g : ℝ) = cutoffRadius ((1/2 : ℝ)^g) k := by
  simp [cutoffRat, cutoffRadius]

theorem dyadic_bits (a : ℕ) : RatBits (a+1) ((1/2 : ℚ)^a) := by
  have h := ratBits_of_nat_fraction (x := 1) (y := 2^a)
    (Nat.one_le_pow a 2 (by decide)) le_rfl (by positivity)
  simpa [div_pow] using h

theorem cutoffRat_bits (k g : ℕ) : RatBits (g + 2 + (k+2) + 1) (cutoffRat k g) := by
  have hd : 2^g * (4 * (k+2)) ≤ 2^(g + 2 + (k+2)) := by
    rw [pow_add, pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have h := ratBits_of_nat_fraction (x := 1) (Nat.one_le_pow _ _ (by decide)) hd (by positivity)
  simpa [cutoffRat, div_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h

theorem spectralRadius_bits (n k L w : ℕ) :
    RatBits (pencilSpectralExponent n k L w + 2 + 1) (spectralRadius n k L w : ℚ) := by
  have hd : spectralRadius n k L w ≤ 2^(pencilSpectralExponent n k L w + 2) := by
    rw [spectralRadius, pow_add, mul_comm]; norm_num
  simpa using ratBits_of_nat_fraction hd (y := 1)
    (Nat.one_le_pow _ _ (by decide)) (by decide)

private theorem factor_cap (n d : ℕ) :
    Fast.factor n d ≤ 2^(1+n+(d+1)*2+1) := by
  have h : 2*n*(d+1)^2 ≤ (2 : ℕ)^(1+n+(d+1)*2) := by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
  rw [pow_succ, mul_two]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) h

theorem eta_bits (hn : 0 < n) {R : ℚ} (hR : 1 ≤ (R : ℝ)) (ha : RatBits A R) (d t : ℕ) :
    RatBits (accuracyCap n d t A + 1) (Fast.eta n d R t) := by
  have hq : 0 < R := Rat.cast_pos.mp (by linarith : 0 < (R : ℝ))
  have hnum := Rat.num_pos.mpr hq
  have hnat : 0 < R.num.natAbs := Int.natAbs_pos.mpr hnum.ne'
  have hh : R.num.natAbs ≤ 2^A := (Nat.size_le.mp ha.1).le
  have hd : R.den ≤ 2^accuracyCap n d t A :=
    (Nat.size_le.mp ha.2).le.trans (Nat.pow_le_pow_right (by decide) (by unfold accuracyCap; omega))
  have he : 2^t * 32 * n * R.num.natAbs * Fast.factor n d ≤ 2^accuracyCap n d t A := by
    unfold accuracyCap
    conv_rhs => rw [pow_add, pow_add, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) hh)
      (factor_cap n d)
  have hz : (R.num.natAbs : ℚ) = R * R.den := by
    rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  have hx : Fast.eta n d R t = (R.den : ℚ) /
      ((2^t * 32 * n * R.num.natAbs * Fast.factor n d : ℕ) : ℚ) := by
    unfold Fast.eta precision tolerance
    push_cast
    rw [hz]
    have hden : 0 < R.den := R.den_pos
    have hf := Fast.factor_pos n d
    field_simp
  rw [hx]
  exact ratBits_of_nat_fraction hd he (Nat.mul_pos (by positivity) (Fast.factor_pos _ _))

/-- Both integer indices of the real filter can be recovered using only
rational operations, a ceiling and a natural binary logarithm. -/
theorem rational_indices (k b g d t : ℕ) {R : ℚ} (hn : 0 < n) (hr : 1 ≤ (R : ℝ)) :
    rationalFilterLog (4 * 2^b / cutoffRat k g) =
        filterLog (4 * (2 : ℝ)^b / cutoffRadius ((1/2 : ℝ)^g) k) ∧
    rationalFilterLog (1 / Fast.eta n d R t) =
        filterLog (1 / (Fast.eta n d R t : ℝ)) := by
  have hd := cutoffRadius_pos (by positivity : 0 < (1/2 : ℝ)^g) k
  have he := (Fast.eta_bounds hn d hr t).1
  constructor
  · rw [rationalFilterLog_correct]
    · simp [cutoffRat_cast]
    · push_cast
      rw [cutoffRat_cast]
      positivity
  · rw [rationalFilterLog_correct]
    · simp
    · push_cast; positivity

end FairPCA.Perturb
