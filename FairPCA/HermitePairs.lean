import FairPCA.HermiteRoots

/-! # Diagonalization on conjugate root pairs

Over a nonreal pair a nonzero complex coefficient has a square root.
Multiplying the evaluation vector by this root makes the real quadratic
form twice the difference of two squares. A zero coefficient uses the
identity transformation, so surjectivity is preserved.
-/

noncomputable section
namespace FairPCA.Hermite
open scoped ComplexConjugate

private def root (a : ℂ) : ℂ :=
  if a = 0 then 1 else (IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)).choose

private theorem root_sq {a : ℂ} (h : a ≠ 0) : root a ^ 2 = a := by
  rw [root, if_neg h]
  exact (IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)).choose_spec

private theorem root_ne (a : ℂ) : root a ≠ 0 := by
  by_cases ha : a = 0
  · simp [root,ha]
  intro h
  exact ha (by rw [← root_sq ha,h]; simp)

/-- Use conjugate choices of the square root on the two half planes. -/
def phase (z a : ℂ) : ℂ :=
  if z.im < 0 then conj (root (conj a)) else if 0 < z.im then root a else 1

theorem phase_ne (z a : ℂ) : phase z a ≠ 0 := by
  unfold phase
  split_ifs <;> simp [root_ne]

theorem phase_conj (z a : ℂ) : phase (conj z) (conj a) = conj (phase z a) := by
  unfold phase
  rcases lt_trichotomy z.im 0 with h|h|h
  · simp [h, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, not_lt_of_ge h.le]

theorem phase_sq {z a : ℂ} (hz : z.im ≠ 0) (ha : a ≠ 0) : phase z a ^ 2 = a := by
  rcases lt_or_gt_of_ne hz with h | h
  · rw [phase, if_pos h, ← _root_.map_pow, root_sq (by simpa), Complex.conj_conj]
  · rw [phase, if_neg (not_lt_of_ge h.le), if_pos h, root_sq ha]

def weight (z a : ℂ) : ℝ :=
  if a = 0 then 0 else if z.im < 0 then -2 else if 0 < z.im then 2 else a.re

private theorem pair_real (z a t : ℂ) (hz : z.im = 0)
    (ha : a.im = 0) (ht : t.im = 0) :
    weight z a * (coordinate z (phase z a * t))^2 = (a * t^2).re := by
  by_cases h : a = 0
  · simp [weight, h]
  simp [weight, phase, coordinate, hz, h, pow_two, ha, ht, Complex.mul_re, Complex.mul_im]

private theorem pair_nonreal (z a t : ℂ) (hz : z.im ≠ 0) (ha : a ≠ 0) :
    weight z a * (coordinate z t)^2 +
      weight (conj z) (conj a) * (coordinate (conj z) (conj t))^2 =
      (t^2).re + (conj (t^2)).re := by
  rcases lt_or_gt_of_ne hz with h|h
  · simp [weight, coordinate, ha, h, not_lt_of_ge h.le, pow_two, Complex.mul_re]
    ring
  · simp [weight, coordinate, ha, h, not_lt_of_ge h.le, pow_two, Complex.mul_re]
    ring

theorem pair_value (z a t : ℂ) (ha : z.im = 0 → a.im = 0)
    (ht : z.im = 0 → t.im = 0) :
    weight z a * (coordinate z (phase z a * t))^2 +
    weight (conj z) (conj a) *
      (coordinate (conj z) (phase (conj z) (conj a) * conj t))^2 =
    (a * t^2).re + (conj a * (conj t)^2).re := by
  by_cases hz : z.im = 0
  · rw [Complex.conj_eq_iff_im.mpr hz, Complex.conj_eq_iff_im.mpr (ha hz),
      Complex.conj_eq_iff_im.mpr (ht hz), pair_real z a t hz (ha hz) (ht hz)]
  by_cases h : a = 0
  · simp [h, weight]
  have he := pair_nonreal z a (phase z a * t) hz h
  rw [mul_pow, phase_sq hz h, _root_.map_mul, _root_.map_mul, _root_.map_pow] at he
  rw [phase_conj]
  exact he

theorem pair_sign (z a : ℂ) :
    sign (weight z a) + sign (weight (conj z) (conj a)) =
    (if z.im = 0 then sign a.re else 0) +
    (if (conj z).im = 0 then sign (conj a).re else 0) := by
  by_cases h : a = 0
  · simp [h,weight,sign]
  rcases lt_trichotomy z.im 0 with h'|h'|h'
  · norm_num [weight, sign, h, h', h'.ne, not_lt_of_ge h'.le]
  · simp [weight,h,h']
  · norm_num [weight, sign, h, h', h'.ne', not_lt_of_ge h'.le]

end FairPCA.Hermite
