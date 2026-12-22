-- Adapted from SmoothedSDPLean, SmoothedSDP/SlackCostField.lean.
import FairPCA.Machine.DenseCode

-- Basic rational size bounds from RationalInput and PerturbedSize.
namespace FairPCA.Machine
open Finset

variable {N n m ℓ : ℕ} {x : ℝ}

/-- A scalar whose numerator and denominator have the stated size bounds. -/
def BoundedRational (N : ℕ) (x : ℝ) : Prop :=
  ∃ (z : ℤ) (d : ℕ), 0 < d ∧ d ≤ 2 ^ N ∧ |z| ≤ (2 : ℤ) ^ N ∧ (d : ℝ) * x = z

/-- The reduced numerator and denominator suffice. -/
theorem BoundedRational.of_rat (q : ℚ) (hn : q.num.natAbs ≤ 2 ^ N) (hd : q.den ≤ 2 ^ N) :
    BoundedRational N (q : ℝ) := by
  refine ⟨q.num, q.den, q.den_pos, hd, ?_, ?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hn
  · rw [Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]

/-- Reduction to lowest terms does not increase either size bound. -/
theorem boundedRational_iff :
    BoundedRational N x ↔ ∃ q : ℚ, (q : ℝ) = x ∧ q.num.natAbs ≤ 2 ^ N ∧ q.den ≤ 2 ^ N := by
  constructor
  · rintro ⟨z, d, hd, hsize, hz, heq⟩
    refine ⟨Rat.divInt z d, ?_, ?_, ?_⟩
    · rw [Rat.cast_divInt, Int.cast_natCast, div_eq_iff (by positivity), mul_comm, heq]
    · by_cases h : z = 0
      · simp [h]
      have h' := Int.natAbs_le_of_dvd_ne_zero
        (Rat.num_dvd z (show (d : ℤ) ≠ 0 by positivity)) h
      refine h'.trans ?_
      rw [← Int.natCast_natAbs] at hz
      exact_mod_cast hz
    · exact (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp (Rat.den_dvd z d))).trans hsize
  · rintro ⟨q, rfl, hn, hd⟩
    exact BoundedRational.of_rat q hn hd

theorem boundedRational_cast_iff (q : ℚ) :
    BoundedRational N (q : ℝ) ↔ q.num.natAbs ≤ 2 ^ N ∧ q.den ≤ 2 ^ N := by
  simp only [boundedRational_iff, Rat.cast_inj, exists_eq_left]

theorem BoundedRational.abs_le (h : BoundedRational N x) : |x| ≤ (2 : ℝ) ^ N := by
  obtain ⟨z, d, hd, _, hz, he⟩ := h
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ (d : ℝ) * |x| := le_mul_of_one_le_left (abs_nonneg _) hd'
    _ = |(z : ℝ)| := by rw [← he, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)]
    _ ≤ _ := by exact_mod_cast hz

/-- A finite family of bounded rationals has an explicit common
denominator bound, including for the empty family. -/
theorem BoundedRational.common_denominator {I : Type*} [Fintype I] {f : I → ℝ}
    (h : ∀ i, BoundedRational N (f i)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (N * Fintype.card I) ∧
      ∀ i, ∃ z : ℤ, (D : ℝ) * f i = z := by
  classical
  unfold BoundedRational at h
  choose z d hd hsize _ he using h
  refine ⟨∏ i, d i, prod_pos (fun i _ => hd i), ?_, ?_⟩
  · calc
      _ ≤ ∏ _ : I, 2 ^ N := prod_le_prod' (fun i _ => hsize i)
      _ = _ := by rw [prod_const, card_univ, pow_mul]
  · intro i
    obtain ⟨c, hc⟩ := dvd_prod_of_mem d (mem_univ i)
    refine ⟨(c : ℤ) * z i, ?_⟩
    rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm (d i : ℝ), mul_assoc, he]

theorem BoundedRational.of_size {q : ℚ} (h : ratBinarySize q ≤ N) :
    BoundedRational N (q : ℝ) := by
  unfold ratBinarySize at h
  exact .of_rat q (Nat.size_le.mp (by omega : q.num.natAbs.size ≤ N)).le
    (Nat.size_le.mp (by omega : q.den.size ≤ N)).le

end FairPCA.Machine

/-!
# Elementary binary size estimates for forming affine slacks

The estimates use unreduced rational representations throughout the
calculation. They give upper bounds for the final reduced encodings.
-/

namespace FairPCA.Machine.BoundedRational
open Finset

variable {L N : ℕ} {x y : ℝ}

theorem mono (h : BoundedRational L x) (hle : L ≤ N) : BoundedRational N x := by
  obtain ⟨a, d, hd, hdL, ha, he⟩ := h
  exact ⟨a, d, hd, hdL.trans (Nat.pow_le_pow_right (by decide) hle),
    ha.trans (pow_le_pow_right₀ (by decide) hle), he⟩

theorem zero (N : ℕ) : BoundedRational N 0 :=
  ⟨0, 1, by decide, Nat.one_le_two_pow, by rw [abs_zero]; positivity, by simp⟩

theorem one (N : ℕ) : BoundedRational N 1 :=
  ⟨1, 1, by decide, Nat.one_le_two_pow, by rw [abs_one]; exact one_le_pow₀ (by decide), by simp⟩

theorem nat (n : ℕ) (h : n ≤ 2 ^ N) : BoundedRational N n :=
  ⟨n, 1, by decide, Nat.one_le_two_pow, by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast h, by simp⟩

theorem half : BoundedRational 1 (1 / 2) :=
  ⟨1, 2, by decide, by decide, by decide, by norm_num⟩

theorem quarter : BoundedRational 2 (1 / 4) :=
  ⟨1, 4, by decide, by decide, by decide, by norm_num⟩

theorem two : BoundedRational 1 2 := by
  exact ⟨2, 1, by decide, by decide, by decide, by norm_num⟩

theorem three : BoundedRational 2 3 := by
  exact ⟨3, 1, by decide, by decide, by decide, by norm_num⟩

theorem five : BoundedRational 3 5 := by
  exact ⟨5, 1, by decide, by decide, by decide, by norm_num⟩

theorem neg (h : BoundedRational L x) : BoundedRational L (-x) := by
  obtain ⟨a, d, hd, hdL, ha, he⟩ := h
  exact ⟨-a, d, hd, hdL, by rwa [abs_neg], by rw [mul_neg, he, Int.cast_neg]⟩

theorem mul (hx : BoundedRational L x) (hy : BoundedRational N y) :
    BoundedRational (L + N) (x * y) := by
  obtain ⟨a, d, hd, hdL, ha, he⟩ := hx
  obtain ⟨b, e, he', heN, hb, hf⟩ := hy
  refine ⟨a * b, d * e, Nat.mul_pos hd he', ?_, ?_, ?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul hdL heN
  · rw [abs_mul, pow_add]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  · rw [Nat.cast_mul, Int.cast_mul, ← he, ← hf]
    ring

theorem add (hx : BoundedRational L x) (hy : BoundedRational N y) :
    BoundedRational (L + N + 1) (x + y) := by
  obtain ⟨a, d, hd, hdL, ha, he⟩ := hx
  obtain ⟨b, e, he', heN, hb, hf⟩ := hy
  refine ⟨a * e + d * b, d * e, Nat.mul_pos hd he', ?_, ?_, ?_⟩
  · refine (Nat.mul_le_mul hdL heN).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg d),
      abs_of_nonneg (Int.natCast_nonneg e), pow_succ, mul_two, pow_add]
    exact add_le_add (mul_le_mul ha (by exact_mod_cast heN) (by positivity) (by positivity))
      (mul_le_mul (by exact_mod_cast hdL) hb (abs_nonneg _) (by positivity))
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_mul, ← he, ← hf]
    ring

theorem sub (hx : BoundedRational L x) (hy : BoundedRational N y) :
    BoundedRational (L + N + 1) (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem sum {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, BoundedRational N (f i)) :
    BoundedRational ((N + 1) * Fintype.card ι) (∑ i, f i) := by
  classical
  suffices ∀ s : Finset ι, BoundedRational ((N + 1) * s.card) (∑ i ∈ s, f i) by
    simpa only [card_univ] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, sum_insert hi, Nat.mul_succ]
    exact ((hf i).add ih).mono (by omega)

theorem bits {q : ℚ} (h : BoundedRational N (q : ℝ)) :
    ratBinarySize q ≤ 3 + 4 * (N + 1) := by
  obtain ⟨hn, hd⟩ := (boundedRational_cast_iff _).mp h
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self N)
  have hu := Nat.size_le.mpr (hn.trans_lt hp)
  have hv := Nat.size_le.mpr (hd.trans_lt hp)
  unfold ratBinarySize
  omega

end FairPCA.Machine.BoundedRational
