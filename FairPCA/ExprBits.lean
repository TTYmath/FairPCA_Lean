import FairPCA.Bounds
import FairPCA.Budget
import FairPCA.MinorInput

/-! Common denominators for expression bounds. The cost at a product is
additive in the expression sizes, even for the Lipschitz recurrence with
two product terms. The two terms share the same clearing denominator. -/
namespace FairPCA.Expr
open Perturb
variable {n : ℕ}

def weight : Expr n → ℕ
  | .const q => Max.max q.num.natAbs.size q.den.size + 1
  | .entry .. => 2
  | .add a b | .mul a b | .max a b => a.weight + b.weight
  | .neg a => a.weight

def commonDen : Expr n → ℕ
  | .const q => q.den
  | .entry .. => 1
  | .add a b | .mul a b | .max a b => a.commonDen * b.commonDen
  | .neg a => a.commonDen

theorem commonDen_pos (e : Expr n) : 0 < e.commonDen := by
  induction e with
  | const q => exact q.den_pos
  | entry => exact Nat.one_pos
  | neg _ ih => exact ih
  | _ => simp only [commonDen]; positivity

theorem commonDen_le (e : Expr n) : e.commonDen ≤ 2^e.weight := by
  induction e with
  | const q =>
    exact (Nat.lt_size_self q.den).le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold weight; omega))
  | entry => norm_num [weight,commonDen]
  | neg _ ih => exact ih
  | add a b ha hb | mul a b ha hb | max a b ha hb =>
    simpa only [commonDen,weight,pow_add] using Nat.mul_le_mul ha hb

private theorem den_add {a b : ℚ} {d : ℕ} (ha : a.den ∣ d) (hb : b.den ∣ d) :
    (a+b).den ∣ d := (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd ha hb)

theorem commonDen_clears (e : Expr n) :
    e.bound.den ∣ e.commonDen ∧ e.lip.den ∣ e.commonDen := by
  induction e with
  | const q =>
    rw [bound,lip,commonDen]
    rcases le_total 0 q with h | h
    · simp [abs_of_nonneg h]
    · simp [abs_of_nonpos h]
  | entry => simp [bound,lip,commonDen]
  | neg _ ih => exact ih
  | add a b ha hb =>
    exact ⟨(Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul ha.1 hb.1),
      (Rat.add_den_dvd _ _).trans (Nat.mul_dvd_mul ha.2 hb.2)⟩
  | mul a b ha hb =>
    exact ⟨(Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ha.1 hb.1),
      den_add ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ha.1 hb.2))
        ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul ha.2 hb.1))⟩
  | max a b ha hb =>
    simp only [commonDen,bound,lip]
    constructor
    · rcases max_choice a.bound b.bound with h|h <;> rw [h]
      · exact dvd_mul_of_dvd_left ha.1 _
      · exact dvd_mul_of_dvd_right hb.1 _
    · rcases max_choice a.lip b.lip with h|h <;> rw [h]
      · exact dvd_mul_of_dvd_left ha.2 _
      · exact dvd_mul_of_dvd_right hb.2 _

theorem magnitude (e : Expr n) :
    1 + e.bound + e.lip ≤ (2:ℚ)^e.weight := by
  induction e with
  | const q =>
    let a := Max.max q.num.natAbs.size q.den.size
    have h : |q| ≤ (2:ℚ)^a := by
      have hq : RatBits a q := ⟨le_max_left _ _,le_max_right _ _⟩
      exact_mod_cast hq.abs_cast_le
    have h₁ : (1:ℚ) ≤ 2^a := one_le_pow₀ (by norm_num)
    change 1 + |q| + 0 ≤ (2:ℚ)^(a+1)
    rw [pow_succ]; linarith
  | entry => norm_num [bound,lip,weight]
  | neg _ ih => exact ih
  | add a b ha hb | mul a b ha hb | max a b ha hb =>
    have h₁ := a.bound_nonneg
    have h₂ := b.bound_nonneg
    have h₃ := a.lip_nonneg
    have h₄ := b.lip_nonneg
    simp only [weight,pow_add,bound,lip]
    apply le_trans _ (mul_le_mul ha hb (by linarith) (by positivity))
    first
    | exact (add_le_add (add_le_add le_rfl (max_le (le_add_of_nonneg_right h₂)
        (le_add_of_nonneg_left h₁))) (max_le (le_add_of_nonneg_right h₄)
        (le_add_of_nonneg_left h₃))).trans (by
          nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₁ h₄,mul_nonneg h₃ h₂,mul_nonneg h₃ h₄])
    | nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₁ h₄,mul_nonneg h₃ h₂,mul_nonneg h₃ h₄]

theorem doubled_weight (e : Expr n) : e.doubled.weight ≤ 2 * e.weight := by
  induction e <;> simp only [doubled, weight] <;> omega

theorem radius_den (e : Expr n) : e.radius.den ∣ e.doubled.commonDen := by
  have h := e.doubled.commonDen_clears
  exact den_add (den_add (by simp) h.1) h.2

theorem radius_bits (e : Expr n) : RatBits (4*e.weight+1) e.radius := by
  have hw := e.doubled_weight
  have hd : e.radius.den ≤ 2^e.doubled.weight :=
    (Nat.le_of_dvd e.doubled.commonDen_pos e.radius_den).trans e.doubled.commonDen_le
  have he : (1:ℚ) ≤ e.radius := by exact_mod_cast e.one_le_radius
  have hn : e.radius.num.natAbs ≤ 2^(e.doubled.weight + e.doubled.weight) := by
    have h : |(e.radius.num : ℚ)| ≤ (2:ℚ)^(e.doubled.weight + e.doubled.weight) := by
      rw [← Rat.mul_den_eq_num, abs_of_nonneg (by positivity), pow_add]
      exact mul_le_mul e.doubled.magnitude (by exact_mod_cast hd) (by positivity) (by positivity)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
    exact_mod_cast h
  constructor
  · exact Nat.size_le.mpr (hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  · exact Nat.size_le.mpr (hd.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem lip_bits (e : Expr n) : Nat.clog 2 ⌈e.lip⌉₊ ≤ e.weight := by
  apply Nat.clog_le_of_le_pow
  apply Nat.ceil_le.mpr
  push_cast
  linarith [e.bound_nonneg,e.magnitude]

end FairPCA.Expr
