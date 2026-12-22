import FairPCA.RecoveryCost

/-! # A bit-cell charge for sign-magnitude integer arithmetic

The model uses padded binary words and free wiring. Low bit, dropping
one bit, and appending a bit denote wire selection and concatenation.
One cell can transform a fixed number of bits (a full adder or a full
subtractor), or select one output bit. Word-wide selection is charged
once per bit. The natural numbers below denote the values on those
wires. The cost field counts cells, not evaluation steps of Lean's
unbounded integer implementation and not tape movement.
-/

namespace FairPCA.BinaryCells

structure Run (α : Type) where
  val : α
  cost : ℕ
  deriving Repr

/-- Least significant bit first, with a one-bit incoming carry. -/
def add : ℕ → ℕ → ℕ → ℕ → Run ℕ
  | 0, _, _, c => ⟨c, 0⟩
  | r+1, x, y, c =>
    let s := x%2 + y%2 + c
    let a := add r (x/2) (y/2) (s/2)
    ⟨s%2 + 2*a.val, a.cost + 1⟩

theorem add_spec {r x y c : ℕ} (hx : x < 2^r) (hy : y < 2^r) (hc : c ≤ 1) :
    (add r x y c).val = x+y+c ∧ (add r x y c).cost = r := by
  induction r generalizing x y c with
  | zero => simp [add, show x = 0 by omega, show y = 0 by omega]
  | succ r ih =>
    rw [pow_succ] at hx hy
    obtain ⟨hv,hw⟩ := ih (x := x/2) (y := y/2) (c := (x%2 + y%2 + c)/2)
      (by omega) (by omega) (by omega)
    simp only [add, hv, hw]
    simp only [and_true]
    omega

/-- Difference and final borrow. The latter is also the strict comparator. -/
def sub : ℕ → ℕ → ℕ → ℕ → Run (ℕ × ℕ)
  | 0, _, _, c => ⟨(0,c), 0⟩
  | r+1, x, y, c =>
    let s := 2 + x%2 - (y%2 + c)
    let a := sub r (x/2) (y/2) (1-s/2)
    ⟨(s%2 + 2*a.val.1, a.val.2), a.cost + 1⟩

theorem sub_spec {r x y c : ℕ} (hx : x < 2^r) (hy : y < 2^r) (hc : c ≤ 1) :
    let a := sub r x y c
    (a.val.1 + y + c = x + 2^r * a.val.2) ∧ a.val.1 < 2^r ∧
      a.val.2 ≤ 1 ∧ a.cost = r := by
  induction r generalizing x y c with
  | zero => simp [sub, show x = 0 by omega, show y = 0 by omega, hc]
  | succ r ih =>
    rw [pow_succ] at hx hy
    obtain ⟨hv,hs,hb,hw⟩ := ih (x := x/2) (y := y/2)
      (c := 1-(2+x%2-(y%2+c))/2) (by omega) (by omega) (by omega)
    simp only [sub, pow_succ, hw]
    rw [mul_right_comm (2^r) 2]
    simp only [and_true]
    omega

theorem compare_spec {r x y : ℕ} (hx : x < 2^r) (hy : y < 2^r) :
    let a := sub r x y 0
    (a.val.2 = 0 ↔ y ≤ x) ∧ (y ≤ x → a.val.1 = x-y) ∧ a.cost = r := by
  obtain ⟨he,hs,hb,hw⟩ := sub_spec hx hy (Nat.zero_le 1)
  dsimp only
  rcases show (sub r x y 0).val.2 = 0 ∨ (sub r x y 0).val.2 = 1 by omega with h|h
  · rw [h, mul_zero] at he
    omega
  · rw [h, mul_one] at he
    omega

/-- Schoolbook multiplication. Each row uses w one-bit selectors and
a padded ripple addition. -/
def mul (w : ℕ) : ℕ → ℕ → ℕ → Run ℕ
  | 0, _, _ => ⟨0,0⟩
  | r+1, x, y =>
    let a := mul w r (x/2) y
    let row := if x%2 = 1 then y else 0
    let t := add (r+1+w) (2*a.val) row 0
    ⟨t.val, a.cost + w + t.cost⟩

theorem mul_spec {r w x y : ℕ} (hx : x < 2^r) (hy : y < 2^w) :
    (mul w r x y).val = x*y ∧ (mul w r x y).cost ≤ r * (r+2*w) := by
  induction r generalizing x with
  | zero => simp [mul, show x = 0 by omega]
  | succ r ih =>
    rw [pow_succ] at hx
    obtain ⟨hv,hc⟩ := ih (x := x/2) (by omega)
    have ha : 2*(mul w r (x/2) y).val < 2^(r+1+w) := by
      rw [hv, ← mul_assoc, pow_add, pow_succ]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) hy
    have hb : (if x%2 = 1 then y else 0) < 2^(r+1+w) := by
      have hh := hy.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w (r+1)))
      split <;> omega
    obtain ⟨hs,ht⟩ := add_spec ha hb (Nat.zero_le 1)
    simp only [mul, hs, ht]
    rw [hv, add_zero]
    constructor
    · rw [← mul_assoc]
      split
      · rw [← Nat.succ_mul, show (2*(x/2)).succ = x by omega]
      · rw [add_zero, show 2*(x/2) = x by omega]
    · nlinarith

/-- High-to-low binary long division. A tentative remainder is below
twice the divisor, so each step needs one subtraction and one selection.
This uses the invariant of SmoothedSDP/NatMachines.lean. -/
def divide (w : ℕ) : ℕ → ℕ → ℕ → Run (ℕ × ℕ)
  | 0, _, _ => ⟨(0,0), 0⟩
  | r+1, x, y =>
    let a := divide w r (x/2) y
    let z := x%2 + 2*a.val.2
    let s := sub (w+1) z y 0
    let q := 2*a.val.1
    ⟨if s.val.2 = 0 then (q+1,s.val.1) else (q,z), a.cost + s.cost + (w+1) + 1⟩

theorem divide_spec {r w x y : ℕ} (hx : x < 2^r) (hy : y < 2^w) (hp : 0 < y) :
    let a := divide w r x y
    x = y*a.val.1 + a.val.2 ∧ a.val.2 < y ∧ a.cost = r*(2*w+3) := by
  induction r generalizing x with
  | zero => simp [divide, show x = 0 by omega, hp]
  | succ r ih =>
    rw [pow_succ] at hx
    obtain ⟨he,hr,hc⟩ := ih (x := x/2) (by omega)
    let a := divide w r (x/2) y
    let z := x%2 + 2*a.val.2
    have hz : z < 2*y := by unfold z a; omega
    have hx' : x = y*(2*a.val.1) + z := by
      rw [mul_left_comm]
      unfold z a
      omega
    obtain ⟨hb,hs,hw⟩ := compare_spec
      (show z < 2^(w+1) by rw [pow_succ]; omega)
      (show y < 2^(w+1) by rw [pow_succ]; omega)
    unfold z a at hw hs hb hx' hz
    simp only [divide, hw, hc, Nat.succ_mul r]
    split
    · rename_i h
      have hh := hb.mp h
      dsimp only
      rw [hs hh, mul_add, mul_one]
      omega
    · rename_i h
      have hh := mt hb.mpr h
      dsimp only
      omega

/-- Signed operations receive sign and magnitude as separate wires.
Negating a zero magnitude still represents zero. -/
def zadd (w : ℕ) (x y : ℤ) : Run ℤ :=
  let a := add w x.natAbs y.natAbs 0
  let s := sub w x.natAbs y.natAbs 0
  let t := sub w y.natAbs x.natAbs 0
  let z : ℤ := if s.val.2 = 0 then s.val.1 else -(t.val.1 : ℤ)
  let u : ℤ := if x < 0 then (if y < 0 then -(a.val : ℤ) else -z)
               else (if y < 0 then z else (a.val : ℤ))
  ⟨u, a.cost + s.cost + t.cost + 4*(w+2)⟩

def zsub (w : ℕ) (x y : ℤ) : Run ℤ :=
  let a := zadd w x (-y)
  ⟨a.val, a.cost + 1⟩

def zmul (w : ℕ) (x y : ℤ) : Run ℤ :=
  let a := mul w w x.natAbs y.natAbs
  ⟨if (x < 0 ↔ y < 0) then (a.val : ℤ) else -(a.val : ℤ), a.cost + 1⟩

/-- Exact division by a positive integer. -/
def zdiv (w : ℕ) (x : ℤ) (y : ℕ) : Run ℤ :=
  let a := divide w w x.natAbs y
  ⟨if x < 0 then -(a.val.1 : ℤ) else (a.val.1 : ℤ), a.cost⟩

def price (w : ℕ) := 3*w*w + 8*w + 10

variable {w : ℕ} {x y : ℤ}

theorem zadd_spec (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w) :
    (zadd w x y).val = x+y ∧ (zadd w x y).cost = 3*w + 4*(w+2) := by
  obtain ⟨ha,hw⟩ := add_spec (Nat.size_le.mp hx) (Nat.size_le.mp hy) (Nat.zero_le 1)
  obtain ⟨hb,hs,hu⟩ := compare_spec (Nat.size_le.mp hx) (Nat.size_le.mp hy)
  obtain ⟨_,ht,hv⟩ := compare_spec (Nat.size_le.mp hy) (Nat.size_le.mp hx)
  simp only [zadd, hw, hu, hv, ha, hb]
  constructor
  · by_cases h : y.natAbs ≤ x.natAbs
    · simp only [if_pos h, hs h]
      split_ifs <;> omega
    · simp only [if_neg h, ht (le_of_not_ge h)]
      split_ifs <;> omega
  · omega

theorem zsub_spec (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w) :
    (zsub w x y).val = x-y ∧ (zsub w x y).cost ≤ price w := by
  obtain ⟨ha,hc⟩ := zadd_spec hx (y := -y) (by simpa)
  simp only [zsub, ha, hc, sub_eq_add_neg, price, true_and]
  omega

theorem zmul_spec (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w) :
    (zmul w x y).val = x*y ∧ (zmul w x y).cost ≤ price w := by
  obtain ⟨ha,hc⟩ := mul_spec (Nat.size_le.mp hx) (Nat.size_le.mp hy)
  simp only [zmul, ha, Nat.cast_mul, ← Int.abs_eq_natAbs]
  constructor
  · by_cases h : x < 0 <;> by_cases g : y < 0
    · simp [h,g,abs_of_neg]
    · simp [h,g,abs_of_neg h,abs_of_nonneg (not_lt.mp g)]
    · simp [h,g,abs_of_neg g,abs_of_nonneg (not_lt.mp h)]
    · simp [h,g,abs_of_nonneg (not_lt.mp h),abs_of_nonneg (not_lt.mp g)]
  · unfold price
    nlinarith

theorem zdiv_spec {d : ℕ} {q : ℤ} (hx : x.natAbs.size ≤ w) (hd : d.size ≤ w)
    (hp : 0 < d) (he : q * (d:ℤ) = x) :
    (zdiv w x d).val = q ∧ (zdiv w x d).cost ≤ price w := by
  obtain ⟨hr,hs,hc⟩ := divide_spec (Nat.size_le.mp hx) (Nat.size_le.mp hd) hp
  have hv : (divide w w x.natAbs d).val.1 = q.natAbs := by
    calc
      _ = x.natAbs / d := by
        symm
        exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
          (by rw [add_mul, one_mul, mul_comm _ d]; omega)
      _ = q.natAbs := by rw [← he, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel _ hp]
  simp only [zdiv, hc, hv, price]
  constructor
  · have h : 0 < (d:ℤ) := by omega
    simp only [← he, mul_neg_iff]
    split <;> omega
  · nlinarith

end FairPCA.BinaryCells
