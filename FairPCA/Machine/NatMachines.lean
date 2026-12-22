-- Adapted from SmoothedSDPLean, SmoothedSDP/NatMachines.lean.
import FairPCA.Machine.NatFold

/-!
# Binary long division and the natural arithmetic library

Appending one high-to-low digit doubles the quotient and gives a tentative
remainder below twice the divisor. At most one subtraction is needed. The
zero divisor follows Lean's conventions for natural division and modulus.
-/

namespace FairPCA.Machine.Uniform
open Tape Binary

namespace Bits

def subtractBit (y z : ℕ) := if 1 ≤ y then decide (y ≤ z) else false

theorem division_step (x y : ℕ) (d : Bool) :
    let z := d.toNat + 2 * (x % y)
    let c := subtractBit y z
    (d.toNat + 2 * x) / y = c.toNat + 2 * (x / y) ∧
    (d.toNat + 2 * x) % y = if c then z - y else z := by
  by_cases hy : y = 0
  · simp [hy,subtractBit]
  have hp : 0 < y := Nat.pos_of_ne_zero hy
  let z := d.toNat + 2 * (x % y)
  have he : d.toNat + 2 * x = z + y * (2 * (x / y)) := by
    unfold z
    rw [show y * (2 * (x / y)) = 2 * (y * (x / y)) by ring,
      Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div]
  have hz : z < 2 * y := by
    have := Nat.mod_lt x hp
    unfold z
    cases d <;> simp <;> omega
  change _ = (subtractBit y z).toNat + 2 * (x / y) ∧ _ = if subtractBit y z then z - y else z
  rw [he, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
  by_cases hle : y ≤ z
  · have hd : z / y = 1 := Nat.div_eq_of_lt_le (by simpa using hle) hz
    have hm : z % y = z - y := (Nat.mod_eq_sub_mod hle).trans (Nat.mod_eq_of_lt (by omega))
    simp [hd,hm,subtractBit,show 1 ≤ y from hp,hle]
  · have hlt : z < y := lt_of_not_ge hle
    simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, subtractBit, hle]

def quotRem (x y : ℕ) := pair (natural (x / y)) (natural (x % y))

theorem quotRem_size (x y : ℕ) : (quotRem x y).length ≤ 10 * (x.size + y.size + 1) := by
  have := Nat.size_le_size (Nat.div_le_self x y)
  have := Nat.size_le_size (Nat.mod_le x y)
  simp [quotRem]
  omega

variable [Closure] {α : Type} {c : Ctx α} {a b : α → ℕ}

theorem shouldSubtract (ha : Bin c a) (hb : Bin c b) :
    Fast c (fun i => [subtractBit (a i) (b i)]) := by
  have h := choose (leTest (literal c 1) ha) (leTest ha hb) (constant c [false])
  apply h.congr
  intro i
  by_cases hi : 1 ≤ a i <;> simp [subtractBit,hi]

theorem quotient_remainder : Fast ctx (fun p => quotRem p.1 p.2) := by
  apply iterate quotRem (pair (natural 0) (natural 0)) (by simp [quotRem]) quotRem_size
  obtain ⟨hd,hw,hy,hs⟩ := cursor_input quotRem
  let c := Words.context (source quotRem)
  have h : Fast c (fun p => pair (natural (p.x / p.y)) (natural (p.x % p.y))) := hs
  have hq : Bin c (fun p => p.x / p.y) := left h
  have hr : Bin c (fun p => p.x % p.y) := right h
  have hz := plus (digit hd) (twice hr)
  have hb := shouldSubtract hy hz
  have hu := plus (digit hb) (twice hq)
  have hv := select hb (minus hz hy) hz
  have he : Fast c (fun p => quotRem (p.b.toNat + 2 * p.x) p.y) := by
    apply (hu.pair hv).congr
    intro p
    obtain ⟨h₁,h₂⟩ := division_step p.x p.y p.b
    simp only [quotRem,h₁,h₂]
  exact hw.pair (hy.pair he)

theorem div : binaryRel natural natural (fun x y => natural (x / y)) := by
  apply binary
  exact left (y := fun p => natural (p.1 % p.2)) quotient_remainder

theorem mod : binaryRel natural natural (fun x y => natural (x % y)) := by
  apply binary
  exact Fast.apply Words.second quotient_remainder fun p =>
    ⟨natural (p.1 / p.2),natural (p.1 % p.2),rfl,rfl⟩

end Bits

theorem natOps [Closure] : NatOps where
  add := Bits.add
  sub := Bits.sub
  mul := Bits.mul
  div := Bits.div
  mod := Bits.mod
  le := Bits.le

end FairPCA.Machine.Uniform
