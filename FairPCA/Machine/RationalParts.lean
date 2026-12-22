-- Adapted from SmoothedSDPLean, SmoothedSDP/RationalParts.lean.
import FairPCA.Machine.RationalGCD

/-!
# Signed arithmetic and reduction of fractions

Internally an integer is represented by binary words for its positive
and negative parts. We prove that division by the common divisor in
both components of a fraction produces Lean's canonical rational word.
-/

namespace FairPCA.Machine.Uniform
open Tape Binary

structure SignedParts {α : Type} (c : Ctx α) (x : α → ℤ) : Prop where
  pos : BN c (fun a => (x a).toNat)
  neg : BN c (fun a => (-(x a)).toNat)

namespace SignedParts

variable {α : Type} {c : Ctx α} {x y : α → ℤ} {p q : α → ℕ} {f : α → ℚ} [Closure]

theorem ofNat (hp : BN c p) : SignedParts c (fun a => (p a : ℤ)) :=
  ⟨hp.congr fun a => by simp, (BN.literal c 0).congr fun a => by simp⟩

theorem denominator (hf : Q c f) : BN c (fun a => (f a).den) :=
  Fast.unary (v := f) (Words.certify _ _ Words.denominatorWord) hf

theorem numerator (hf : Q c f) : SignedParts c (fun a => (f a).num) := by
  have hn : BN c (fun a => (f a).num.natAbs) :=
    Fast.unary (v := f) (Words.certify _ _ Words.numeratorWord) hf
  have hb : Fast c (fun a => [decide ((f a).num < 0)]) :=
    Fast.apply Words.head hf fun a =>
      ⟨_,natural (f a).num.natAbs ++ natural (f a).den,rfl,rfl⟩
  constructor
  · apply (BN.branch hb (BN.literal c 0) hn).congr
    intro a
    simp only [decide_eq_true_eq]
    split <;> exact congrArg natural (by omega)
  · apply (BN.branch hb hn (BN.literal c 0)).congr
    intro a
    simp only [decide_eq_true_eq]
    split <;> exact congrArg natural (by omega)

omit [Closure] in
theorem opposite (hx : SignedParts c x) : SignedParts c (fun a => -x a) :=
  ⟨hx.neg,hx.pos.congr fun a => by simp⟩

variable [NatOps]

theorem difference (hp : BN c p) (hq : BN c q)
    (he : ∀ a, x a = (p a : ℤ) - q a) : SignedParts c x := by
  constructor
  · exact (hp.sub hq).congr fun a => congrArg natural (by dsimp only; have := he a; omega)
  · exact (hq.sub hp).congr fun a => congrArg natural (by dsimp only; have := he a; omega)

theorem add (hx : SignedParts c x) (hy : SignedParts c y) :
    SignedParts c (fun a => x a + y a) :=
  difference (hx.pos.add hy.pos) (hx.neg.add hy.neg) (by intro a; omega)

theorem mul (hx : SignedParts c x) (hy : SignedParts c y) :
    SignedParts c (fun a => x a * y a) := by
  apply difference ((hx.pos.mul hy.pos).add (hx.neg.mul hy.neg))
    ((hx.pos.mul hy.neg).add (hx.neg.mul hy.pos))
  intro a
  have h (z : ℤ) : z = (z.toNat : ℤ) - (-z).toNat := by omega
  refine (congrArg₂ (· * ·) (h (x a)) (h (y a))).trans ?_
  push_cast
  ring

theorem abs (hx : SignedParts c x) : BN c (fun a => (x a).natAbs) :=
  (hx.pos.add hx.neg).congr fun a => congrArg natural (by dsimp only; omega)

theorem sign (hx : SignedParts c x) : Fast c (fun a => [decide (x a < 0)]) := by
  apply ((BN.literal c 1).le hx.neg).congr
  intro a
  have he : 1 ≤ (-x a).toNat ↔ x a < 0 := by omega
  simp [he]

omit [Closure] [NatOps] in
theorem reduced_word (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    rational (Rat.normalize z d hd) =
      decide (z < 0) :: (natural (z.natAbs / z.natAbs.gcd d) ++ natural (d / z.natAbs.gcd d)) := by
  let g := z.natAbs.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)
  have hz : (Rat.normalize z d hd).num * (g : ℤ) = z := by
    rw [Rat.num_normalize]
    exact Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
  have hs : (Rat.normalize z d hd).num < 0 ↔ z < 0 := by
    have hg' : 0 < (g : ℤ) := by exact_mod_cast hg
    constructor
    · intro h
      exact hz ▸ mul_neg_of_neg_of_pos h hg'
    · intro h
      by_contra! hn
      have hnn := mul_nonneg hn hg'.le
      exact h.not_ge (hz ▸ hnn)
  have ha : z.natAbs / g = (Rat.normalize z d hd).num.natAbs := by
    have hh := congrArg Int.natAbs hz
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hh
    exact (congrArg (· / g) hh.symm).trans (Nat.mul_div_cancel _ hg)
  unfold rational
  rw [Rat.den_normalize, ← ha]
  simp only [hs, g]

theorem normalize (hx : SignedParts c x) (hp : BN c p) (hn : ∀ a, p a ≠ 0) :
    Q c (fun a => Rat.normalize (x a) (p a) (hn a)) := by
  let g (a : α) := (x a).natAbs.gcd (p a)
  have hg : BN c g := hx.abs.gcd hp
  have hm : Fast c (fun a => natural ((x a).natAbs / g a) ++ natural (p a / g a)) :=
    Fast.apply Words.append ((hx.abs.div hg).pair (hp.div hg))
      fun a => ⟨natural ((x a).natAbs / g a), natural (p a / g a),rfl,rfl⟩
  apply Fast.apply Words.cons (hx.sign.pair hm)
  intro a
  exact ⟨decide (x a < 0), _, rfl, reduced_word (x a) (p a) (hn a)⟩

end SignedParts
end FairPCA.Machine.Uniform
