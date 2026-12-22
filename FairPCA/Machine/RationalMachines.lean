-- Adapted from SmoothedSDPLean, SmoothedSDP/RationalMachines.lean.
import FairPCA.Machine.RationalParts
import FairPCA.Machine.WordScalar
import FairPCA.Machine.WordAggregate

/-!
# Rational arithmetic from binary natural operations

Each scalar operation produces the canonical reduced word. The list
algorithms then use these scalar machines at each iteration.
-/

namespace FairPCA.Machine.Uniform
open Tape Binary

namespace Rationals

variable {α : Type} {c : Ctx α} {f g : α → ℚ} [Closure] [NatOps]

open SignedParts

theorem add (hf : Q c f) (hg : Q c g) : Q c (fun a => f a + g a) := by
  have h₁ := (numerator hf).mul (ofNat (denominator hg))
  have h₂ := (numerator hg).mul (ofNat (denominator hf))
  have h := (h₁.add h₂).normalize ((denominator hf).mul (denominator hg))
    (fun a => Nat.mul_ne_zero (f a).den_nz (g a).den_nz)
  exact h.congr fun a => congrArg rational (Rat.add_def _ _).symm

theorem sub (hf : Q c f) (hg : Q c g) : Q c (fun a => f a - g a) := by
  have h₁ := (numerator hf).mul (ofNat (denominator hg))
  have h₂ := (numerator hg).mul (ofNat (denominator hf))
  have h := (h₁.add h₂.opposite).normalize ((denominator hf).mul (denominator hg))
    (fun a => Nat.mul_ne_zero (f a).den_nz (g a).den_nz)
  exact h.congr fun a => congrArg rational (Rat.sub_def _ _).symm

theorem mul (hf : Q c f) (hg : Q c g) : Q c (fun a => f a * g a) := by
  have h := ((numerator hf).mul (numerator hg)).normalize
    ((denominator hf).mul (denominator hg))
    (fun a => Nat.mul_ne_zero (f a).den_nz (g a).den_nz)
  exact h.congr fun a => congrArg rational (Rat.mul_def _ _).symm

theorem div (hf : Q c f) (hg : Q c g) : Q c (fun a => f a / g a) := by
  have hi : Q c (fun a => (g a)⁻¹) := Fast.unary (v := g) Words.inverse hg
  exact (mul hf hi).congr fun a => congrArg rational (div_eq_mul_inv _ _).symm

omit [NatOps] in
theorem binary {op : ℚ → ℚ → ℚ}
    (h : ∀ {β : Type} {d : Ctx β} {x y : β → ℚ},
      Q d x → Q d y → Q d (fun a => op (x a) (y a))) : calcRel op := by
  let args (p : ℚ × ℚ) := pair (rational p.1) (rational p.2)
  have hx : Q (Words.context args) Prod.fst :=
    Fast.apply Words.first (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩
  have hy : Q (Words.context args) Prod.snd :=
    Fast.apply Words.second (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩
  apply Words.reduce (Words.certify args _ (h hx hy))
  rintro _ _ ⟨x,y,rfl,rfl⟩
  exact ⟨(x,y),rfl,rfl⟩

end Rationals

open Rationals in
theorem arithmetic [Closure] [NatOps] : Arithmetic where
  rat := Scalar.rat (Words.sum (binary add))
  add := binary add
  sub := binary sub
  mul := binary mul
  div := binary div
  sum := Words.sum (binary add)
  prod := Words.prod (binary mul)

end FairPCA.Machine.Uniform
