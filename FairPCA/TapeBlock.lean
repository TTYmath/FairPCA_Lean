import FairPCA.TapeGrid
import FairPCA.SampleTime

/-! Building complete columns of the evaluation table, including relation tags. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems

namespace Grid
variable {n m l : α → ℕ} {σ : α → Type} {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ}

def Ready (c : Ctx α) (φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ)
    (B : ∀ a, Block (σ a) (m a)) : Prop :=
  Fast c (fun a => point (φ a) (B a))

theorem join {B : ∀ a, Block (σ a) (m a)} {C : ∀ a, Block (σ a) (l a)}
    (hb : Ready c φ B) (hc : Ready c φ C) :
    Ready c φ (fun a => (B a).join (C a)) := by
  unfold Ready point pack at *
  simpa only [Block.join,List.map_append,List.flatMap_append] using hb.appendWords hc

theorem each (hn : N c n) (B : ∀ a, Fin (n a) → Block (σ a) (m a))
    (body : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ i : ∀ b, Fin (n (r b)), Key u i →
        Ready u (fun b => φ (r b)) (fun b => B (r b) (i b))) :
    Ready c φ (fun a => Block.each (B a)) := by
  have h := writeArray (A := fun _ => W) hn (fun _ => id)
    (fun a i => point (φ a) (B a i)) body
  refine h.congr fun a => ?_
  rw [← array_flatten]
  simp only [point,Block.each,pack,id_eq,List.map_flatMap,List.flatMap_assoc,List.flatMap_map]
  rw [List.flatMap_def (l := List.finRange (n a))]

theorem single (rel : Relation) {x : ∀ a, MvPolynomial (σ a) ℚ}
    (hx : Q c (fun a => φ a (x a))) :
    Ready c φ (m := fun _ => 1) (fun a => ⟨[(rel,x a)],rfl⟩) := by
  unfold Ready point
  simp only [List.map_cons,List.map_nil,pack_cons,pack_nil,rational_eq]
  exact ((Fast.const c (Block.tag rel)).pair hx).pair (Fast.const _ _)

variable {x y : ∀ a, MvPolynomial (σ a) ℚ}

theorem eqn (hx : Q c (fun a => φ a (x a))) (hy : Q c (fun a => φ a (y a))) :
    Ready c φ (fun a => Block.eqn (x a) (y a)) := by
  refine single .eq (x := fun a => x a - y a) ?_
  simpa only [map_sub] using hx.sub hy

theorem strict (hx : Q c (fun a => φ a (x a))) (hy : Q c (fun a => φ a (y a))) :
    Ready c φ (fun a => Block.strict (x a) (y a)) := by
  refine single .pos (x := fun a => y a - x a) ?_
  simpa only [map_sub] using hy.sub hx

theorem weak (hx : Q c (fun a => φ a (x a))) (hy : Q c (fun a => φ a (y a))) :
    Ready c φ (fun a => Block.weak (x a) (y a)) := by
  refine single .nonneg (x := fun a => y a - x a) ?_
  simpa only [map_sub] using hy.sub hx

theorem signCoeff {A : ∀ a, Sq (MvPolynomial (σ a) ℚ) (n a)} {j : α → ℕ}
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hj : N c j) :
    Q c (fun a => φ a (Small.signCoeffPoly (A a) (j a))) := by
  have h := hA.charAccess.alt.read id (d := c) ⟨Fast.input _,fun _ => rfl⟩ j hj
  have hp := ((Q.const c (-1)).powN hA.dim).mul h
  refine hp.congr fun a => ?_
  simp only [Small.signCoeffPoly, ← Polynomial.coeff_map, ← Matrix.charpoly_map,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_comp, Polynomial.map_X, id_eq]
  rw [show (-1 : Polynomial ℚ) ^ n a = Polynomial.C ((-1 : ℚ)^n a) by simp,
    Polynomial.coeff_C_mul]
  rfl

end Grid

end FairPCA.Machine.Uniform

