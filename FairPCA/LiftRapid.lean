import FairPCA.RapidPoly
import FairPCA.LiftDecode
import FairPCA.LiftDegree
import FairPCA.LiftTape

/-! # Uniform, bounded-degree evaluation of Hermite projection tests -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Polynomial
variable {α : Type} {c : Ctx α} {r : ℕ}
  {f : α → Polynomial (Projection.Poly r)}

theorem DenseRapid.access_at (hf : DenseRapid c f) (x : α → Fin r → ℚ)
    (hx : ∀ i, Q c (fun a => x a i)) :
    CoeffAccess c (fun a => (f a).map (MvPolynomial.eval (x a))) := by
  constructor
  intro β u s hs i hi
  simp only [coeff_map]
  exact (hf.get _ hs _ hi).atPoint (x := fun b => x (s b)) fun j => (hx j).pull hs

end FairPCA.Machine.Uniform

namespace FairPCA.Lift
open Machine.Uniform
variable {α : Type} {c : Ctx α} {r : ℕ} {n l i : α → ℕ}
  {f q : α → Polynomial (Projection.Poly r)}

theorem tests_rapid (hf : DenseRapid c f) (hq : DenseRapid c q)
    (hn : N c n) (hl : N c l) (hi : N c i)
    (hfb : ∀ a, (f a).natDegree ≤ l a) (hqb : ∀ a, (q a).natDegree ≤ l a) :
    Rapid c (fun a => tests (f a) (q a) (n a) (l a) (i a)) := by
  obtain ⟨b,hb,hb'⟩ := hf.degree hl hfb
  obtain ⟨e,he,he'⟩ := hq.degree hl hqb
  have hd := hb.add he
  have hw := hn.poly.add hl.poly
  refine ⟨(hn.poly.mul ((hw.mul (hd.add hd)).add ((hw.mul hd).add hd))).mono ?_,?_⟩
  · intro a
    exact tests_degree (f := f a) (q := q a) (b := b a + e a)
      (fun i => (hb' a i).trans (Nat.le_add_right _ _))
      (fun i => (he' a i).trans (Nat.le_add_left _ _)) _ _ _
  · intro β u s hs x hx
    exact tests_fast (f := fun z => f (s z)) (q := fun z => q (s z))
      (fun z => MvPolynomial.eval (x z)) ((hf.pull hs).access_at x hx)
      ((hq.pull hs).access_at x hx) (hn.pull hs) (hl.pull hs) (hi.pull hs)

end FairPCA.Lift
