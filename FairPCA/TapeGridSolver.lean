import FairPCA.TapeBlock

/-! A decision procedure receives only integer dimensions and rational samples.
No header, PCA-specific condition or oracle occurs in the machine hypothesis. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems

namespace Grid
open scoped Classical
variable {R : ℕ} {n m d : α → ℕ}

structure Values (c : Ctx α) (φ : ∀ a, MvPolynomial (Fin (n a)) ℚ →+* ℚ) : Prop where
  get : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
    ∀ i : ∀ z, Fin (n (r z)), Key u i → Q u (fun z => φ (r z) (MvPolynomial.X (i z)))

theorem Values.pull {φ : ∀ a, MvPolynomial (Fin (n a)) ℚ →+* ℚ} (h : Values c φ)
    {β : Type} {u : Ctx β} {r : β → α} (hr : Pull u c r) :
    Values u (fun b => φ (r b)) := ⟨fun _ hs => h.get _ (hr.trans hs)⟩

theorem input_fast (hn : N c n) (hm : N c m) (hd : N c d)
    (hr : ∀ a, n a ≤ R) (B : ∀ a, Block (Fin (n a)) (m a))
    (body : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ φ : ∀ b, MvPolynomial (Fin (n (s b))) ℚ →+* ℚ, Values u φ →
        Ready u φ (fun b => B (s b))) :
    Fast c (fun a => input (hr a) (d a) (B a)) := by
  refine hn.appendWords (hm.appendWords (hd.appendWords ?_))
  unfold samples
  refine writeCube hd.succ R _ ?_
  intro β u s hs t ht
  refine body s hs _ ⟨?_⟩
  intro γ v z hz i hi
  simp only [MvPolynomial.eval_X]
  exact tupleRat (t := fun w => t (z w)) (TupleAccess.Read.pull ht hz)
    (i := fun w => (i w).castLE (hr _)) hi

/-- One uniform machine for arbitrary conjunctions, with a fixed cap on
the number of variables. The number of signs and degree are unrestricted. -/
structure Solver (R : ℕ) where
  program : T
  exponent : ℕ
  solves : ∀ {r m d : ℕ} (hr : r ≤ R) (B : Block (Fin r) m), B.Bounded d →
    Runs program (input hr d B) (((input hr d B).length + 2)^exponent) [decide B.sat]

theorem Solver.apply (S : Solver R) (hr : ∀ a, n a ≤ R)
    {B : ∀ a, Block (Fin (n a)) (m a)} (h : ∀ a, (B a).Bounded (d a))
    (hw : Fast c (fun a => input (hr a) (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) :=
  hw.thenRun (M := S.program) ((hw.length.add (Poly.const c 2)).pow S.exponent)
    fun a => S.solves (hr a) _ (h a)

end Grid

end FairPCA.Machine.Uniform

