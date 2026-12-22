import FairPCA.ChartData
import FairPCA.TapeExponentTuple

/-! # Existential tests over finite products and coordinate charts

A tuple can be queried by a variable index. Existential quantification
over tuples of fixed length uses the same nested product encoding as
the determinant program.
-/

namespace FairPCA.Machine.Uniform
open Tape Perturb Small ChartData
open scoped Classical

variable {α β : Type} {c : Ctx α} {d : Ctx β} {r : β → α}
  {k q : ℕ} {n : α → ℕ}

theorem Fast.fixedGet {ι : Type} [Fintype ι] [DecidableEq ι] [Code ι]
    (w : α → ι → W) (hw : ∀ j, Fast c (fun a => w a j))
    {i : α → ι} (hi : Key c i) : Fast c (fun a => w a (i a)) := by
  have hf (s : Finset ι) : Fast c (fun a => if i a ∈ s then w a (i a) else []) := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const c []
    | @insert j s _ ih =>
      have hj : Key c (fun _ => j) := Fast.const _ _
      refine ((hi.eq hj).cond (hw j) ih).congr fun a => ?_
      by_cases h : i a = j <;> simp [h]
  simpa using hf Finset.univ

theorem TupleAccess.Read.get {x : ∀ a, Tuple (n a) q} (hx : TupleAccess.Read c x)
    {j : α → Fin q} (hj : Key c j) : Key c (fun a => x a (j a)) :=
  Fast.fixedGet (fun a i => word (x a i)) hx hj

theorem Fast.anyFixed {ι : Type} [Fintype ι] (P : α → ι → Prop)
    (hp : ∀ i, Fast c (fun a => [decide (P a i)])) :
    Fast c (fun a => [decide (∃ i, P a i)]) := by
  have h (s : Finset ι) : Fast c (fun a => [decide (∃ i ∈ s, P a i)]) := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const c [false]
    | @insert i s _ ih =>
      refine ((hp i).cond (Fast.const _ [true]) ih).congr fun a => ?_
      by_cases hi : P a i <;> simp [hi]
  simpa using h Finset.univ

theorem Fast.anyEnum {I : α → Type} [∀ a, Code (I a)] [∀ a, Fintype (I a)]
    (hI : Enum c I) (P : ∀ a, I a → Prop)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, I (r b), Key d i → Fast d (fun b => [decide (P (r b) (i b))])) :
    Fast c (fun a => [decide (∃ i, P a i)]) := by
  have hs : Q c (fun a => ∑ i, if P a i then (1 : ℚ) else 0) := by
    refine Q.sum hI _ ?_
    intro β d r hr i hi
    exact TupleAccess.choose (body r hr i hi) (Q.const _ 1) (Q.const _ 0)
  refine ((Q.const c 0).lt hs).congr fun a => ?_
  simp [Finset.sum_boole, Finset.card_pos, Finset.Nonempty]

theorem Fast.anyTuple (hn : N c n) (q : ℕ) (P : ∀ a, Tuple (n a) q → Prop)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ x : ∀ b, Tuple (n (r b)) q, TupleAccess.Read d x →
        Fast d (fun b => [decide (P (r b) (x b))])) :
    Fast c (fun a => [decide (∃ x, P a x)]) := by
  obtain ⟨I,hc,hf,hd,e,he,hread⟩ := TupleAccess.codes hn q
  have h := Fast.anyEnum he (fun a i => P a (e a i)) fun r hr i hi =>
    body r hr _ (hread r hr i hi)
  refine h.congr fun a => ?_
  simp [(e a).surjective.exists]

structure ChartAccess (c : Ctx α) (I : ∀ a, SystemIndex (n a) k) : Prop where
  a : N c (fun z => (I z).1.val.1)
  b : N c (fun z => (I z).1.val.2)
  drop : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ (i : ∀ z, Fin (I (r z)).1.val.1) (j : ∀ z, Fin (min (n (r z)) (k+1))),
      Key d i → Key d j → Key d (fun z => dropChart (I (r z)) (i z) (j z))
  take : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ (i : ∀ z, Fin (I (r z)).1.val.2) (j : ∀ z, Fin (min (n (r z)) (k+1))),
      Key d i → Key d j → Key d (fun z => takeChart (I (r z)) (i z) (j z))

theorem ChartAccess.pull {I : ∀ a, SystemIndex (n a) k} (h : ChartAccess c I)
    (hr : Pull d c r) : ChartAccess d (fun b => I (r b)) :=
  ⟨h.a.pull hr,h.b.pull hr,fun _ hs => h.drop _ (hr.trans hs),
    fun _ hs => h.take _ (hr.trans hs)⟩

end FairPCA.Machine.Uniform
