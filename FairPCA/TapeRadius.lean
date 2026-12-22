import FairPCA.TapeArray
import FairPCA.TapeMax
import FairPCA.RadiusFormula
import FairPCA.BitTheorem

/-! From the self-delimiting header to the exact number of bisection steps.
The input size parameter never appears on the tape. -/
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

open RadiusFormula
open Complexity (Problem)
variable {k : ℕ} {n : α → ℕ}

theorem mass_at (hn : N c n) {w : α → W} (hw : Fast c w) {off : α → ℕ} (ho : N c off)
    {X : ∀ a, Sq ℚ (n a)} (h : ∀ a, Layout.At (w a) (off a) (Binary.mat (X a))) :
    Q c (fun a => mass (X a)) := by
  refine Q.sum hn.fin (fun a i => ∑ j, |X a i j| * (1 + 1)) ?_
  intro β d r hr i hi
  refine Q.sum (hn.pull hr).fin (fun b j => |X (r b) (i b) j| * (1 + 1)) ?_
  intro γ e s hs j hj
  have ha := hr.trans hs
  have ht := (ho.pull ha).add (((hi.val.pull hs).mul (hn.pull ha)).add hj.val)
  have he : Q e (fun z => X (r (s z)) (i (s z)) (j z)) :=
    (hw.pull ha).entry ht fun z =>
      (h _).trans (Layout.matrix_at _ _ _)
  exact he.abs.mul (Q.const _ _)

def Masses (c : Ctx α) (B : ∀ a, Fin k → Sq ℚ (n a)) : Prop :=
  ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ i : β → Fin k, Key d i → Q d (fun b => mass (B (r b) (i b)))

variable {B : ∀ a, Fin k → Sq ℚ (n a)}

theorem Masses.pull {β : Type} {d : Ctx β} {r : β → α} (h : Masses c B)
    (hr : Pull d c r) : Masses d (fun b => B (r b)) :=
  fun _ hs => h _ (hr.trans hs)

theorem fastWeight (hB : Masses c B) {x : α → Term k} {t : α → W}
    (h : Fast c (fun a => Header.monomial (x a) ++ t a)) (b : Bool) :
    Q c (fun a => weight b (B a) (x a)) := by
  simp only [Header.monomial,List.append_assoc] at h
  have he {β : Type} {d : Ctx β} (r : β → α) (hr : Pull d c r)
      (i : β → Fin k) (hi : Key d i) : N d (fun z => (x (r z)).powers (i z)) := by
    obtain ⟨_, h₁⟩ := getArray skipUnary ((skipRat h).pull hr) hi
    exact (splitUnary (n := fun z => (x (r z)).powers (i z)) h₁).1
  have hv : Q c (fun a => termVal (B a) (x a)) := by
    refine (getRat h).abs.mul (Q.prod (N.fixed c k).fin
      (fun a i => mass (B a i) ^ (x a).powers i) ?_)
    exact fun r hr i hi => (hB r hr i hi).powN (he r hr i hi)
  cases b
  · exact hv
  · exact hv.mul (Q.sum (N.fixed c k).fin (fun a i => ((x a).powers i : ℚ))
      fun r hr i hi => (he r hr i hi).rat)

set_option maxHeartbeats 800000 in
theorem fastPiece (hB : Masses c B) {g : α → Sparse k} {t : α → W}
    (h : Fast c (fun a => Header.sparse (g a) ++ t a)) (b : Bool) :
    Q c (fun a => piece b (B a) (g a)) := by
  have hs := h
  rw [sparse_marked] at hs
  have hl := (splitMarked (skipTerm _) hs).1
  refine Q.sum hl.fin (fun a i => weight b (B a) ((g a).get i)) ?_
  intro β d r hr i hi
  obtain ⟨_, he⟩ := getTerm (h.pull hr) hi
  exact fastWeight (B := fun z => B (r z)) (x := fun z => (g (r z)).get (i z))
    (Masses.pull (B := B) hB hr) he b

variable {p : α → Problem k}
structure ReadHeader (c : Ctx α) (p : α → Problem k) : Prop where
  n : N c (fun a => (p a).size.n)
  s : N c (fun a => (p a).size.s)
  d : N c (fun a => (p a).size.d)
  degree : N c (fun a => (p a).size.degree)
  t : N c (fun a => (p a).size.t)
  L : N c (fun a => (p a).size.L)
  C : Fast c (fun a => Binary.mat (p a).C ++ (Binary.vector (fun i => Binary.mat ((p a).B i)) ++
    Header.array Header.sparse (p a).g))
  B : Fast c (fun a => Binary.vector (fun i => Binary.mat ((p a).B i)) ++
    Header.array Header.sparse (p a).g)
  g : Fast c (fun a => Header.array Header.sparse (p a).g)

theorem readHeader (h : Fast c (fun a => (p a).header)) : ReadHeader c p := by
  simp only [Complexity.Problem.header,Header.dimensions,List.append_assoc, array_binary,
    matrix_binary,show Header.unary = Binary.unary from rfl] at h
  obtain ⟨hn,h⟩ := splitUnary h.tail
  obtain ⟨hs,h⟩ := splitUnary h
  obtain ⟨hd,h⟩ := splitUnary h
  obtain ⟨he,h⟩ := splitUnary h
  obtain ⟨ht,h⟩ := splitUnary h
  obtain ⟨hl,h⟩ := splitUnary h
  have hb := readCount (hn.mul hn) h (fun _ => Layout.matrix_count _)
  have hg := readCount ((N.fixed c k).mul (hn.mul hn)) hb
    (fun _ => Layout.vector_count _ fun _ => Layout.matrix_count _)
  exact ⟨hn,hs,hd,he,ht,hl,h,hb,hg⟩

theorem ReadHeader.masses (h : ReadHeader c p) : Masses c (fun a => (p a).B) := by
  intro β d r hr i hi
  have hn := h.n.pull hr
  refine mass_at hn (h.B.pull hr) (hi.val.mul (hn.mul hn)) fun a => ?_
  exact (Layout.vector_at (fun j => Binary.mat ((p (r a)).B j))
    (fun _ => Layout.matrix_count _) (i a)).after _

theorem ReadHeader.radius (h : ReadHeader c p) : Q c (fun a => (p a).code.radius) := by
  have hc : Q c (fun a => mass (p a).C) :=
    mass_at h.n h.C (N.fixed c 0) fun a => (Layout.At.self _).after _
  have hf (b : Bool) : Q c (fun a => total b (p a).B (p a).g) := by
    refine Q.maxFin h.s (fun a i => piece b (p a).B ((p a).g i)) ?_
    intro β d r hr i hi
    have hg : Fast d (fun z => Header.array Header.sparse (p (r z)).g ++ []) := by
      simpa using h.g.pull hr
    obtain ⟨_, he⟩ := getArray (skipSparse k) hg hi
    exact fastPiece (B := fun z => (p (r z)).B) (g := fun z => (p (r z)).g (i z))
      (Masses.pull (B := fun a => (p a).B) h.masses hr) he b
  simp only [Complexity.Problem.code,radius_formula]
  exact ((Q.const c 1).add (hc.add (hf false))).add (hc.add (hf true))

theorem ReadHeader.entryBits (h : ReadHeader c p) :
    N c (fun a => FairPCA.Fast.entryBits (p a).size.n (p a).size.d
      (p a).code.radius (p a).size.t) := by
  have hf := (N.fixed c 1).add (((N.fixed c 2).mul h.n).mul (h.d.succ.pow 2))
  exact ((((h.t.add h.radius.numSize).add ((N.fixed c 2).mul h.n.size)).add
    (N.fixed c 7)).add hf.size)

theorem ReadHeader.valueSteps (h : ReadHeader c p) :
    N c (fun a => FairPCA.valueSteps (p a).code.radius (p a).size.t) :=
  (h.t.add h.radius.numSize).add (N.fixed c 3)

theorem ReadHeader.count (h : ReadHeader c p) : N c (fun a => (p a).branchCount) := by
  simp only [Complexity.Problem.branchCount,FairPCA.Fast.count_eq]
  exact ((h.n.pow 2).mul h.entryBits).add h.valueSteps

/-- Concrete preparation program, uniform in all data and all nontrivial ranks. -/
theorem prepare_machine (k : ℕ) :
    ∃ (M : T) (j : ℕ), ∀ p : Problem k, Runs M p.header (p.size.total^j) p.prepared := by
  let c : Ctx (Problem k) := ⟨fun p => p.header,fun p => p.size.total,
    fun p => p.size.two,header_poly k⟩
  have h : Fast c (fun p => p.header) := Fast.input _
  exact (readHeader (p := id) h).count.pair h

end FairPCA.Machine.Uniform

