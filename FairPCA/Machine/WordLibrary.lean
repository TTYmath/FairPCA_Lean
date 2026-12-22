-- Adapted from SmoothedSDPLean, SmoothedSDP/WordLibrary.lean.
import FairPCA.Machine.WordDistribute
import FairPCA.Machine.UniformSum

/-!
# Structural operations for the uniform compiler

The binary machine constructions give all structural fields of the basic
library, including enumeration, table lookup and variable products. Only
operations on rational numbers and their encodings are parameters here.
-/
namespace FairPCA.Machine.Uniform
open Tape

class Arithmetic : Prop where
  rat : unaryRel Binary.unary (fun n => Binary.rational n)
  add : calcRel (· + ·)
  sub : calcRel (· - ·)
  mul : calcRel (· * ·)
  div : calcRel (· / ·)
  sum : aggregate List.sum
  prod : aggregate List.prod

namespace Words

variable {I α : Type} {c : Ctx α} {a b : I → W} {x y : α → W}

/-- Run the compiler with the input length itself as the size parameter. -/
def context (a : I → W) : Ctx I where
  input := a
  size i := (a i).length + 2
  two _ := by omega
  bound := ⟨1,fun i => by rw [pow_one]; omega⟩

theorem certify (a b : I → W) (h : Fast (context a) b) : unaryRel a b := by
  obtain ⟨M,k,hk⟩ := h
  refine ⟨M,k,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  exact hk i

theorem reduce {R : W → W → Prop} (h : unaryRel a b)
    (hr : ∀ x y, R x y → ∃ i, x = a i ∧ y = b i) : PolyRel R := by
  obtain ⟨M,k,hk⟩ := h
  exact ⟨M,k,fun x y he => hk x y (hr _ _ he)⟩

variable [Closure]

theorem mapWords (h : unaryRel a b) (xs : α → List I)
    (hi : Fast c (fun j => pack ((xs j).map a))) :
    Fast c (fun j => pack ((xs j).map b)) := by
  obtain ⟨M,k,hM⟩ := h
  obtain ⟨l,hl⟩ := (hi.length.add (Poly.const c 2)).pow k
  apply hi.batch (M := M) (k := l)
  intro j
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro i him
  refine (hM (a i) (b i) ⟨i,rfl,rfl⟩).mono (le_trans ?_ (hl j))
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (member_length (List.mem_map.mpr ⟨i,him,rfl⟩)) _) _

theorem const (w : W) : PolyRel fun _ z => z = w := by
  induction w with
  | nil => exact empty
  | cons d w ih =>
    have hh := Fast.apply ih (Fast.input (context (id : W → W))) (y := fun _ => w) (fun _ => rfl)
    have hp := Fast.unary (v := fun _ => w) (prepend d) hh
    exact reduce (certify _ _ hp) (fun x _ he => ⟨x,rfl,he⟩)

private theorem getLeft (h : Fast c (fun i => pair (x i) (y i))) : Fast c x :=
  Fast.apply first h fun i => ⟨x i,y i,rfl,rfl⟩

private theorem getRight (h : Fast c (fun i => pair (x i) (y i))) : Fast c y :=
  Fast.apply second h fun i => ⟨x i,y i,rfl,rfl⟩

theorem gate (d : Bool) :
    binaryRel (fun i => [i]) id (fun i x => pack (if i = d then [x] else [])) := by
  let f (p : Bool × W) := pair [p.1] p.2
  let g (p : Bool × W) := pack (if p.1 = d then [p.2] else [])
  have hi : Fast (context f) (fun p => pair [p.1] p.2) := Fast.input _
  have he : Fast (context f) (fun _ => []) := Fast.apply empty hi fun _ => rfl
  have hs := (getRight hi).pair he
  have hp : Fast (context f) (fun p =>
      if d then pair (pair p.2 []) [] else pair [] (pair p.2 [])) := by
    cases d
    · exact he.pair hs
    · exact hs.pair he
  have h : Fast (context f) g := by
    apply Fast.apply choose ((getLeft hi).pair hp)
    rintro ⟨b,x⟩
    refine ⟨b,if d then pair x [] else [],if d then [] else pair x [],?_,?_⟩ <;>
      cases d <;> cases b <;> rfl
  apply reduce (certify f g h)
  rintro _ _ ⟨i,x,rfl,rfl⟩
  exact ⟨(i,x),rfl,rfl⟩

theorem values : unaryRel (fun xs : List (W × W) => pack (xs.map (fun p => pair p.1 p.2)))
    (fun xs => pack (xs.map Prod.snd)) := by
  have hp : unaryRel (fun p : W × W => pair p.1 p.2) Prod.snd := by
    obtain ⟨M,k,hM⟩ := second
    refine ⟨M,k,?_⟩
    rintro _ _ ⟨p,rfl,rfl⟩
    exact hM _ _ ⟨p.1,p.2,rfl,rfl⟩
  apply certify
  exact mapWords hp id (Fast.input _)

private def enc (p : W × W × W) := pair p.1 (pair p.2.1 p.2.2)
private def select (p : W × W × W) := pack (if p.1 = p.2.1 then [p.2.2] else [])

private theorem filterEntry : unaryRel enc select := by
  have hx : Fast (context enc) (fun p => pair p.1 (pair p.2.1 p.2.2)) := Fast.input _
  have hl := getLeft hx
  have hr := getRight hx
  have htest : Fast (context enc) (fun p => [decide (p.1 = p.2.1)]) :=
    Fast.apply eq (hl.pair (getLeft hr)) fun p => ⟨p.1,p.2.1,rfl,rfl⟩
  apply certify
  apply Fast.apply (gate true) (htest.pair (getRight hr))
  intro p
  exact ⟨decide (p.1 = p.2.1),p.2.2,rfl,by simp [select]⟩

private def query (p : W × List (W × W)) :=
  pair (pack (p.2.map fun w => pair w.1 w.2)) p.1

private def answer (p : W × List (W × W)) := (p.2.map fun w => select (p.1,w)).flatten

private theorem query_run : unaryRel query answer := by
  have hi : Fast (context query) (fun p => pair (pack (p.2.map fun w => pair w.1 w.2)) p.1) :=
    Fast.input _
  have hd := Fast.binary (u := Prod.fst) (v := fun p => p.2.map fun w => pair w.1 w.2)
    distribute (getRight hi) (getLeft hi)
  have hm := mapWords filterEntry (c := context query) (fun p => p.2.map fun w => (p.1,w))
    (by simpa [List.map_map, Function.comp_def, enc] using hd)
  apply certify
  apply Fast.apply flatten hm
  intro p
  exact ⟨_,rfl,by simp [answer, Function.comp_def]⟩

omit [Closure] in
private theorem answer_eq {ι : Type} [Code ι] [DecidableEq ι] (f : ι → W) (i : ι) (xs : List ι)
    (hn : xs.Nodup) :
    answer (word i, xs.map fun j => (word j, f j)) =
      if i ∈ xs then pack [f i] else [] := by
  classical
  induction xs with
  | nil => simp [answer]
  | cons j xs ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hn
    change select (word i,word j,f j) ++ answer (word i, xs.map fun j => (word j, f j)) = _
    rw [ih ht]
    by_cases he : i = j
    · subst j; simp [select,hj]
    · simp [select,Code.inj.eq_iff,he]

theorem lookup : PolyRel fun x y => ∃ (ι : Type) (cc : Code ι) (f : ι → W) (i : ι),
    x = pair (@table ι cc f) (@word ι cc i) ∧ y = f i := by
  classical
  let R := fun x y => ∃ (ι : Type) (cc : Code ι) (f : ι → W) (i : ι),
    x = pair (@table ι cc f) (@word ι cc i) ∧ y = f i
  let I := {p : W × W // R p.1 p.2}
  let f (p : I) := p.val.1
  let g (p : I) := p.val.2
  have hq : Fast (context f) (fun p => pack [g p]) := by
    apply Fast.apply query_run (Fast.input _)
    intro p
    obtain ⟨ι,cc,F,i,hx,hy⟩ := p.property
    letI := cc
    refine ⟨(word i,(elems ι).map fun j => (word j,F j)),?_,?_⟩
    · change p.val.1 = _
      rw [hx]
      simp [query,table,Function.comp_def]
    · unfold g
      rw [hy,answer_eq _ _ _ Code.nodup,if_pos (Code.mem i)]
  have he : Fast (context f) g := Fast.apply single hq (fun p => ⟨g p,rfl,rfl⟩)
  exact reduce (certify _ _ he) (fun x y h => ⟨⟨(x,y),h⟩,rfl,rfl⟩)


private theorem addTag (d : Bool) (xs : α → List W)
    (h : Fast c (fun i => pack (xs i))) : Fast c (fun i => pack ((xs i).map (d :: ·))) :=
  mapWords (prepend d) xs (by simpa using h)

omit [Closure] in
private theorem pack_append (a b : List W) : pack (a ++ b) = pack a ++ pack b := by
  simp [pack]

theorem either : PolyRel fun x y => ∃ us vs : List W, x = pair (pack us) (pack vs) ∧
    y = pack (us.map (false :: ·) ++ vs.map (true :: ·)) := by
  let f (p : List W × List W) := pair (pack p.1) (pack p.2)
  let g (p : List W × List W) := pack (p.1.map (false :: ·) ++ p.2.map (true :: ·))
  have h : Fast (context f) (fun p => pair (pack p.1) (pack p.2)) := Fast.input _
  have he : Fast (context f) g := by
    apply Fast.apply append
      ((addTag false Prod.fst (getLeft h)).pair (addTag true Prod.snd (getRight h)))
    intro p
    exact ⟨_,_,rfl,pack_append _ _⟩
  apply reduce (certify f g he)
  rintro _ _ ⟨us,vs,rfl,rfl⟩
  exact ⟨(us,vs),rfl,rfl⟩

private theorem row : unaryRel (fun p : List W × W => pair (pack p.1) p.2)
    (fun p => pack (p.1.map (pair p.2))) := by
  let f (p : List W × W) := pair (pack p.1) p.2
  have h : Fast (context f) (fun p => pair (pack p.1) p.2) := Fast.input _
  apply certify
  exact Fast.apply distribute ((getRight h).pair (getLeft h)) fun p => ⟨p.2,p.1,rfl,rfl⟩

omit [Closure] in
private theorem product_flatten (us vs : List W) :
    pack ((us.product vs).map fun p => pair p.1 p.2) =
      (us.map fun u => pack (vs.map (pair u))).flatten := by
  induction us with
  | nil => rfl
  | cons a us ih =>
    rw [show (a :: us).product vs = vs.map (fun b => (a,b)) ++ us.product vs
      from List.product_cons a us vs, List.map_append, pack_append, ih, List.map_cons,
      List.flatten_cons, List.map_map]
    rfl

theorem product : PolyRel fun x y => ∃ us vs : List W, x = pair (pack us) (pack vs) ∧
    y = pack ((us.product vs).map fun p => pair p.1 p.2) := by
  let f (p : List W × List W) := pair (pack p.1) (pack p.2)
  let g (p : List W × List W) := pack ((p.1.product p.2).map fun q => pair q.1 q.2)
  have h : Fast (context f) (fun p => pair (pack p.1) (pack p.2)) := Fast.input _
  have hd := Fast.binary (u := fun p => pack p.2) (v := Prod.fst)
    distribute (getRight h) (getLeft h)
  have hm := mapWords row (c := context f) (fun p => p.1.map fun u => (p.2,u))
    (by simpa [List.map_map,Function.comp_def] using hd)
  have he : Fast (context f) g := by
    apply Fast.apply flatten hm
    intro p
    exact ⟨_,rfl,by simp [g,product_flatten,Function.comp_def]⟩
  apply reduce (certify f g he)
  rintro _ _ ⟨us,vs,rfl,rfl⟩
  exact ⟨(us,vs),rfl,rfl⟩

end Words

theorem listOps [Closure] : ListOps := ⟨Words.either, Words.product⟩

theorem basicOfArithmetic [Closure] [Arithmetic] : Basic where
  const := Words.const
  first := Words.first
  second := Words.second
  cons := Words.cons
  head := Words.head
  tail := Words.tail
  eq := Words.eq
  choose := Words.choose
  gate := Words.gate
  single := Words.single
  distribute := Words.distribute
  lookup := Words.lookup
  values := Words.values
  range := Words.range
  succ := Words.succ
  rat := Arithmetic.rat
  add := Arithmetic.add
  sub := Arithmetic.sub
  mul := Arithmetic.mul
  div := Arithmetic.div
  sum := Arithmetic.sum
  prod := Arithmetic.prod

end FairPCA.Machine.Uniform
