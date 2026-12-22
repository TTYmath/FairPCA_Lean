-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformSum.lean.
import FairPCA.Machine.UniformBase

/-!
# Variable product, option and sum indices

Two list operations suffice to enumerate these types. The tagged union
prepends the tag to each payload. The Cartesian product pairs each left
payload with every right payload. Their specifications are independent
of the input indices and of semidefinite programming.
-/

namespace FairPCA.Machine.Uniform
open Tape

class ListOps : Prop where
  either : PolyRel fun x y => ∃ us vs : List W, x = pair (pack us) (pack vs) ∧
    y = pack (us.map (false :: ·) ++ vs.map (true :: ·))
  product : PolyRel fun x y => ∃ us vs : List W, x = pair (pack us) (pack vs) ∧
    y = pack ((us.product vs).map fun p => pair p.1 p.2)

variable {α : Type} {c : Ctx α} {I J : α → Type}
  [∀ a, Code (I a)] [∀ a, Code (J a)] [Basic] [Closure]

omit [Basic] [Closure] in
private theorem products {ι κ : Type} [Code ι] [Code κ] (us : List ι) (vs : List κ) :
    (us.product vs).map word =
      ((us.map word).product (vs.map word)).map fun p => pair p.1 p.2 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [List.product, List.map_cons, List.flatMap_cons, List.map_append, List.map_map] at *
    rw [ih]
    rfl

section
variable [ListOps]

omit [Basic] in
theorem Enum.prod (hi : Enum c I) (hj : Enum c J) :
    Enum c (fun a => I a × J a) := by
  apply Fast.apply ListOps.product (hi.pair hj)
  intro a
  exact ⟨(elems (I a)).map word, (elems (J a)).map word, rfl, congrArg pack (products _ _)⟩

omit [Basic] in
theorem Enum.sum (hi : Enum c I) (hj : Enum c J) :
    Enum c (fun a => I a ⊕ J a) := by
  apply Fast.apply ListOps.either (hi.pair hj)
  intro a
  refine ⟨(elems (I a)).map word, (elems (J a)).map word, rfl, ?_⟩
  change pack ((((elems (I a)).map Sum.inl ++ (elems (J a)).map Sum.inr) :
    List (I a ⊕ J a)).map word) = _
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  rfl

theorem Enum.option (hi : Enum c I) : Enum c (fun a => Option (I a)) := by
  apply Fast.apply ListOps.either ((Fast.const c (pack [[]])).pair hi)
  intro a
  refine ⟨[[]], (elems (I a)).map word, rfl, ?_⟩
  change pack ((none :: (elems (I a)).map some).map word) = _
  simp only [List.map_cons, List.map_nil, List.map_map, List.cons_append, List.nil_append]
  rfl

end

omit [Basic] in
theorem Key.prod {i : ∀ a, I a} {j : ∀ a, J a} (hi : Key c i) (hj : Key c j) :
    Key c (fun a => (i a, j a)) := hi.pair hj

theorem Key.fst {p : ∀ a, I a × J a} (hp : Key c p) :
    Key c (fun a => (p a).1) := by
  change Fast c (fun a => pair (word (p a).1) (word (p a).2)) at hp
  exact hp.first

theorem Key.snd {p : ∀ a, I a × J a} (hp : Key c p) :
    Key c (fun a => (p a).2) := by
  change Fast c (fun a => pair (word (p a).1) (word (p a).2)) at hp
  exact hp.second

theorem Key.inl (J : α → Type) [∀ a, Code (J a)] {i : ∀ a, I a} (hi : Key c i) :
    Key c (fun a => (Sum.inl (i a) : I a ⊕ J a)) :=
  Fast.cons (Fast.const c [false]) hi

theorem Key.inr (I : α → Type) [∀ a, Code (I a)] {j : ∀ a, J a} (hj : Key c j) :
    Key c (fun a => (Sum.inr (j a) : I a ⊕ J a)) :=
  Fast.cons (Fast.const c [true]) hj

theorem Key.some {i : ∀ a, I a} (hi : Key c i) :
    Key c (fun a => some (i a)) :=
  Fast.cons (Fast.const c [true]) hi

theorem Key.none (c : Ctx α) (I : α → Type) [∀ a, Code (I a)] :
    Key c (fun a => (none : Option (I a))) := Fast.const c [false]

theorem Key.bool (c : Ctx α) (b : Bool) : Key c (fun _ => b) := Fast.const c [b]

private theorem branch {b : α → Bool} {v : α → W} (hb : Fast c (fun a => [b a]))
    (hy : Fast (c.restrict (fun a => b a = true)) (fun z => v z.val))
    (hn : Fast (c.restrict (fun a => b a = false)) (fun z => v z.val)) :
    Fast c v := by
  exact (Fast.cases (x := v) (y := v) hb hy hn).congr (fun a => by simp)

theorem Fast.optionElim {i : ∀ a, Option (I a)} (hi : Key c i)
    (f : ∀ a, Option (I a) → W) (hn : Fast c (fun a => f a none))
    (hs : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r → ∀ j : ∀ b, I (r b),
      Key d j → Fast d (fun b => f (r b) (some (j b)))) :
    Fast c (fun a => f a (i a)) := by
  have ht : Fast c (fun a => (i a).isSome :: (word (i a)).tail) :=
    hi.congr fun a => by cases i a <;> rfl
  apply branch ht.head
  · let p (a : α) := (i a).isSome = true
    let j (z : Subtype p) := (i z.val).get z.property
    have he (z : Subtype p) : some (j z) = i z.val := Option.some_get _
    have hj : Key (c.restrict p) j := by
      apply (ht.tail.pull (Pull.restrict c p)).congr
      intro z
      change (word (i z.val)).tail = word (j z)
      rw [← he z]; rfl
    exact (hs _ (Pull.restrict c p) j hj).congr fun z => by rw [he]
  · exact (hn.pull (Pull.restrict c (fun a => (i a).isSome = false))).congr fun z => by
      have hz : i z.val = none := by simpa using z.property
      rw [hz]

theorem Fast.sumElim {i : ∀ a, I a ⊕ J a} (hi : Key c i)
    (f : ∀ a, I a ⊕ J a → W)
    (hl : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r → ∀ j : ∀ b, I (r b),
      Key d j → Fast d (fun b => f (r b) (Sum.inl (j b))))
    (hr : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r → ∀ j : ∀ b, J (r b),
      Key d j → Fast d (fun b => f (r b) (Sum.inr (j b)))) :
    Fast c (fun a => f a (i a)) := by
  have ht : Fast c (fun a => (i a).isRight :: (word (i a)).tail) :=
    hi.congr fun a => by cases i a <;> rfl
  apply branch ht.head
  · let p (a : α) := (i a).isRight = true
    have hx (z : Subtype p) : ∃ j, Sum.inr j = i z.val := by
      have hp : (i z.val).isRight = true := z.property
      cases ht' : i z.val with
      | inr j => exact ⟨j, rfl⟩
      | inl j => rw [ht'] at hp; contradiction
    choose j he using hx
    have hj : Key (c.restrict p) j := by
      apply (ht.tail.pull (Pull.restrict c p)).congr
      intro z
      change (word (i z.val)).tail = word (j z)
      rw [← he z]; rfl
    exact (hr _ (Pull.restrict c p) j hj).congr fun z => by rw [he]
  · let p (a : α) := (i a).isRight = false
    have hx (z : Subtype p) : ∃ j, Sum.inl j = i z.val := by
      have hp : (i z.val).isRight = false := z.property
      cases ht' : i z.val with
      | inl j => exact ⟨j, rfl⟩
      | inr j => rw [ht'] at hp; contradiction
    choose j he using hx
    have hj : Key (c.restrict p) j := by
      apply (ht.tail.pull (Pull.restrict c p)).congr
      intro z
      change (word (i z.val)).tail = word (j z)
      rw [← he z]; rfl
    exact (hl _ (Pull.restrict c p) j hj).congr fun z => by rw [he]

end FairPCA.Machine.Uniform
