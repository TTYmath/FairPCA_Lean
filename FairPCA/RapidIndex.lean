import FairPCA.RapidFamily
import FairPCA.RecBase

/-! A uniformly enumerable index set can be used to address sign tests.
The position of an index is found by tabulating the inverse lookup, not
by an oracle for the enumeration. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape SignQueries
variable {α : Type} {c : Ctx α} {I : α → Type} [∀ a, Code (I a)] {r : ℕ}

def slots (ι : Type) [Code ι] : Fin (elems ι).length ≃ ι :=
  Equiv.ofBijective (elems ι).get ⟨List.nodup_iff_injective_get.mp Code.nodup,
    fun i => List.get_of_mem (Code.mem i)⟩

theorem Enum.lengthN (h : Enum c I) : N c (fun a => (elems (I a)).length) := by
  simpa only [List.length_map] using
    Fast.unary (v := fun a => (elems (I a)).map word) Words.Fold.count h

theorem Enum.atSlot (h : Enum c I) {i : ∀ a, Fin (elems (I a)).length} (hi : Key c i) :
    Key c (fun a => slots (I a) (i a)) := by
  have hj := Fast.packedAt (f := fun a => (elems (I a)).map word) h hi.val
    (fun a => by simp)
  refine hj.congr (fun a => ?_)
  rw [List.getElem_map]
  rfl

theorem Enum.position (h : Enum c I) {i : ∀ a, I a} (hi : Key c i) :
    Key c (fun a => (slots (I a)).symm (i a)) := by
  let f := fun a (j : I a) => word ((slots (I a)).symm j)
  suffices ht : Fast c (fun a => table (f a)) from Fast.lookup (f := f) ht hi
  let g := fun a (j : Fin (elems (I a)).length) => pair (word (slots (I a) j)) (word j)
  have ht : Fast c (fun a => table (g a)) :=
    Fast.tabulate h.lengthN.fin g fun _ hs _ hj => ((h.pull hs).atSlot hj).pair hj
  refine (Fast.values (f := g) ht).congr fun a => congrArg pack ?_
  change (List.finRange (elems (I a)).length).map (g a) =
    (elems (I a)).map (fun j => pair (word j) (f a j))
  have he (j : Fin (elems (I a)).length) :
      g a j = (fun i => pair (word i) (f a i)) ((elems (I a)).get j) := by
    change _ = pair (word (slots (I a) j)) (word ((slots (I a)).symm (slots (I a) j)))
    rw [Equiv.symm_apply_apply]
  rw [show g a = (fun i => pair (word i) (f a i)) ∘ (elems (I a)).get from funext he,
    ← List.map_map,List.map_get_finRange]

theorem Rapid.optionElim {i : ∀ a, Option (I a)} (hi : Key c i)
    (f : ∀ a, Option (I a) → Projection.Poly r) (hn : Rapid c (fun a => f a none))
    (hs : ∀ {β : Type} {d : Ctx β} (s : β → α), Pull d c s →
      ∀ j : ∀ b, I (s b), Key d j → Rapid d (fun b => f (s b) (some (j b)))) :
    Rapid c (fun a => f a (i a)) := by
  constructor
  · let p (a : α) := (i a).isSome = true
    let j (z : Subtype p) := (i z.val).get z.property
    have he (z : Subtype p) : some (j z) = i z.val := Option.some_get _
    have ht : Fast c (fun a => (i a).isSome :: (word (i a)).tail) :=
      hi.congr fun a => by cases i a <;> rfl
    have hj : Key (c.restrict p) j := by
      apply (ht.tail.pull (Pull.restrict c p)).congr
      intro z
      change (word (i z.val)).tail = word (j z)
      rw [← he z]; rfl
    obtain ⟨k,hk⟩ := (hs _ (Pull.restrict c p) j hj).degree
    refine (hn.degree.add ((Poly.size c).pow k)).mono ?_
    intro a
    by_cases ha : p a
    · have h := hk ⟨a,ha⟩
      change (f a (some (j ⟨a,ha⟩))).totalDegree ≤ c.size a ^ k at h
      rw [he] at h
      exact h.trans (Nat.le_add_left _ _)
    · have hz : i a = none := by simpa [p] using ha
      rw [hz]; exact Nat.le_add_right _ _
  intro β u s hh x hx
  refine Fast.optionElim (hi.pull hh)
    (fun b k => Binary.rational (MvPolynomial.eval (x b) (f (s b) k))) (hn.eval _ hh x hx) ?_
  intro γ v t ht j hj
  exact (hs _ (hh.trans ht) _ hj).atPoint (x := fun z => x (t z)) (fun k => (hx k).pull ht)

namespace RecSigns

def indexed {ι : Type} [Code ι] (f : ι → Projection.Poly r) :
    Projection.Family r (elems ι).length :=
  ⟨List.ofFn (fun j => (.eq,f (slots ι j))),by simp⟩

theorem atom_indexed {ι : Type} [Code ι] (f : ι → Projection.Poly r) (i) :
    (Sample.atomAt (indexed f) i).2 = f (slots ι i) := by
  simp [Sample.atomAt,indexed]

theorem indexed_sign {ι : Type} [Code ι] (f : ι → Projection.Poly r)
    (x : Projection.Point r) (i : ι) :
    Projection.signAt (indexed f) x ((slots ι).symm i) = code (Projection.value (f i) x) := by
  simp only [Projection.signAt,Sample.lifted,atom_indexed,Equiv.apply_symm_apply,
    MvPolynomial.eval_map]
  rfl

theorem indexed_access (hI : Enum c I) (f : ∀ a, I a → Projection.Poly r)
    (h : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s → ∀ i : ∀ b, I (s b),
      Key u i → Rapid u (fun b => f (s b) (i b))) :
    Access c (fun a => indexed (f a)) := by
  refine ⟨fun s hs i hi => ?_⟩
  simp only [atom_indexed]
  exact h _ hs _ ((hI.pull hs).atSlot hi)

theorem Access.bound {m : α → ℕ} {B : ∀ a, Projection.Family r (m a)}
    (h : Access c B) (hc : N c c.size) (hm : N c m) :
    ∃ d, N c d ∧ ∀ a, (B a).Bounded (d a) := by
  obtain ⟨k,hk⟩ := Rapid.uniform hm.fin (fun a i => (Sample.atomAt (B a) i).2) h.get
  refine ⟨_,hc.pow k,fun a p hp => ?_⟩
  obtain ⟨i,rfl⟩ := List.get_of_mem hp
  simpa only [Sample.atomAt,Fin.cast_cast,Fin.cast_refl,id_eq] using hk a (i.cast (B a).count)

end RecSigns
end FairPCA.Machine.Uniform
