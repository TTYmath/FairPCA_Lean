import FairPCA.TapeProject
import FairPCA.TapeMax

/-!
# Index words used during the local volume search

Both row and column maps are stored as tables of unary words. Extending a
minor adds a new index at the front. Exchanging indices then omits one
position in each table.
-/

namespace FairPCA.Machine.Uniform.Pivots
open Tape Matrix
open FairPCA.VolumeSearch (extend exchange indexEquiv)
local notation "Choice" => VolumeSearch.Key

def indices {n d : ℕ} (p : Fin d → Fin n) : W := table (fun i => word (p i))

def key {n d : ℕ} (p : Choice n d) : W := pair (indices p.1) (indices p.2)

def result {n d : ℕ} : Option (Choice n d) → W
  | none => [false]
  | some p => true :: key p

def keyBound (n d : ℕ) := 3*Dense.allowance (d+1) (n+1) + 2

theorem indices_bound {n d : ℕ} (p : Fin d → Fin n) :
    (indices p).length ≤ Dense.allowance (d+1) (n+1) := by
  refine Dense.table_le _ (by simp) ?_ ?_
  · intro i
    change (Binary.unary i.val).length ≤ _
    simp [Binary.unary]
  · intro i
    change (Binary.unary (p i).val).length ≤ _
    simp [Binary.unary]

theorem result_bound {n d : ℕ} (p : Option (Choice n d)) : (result p).length ≤ keyBound n d := by
  cases p with
  | none => simp [result,keyBound]
  | some p =>
    have hr := indices_bound p.1
    have hc := indices_bound p.2
    simp only [result, key, List.length_cons, pair_length, keyBound]
    omega

theorem option_word {d : ℕ} (i : Fin (d+1)) :
    word i = word (finSuccEquiv d i) := by
  cases i using Fin.cases with
  | zero => rw [finSuccEquiv_zero]; rfl
  | succ i =>
    rw [finSuccEquiv_succ]
    change Binary.unary (i.val+1) = true :: Binary.unary i.val
    simp [Binary.unary,List.replicate_succ]

variable {α : Type} {c : Ctx α} {n d : α → ℕ}

abbrev Known (c : Ctx α) (p : ∀ a, Choice (n a) (d a)) :=
  Fast c (fun a => key (p a))

abbrev Found (c : Ctx α) (p : ∀ a, Option (Choice (n a) (d a))) :=
  Fast c (fun a => result (p a))

variable {p : ∀ a, Choice (n a) (d a)}

theorem Known.pull (hp : Known c p) {β : Type} {u : Ctx β} {r : β → α} (hr : Pull u c r) :
    Known u (fun b => p (r b)) := Fast.pull hp hr

theorem Known.row (hp : Known c p) {i : ∀ a, Fin (d a)} (hi : Key c i) :
    Key c (fun a => (p a).1 (i a)) := by
  unfold Known key at hp
  exact Fast.lookup (f := fun a j => word ((p a).1 j)) hp.first hi

theorem Known.col (hp : Known c p) {i : ∀ a, Fin (d a)} (hi : Key c i) :
    Key c (fun a => (p a).2 (i a)) := by
  unfold Known key at hp
  exact Fast.lookup (f := fun a j => word ((p a).2 j)) hp.second hi

theorem Known.some (hp : Known c p) : Found c (fun a => some (p a)) :=
  Fast.cons (Fast.const c [true]) hp

theorem foundElim {x : ∀ a, Option (Choice (n a) (d a))} (hx : Found c x)
    (f : ∀ a, Option (Choice (n a) (d a)) → W)
    (hnone : Fast c (fun a => f a none))
    (hsome : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ p : ∀ b, Choice (n (r b)) (d (r b)), Known u p →
        Fast u (fun b => f (r b) (some (p b)))) :
    Fast c (fun a => f a (x a)) := by
  have h : Fast c (fun a => (x a).isSome :: (result (x a)).tail) :=
    hx.congr fun a => by cases x a <;> rfl
  let y := fun a => f a (x a)
  have ht : Fast c (fun a => if (x a).isSome then y a else y a) := by
    apply h.head.cases
    · let P (a : α) := (x a).isSome = true
      let j (z : Subtype P) := (x z.val).get z.property
      have he (z : Subtype P) : some (j z) = x z.val := Option.some_get _
      have hj : Known (c.restrict P) j := by
        refine (h.tail.pull (Pull.restrict c P)).congr ?_
        intro z
        rw [← he z]
        rfl
      exact (hsome _ (Pull.restrict c P) j hj).congr fun z => by rw [he]
    · refine (hnone.pull (Pull.restrict _ _)).congr ?_
      intro z
      have hz : x z.val = none := by simpa using z.property
      unfold y
      rw [hz]
  simpa only [ite_self] using ht

theorem skipIndex {i : ∀ a, Fin (d a)} {j : ∀ a, Fin (d a+1)} (hi : Key c i) (hj : Key c j) :
    Key c (fun a => (j a).succAbove (i a)) := by
  have h := hi.val.rat.lt hj.val.rat
  refine (h.cond hi.val hi.val.succ).congr ?_
  intro a
  simp only [decide_eq_true_eq,Nat.cast_lt]
  by_cases hlt : (i a).castSucc < j a
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, if_pos (show (i a).val < (j a).val from hlt)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), if_neg (show ¬(i a).val < (j a).val from hlt)]
    rfl

theorem prependIndex {v : ∀ a, Fin (d a) → Fin (n a)} {j : ∀ a, Fin (n a)}
    (hd : N c d) (hv : Fast c (fun a => indices (v a))) (hj : Key c j) :
    Fast c (fun a => indices (borderIdx (v a) (j a) ∘ indexEquiv (d a))) := by
  refine Fast.tabulate hd.succ.fin
    (fun a i => word (borderIdx (v a) (j a) (indexEquiv (d a) i))) ?_
  intro β u r hr i hi
  have he : Key u (fun b => finSuccEquiv (d (r b)) (i b)) := hi.congr fun b => option_word _
  refine Fast.optionElim he (fun b t =>
    word (borderIdx (v (r b)) (j (r b)) (Equiv.optionEquivSumPUnit _ t))) (hj.pull hr) ?_
  intro γ t s hs l hl
  exact Fast.lookup (f := fun a b => word (v (r (s a)) b))
    (hv.pull (hr.trans hs)) hl

theorem Known.extend (hp : Known c p) (hd : N c d)
    {ij : ∀ a, Fin (n a) × Fin (n a)} (hij : Key c ij) :
    Known c (fun a => VolumeSearch.extend (p a) (ij a)) := by
  unfold Known key at hp
  exact (prependIndex hd hp.first hij.fst).pair (prependIndex hd hp.second hij.snd)

theorem Known.exchange (hp : Known c p) (hd : N c d)
    {ij : ∀ a, VolumeSearch.Exchange (n a) (d a)} (hij : Key c ij) :
    Known c (fun a => VolumeSearch.exchange (p a) (ij a)) := by
  have hx := hp.extend hd hij.fst
  unfold Known key indices VolumeSearch.exchange
  dsimp only
  apply Fast.pair
  · apply Fast.tabulate hd.fin
    intro β u r hr i hi
    exact (hx.pull hr).row (skipIndex hi (hij.snd.snd.pull hr))
  · apply Fast.tabulate hd.fin
    intro β u r hr i hi
    exact (hx.pull hr).col (skipIndex hi (hij.snd.fst.pull hr))

end FairPCA.Machine.Uniform.Pivots
