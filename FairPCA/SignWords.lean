import FairPCA.SignCompute
import FairPCA.SignLoop
import FairPCA.TapeProjectKey
import FairPCA.TapeArray

/-! Tables for exponent and sign vectors, packed arrays of such tables. -/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries

def vec {m : ℕ} (e : Pattern m) : W := table fun i => word (e i)
def db {m : ℕ} (S : List (Pattern m)) := pack (S.map vec)
def cap (m n : ℕ) := n*(2*Dense.allowance (m+1) (3+1)+1)

theorem db_bound {m n l : ℕ} {S : List (Pattern m)} (hm : m ≤ l) (hn : S.length ≤ n) :
    (db S).length ≤ cap l n := by
  refine (Grid.pack_bound S vec (fun e => Pivots.indices_bound e)).trans ?_
  unfold cap Dense.allowance
  gcongr

variable {α β : Type} {c : Ctx α} {d : Ctx β} {r : β → α} {m n : α → ℕ}

theorem cap_poly (hm : Poly c m) (hn : Poly c n) : Poly c (fun a => cap (m a) (n a)) :=
  hn.mul (((Poly.const c 2).mul (Dense.allowance_poly
    (hm.add (Poly.const c 1)) (Poly.const c (3+1)))).add (Poly.const c 1))

abbrev Vec (c : Ctx α) (e : ∀ a, Pattern (m a)) := Fast c (fun a => vec (e a))
abbrev DB (c : Ctx α) (S : ∀ a, List (Pattern (m a))) := Fast c (fun a => db (S a))

variable {S : ∀ a, List (Pattern (m a))} {e : ∀ a, Pattern (m a)}

theorem Vec.pull (h : Vec c e) (hr : Pull d c r) : Vec d (fun z => e (r z)) :=
  Fast.pull (r := r) h hr

theorem Vec.get (h : Vec c e) {i : ∀ a, Fin (m a)} (hi : Key c i) :
    Key c (fun a => e a (i a)) := Fast.lookup (f := fun a j => word (e a j)) h hi

theorem DB.pull (h : DB c S) (hr : Pull d c r) : DB d (fun z => S (r z)) :=
  Fast.pull (r := r) h hr

theorem DB.size (h : DB c S) : N c (fun a => (S a).length) := by
  simpa only [List.length_map] using
    Fast.unary (v := fun a => (S a).map vec) Words.Fold.count h

theorem DB.cons (h : DB c S) (he : Vec c e) : DB c (fun a => e a :: S a) := he.pair h

theorem DB.get (h : DB c S) {i : ∀ a, Fin (S a).length} (hi : Key c i) :
    Vec c (fun a => (S a).get (i a)) := by
  have hf : Skips frame := by
    intro γ u x t h
    exact Fast.second (x := x) h
  have hs : Fast c (fun a => ((S a).map vec).flatMap frame ++ []) := by
    simp only [List.append_nil]; exact h
  have hh (a) : (i a).val < ((S a).map vec).length := by simp
  have hw := readFlat hf hs hi.val (fun a => (hh a).le)
  refine Fast.first (y := fun a => (((S a).map vec).drop ((i a).val+1)).flatMap frame)
    (hw.congr ?_)
  intro a
  rw [List.drop_eq_getElem_cons (hh a)]
  simp [Tape.pair]

theorem fin_cases {i : ∀ a, Fin (m a+1)} (hi : Key c i)
    (f : ∀ a, Fin (m a+1) → W) (hz : Fast c (fun a => f a 0))
    (hs : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ j : ∀ z, Fin (m (r z)), Key d j → Fast d (fun z => f (r z) (j z).succ)) :
    Fast c (fun a => f a (i a)) := by
  have he : Key c (fun a => finSuccEquiv (m a) (i a)) :=
    hi.congr fun _ => Pivots.option_word _
  let g := fun a (v : Option (Fin (m a))) => v.elim (f a 0) (fun j => f a j.succ)
  refine (Fast.optionElim he g hz hs).congr ?_
  intro a
  cases i a using Fin.cases <;> simp [g]

theorem Vec.prepend (hm : N c m) (h : Vec c e) {i : α → Fin 3} (hi : Key c i) :
    Vec c (fun a => SignQueries.prepend (i a) (e a)) := by
  refine Fast.tabulate hm.succ.fin
    (fun a j => word (SignQueries.prepend (i a) (e a) j)) ?_
  intro β d r hr j hj
  refine fin_cases hj (fun z l => word (SignQueries.prepend (i (r z)) (e (r z)) l))
    ?_ ?_
  · simpa only [SignQueries.prepend,Fin.cons_zero] using hi.pull hr
  · intro γ u s hs l hl
    simpa only [SignQueries.prepend,Fin.cons_succ] using ((h.pull (hr.trans hs)).get hl)

private theorem expand_map {m : ℕ} (S : List (Pattern m)) :
    ((elems (Fin 3 × Fin S.length)).map
      (fun p => vec (prepend p.1 (S.get p.2)))) = (expand S).map vec := by
  change ((List.finRange 3).product (List.finRange S.length)).map
    (fun p => vec (prepend p.1 (S.get p.2))) =
    (((List.finRange 3).product S).map (fun p => prepend p.1 p.2)).map vec
  simp only [List.product,List.map_flatMap,List.map_map,Function.comp_def]
  apply congrArg (fun f => (List.finRange 3).flatMap f)
  funext u
  exact (List.map_map (f := S.get) (g := fun e => vec (prepend u e))).symm.trans
    (by rw [List.map_get_finRange])

local instance : ListOps := listOps

theorem DB.expand (hm : N c m) (h : DB c S) :
    DB c (fun a => SignQueries.expand (S a)) := by
  let f := fun a (p : Fin 3 × Fin (S a).length) => vec (prepend p.1 ((S a).get p.2))
  have ht : Fast c (fun a => table (f a)) := by
    refine Fast.tabulate ((N.fixed c 3).fin.prod h.size.fin) f ?_
    intro β d r hr p hp
    exact Vec.prepend (hm.pull hr) ((h.pull hr).get hp.snd) hp.fst
  exact (Fast.values (f := f) ht).congr fun a => congrArg pack (expand_map _)

end FairPCA.Machine.Uniform.Signs
