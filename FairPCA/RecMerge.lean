import FairPCA.SignGlobalTape

/-! # Merging the fibers of a projection

Read each list of signs, concatenate the packed words, then scan from right
to left. Keeping the last copy of every vector gives precisely List.dedup.
-/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries
variable {α : Type} {c : Ctx α} {n m : α → ℕ}

private theorem eq_vec {x y : ∀ a, Pattern (m a)} (hx : Vec c x) (hy : Vec c y) :
    Fast c (fun a => [decide (x a = y a)]) := by
  have inj {l : ℕ} : Function.Injective (vec (m := l)) := by
    intro a b h
    exact funext fun i => Code.inj (congrFun (table_inj h) i)
  exact Fast.apply Basic.eq (hx.pair hy) fun a =>
    ⟨vec (x a),vec (y a),rfl,by simp [inj.eq_iff]⟩

private theorem mem_zero {k : ℕ} (x : Pattern k) (L : List (Pattern k)) :
    (∑ i : Fin L.length, if x = L.get i then (1 : ℚ) else 0) = 0 ↔ x ∉ L := by
  constructor
  · intro he hx
    obtain ⟨i,rfl⟩ := List.get_of_mem hx
    exact (Finset.sum_pos' (fun j _ => show (0 : ℚ) ≤ if L.get i = L.get j then 1 else 0 by
      split <;> norm_num) ⟨i,Finset.mem_univ _,by simp⟩).ne' he
  · intro h
    exact Finset.sum_eq_zero fun i _ =>
      if_neg (fun he : x = L.get i => h (he.symm ▸ List.get_mem L i))

theorem DB.absent {L : ∀ a, List (Pattern (m a))} {x : ∀ a, Pattern (m a)}
    (h : DB c L) (hx : Vec c x) : Fast c (fun a => [decide (x a ∉ L a)]) := by
  have hs := Q.sum h.size.fin
    (fun a i => if x a = (L a).get i then (1 : ℚ) else 0) (by
      intro β d s hs i hi
      refine ((eq_vec (hx.pull hs) ((h.pull hs).get hi)).cond (Q.const d 1) (Q.const d 0)).congr ?_
      intro z
      simp only [decide_eq_true_eq]
      split <;> rfl)
  have hh := (hs.lt (Q.const c 0)).cond (Fast.const c [false])
    (((Q.const c 0).lt hs).cond (Fast.const c [false]) (Fast.const c [true]))
  refine hh.congr ?_
  intro a
  have hz := mem_zero (x a) (L a)
  simp only [← hz]
  generalize (∑ i : Fin (L a).length, if x a = (L a).get i then (1 : ℚ) else 0) = q
  rcases lt_trichotomy q 0 with h | rfl | h
  · simp [h,h.ne]
  · simp
  · simp [h,h.not_gt,h.ne']

theorem DB.dedup {L : ∀ a, List (Pattern (m a))} (hm : N c m) (h : DB c L) :
    DB c (fun a => (L a).dedup) := by
  refine select_fast hm h (fun _ => List.dedup)
    (fun _ x l => decide (x ∉ l)) (fun _ => rfl) ?_
    (fun _ l => (List.dedup_sublist l).length_le) ?_
  · intro a x l
    by_cases h : x ∈ l
    · simp [List.dedup_cons_of_mem h,h]
    · simp [List.dedup_cons_of_notMem h,h]
  · intro β d r hr x l hx hl
    exact hl.absent hx

private theorem flat_eq {k : ℕ} {ι : Type} (L : List ι) (f : ι → List (Pattern k)) :
    (L.map (fun i => db (f i))).flatten = db (L.flatMap f) := by
  induction L with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.flatMap_cons]
    simp only [db,pack,List.map_append,List.flatMap_append]

theorem DB.flatten {f : ∀ a, Fin (n a) → List (Pattern (m a))} (hn : N c n)
    (h : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, Fin (n (s b)), Key u i → DB u (fun b => f (s b) (i b))) :
    DB c (fun a => (List.finRange (n a)).flatMap (f a)) := by
  let g := fun a (i : Fin (n a)) => db (f a i)
  have ht := Fast.tabulate hn.fin g h
  have hp := Fast.values (f := g) ht
  exact Fast.apply Words.flatten hp (fun a => ⟨_,rfl,(flat_eq _ _).symm⟩)

theorem DB.merge {f : ∀ a, Fin (n a) → List (Pattern (m a))} (hn : N c n) (hm : N c m)
    (h : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, Fin (n (s b)), Key u i → DB u (fun b => f (s b) (i b))) :
    DB c (fun a => ((List.finRange (n a)).flatMap (f a)).dedup) :=
  DB.dedup hm (DB.flatten hn h)

end FairPCA.Machine.Uniform.Signs
