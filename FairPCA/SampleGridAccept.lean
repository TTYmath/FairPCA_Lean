import FairPCA.SampleGrid
import FairPCA.SignCompute
import FairPCA.TapeGridSolver

/-!
# Matching recovered sign patterns to the relation tags

A product of 0/1 indicators tests a conjunction, including an empty one.
A positive sum recognizes whether any recovered pattern passes.
-/
noncomputable section

namespace FairPCA.Machine.Uniform.Grid
open Tape Systems Sample SignQueries
open scoped Classical
variable {α : Type} {c : Ctx α} {m d : α → ℕ}

private theorem signIndicator {r : α → Relation} {s : α → Fin 3}
    (hr : Fast c (fun a => Block.tag (r a))) (hs : Key c s) :
    Q c (fun a => if acceptSign (r a) (s a) then 1 else 0) := by
  have ht (t : Relation) : Fast c (fun a => [decide (Block.tag (r a) = Block.tag t)]) :=
    Fast.binary (u := fun a => Block.tag (r a)) (v := fun _ => Block.tag t)
      Basic.eq hr (Fast.const c _)
  have hv (v : Fin 3) : Key c (fun _ => v) := Fast.const _ _
  have h0 := Q.chooseEq hs (hv 0) (Q.const c 1) (Q.const c 0)
  have h1 := Q.chooseEq hs (hv 1) (Q.const c 1) (Q.const c 0)
  have h2 := Q.chooseEq hs (hv 2) (Q.const c 0) (Q.const c 1)
  refine ((ht .eq).cond h0 ((ht .pos).cond h1 h2)).congr fun a => ?_
  dsimp only
  generalize r a = u
  generalize s a = i
  cases u <;> fin_cases i <;> rfl

private theorem accept_prod {m : ℕ} {σ : Type} (B : Block σ m) (s : Pattern m) :
    (∏ i, if acceptSign (atomAt B i).1 (s i) then (1 : ℚ) else 0) =
      if accept B s then 1 else 0 := by
  by_cases h : ∀ i, acceptSign (atomAt B i).1 (s i) = true
  · simp [h,accept]
  · rw [accept,if_neg (by simpa using h)]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem accept_fast {σ : α → Type} {B : ∀ a, Block (σ a) (m a)}
    {s : ∀ a, Pattern (m a)} (hm : N c m)
    (body : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ i : ∀ z, Fin (m (r z)), Key u i →
        Fast u (fun z => Block.tag (atomAt (B (r z)) (i z)).1) ∧
        Key u (fun z => s (r z) (i z))) :
    Q c (fun a => if accept (B a) (s a) then 1 else 0) := by
  have h := Q.prod hm.fin (fun a i =>
    if acceptSign (atomAt (B a) i).1 (s a i) then (1 : ℚ) else 0)
    (fun r hr i hi => signIndicator (body r hr i hi).1 (body r hr i hi).2)
  exact h.congr (fun _ => by simp only [accept_prod])

private theorem any_iff {δ : Type} (L : List δ) (p : δ → Bool) :
    0 < (∑ i : Fin L.length, if p (L.get i) then (1 : ℚ) else 0) ↔ L.any p := by
  rw [List.any_eq_true]
  constructor
  · intro h
    by_contra hn
    have hz (i : Fin L.length) : ¬ p (L.get i) = true :=
      fun he => hn ⟨_,List.get_mem _ _,he⟩
    simp only [if_neg (hz _), Finset.sum_const_zero, lt_self_iff_false] at h
  · rintro ⟨x,hx,hp⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hx
    exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      ⟨i, Finset.mem_univ _, by rw [if_pos hp]; norm_num⟩

variable {B : ∀ a, Block (Fin 1) (m a)}

theorem any_fast {L : ∀ a, List (Pattern (m a))}
    (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a)))
    (hn : N c (fun a => (L a).length))
    (hl : Fast c (fun a => table (fun i : Fin (L a).length =>
      table (fun j => word ((L a).get i j))))) :
    Fast c (fun a => [(L a).any (accept (B a))]) := by
  have hs := Q.sum hn.fin (fun a i =>
      if accept (B a) ((L a).get i) then (1 : ℚ) else 0) (by
    intro β u r hr i hi
    have hp := (hl.pull hr).lookup hi
    refine accept_fast ((inputParts h).1.pull hr) ?_
    intro γ v t ht j hj
    exact ⟨tag (h.pull (hr.trans ht)) hj,(hp.pull ht).lookup hj⟩)
  refine ((Q.const c 0).lt hs).congr fun a => ?_
  rw [List.cons.injEq]
  refine ⟨?_,rfl⟩
  rw [Bool.eq_iff_iff,decide_eq_true_eq,any_iff]

def oracle {m : ℕ} (B : Block (Fin 1) m) (e : Pattern m) :=
  tarski (points B 0) (queryPoly (Sample.family B 0) e)

theorem oracle_eq {m : ℕ} (B : Block (Fin 1) m) (e : Pattern m) :
    (oracle B e : ℚ) = moment (points B 0) (signs B 0) e :=
  (moment_queryPoly _ _ _).symm

theorem oracle_fast (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a))) :
    ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ e : ∀ z, Pattern (m (r z)), Fast u (fun z => table (fun i => word (e z i))) →
        Q u (fun z => (oracle (B (r z)) (e z) : ℚ)) := by
  intro β u r hr e he
  simp only [oracle_eq]
  exact moments_fast (fun _ => hd _) (h.pull hr) he

def found {m : ℕ} (B : Block (Fin 1) m) := (compute m (oracle B)).patterns

theorem found_correct {m : ℕ} (B : Block (Fin 1) m) :
    (found B).any (accept B) = true ↔ B.sat := by
  rw [found, ← decideSigns, decideSigns_correct (points B 0) (signs B 0)
    (oracle B) (oracle_eq B), ← feasible_iff_signs]
  rw [Block.sat]
  constructor
  · exact fun ⟨t,ht⟩ => ⟨_,ht⟩
  · rintro ⟨x,hx⟩
    refine ⟨x 0,?_⟩
    have he : Fin.cons (x 0) (0 : Fin 0 → ℝ) = x := by
      rw [← show Fin.tail x = 0 from Subsingleton.elim _ _]
      exact Fin.cons_self_tail x
    rwa [he]

theorem one_of_found (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a)))
    (hn : N c (fun a => (found (B a)).length))
    (hl : Fast c (fun a => table (fun i : Fin (found (B a)).length =>
      table (fun j => word ((found (B a)).get i j))))) :
    Fast c (fun a => [decide (B a).sat]) := by
  refine (any_fast (L := fun a => found (B a)) h hn hl).congr fun a => ?_
  rw [List.cons.injEq]
  refine ⟨?_,rfl⟩
  rw [Bool.eq_iff_iff,decide_eq_true_eq,found_correct]

end FairPCA.Machine.Uniform.Grid
