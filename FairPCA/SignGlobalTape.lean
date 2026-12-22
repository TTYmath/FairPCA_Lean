import FairPCA.SignGlobal
import FairPCA.SignTape
import FairPCA.SampleGridAccept

/-!
# Tape implementation of nonadaptive sign projection

The query rows are computed from the candidate list alone. The second
transducer consumes a vector of replies in that order. No assumption on
the replies is needed for its polynomial running time. Correctness for
specialized moments is supplied by `Sample.feasible_iff_global`.
-/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries Sample Systems

variable {α : Type} {c : Ctx α} {m : α → ℕ} {S : ∀ a, List (Pattern (m a))}

theorem DB.of_table (h : Fast c (fun a => table (fun i => vec ((S a).get i)))) : DB c S := by
  refine (Fast.values (f := fun a i => vec ((S a).get i)) h).congr ?_
  intro a
  change pack ((List.finRange (S a).length).map (fun i => vec ((S a).get i))) = _
  rw [← Function.comp_def,← List.map_map,List.map_get_finRange]
  rfl

theorem DB.as_table (h : DB c S) : Fast c (fun a => table (fun i => vec ((S a).get i))) := by
  refine Fast.tabulate h.size.fin _ ?_
  exact fun _ hr _ hi => (h.pull hr).get hi

private def indexed {m : ℕ} (S : List (Pattern m)) (i : ℕ) : Pattern m :=
  if hi : i < S.length then S.get ⟨i,hi⟩ else 0

private def allPositions {m : ℕ} (S : List (Pattern m)) :=
  (Finset.univ : Finset (Fin S.length)).image Fin.val

private theorem sim_indexed {m : ℕ} (S : List (Pattern m)) (e : Pattern m) :
    (simulation S e : ℚ) = moment (allPositions S) (indexed S) e := by
  rw [simulation_eq, moment, moment, allPositions, Finset.sum_image Fin.val_injective.injOn]
  simp [indexed]

theorem DB.prepare_fast (hm : N c m) (hS : DB c S) :
    Fast c (fun a => state (prepare (S a))) := by
  refine state_fast hm (fun a => allPositions (S a)) (fun a => indexed (S a))
    (fun a => simulation (S a)) (fun a => sim_indexed _) (hS.size.poly.mono ?_) ?_
  · intro a
    exact Finset.card_image_le.trans (by simp)
  · intro β d r hr e he
    simp only [simulation, Int.cast_sum]
    refine Q.sum (hS.size.pull hr).fin _ ?_
    intro γ u s hs i hi
    exact row_fast (hm.pull (hr.trans hs)) (he.pull hs) ((hS.pull (hr.trans hs)).get hi)

theorem DB.rows_fast (hm : N c m) (hS : DB c S) : DB c (fun a => globalRows (S a)) :=
  Fast.second (x := fun a => db (prepare (S a)).patterns) (DB.prepare_fast hm hS)

theorem globalRows_fast (hm : N c m)
    (h : Fast c (fun a => table (fun i => table (fun j => word ((S a).get i j))))) :
    N c (fun a => (globalRows (S a)).length) ∧
    Fast c (fun a => table (fun i => table (fun j => word ((globalRows (S a)).get i j)))) := by
  have hR := DB.rows_fast hm (DB.of_table (S := S) h)
  exact ⟨hR.size,hR.as_table⟩

private theorem numerator_rat {q : α → ℚ} (hq : Q c q) :
    Q c (fun a => ((q a).num : ℚ)) := by
  have h := (SignedParts.numerator hq).normalize (BN.literal c 1) (fun _ => by decide)
  refine h.congr fun a => ?_
  dsimp only
  rw [Rat.normalize_eq_mk' _ _ _ (by simp)]
  rfl

theorem DB.decode_fast (hm : N c m) (hS : DB c S)
    {q : ∀ a, Fin (globalRows (S a)).length → ℚ} (hq : ReadyVector c q) :
    DB c (fun a => decodeGlobal (S a) (q a)) := by
  have hT : DB c (fun a => (prepare (S a)).patterns) :=
    Fast.first (y := fun a => db (prepare (S a)).rows) (DB.prepare_fast hm hS)
  have hR := DB.rows_fast hm hS
  refine filter_fast hm hT hR (q := fun a i => (q a i).num) ?_
  exact assembleVector hR.size.fin _ fun _ hr _ hi => numerator_rat ((hq.pull hr).get hi)

theorem decodeGlobal_fast (hm : N c m)
    (h : Fast c (fun a => table (fun i => table (fun j => word ((S a).get i j)))))
    {q : ∀ a, Fin (globalRows (S a)).length → ℚ} (hq : ReadyVector c q) :
    N c (fun a => (decodeGlobal (S a) (q a)).length) ∧
    Fast c (fun a => table (fun i =>
      table (fun j => word ((decodeGlobal (S a) (q a)).get i j)))) := by
  have hT := DB.decode_fast hm (DB.of_table (S := S) h) hq
  exact ⟨hT.size,hT.as_table⟩

theorem globalReplies_fast {r d : α → ℕ} {B : ∀ a, Block (Fin (r a + 1)) (m a)}
    {x : ∀ a, Fin (r a) → ℚ} (hd : ∀ a, (B a).Bounded (d a)) (hm : N c m)
    (hn : N c d) (hf : FamilyAccess c (fun a => familyQ (B a) (x a))) (hS : DB c S) :
    ReadyVector c (fun a => globalReplies (B a) (S a) (castPoint (x a))) := by
  have hR := DB.rows_fast hm hS
  refine assembleVector hR.size.fin _ ?_
  intro β u t ht i hi
  exact moments_fast (B := fun z => B (t z)) (x := fun z => x (t z))
    (e := fun z => (globalRows (S (t z))).get (i z)) (fun _ => hd _)
    (hm.pull ht) (hn.pull ht) (hf.pull ht) ((hR.pull ht).get hi)

private theorem sum_pos {δ : Type} (L : List δ) (p : δ → Bool) :
    0 < (∑ i : Fin L.length, if p (L.get i) then (1 : ℚ) else 0) ↔ L.any p := by
  rw [List.any_eq_true]
  constructor
  · intro h
    by_contra hn
    have hz (i : Fin L.length) : ¬ p (L.get i) = true :=
      fun he => hn ⟨_,List.get_mem _ _,he⟩
    simp only [if_neg (hz _),Finset.sum_const_zero,lt_self_iff_false] at h
  · rintro ⟨x,hx,hp⟩
    obtain ⟨i,rfl⟩ := List.get_of_mem hx
    exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      ⟨i,Finset.mem_univ _,by rw [if_pos hp]; norm_num⟩

/-- Polynomial tape time for the decoder and a general acceptance predicate. -/
theorem testGlobal_fast (hm : N c m) (hS : DB c S)
    {q : ∀ a, Fin (globalRows (S a)).length → ℚ} (hq : ReadyVector c q)
    {p : ∀ a, Pattern (m a) → Bool}
    (hp : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ e : ∀ z, Pattern (m (r z)), Vec d e →
        Q d (fun z => if p (r z) (e z) then 1 else 0)) :
    Fast c (fun a => [testGlobal (S a) (p a) (q a)]) := by
  let T := fun a => decodeGlobal (S a) (q a)
  have hT : DB c T := DB.decode_fast hm hS hq
  have ht := Q.sum hT.size.fin (fun a i =>
      if p a ((T a).get i) then (1 : ℚ) else 0)
      fun r hr _ hi => hp r hr _ ((hT.pull hr).get hi)
  refine ((Q.const c 0).lt ht).congr fun a => ?_
  rw [List.cons.injEq]
  refine ⟨?_,rfl⟩
  rw [Bool.eq_iff_iff,decide_eq_true_eq,sum_pos]
  rfl

open scoped Classical in
/-- All queries are selected from the candidate set before the fiber
is inspected. For rational base points, access to the univariate
coefficients and the relation tags suffices to run the entire test. -/
theorem fiber_fast {r d : α → ℕ} {B : ∀ a, Block (Fin (r a + 1)) (m a)}
    {x : ∀ a, Fin (r a) → ℚ} (hd : ∀ a, (B a).Bounded (d a)) (hm : N c m)
    (hn : N c d) (hf : FamilyAccess c (fun a => familyQ (B a) (x a))) (hS : DB c S)
    (htags : ∀ {β : Type} {u : Ctx β} (t : β → α), Pull u c t →
      ∀ i : ∀ z, Fin (m (t z)), Key u i →
        Fast u (fun z => Block.tag (atomAt (B (t z)) (i z)).1))
    (hc : ∀ a t, t ∈ points (B a) (castPoint (x a)) →
      signs (B a) (castPoint (x a)) t ∈ S a) :
    Fast c (fun a => [decide (∃ t : ℝ, (B a).Holds
      (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t (castPoint (x a)))))]) := by
  have hq := globalReplies_fast hd hm hn hf hS
  refine (testGlobal_fast hm hS hq (p := fun a => accept (B a)) ?_).congr ?_
  · intro β u t ht e he
    refine Grid.accept_fast (hm.pull ht) ?_
    intro δ b w hw i hi
    exact ⟨htags _ (ht.trans hw) i hi,(he.pull hw).get hi⟩
  · intro a
    rw [List.cons.injEq]
    refine ⟨?_,rfl⟩
    rw [Bool.eq_iff_iff,decide_eq_true_eq,feasible_iff_global _ _ _ (hc a)]

end FairPCA.Machine.Uniform.Signs
