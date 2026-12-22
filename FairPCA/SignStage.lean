import FairPCA.SignGram

/-!
A right-to-left scan suffices for each greedy basis selection and for
support filtering. Only the retained sublist is saved between rounds.
-/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries
variable {α : Type} {c : Ctx α} {m : α → ℕ}
variable {S L : ∀ a, List (Pattern (m a))}

theorem select_fast (hm : N c m) (hL : DB c L)
    (F : ∀ a, List (Pattern (m a)) → List (Pattern (m a)))
    (keep : ∀ a, Pattern (m a) → List (Pattern (m a)) → Bool)
    (nil : ∀ a, F a [] = [])
    (cons : ∀ a x l, F a (x::l) =
      if keep a x (F a l) then x::F a l else F a l)
    (le : ∀ a l, (F a l).length ≤ l.length)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ (x : ∀ z, Pattern (m (r z))) (l : ∀ z, List (Pattern (m (r z)))),
      Vec d x → DB d l → Fast d (fun z => [keep (r z) (x z) (l z)])) :
    DB c (fun a => F a (L a)) := by
  let tail := fun a i => (L a).drop ((L a).length-i)
  let A := fun a i => db (F a (tail a i))
  have hr : Fast c (fun a => A a (L a).length) := by
    refine Fast.loopKeep A hL.size ?_ ?_ (cap_poly hm.poly hL.size.poly) ?_
    · refine (Fast.const c []).congr ?_
      intro a
      simp [A,tail,nil,db]
    · intro β d r hr i hi hl h
      let j : ∀ z, Fin (L (r z)).length :=
        fun z => ⟨(L (r z)).length - (i z + 1), by have := hl z; omega⟩
      have hj : Key d j := ((hL.size.pull hr).sub hi.succ)
      let x := fun z => (L (r z)).get (j z)
      let l := fun z => F (r z) (tail (r z) (i z))
      have hx : Vec d x := (hL.pull hr).get hj
      have h₀ : DB d l := h
      refine ((body r hr x l hx h₀).cond (h₀.cons hx) h₀).congr ?_
      intro z
      have he : tail (r z) (i z + 1) = x z :: tail (r z) (i z) := by
        have hj' := List.drop_eq_getElem_cons (j z).isLt
        have ha : (j z).val + 1 = (L (r z)).length - i z := by
          dsimp only [j]
          have := hl z
          omega
        rw [ha] at hj'
        exact hj'
      dsimp only [A]
      rw [he,cons]
      split <;> rfl
    · intro a i _
      exact db_bound le_rfl ((le _ _).trans (List.drop_sublist _ _).length_le)
  exact hr.congr fun a => by simp [A,tail]

theorem basis_fast (hm : N c m) (hS : DB c S) (hL : DB c L) :
    DB c (fun a => basisRows (S a) (L a)) := by
  refine select_fast hm hL (fun a => basisRows (S a))
    (fun a x l => independent (fun i => values (S a) ((x::l).get i)))
    (fun _ => rfl) (fun _ _ _ => rfl) (fun a l => (chooseRows_sublist (values (S a)) l).length_le) ?_
  intro β d r hr x l hx hl
  exact test_fast (hm.pull hr) (hS.pull hr) (hl.cons hx)

theorem filter_fast (hm : N c m) (hS : DB c S) (hL : DB c L)
    {q : ∀ a, Fin (L a).length → ℤ} (hq : ReadyVector c (fun a i => (q a i : ℚ))) :
    DB c (fun a => readSupport (S a) (L a).get (q a)) := by
  let test := fun a => occurs (S a) (L a).get (q a)
  refine select_fast hm hS (fun a => List.filter (test a)) (fun a x _ => test a x)
    (fun _ => rfl) (fun _ _ _ => List.filter_cons) (fun _ _ => List.length_filter_le ..) ?_
  intro β d r hr x l hx hl
  exact occurs_fast (hm.pull hr) (hS.pull hr) (hL.pull hr)
    (q := fun z => q (r z)) (hq.pull hr) hx

def state {m : ℕ} (p : Frontier m) : W := pair (db p.patterns) (db p.rows)

def Oracle (c : Ctx α) (o : ∀ a, Pattern (m a) → ℤ) : Prop :=
  ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ e : ∀ z, Pattern (m (r z)), Vec d e → Q d (fun z => (o (r z) (e z) : ℚ))

theorem stage_fast (hm : N c m) (hS : DB c S) (hL : DB c L)
    {o : ∀ a, Pattern (m a) → ℤ} (ho : Oracle c o) :
    Fast c (fun a => state (stage (S a) (L a) (o a))) := by
  let B := fun a => basisRows (S a) (L a)
  let q := fun a (i : Fin (B a).length) => o a ((B a).get i)
  have hB : DB c B := basis_fast hm hS hL
  have hq : ReadyVector c (fun a i => (q a i : ℚ)) := by
    refine assembleVector hB.size.fin _ ?_
    exact fun r hr _ hi => ho r hr _ ((hB.pull hr).get hi)
  have hT := filter_fast hm hS hB (q := q) hq
  simp only [stage_eq]
  exact hT.pair (basis_fast hm hT hB)

end FairPCA.Machine.Uniform.Signs
