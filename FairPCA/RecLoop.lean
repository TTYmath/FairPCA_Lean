import FairPCA.SignLoop

/-! # Iterating an output relation on binary tapes

The state need not have a canonical representation. Compile a single step
on the context of *all* valid states. Its selected output is then used at
every stage. A polynomial envelope for all valid states controls the loop.
-/
namespace FairPCA.Machine.Uniform
open Tape
variable {α : Type} {c : Ctx α}

theorem Fast.loopRelation (R : α → ℕ → W → Prop) {n b : α → ℕ} (hn : N c n)
    (init : ∃ f, Fast c f ∧ ∀ a, R a 0 (f a))
    (step : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : β → ℕ, N d i → (∀ z, i z < n (r z)) →
        ∀ w, Fast d w → (∀ z, R (r z) (i z) (w z)) →
        ∃ u, Fast d u ∧ ∀ z, R (r z) (i z + 1) (u z))
    (hb : Poly c b) (length : ∀ a i, i ≤ n a → ∀ w, R a i w → w.length ≤ b a) :
    ∃ u, Fast c u ∧ ∀ a, R a (n a) (u a) := by
  let J := {p : α × ℕ × W // p.2.1 < n p.1 ∧ R p.1 p.2.1 p.2.2}
  let r : J → α := fun z => z.val.1
  let i : J → ℕ := fun z => z.val.2.1
  let w : J → W := fun z => z.val.2.2
  let G := fun a j u => Tape.pair (c.input a) (Tape.pair (Binary.unary j) u)
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  have hG : Poly c (fun a => 2*(c.input a).length+1+(2*(n a+1)+1+b a)) :=
    ((h₂.mul c.bound).add h₁).add (((h₂.mul (hn.poly.add h₁)).add h₁).add hb)
  let d : Ctx J := {
    input := fun z => G (r z) (i z) (w z)
    size := fun z => c.size (r z)
    two := fun z => c.two _
    bound := by
      obtain ⟨k,hk⟩ := hG
      refine ⟨k,fun z => le_trans ?_ (hk (r z))⟩
      have hi : i z < n (r z) := z.property.1
      have := length (r z) (i z) hi.le (w z) z.property.2
      simp only [G,pair_length,Binary.unary,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil]
      omega }
  have hx : Fast d (fun z => Tape.pair (c.input (r z))
      (Tape.pair (Binary.unary (i z)) (w z))) := Fast.input d
  obtain ⟨out,hout,ok⟩ := step r (d := d) ⟨hx.first,fun _ => rfl⟩ i hx.second.first
    (fun z => z.property.1) w hx.second.second (fun z => z.property.2)
  obtain ⟨f,hf,h0⟩ := init
  let seq (a : α) : ∀ j, j ≤ n a → {v // R a j v} :=
    Nat.rec (motive := fun j => j ≤ n a → {v // R a j v})
      (fun _ => ⟨f a,h0 a⟩)
      (fun j prev hj =>
        let t := prev (Nat.le_of_succ_le hj)
        let x : J := ⟨(a,j,t.val),hj,t.property⟩
        ⟨out x,ok x⟩)
  let F (a : α) (j : ℕ) := if h : j ≤ n a then (seq a j h).val else []
  have he (a j) (hj : j ≤ n a) : F a j = (seq a j hj).val := dif_pos hj
  have hv (a j) (hj : j ≤ n a) : R a j (F a j) :=
    (he a j hj).symm ▸ (seq a j hj).property
  refine ⟨fun a => F a (n a),?_,fun a => hv a _ le_rfl⟩
  refine Fast.loopKeep F hn (hf.congr fun a => (he a 0 (Nat.zero_le _)).symm)
    ?_ hb (fun a j hj => length a j hj _ (hv a j hj))
  intro β u s hs j hj hl hw
  let t (z : β) : J := ⟨(s z,j z,F (s z) (j z)),hl z,hv _ _ (hl z).le⟩
  have ht : Pull u d t := ⟨hs.1.pair (hj.pair hw),hs.2⟩
  refine (hout.pull ht).congr fun z => ?_
  rw [he _ _ (hl z)]
  exact congrArg out (Subtype.ext (Prod.ext rfl (Prod.ext rfl (he _ _ (hl z).le))))

end FairPCA.Machine.Uniform
