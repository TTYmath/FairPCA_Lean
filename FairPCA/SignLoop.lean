import FairPCA.TapeNat

/-! Bounded iteration with continued access to the original input. -/
namespace FairPCA.Machine.Uniform
open Tape
variable {α : Type} {c : Ctx α}

theorem Fast.loopKeep (F : α → ℕ → W) {n b : α → ℕ} (hn : N c n)
    (init : Fast c (fun a => F a 0))
    (step : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : β → ℕ, N d i → (∀ z, i z < n (r z)) →
        Fast d (fun z => F (r z) (i z)) → Fast d (fun z => F (r z) (i z + 1)))
    (hb : Poly c b) (length : ∀ a i, i ≤ n a → (F a i).length ≤ b a) :
    Fast c (fun a => F a (n a)) := by
  let G := fun a i => Tape.pair (c.input a) (Tape.pair (Binary.unary i) (F a i))
  let J := {p : α × ℕ // p.2 < n p.1}
  let r : J → α := fun z => z.val.1
  let i : J → ℕ := fun z => z.val.2
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  have hG : Poly c (fun a => 2*(c.input a).length+1+(2*(n a+1)+1+b a)) :=
    ((h₂.mul c.bound).add h₁).add (((h₂.mul (hn.poly.add h₁)).add h₁).add hb)
  let d : Ctx J := {
    input := fun z => G (r z) (i z)
    size := fun z => c.size (r z)
    two := fun z => c.two _
    bound := by
      obtain ⟨k,hk⟩ := hG
      refine ⟨k,fun z => le_trans ?_ (hk (r z))⟩
      have hi : i z < n (r z) := z.property
      have := length (r z) (i z) hi.le
      simp only [G,pair_length,Binary.unary,List.length_append,List.length_replicate,
        List.length_cons,List.length_nil]
      omega }
  have hx : Fast d (fun z => Tape.pair (c.input (r z))
      (Tape.pair (Binary.unary (i z)) (F (r z) (i z)))) := Fast.input d
  have hi : N d i := hx.second.first
  have hy := step r (d := d) ⟨hx.first,fun _ => rfl⟩ i hi (fun z => z.property) hx.second.second
  have hz : Fast d (fun z => G (r z) (i z + 1)) := hx.first.pair (hi.succ.pair hy)
  obtain ⟨M,k,hk⟩ := hz
  have hl := hn.poly
  have ht := (Poly.size c).pow k
  have hp := (((hl.mul ((h₂.mul ht).add h₂)).add h₁).add (h₂.mul hl)).add (Poly.const c 3)
  have hinit : Fast c (fun a => G a 0) := (Fast.input c).pair ((N.fixed c 0).pair init)
  have h : Fast c (fun a => G a (n a)) := by
    refine (hn.pair hinit).thenRun (M := loopMachine M) hp fun a => ?_
    apply loop_runs (A := M) (G a) (n a) (c.size a ^ k)
    exact fun j hj => hk ⟨(a,j),hj⟩
  unfold G at h
  exact h.second.second

end FairPCA.Machine.Uniform
