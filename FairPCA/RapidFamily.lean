import FairPCA.Rapid

/-! Uniform bounds under indexed evaluation. Keep the instance size
unchanged when supplying the extra index, so the degree exponent of
the body bounds all entries at once. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
variable {α : Type} {c : Ctx α} {r : ℕ} {n : α → ℕ} {ι : α → Type} [∀ a, Code (ι a)]

private def indexCtx (hi : Enum c ι) : Ctx (Σ a, ι a) where
  input p := pair (c.input p.1) (word p.2)
  size p := c.size p.1
  two p := c.two _
  bound := by
    have h : Poly c (fun a => (c.input a).length) := c.bound
    obtain ⟨k,hk⟩ := ((((Poly.const c 2).mul h).add (Poly.const c 1)).add hi.length)
    refine ⟨k,fun p => le_trans ?_ (hk p.1)⟩
    rw [pair_length]
    exact Nat.add_le_add_left (member_length (List.mem_map.mpr ⟨p.2,Code.mem _,rfl⟩)) _

theorem Rapid.uniform (hi : Enum c ι) (f : ∀ a, ι a → Projection.Poly r)
    (body : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, ι (s b), Key u i → Rapid u (fun b => f (s b) (i b))) :
    ∃ k : ℕ, ∀ a i, (f a i).totalDegree ≤ (c.size a)^k := by
  let d := indexCtx hi
  have hx : Fast d (fun p => Tape.pair (c.input p.1) (word p.2)) := Fast.input d
  have hp : Pull d c Sigma.fst := ⟨hx.first,fun _ => rfl⟩
  obtain ⟨k,hk⟩ := (body _ hp Sigma.snd hx.second).degree
  exact ⟨k,fun a i => hk ⟨a,i⟩⟩

namespace Rapid
variable {f g : α → Projection.Poly r}

theorem sum (hn : N c n) (f : ∀ a, Fin (n a) → Projection.Poly r)
    (body : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, Fin (n (s b)), Key u i → Rapid u (fun b => f (s b) (i b))) :
    Rapid c (fun a => ∑ i, f a i) := by
  obtain ⟨k,hk⟩ := uniform hn.fin f body
  refine ⟨⟨k,fun a => MvPolynomial.totalDegree_finsetSum_le (fun i _ => hk a i)⟩,?_⟩
  intro β u s hs x hx
  simp only [map_sum]
  refine Q.sum (hn.pull hs).fin _ ?_
  intro γ w t ht i hi
  exact (body _ (hs.trans ht) _ hi).atPoint (x := fun z => x (t z)) (fun j => (hx j).pull ht)

theorem prod (hn : N c n) (f : ∀ a, Fin (n a) → Projection.Poly r)
    (body : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, Fin (n (s b)), Key u i → Rapid u (fun b => f (s b) (i b))) :
    Rapid c (fun a => ∏ i, f a i) := by
  obtain ⟨k,hk⟩ := uniform hn.fin f body
  refine ⟨(hn.poly.mul ((Poly.size c).pow k)).mono ?_,?_⟩
  · intro a
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hk a i)
  intro β u s hs x hx
  simp only [map_prod]
  refine Q.prod (hn.pull hs).fin _ ?_
  intro γ w t ht i hi
  exact (body _ (hs.trans ht) _ hi).atPoint (x := fun z => x (t z)) (fun j => (hx j).pull ht)

theorem cond {p : α → Bool} (hp : Fast c (fun a => [p a])) (hf : Rapid c f) (hg : Rapid c g) :
    Rapid c (fun a => if p a then f a else g a) := by
  refine ⟨(hf.degree.add hg.degree).mono ?_,?_⟩
  · intro a
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  intro β u s hs x hx
  refine ((hp.pull hs).cond (hf.eval _ hs x hx) (hg.eval _ hs x hx)).congr ?_
  intro a; dsimp only; split <;> rfl

theorem natCast (hn : N c n) : Rapid c (fun a => (n a : Projection.Poly r)) :=
  (rat hn.rat).congr (by intro a; simp)

end Rapid
end FairPCA.Machine.Uniform
