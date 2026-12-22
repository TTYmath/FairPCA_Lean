import FairPCA.SignStage
import FairPCA.SampleGridPad

/-!
# Polynomial-time adaptive sign determination on binary tapes

The tape holds the surviving sign vectors and their compressed query rows.
Both lists have at most as many members as there are sample points. The
samples and their sign vectors occur only in the proof of the bound. At
each iteration the oracle receives a full-length vector of exponents.
-/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries

variable {α γ : Type} {c : Ctx α} {m : α → ℕ}

def partialResult {n : ℕ} (o : Pattern n → ℤ) (j : ℕ) :=
  compute j (fun e => o (pad j e))

theorem partial_step {n j : ℕ} (o : Pattern n → ℤ) (h : j < n) :
    partialResult o (j+1) = stage (expand (partialResult o j).patterns)
      (expand (partialResult o j).rows) (fun e => o (pad (j+1) e)) := by
  unfold partialResult
  rw [compute]
  simp only [pad_step h]

theorem partial_end {n : ℕ} (o : Pattern n → ℤ) :
    partialResult o n = compute n o := by simp [partialResult,pad_self]

theorem suffix_oracle {n : ℕ} (X : Finset γ) (σ : γ → Pattern n) (o : Pattern n → ℤ)
    (ho : ∀ e, (o e : ℚ) = moment X σ e) (j : ℕ) (hj : j ≤ n) :
    ∃ τ : γ → Pattern j, ∀ e, (o (pad j e) : ℚ) = moment X τ e := by
  rcases hj.eq_or_lt with rfl|h
  · exact ⟨σ,fun e => by rw [pad_self,ho]⟩
  · obtain ⟨τ,ht⟩ := suffix_oracle X σ o ho (j+1) h
    exact ⟨fun x => drop (τ x), fun e => by rw [← pad_step h e,ht,moment_drop]⟩
termination_by n-j

theorem partial_bound {n : ℕ} (X : Finset γ) (σ : γ → Pattern n) (o : Pattern n → ℤ)
    (ho : ∀ e, (o e : ℚ) = moment X σ e) (j : ℕ) (hj : j ≤ n) :
    (state (partialResult o j)).length ≤ 2*cap n X.card+1+cap n X.card := by
  obtain ⟨τ,ht⟩ := suffix_oracle X σ o ho j hj
  have hv : Valid X τ (partialResult o j) := compute_correct X τ _ ht
  rw [state,pair_length]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (db_bound hj hv.size)) (le_refl 1))
    (db_bound hj (hv.small.trans hv.size))

theorem Oracle.padded {o : ∀ a, Pattern (m a) → ℤ} (ho : Oracle c o) (hm : N c m)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r)
    {j : β → ℕ} (hj : N d j) (hle : ∀ a, j a ≤ m (r a)) :
    Oracle d (fun a e => o (r a) (pad (j a) e)) := by
  intro δ u s hs e he
  exact ho _ (hr.trans hs) _ (pad_fast (hm.pull (hr.trans hs))
    (hj.pull hs) (fun z => hle (s z)) he)

theorem state_fast (hm : N c m) (X : α → Finset γ)
    (σ : ∀ a, γ → Pattern (m a)) (o : ∀ a, Pattern (m a) → ℤ)
    (hq : ∀ a e, (o a e : ℚ) = moment (X a) (σ a) e)
    (hX : Poly c (fun a => (X a).card)) (ho : Oracle c o) :
    Fast c (fun a => state (compute (m a) (o a))) := by
  have hc := cap_poly hm.poly hX
  let F := fun a j => state (partialResult (o a) j)
  have h : Fast c (fun a => F a (m a)) := by
    refine Fast.loopKeep F hm ?_ ?_
      ((((Poly.const c 2).mul hc).add (Poly.const c 1)).add hc)
      (fun a j hj => partial_bound _ _ _ (hq a) j hj)
    · have hb : DB c (fun _ => [(Fin.elim0 : Pattern 0)]) := Fast.const _ _
      have hp : Pull c c id := ⟨Fast.input _,fun _ => rfl⟩
      exact stage_fast (o := fun a e => o a (pad 0 e)) (N.fixed c 0) hb hb (ho.padded hm hp (N.fixed c 0) (fun _ => Nat.zero_le _))
    · intro β d r hr j hj hl hs
      let p := fun z => partialResult (o (r z)) (j z)
      have h₁ : DB d (fun z => (p z).patterns) := Fast.first
        (y := fun z => db (p z).rows) hs
      have h₂ : DB d (fun z => (p z).rows) := Fast.second
        (x := fun z => db (p z).patterns) hs
      refine (stage_fast (o := fun z e => o (r z) (pad (j z+1) e)) hj.succ (DB.expand hj h₁) (DB.expand hj h₂)
        (ho.padded hm hr hj.succ hl)).congr ?_
      intro z
      simp only [F, partial_step _ (hl z)]
      rfl
  simpa only [F,partial_end] using h

theorem compute_fast (hm : N c m) (X : α → Finset γ)
    (σ : ∀ a, γ → Pattern (m a)) (o : ∀ a, Pattern (m a) → ℤ)
    (hq : ∀ a e, (o a e : ℚ) = moment (X a) (σ a) e)
    (hX : Poly c (fun a => (X a).card))
    (ho : ∀ {β : Type} {b : Ctx β} (r : β → α), Pull b c r →
      ∀ e : ∀ z, Pattern (m (r z)), Fast b (fun z => table (fun i => word (e z i))) →
        Q b (fun z => (o (r z) (e z) : ℚ))) :
    N c (fun a => (compute (m a) (o a)).patterns.length) ∧
    Fast c (fun a => table (fun i =>
      table (fun j => word ((compute (m a) (o a)).patterns.get i j)))) := by
  let S := fun a => (compute (m a) (o a)).patterns
  have hs : DB c S := Fast.first (y := fun a => db (compute (m a) (o a)).rows)
    (state_fast hm X σ o hq hX ho)
  refine ⟨hs.size, Fast.tabulate hs.size.fin (fun a i => vec ((S a).get i)) ?_⟩
  exact fun _ hr _ hi => (hs.pull hr).get hi

end FairPCA.Machine.Uniform.Signs
