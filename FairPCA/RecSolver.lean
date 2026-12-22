import FairPCA.RecEnumerate
import FairPCA.RecReads
import FairPCA.Machine.UniformLength

/-! # Turning sign enumeration into a single grid solver

The dimension bound R is fixed when compiling the machine. Its input
includes the actual dimension, which may be any integer from 0 to R.
Each branch enumerates sign vectors and tests the original comparison tags.
-/

noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Tape Projection Systems SignQueries Sample
open scoped Classical
variable {α : Type} {c : Ctx α} {r R : ℕ} {m d n : α → ℕ}

private theorem accepted {m : ℕ} {L : List (Pattern m)} {B : Family r m}
    (h : Exact B L) :
    0 < (∑ i : Fin L.length, if accept B (L.get i) then (1 : ℚ) else 0) ↔ B.sat := by
  have ht (x : Fin r → ℝ) : accept B (signAt B x) = true ↔
      B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) := by
    simp only [accept,decide_eq_true_eq,signAt,lifted,MvPolynomial.eval_map,acceptSign_iff,
      holds_iff_index]
    rfl
  constructor
  · intro hp
    by_contra hn
    have hz (i : Fin L.length) : ¬ accept B (L.get i) = true := by
      obtain ⟨x,hx⟩ := (h _).mp (List.get_mem L i)
      rw [← hx,ht]
      exact fun e => hn ⟨x,e⟩
    simp only [if_neg (hz _),Finset.sum_const_zero,lt_self_iff_false] at hp
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := List.get_of_mem ((h (signAt B x)).mpr ⟨x,rfl⟩)
    exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
      ⟨i,Finset.mem_univ _,by rw [hi,if_pos ((ht x).mpr hx)]; norm_num⟩

theorem Enumerate.sat (hen : Enumerate r) {B : ∀ a, Family r (m a)}
    (hc : N c c.size) (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (hB : Access c B)
    (tags : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ z, Fin (m (s z)), Key u i →
        Fast u (fun z => Block.tag (atomAt (B (s z)) (i z)).1)) :
    Fast c (fun a => [decide (B a).sat]) := by
  obtain ⟨L,hL,hl⟩ := hen hc hm hd hb hB
  have hs := Q.sum hL.size.fin (fun a i =>
      if accept (B a) ((L a).get i) then (1 : ℚ) else 0) (by
    intro β u s ht i hi
    have hv := (hL.pull ht).get hi
    refine Grid.accept_fast (hm.pull ht) ?_
    intro γ v t hu j hj
    exact ⟨tags _ (ht.trans hu) j hj,(hv.pull hu).get hj⟩)
  refine ((Q.const c 0).lt hs).congr fun a => ?_
  rw [List.cons.injEq]
  refine ⟨?_,rfl⟩
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,accepted (hl a).1]

private theorem dispatch_at (h : Reads R) (hen : ∀ r, Enumerate r)
    {B : ∀ a, Family (n a) (m a)} {hr : ∀ a, n a ≤ R} (hc : N c c.size)
    (hb : ∀ a, (B a).Bounded (d a)) (hi : Fast c (fun a => Grid.input (hr a) (d a) (B a)))
    (he : ∀ a, n a = r) (hle : r ≤ R) :
    Fast c (fun a => [decide (B a).sat]) := by
  have eqn : n = fun _ => r := funext he
  subst n
  obtain ⟨hm,hd,_⟩ := Grid.inputParts (hr := hle) hi
  exact Enumerate.sat (hen r) hc hm hd hb (h hle hm hd hb hi)
    (fun _ hs _ hj => readTag (hr := hle) (hi.pull hs) hj)

private theorem dispatch (h : Reads R) (hen : ∀ r, Enumerate r) (k : ℕ) (hk : k ≤ R)
    {B : ∀ a, Family (n a) (m a)} {hr : ∀ a, n a ≤ R} (hc : N c c.size)
    (hb : ∀ a, (B a).Bounded (d a)) (hi : Fast c (fun a => Grid.input (hr a) (d a) (B a)))
    (hle : ∀ a, n a ≤ k) :
    Fast c (fun a => [decide (B a).sat]) := by
  induction k generalizing α with
  | zero => exact dispatch_at h hen hc hb hi (fun a => Nat.eq_zero_of_le_zero (hle a)) hk
  | succ k ih =>
    have hn : N c n := (splitUnary (n := n) hi).1
    have he := hn.eq (N.fixed c (k+1))
    have hs : Fast c (fun a => if decide (n a = k+1) then [decide (B a).sat]
        else [decide (B a).sat]) := by
      apply he.cases
      · have hp := Pull.restrict c (fun a => decide (n a = k+1) = true)
        exact dispatch_at h hen (hc.pull hp) (fun z => hb z.val) (hi.pull hp)
          (fun z => of_decide_eq_true z.property) hk
      · have hp := Pull.restrict c (fun a => decide (n a = k+1) = false)
        refine ih (Nat.le_of_succ_le hk) (hc.pull hp) (fun z => hb z.val) (hi.pull hp) ?_
        intro z
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hle z.val) (of_decide_eq_false z.property))
    simpa only [ite_self] using hs

theorem solver (R : ℕ) (h : Reads R) (hen : ∀ r, Enumerate r) :
    Nonempty (Grid.Solver R) := by
  let J := Σ r : ℕ, Σ m : ℕ, Σ d : ℕ, {B : Family r m // r ≤ R ∧ B.Bounded d}
  let B : ∀ a : J, Family a.1 a.2.1 := fun a => a.2.2.2.val
  let hr : ∀ a : J, a.1 ≤ R := fun a => a.2.2.2.property.1
  let c := Words.context (fun a : J => Grid.input (hr a) a.2.2.1 (B a))
  have hc : N c c.size := (Fast.input c).count.succ.succ
  obtain ⟨M,k,hk⟩ := dispatch h hen R le_rfl (B := B) (hr := hr) (α := J) (c := c)
    (n := fun a : J => a.1) (m := fun a : J => a.2.1) (d := fun a : J => a.2.2.1)
    hc (fun a => a.2.2.2.property.2) (Fast.input c) hr
  exact ⟨⟨M,k,fun {_ _ _} h B hd => hk ⟨_,_,_,⟨B,h,hd⟩⟩⟩⟩

end FairPCA.Machine.Uniform.RecSigns
