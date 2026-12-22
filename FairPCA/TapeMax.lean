import FairPCA.TapeRead

/-! Exact rational comparisons, variable powers and maxima. The maximum
is the mean of the entries that dominate every other entry. This formula
allows ties without needing any choice of index on the tape. -/
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

open Finset

theorem N.fixed (c : Ctx α) (n : ℕ) : N c (fun _ => n) := Fast.const _ _

theorem Q.negative {x : α → ℚ} (hx : Q c x) :
    Fast c (fun a => [decide (x a < 0)]) := by
  unfold Q Binary.rational at hx
  refine hx.head.congr fun a => ?_
  have he : (x a).num < 0 ↔ x a < 0 := by
    conv_rhs => rw [← Rat.num_div_den (x a)]
    rw [div_lt_iff₀ (by exact_mod_cast (x a).den_pos),zero_mul,Int.cast_lt_zero]
  simp [he]

theorem Q.lt {x y : α → ℚ} (hx : Q c x) (hy : Q c y) :
    Fast c (fun a => [decide (x a < y a)]) := by
  simpa only [sub_neg] using (hx.sub hy).negative

theorem Q.abs {x : α → ℚ} (hx : Q c x) : Q c (fun a => |x a|) := by
  refine (hx.negative.cond hx.neg hx).congr fun a => ?_
  by_cases h : x a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (le_of_not_gt h)]

theorem Q.powN {x : α → ℚ} {n : α → ℕ} (hx : Q c x) (hn : N c n) :
    Q c (fun a => x a ^ n a) := by
  simpa using Q.prod hn.fin (fun a _ => x a) (fun _ hr _ _ => hx.pull hr)

def topWeight {m : ℕ} (f : Fin (m+1) → ℚ) (i : Fin (m+1)) : ℚ :=
  ∏ j, if f i < f j then (0 : ℚ) else 1

theorem topWeight_eq {m : ℕ} (f : Fin (m+1) → ℚ) (i : Fin (m+1)) :
    topWeight f i = if f i = univ.sup' univ_nonempty f then 1 else 0 := by
  unfold topWeight
  split
  · next h =>
    apply prod_eq_one
    intro j hj
    exact if_neg (not_lt.mpr (h.symm ▸ le_sup' f hj))
  · next h =>
    obtain ⟨j,hj,e⟩ := exists_mem_eq_sup' univ_nonempty f
    exact prod_eq_zero hj (if_pos (e ▸ lt_of_le_of_ne (le_sup' f (mem_univ i)) h))

theorem topWeight_mean {m : ℕ} (f : Fin (m+1) → ℚ) :
    (∑ i, f i * topWeight f i) / (∑ i, topWeight f i) = univ.sup' univ_nonempty f := by
  have hp : 0 < ∑ i, topWeight f i := by
    obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' univ_nonempty f
    apply sum_pos' _ ⟨i,hi,by rw [topWeight_eq, if_pos e.symm]; norm_num⟩
    exact fun j _ => by rw [topWeight_eq]; split <;> norm_num
  rw [div_eq_iff hp.ne', Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [topWeight_eq]
  split
  · next h => rw [h]
  · simp

theorem Q.maxFin {m : α → ℕ} (hm : N c m) (f : ∀ a, Fin (m a+1) → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, Fin (m (r b)+1), Key d i → Q d (fun b => f (r b) (i b))) :
    Q c (fun a => univ.sup' univ_nonempty (f a)) := by
  have hw {β : Type} {d : Ctx β} (r : β → α) (hr : Pull d c r)
      (i : ∀ b, Fin (m (r b)+1)) (hi : Key d i) :
      Q d (fun b => topWeight (f (r b)) (i b)) := by
    refine Q.prod (hm.succ.pull hr).fin
      (fun b j => if f (r b) (i b) < f (r b) j then (0 : ℚ) else 1) ?_
    intro γ e s hs j hj
    have h := ((body r hr i hi).pull hs).lt (body _ (hr.trans hs) j hj)
    exact (h.cond (Q.const e 0) (Q.const e 1)).congr (fun b => by simp; split <;> rfl)
  have hn := Q.sum hm.succ.fin (fun a i => f a i * topWeight (f a) i)
    (fun r hr i hi => (body r hr i hi).mul (hw r hr i hi))
  have hd := Q.sum hm.succ.fin (fun a => topWeight (f a)) hw
  simpa only [topWeight_mean] using hn.div hd

end FairPCA.Machine.Uniform

