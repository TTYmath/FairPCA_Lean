import FairPCA.Driver
import FairPCA.Search

/-! # Dyadic coordinates along every branch of the search

We bound the *actual* thresholds, not just the depth of the binary tree.
Both the entry grid and the scaled objective grid share denominators. -/
namespace FairPCA
namespace Plan
variable {I O U : Type} {m l : ℕ}

def Safe (Q : I → Prop) (P : O → Prop) : {m : ℕ} → Plan I O m → Prop
  | _, .done x => P x
  | _, .ask i f => Q i ∧ ∀ b, Safe Q P (f b)

theorem Safe.next {p : Plan I O m} {f : O → Plan I U l}
    {Q : I → Prop} {P : O → Prop} {R : U → Prop}
    (hp : Safe Q P p) (hf : ∀ x, P x → Safe Q R (f x)) :
    Safe Q R (Plan.next p f) := by
  induction p with
  | done x => exact hf x hp
  | ask i k ih => exact ⟨hp.1,fun b => ih b (hp.2 b)⟩

theorem Safe.run {p : Plan I O m} {Q : I → Prop} {P : O → Prop}
    (hp : Safe Q P p) (test : I → Bool) : P (Plan.run test p) := by
  induction p with
  | done x => exact hp
  | ask i k ih => exact ih (test i) (hp.2 _)

theorem Safe.question {p : Plan I O m} {Q : I → Prop} {P : O → Prop}
    (hp : Safe Q P p) {bs : List Bool} {i : I} (hq : Plan.question p bs = some i) :
    bs.length < m ∧ Q i := by
  induction p generalizing bs with
  | done x => cases hq
  | ask j k ih =>
    cases bs with
    | nil => cases hq; exact ⟨Nat.zero_lt_succ _,hp.1⟩
    | cons b bs =>
      obtain ⟨hl,h⟩ := ih b (hp.2 b) (bs := bs) hq
      exact ⟨Nat.succ_lt_succ hl,h⟩
end Plan

namespace Bisection
variable {n m l v : ℕ} {R a b : ℚ}

def GridVal (R : ℚ) (m : ℕ) (a : ℚ) : Prop :=
  ∃ z : ℤ, z.natAbs ≤ 2^(m+1) ∧ (2:ℚ)^m * a = z * R

theorem GridVal.mid (ha : GridVal R m a) (hb : GridVal R m b) :
    GridVal R (m+1) ((a+b)/2) := by
  obtain ⟨u,hu,heu⟩ := ha
  obtain ⟨w,hw,hew⟩ := hb
  refine ⟨u+w,(Int.natAbs_add_le _ _).trans ?_,?_⟩
  · rw [pow_succ _ (m+1),mul_two]
    exact Nat.add_le_add hu hw
  · push_cast
    rw [pow_succ]
    linear_combination heu + hew

theorem GridVal.mono (ha : GridVal R m a) (hm : m ≤ l) : GridVal R l a := by
  induction hm with
  | refl => exact ha
  | step _ h => simpa only [add_halves,add_div] using h.mid h

theorem GridVal.max (ha : GridVal R m a) (hb : GridVal R m b) :
    GridVal R m (max a b) := by
  rcases max_choice a b with h | h <;> rwa [h]

theorem bisect_grid {I : Type} (test : ℚ → I) (Q : I → Prop)
    (ht : ∀ x, GridVal R l x → Q (test x)) (s : ℕ) (w : ℚ)
    (hv : v+s ≤ l) (ha : GridVal R v a) (hb : GridVal R v (a+w)) :
    Plan.Safe Q (GridVal R l) (bisect test s a w) := by
  induction s generalizing v a w with
  | zero => exact ha.mono hv
  | succ s ih =>
    have hm : GridVal R (v+1) (a+w/2) := by
      rw [show a+w/2 = (a+(a+w))/2 by ring]; exact ha.mid hb
    rw [bisect,Plan.Safe]
    refine ⟨ht _ (hm.mono (by omega)),?_⟩
    rintro (_|_)
    · exact ih _ (by omega) (ha.mono (Nat.le_succ _)) hm
    · apply ih _ (by omega : (v+1)+s ≤ l) hm
      rw [show a+w/2+w/2 = a+w by ring]
      exact hb.mono (Nat.le_succ _)

def small (R : ℚ) (m l : ℕ) (S : Thresholds n) : Prop :=
  GridVal R m (S none) ∧ ∀ i j, GridVal 1 l (S (some (i,j)))

theorem small.raise {S : Thresholds n} (hs : small R m l S) (ij : Fin n × Fin n)
    (hq : GridVal 1 l a) : small R m l (raiseAt S (some ij) a) := by
  refine ⟨by simpa [raiseAt] using hs.1,?_⟩
  intro i j
  by_cases h : (i,j) = ij
  · subst ij; simpa [raiseAt] using (hs.2 i j).max hq
  · simpa [raiseAt,h] using hs.2 i j

theorem minusTwo : GridVal 1 0 (-2) := ⟨-2, by decide, by norm_num⟩

theorem scan_grid (z : List (Fin n × Fin n)) {S : Thresholds n} (hs : small R m l S) :
    Plan.Safe (small R m l) (small R m l) (scan (z.map (entryStep l)) S) := by
  induction z generalizing S with
  | nil => exact hs
  | cons ij z ih =>
    have ht := bisect_grid (raiseAt S (some ij)) (small R m l)
      (fun _ h => hs.raise ij h) l 4 (by simp) minusTwo ⟨2, by decide, by norm_num⟩
    exact ht.next (f := fun q => scan (z.map (entryStep l)) (raiseAt S (some ij) q))
      (fun _ h => ih (hs.raise ij h))

theorem search_grid (n : ℕ) (R : ℚ) (m l : ℕ) :
    Plan.Safe (small R m l) (small R m l) (search n R m l) := by
  have hinit (a : ℚ) (ha : GridVal R m a) : small R m l (init n a) :=
    ⟨ha,fun _ _ => minusTwo.mono (Nat.zero_le _)⟩
  have ht := bisect_grid (R := R) (v := 0) (init n) (small R m l) hinit m (2*R)
    (a := -R) (by simp) ⟨-1,by decide,by simp⟩ ⟨1,by decide,by push_cast; ring⟩
  exact ht.next (f := fun a => scan (entries n l) (init n a))
    (fun a h => scan_grid _ (hinit a h))

theorem integer_matrix (test : Thresholds n → Bool) (R : ℚ) (m l : ℕ) :
    ∃ T : Sq ℤ n, (∀ i j, (T i j).natAbs ≤ 2^(l+1)) ∧
      ∀ i j, (T i j : ℝ) = (2:ℝ)^l * toReal (approximate test R m l) i j := by
  have h := ((search_grid n R m l).run test).2
  choose z hz he using h
  refine ⟨Matrix.of z,hz,?_⟩
  intro i j
  have hu := he i j
  rw [mul_one] at hu
  change (z i j : ℝ) = (2:ℝ)^l * ((Plan.run test (search n R m l) (some (i,j)) : ℚ) : ℝ)
  exact_mod_cast hu.symm

end Bisection
end FairPCA
