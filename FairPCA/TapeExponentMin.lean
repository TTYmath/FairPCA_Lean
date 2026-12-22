import FairPCA.TapeExponentTest

/-! # Polynomial-time bounded minimization

For a Boolean test on a unary interval, maximize the reversed index
among the successes. This finds the first success without maintaining
a growing history of the intermediate determinant computations.
-/

namespace FairPCA.Machine.Uniform
open Finset Perturb
open Complexity (Problem)

variable {α : Type} {c : Ctx α} {n l : α → ℕ} {k : ℕ} {p : α → Problem k}

theorem N.ofNatCast (hn : N c n) (h : ∀ a, l a ≤ n a)
    (hl : Q c (fun a => (l a : ℚ))) : N c l :=
  BN.unary_of_le (by simpa using (SignedParts.numerator hl).abs) hn h

theorem N.minimum (hn : N c n) (hl : ∀ a, l a ≤ n a)
    (f : α → ℕ → Bool) (hs : ∀ a, f a (l a))
    (hmin : ∀ a i, f a i → l a ≤ i)
    (hf : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : β → ℕ, N d i → Fast d (fun b => [f (r b) (i b)])) :
    N c l := by
  let score := fun a (i : Fin (n a+1)) => if f a i.val then ((n a-i.val : ℕ) : ℚ) else 0
  have hmax : Q c (fun a => univ.sup' univ_nonempty (score a)) := by
    refine Q.maxFin hn score ?_
    intro β d r hr i hi
    exact Q.select (b := fun b => f (r b) (i b).val) (hf r hr _ hi.val)
      ((hn.pull hr).sub hi.val).rat (Q.const d 0)
  have he (a : α) : univ.sup' univ_nonempty (score a) = ((n a - l a : ℕ) : ℚ) := by
    apply le_antisymm
    · refine sup'_le _ _ fun i _ => ?_
      unfold score
      split
      · rename_i h
        exact_mod_cast Nat.sub_le_sub_left (hmin _ _ h) (n a)
      · positivity
    · let i : Fin (n a+1) := ⟨l a,Nat.lt_succ_of_le (hl a)⟩
      simpa [score,i,hs] using le_sup' (score a) (mem_univ i)
  simp only [he] at hmax
  have hd := hn.ofNatCast (l := fun a => n a - l a) (fun _ => Nat.sub_le _ _) hmax
  simpa only [Nat.sub_sub_self (hl _)] using hn.sub hd

theorem Q.filterLog {x : α → ℚ} (hx : Q c x) (hn : N c n)
    (hb : ∀ a, rationalFilterLog (x a) ≤ n a) :
    N c (fun a => rationalFilterLog (x a)) := by
  have he (a : α) (j : ℕ) : rationalFilterLog (x a) ≤ j ↔ x a ≤ 2^j := by
    rw [rationalFilterLog, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
    simp
  refine hn.minimum hb (fun a i => decide (x a ≤ 2^i))
    (fun a => decide_eq_true ((he _ _).mp le_rfl))
    (fun a i h => (he _ _).mpr (of_decide_eq_true h)) ?_
  intro β d r hr i hi
  have h := ((Q.const d 2).powN hi).lt (hx.pull hr)
  refine (h.cond (Fast.const d [false]) (Fast.const d [true])).congr fun b => ?_
  by_cases hlt : (2 : ℚ)^i b < x (r b)
  · simp [hlt,not_le.mpr hlt]
  · simp [hlt,le_of_not_gt hlt]

private theorem first_le (f : ℕ → Bool) (a l i z : ℕ)
    (hz : (List.range' a l).find? f = some z) (ha : a ≤ i) (hi : f i) : z ≤ i := by
  induction l generalizing a with
  | zero => simp at hz
  | succ l ih =>
    rw [List.range'_succ,List.find?_cons] at hz
    split at hz
    · simpa [← Option.some.inj hz] using ha
    · rename_i h
      apply ih _ hz
      by_contra! hle
      have hi' : a = i := by omega
      simp [hi',hi] at h

def exponentPass (p : Problem k) (i : ℕ) : Bool :=
  if k+1 < p.size.n then
    goodExponent p.C p.B (Complexity.initial k p.size + i)
  else true

theorem exponent_first (p : Problem k) :
    let m := p.exponent - Complexity.initial k p.size
    exponentPass p m ∧ ∀ i, exponentPass p i → m ≤ i := by
  have hl := p.exponent_bounds.1
  dsimp only
  constructor
  · rw [exponentPass, Nat.add_sub_of_le hl]
    split
    · exact (chooseExponent_spec p.C p.B _).2.2 ‹_›
    · rfl
  · intro i hi
    rw [exponentPass] at hi
    rw [Problem.exponent, chooseExponent]
    split
    next hn =>
      rw [if_pos hn] at hi
      cases hf : (exponentList p.size.n k (Complexity.initial k p.size)).find?
          (goodExponent p.C p.B) with
      | none => simp
      | some z =>
        have hle := first_le _ _ _ _ _ hf (Nat.le_add_right _ i) hi
        simp only [Option.getD_some]
        omega
    next => simp

theorem ReadHeader.initial (h : ReadHeader c p) :
    N c (fun a => Complexity.initial k (p a).size) := by
  unfold Complexity.initial Complexity.weight Prices.full Prices.piece Prices.shift Prices.linear
  repeat' first | exact h.n | exact h.s | exact h.t | exact h.L | exact h.degree | apply N.fixed | apply N.add | apply N.mul | apply N.pow

/-- The exact first successful perturbation, with the original fallback for small dimensions. -/
theorem ReadHeader.exponent (h : ReadHeader c p) : N c (fun a => (p a).exponent) := by
  let l := fun a => (p a).exponent - Complexity.initial k (p a).size
  have hb (a : α) : l a ≤ (p a).size.n * (p a).size.n ^ (k+1) := by
    have hu := (p a).exponent_bounds.2
    unfold Complexity.maxExponent at hu
    unfold l
    omega
  have hl : N c l := by
    refine (h.n.mul (h.n.pow (k+1))).minimum hb (fun a => exponentPass (p a))
      (fun a => (exponent_first (p a)).1) (fun a => (exponent_first (p a)).2) ?_
    intro β d r hr i hi
    have ht := (N.fixed d (k+1)).lt (h.n.pull hr)
    have hg := (h.pull hr).good ((h.initial.pull hr).add hi)
    refine (ht.cond hg (Fast.const d [true])).congr fun b => ?_
    simp only [exponentPass,decide_eq_true_eq]
    split <;> rfl
  refine (h.initial.add hl).congr fun a => ?_
  simp only [l,Nat.add_sub_of_le (p a).exponent_bounds.1]

end FairPCA.Machine.Uniform
