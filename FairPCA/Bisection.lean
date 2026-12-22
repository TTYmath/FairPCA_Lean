import FairPCA.Basic

/-! # Adaptive finite queries with a type-level query count

The oracle accepts rational lower bounds on several real coordinates of a
single witness. No attainment of a supremum is required. -/
namespace FairPCA

inductive Plan (I O : Type) : ℕ → Type where
  | done (a : O) : Plan I O 0
  | ask {m : ℕ} (q : I) (k : Bool → Plan I O m) : Plan I O (m+1)

namespace Plan
variable {I O U : Type} {m l : ℕ}

def run (test : I → Bool) : {m : ℕ} → Plan I O m → O
  | _, .done x => x
  | _, .ask q k => run test (k (test q))

def next : {m : ℕ} → Plan I O m → (O → Plan I U l) → Plan I U (l+m)
  | _, .done x, f => f x
  | _, .ask q k, f => .ask q fun b => next (k b) f

theorem run_next (test : I → Bool) (p : Plan I O m) (f : O → Plan I U l) :
    run test (p.next f) = run test (f (run test p)) := by
  induction p with
  | done a => rfl
  | ask q k ih => simp only [next,run,ih]

end Plan

namespace Bisection
variable {I X : Type}

/-- Search an interval of rational thresholds. The two branches are lazy. -/
def bisect (test : ℚ → I) : (steps : ℕ) → ℚ → ℚ → Plan I ℚ steps
  | 0, a, _ => .done a
  | m+1, a, w => .ask (test (a+w/2)) fun b =>
      bisect test m (if b then a+w/2 else a) (w/2)

theorem bisect_spec (check : I → Bool) (test : ℚ → I) (good : ℚ → Prop)
    (ok : ∀ q, check (test q) = true ↔ good q)
    (m : ℕ) (a w : ℚ) (hl : good a) (hu : ¬good (a+w)) :
    let b := Plan.run check (bisect test m a w)
    good b ∧ ¬good (b + w / 2^m) := by
  induction m generalizing a w with
  | zero => simpa [bisect,Plan.run] using And.intro hl hu
  | succ m ih =>
    have hw : w/2/2^m = w/2^(m+1) := by rw [div_div, pow_succ']
    cases hc : check (test (a + w/2)) with
    | false =>
      have hneg : ¬good (a+w/2) := by simp [← ok,hc]
      simpa only [bisect,Plan.run,hc,Bool.false_eq_true,↓reduceIte,hw] using
        ih a (w/2) hl hneg
    | true =>
      have hu' : ¬good (a+w/2+w/2) := by rwa [show a+w/2+w/2 = a+w by ring]
      simpa only [bisect,Plan.run,hc,↓reduceIte,hw] using
        ih (a+w/2) (w/2) ((ok _).mp hc) hu'

/-- A single witness must satisfy all lower bounds simultaneously. -/
def meets (F : X → I → ℝ) (s : I → ℚ) (x : X) : Prop := ∀ i, (s i : ℝ) < F x i

def oracleSpec (F : X → I → ℝ) (test : (I → ℚ) → Bool) : Prop :=
  ∀ s, test s = true ↔ ∃ x, meets F s x

variable [DecidableEq I]

def raiseAt (s : I → ℚ) (i : I) (q : ℚ) : I → ℚ :=
  fun j => if j = i then max (s i) q else s j

theorem meets_raise {F : X → I → ℝ} {s : I → ℚ} {x : X} {i : I} {q : ℚ} :
    meets F (raiseAt s i q) x ↔ meets F s x ∧ (q : ℝ) < F x i := by
  constructor
  · intro h
    have hi := h i
    simp only [raiseAt, if_pos, Rat.cast_max, max_lt_iff] at hi
    refine ⟨fun j => ?_, hi.2⟩
    by_cases e : j = i
    · exact e.symm ▸ hi.1
    · simpa [raiseAt, e] using h j
  · rintro ⟨h,hq⟩ j
    by_cases e : j = i
    · subst j
      simpa [raiseAt] using And.intro (h i) hq
    · simpa [raiseAt,e] using h j

/-- Each target coordinate starts in (lo,lo+width]. -/
structure Step (I : Type) where
  idx : I
  lo : ℚ
  width : ℚ
  rounds : ℕ

def calls : List (Step I) → ℕ
  | [] => 0
  | a :: l => calls l + a.rounds

def scan : (l : List (Step I)) → (I → ℚ) → Plan (I → ℚ) (I → ℚ) (calls l)
  | [], s => .done s
  | a :: l, s => (bisect (raiseAt s a.idx) a.rounds a.lo a.width).next
      (fun q => scan l (raiseAt s a.idx q))

def inRange (F : X → I → ℝ) (a : Step I) : Prop :=
  ∀ x, (a.lo : ℝ) < F x a.idx ∧ F x a.idx ≤ ((a.lo + a.width : ℚ) : ℝ)

def tight (F : X → I → ℝ) (s : I → ℚ) (a : Step I) : Prop :=
  ∀ x, meets F s x → F x a.idx ≤ (s a.idx : ℝ) + a.width / (2 : ℝ)^a.rounds

theorem scan_spec {F : X → I → ℝ} {test : (I → ℚ) → Bool}
    (htest : oracleSpec F test) (l : List (Step I))
    (hb : ∀ a ∈ l, inRange F a) (s : I → ℚ) (hne : ∃ x, meets F s x) :
    let S := Plan.run test (scan l s)
    (∃ x, meets F S x) ∧ s ≤ S ∧ ∀ a ∈ l, tight F S a := by
  induction l generalizing s with
  | nil => exact ⟨hne, le_rfl, by simp⟩
  | cons a l ih =>
    have ha := hb a (List.mem_cons_self ..)
    let ok := fun q : ℚ => ∃ x, meets F (raiseAt s a.idx q) x
    have hl : ok a.lo := by
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,meets_raise.mpr ⟨hx,(ha x).1⟩⟩
    have hu : ¬ok (a.lo + a.width) := by
      rintro ⟨x,hx⟩
      exact (not_lt_of_ge (ha x).2) (meets_raise.mp hx).2
    let q := Plan.run test (bisect (raiseAt s a.idx) a.rounds a.lo a.width)
    have hr : ok q ∧ ¬ok (q + a.width / 2^a.rounds) :=
      bisect_spec test (raiseAt s a.idx) ok (fun _ => htest _) _ _ _ hl hu
    let b := raiseAt s a.idx q
    have b0 : s ≤ b := by
      intro i
      by_cases e : i = a.idx <;> simp [b,raiseAt,e]
    have b1 : q ≤ b a.idx := by simp [b,raiseAt]
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun a ha => hb a (List.mem_cons_of_mem _ ha)) b hr.1
    dsimp only
    rw [scan]
    erw [Plan.run_next]
    refine ⟨h₁,b0.trans h₂,?_⟩
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | hmem
    · intro x hx
      apply le_of_not_gt
      intro hgt
      apply hr.2
      refine ⟨x, meets_raise.mpr ⟨?_,?_⟩⟩
      · exact fun i => lt_of_le_of_lt (Rat.cast_le.mpr ((b0.trans h₂) i)) (hx i)
      · push_cast
        exact lt_of_le_of_lt (add_le_add_left (Rat.cast_le.mpr (b1.trans (h₂ _))) _) hgt
    · exact h₃ _ hmem

end Bisection
end FairPCA
