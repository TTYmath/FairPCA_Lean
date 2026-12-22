import FairPCA.Budget
import FairPCA.Bounds

/-! # Instantiating the search and error analysis

Here R is a computable objective bound. It can be chosen independently of
the spectral interval used to construct the rational filter. -/
namespace FairPCA
open Bisection
variable {n d k s t : ℕ} {X : Type}

/-- All the parameters of this procedure are rational or discrete. No
projector, spectrum, maximizer or real-valued parameter is passed to the code. -/
def runSearch (e : Expr n) (t : ℕ) (test : Thresholds n → Bool)
    (recover : Sq ℚ n → Sq ℚ n) : Sq ℚ n :=
  reduce test recover e.radius (valueSteps e.radius t) (matrixSteps n e.radius t)

theorem runSearch_correct {P A : X → Sq ℝ n} {g : Sq ℝ n → ℝ}
    {test : Thresholds n → Bool} {recover : Sq ℚ n → Sq ℚ n}
    (e : Expr n) (hd : d < n) (hs : Systems d t P A e.evalR g (precision n e.radius t))
    (ht : oracleSpec (values A e.evalR) test) (hrec : RecoverySpec d recover) :
    OutputSpec d t e.evalR (runSearch e t test recover) := by
  have hn := Nat.zero_lt_of_lt hd
  have hR := e.one_le_radius
  have hR' : 0 < (e.radius : ℝ) := zero_lt_one.trans_le hR
  obtain ⟨hpos, hsmall, _⟩ := precision_bounds hn hR t
  have hb (x : X) : ∀ i j, |A x i j| < 2 :=
    entries_lt_two (hs.projector x) ((hs.accuracy x).trans_lt (by linarith))
  exact reduction_correct hd e.continuous hR' (precision_cast _ _ _) hsmall hs hb
    (fun x => e.abs_lt_radius (hb x)) (fun _ _ => e.op_lip) ht hrec
    _ _ (valueSteps_width _ _) (matrixSteps_width hn hR' _)

/-- Conditional version of Theorem 1 for the general rational polynomial
objective. Uses executable recovery without a complexity guarantee. -/
theorem theorem1_from_systems (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (p : Fin (s+1) → PolyCode k) (hd : d < n) (t : ℕ)
    {P A : X → Sq ℝ n} {g : Sq ℝ n → ℝ} {test : Thresholds n → Bool}
    (hs : Systems d t P A (objective C B (fun j => (p j).poly)) g
      (precision n (objectiveCode C B p).radius t))
    (ht : oracleSpec (values A (objective C B (fun j => (p j).poly))) test) :
    OutputSpec d t (objective C B (fun j => (p j).poly))
      (runSearch (objectiveCode C B p) t test (selectProjector hd.le)) := by
  rw [← objectiveCode_correct] at hs ht ⊢
  exact runSearch_correct _ hd hs ht (exhaustive_recovery_spec hd.le)

/-- A family of systems may be tested separately and the answers combined.
Every witness has a system index, and conversely any successful test must
describe a witness of that same system. -/
def unionTest {I : Type} [Fintype I] (tests : I → Thresholds n → Bool)
    (q : Thresholds n) : Bool := decide (∃ i, tests i q = true)

theorem unionTest_correct {I : Type} [Fintype I] (which : X → I)
    {F : X → Index n → ℝ} {tests : I → Thresholds n → Bool}
    (h : ∀ i q, tests i q = true ↔ ∃ x, which x = i ∧ meets F q x) :
    oracleSpec F (unionTest tests) := by
  intro q
  simp only [unionTest,decide_eq_true_eq,h]
  constructor
  · rintro ⟨_,x,_,hx⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨which x,x,rfl,hx⟩

end FairPCA
