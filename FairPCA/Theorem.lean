import FairPCA.Certificate
import FairPCA.Objective

/-! # The output guarantee of Theorem 1

The executable algorithm in this module is exhaustive. Its termination and
its approximation guarantee have no solver hypotheses. No polynomial running
time is claimed for this algorithm. The spectral route is developed separately.
-/
namespace FairPCA

variable {n k s d : ℕ}

/-- Explicit dyadic tolerance, computed over the rationals. -/
def tolerance (t : ℕ) : ℚ := 1 / 2^t

theorem tolerance_pos (t : ℕ) : 0 < tolerance t := by unfold tolerance; positivity

/-- Both the rational constraints and their real interpretation are exact.
The optimal real value is represented by the value at an actual maximizer. -/
def OutputSpec (d t : ℕ) (f : Sq ℝ n → ℝ) (Q : Sq ℚ n) : Prop :=
  IsProjector d Q ∧ Q.rank = d ∧ IsProjector d (toReal Q) ∧ (toReal Q).rank = d ∧
    ∃ Pstar : Sq ℝ n, IsProjector d Pstar ∧
      (∀ P : Sq ℝ n, IsProjector d P → f P ≤ f Pstar) ∧
      0 ≤ f Pstar - f (toReal Q) ∧ f Pstar - f (toReal Q) ≤ 1 / (2 : ℝ)^t

theorem solve_output (f : Expr n) (hd : d ≤ n) (t : ℕ) :
    OutputSpec d t f.evalR (solve f hd (tolerance t) (tolerance_pos t)) := by
  obtain ⟨hQ,hr,hX,hrX,h⟩ := solve_spec f hd (tolerance t) (tolerance_pos t)
  obtain ⟨P,hP,hmax⟩ := attained hd f.continuous
  refine ⟨hQ,hr,hX,hrX,P,hP,hmax,sub_nonneg.mpr (hmax _ hX),?_⟩
  have hc := h P hP
  have hc' : ((tolerance t : ℚ) : ℝ) = 1 / (2 : ℝ)^t := by simp [tolerance]
  rw [hc'] at hc
  exact (sub_lt_iff_lt_add'.mpr hc).le

/-- A single deterministic algorithm for the general polynomial objective. -/
def optimize (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → PolyCode k)
    (hd : d ≤ n) (t : ℕ) : Sq ℚ n :=
  solve (objectiveCode C B g) hd (tolerance t) (tolerance_pos t)

theorem optimize_correct (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → PolyCode k)
    (hd : d ≤ n) (t : ℕ) :
    OutputSpec d t (objective C B (fun j => (g j).poly)) (optimize C B g hd t) := by
  rw [← objectiveCode_correct]
  exact solve_output _ hd t

/-- Mathlib multivariate polynomials have equivalent finite syntax, and
every encoding of the given polynomials yields a correct answer. -/
theorem theorem1_output (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (hd : d ≤ n) (t : ℕ) :
    ∃ code : Fin (s+1) → PolyCode k, (∀ j, (code j).poly = g j) ∧
      OutputSpec d t (objective C B g) (optimize C B code hd t) := by
  choose code hc using fun j => PolyCode.poly_surjective k (g j)
  refine ⟨code,hc,?_⟩
  have h := optimize_correct C B code hd t
  rwa [show (fun j => (code j).poly) = g from funext hc] at h

/-- Specialization to one or more groups. -/
def fairPCA (B : Fin (k+1) → Sq ℚ n) (hd : d ≤ n) (t : ℕ) : Sq ℚ n :=
  optimize 0 B (fun i : Fin (k+1) => .var i) hd t

theorem fairPCA_correct (B : Fin (k+1) → Sq ℚ n) (hd : d ≤ n) (t : ℕ) :
    OutputSpec d t (fairValue B) (fairPCA B hd t) := by
  rw [← fair_specialization]
  exact optimize_correct 0 B (fun i : Fin (k+1) => .var i) hd t

end FairPCA
