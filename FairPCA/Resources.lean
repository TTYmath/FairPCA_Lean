import FairPCA.ThresholdBits
import FairPCA.QuantParameters
import FairPCA.Charts

/-! # Aggregate sizes for the actual scalar queries

The dense univariate table represents the filter before it is evaluated
on matrices. The number of scalar relations is counted separately from
the cost of expanding the resulting multivariate polynomials. -/

namespace FairPCA.Complexity
open Perturb Small Bisection

def coeffCap (k : ℕ) (x : Size) :=
  filterCoeffExponent (spectrum k x + 2) (scales k x) (accuracy k x) + 1

theorem coeffCap_poly (k : ℕ) : Poly (coeffCap k) := by
  have hu := Poly.const 1
  have hs := scales_poly k
  have hf := (((spectrum_poly k).add (Poly.const 2)).add hs).add hu
  exact ((hf.mul ((Poly.const 2).mul (accuracy_poly k))).mul (hs.add hu)).add hu

def scalarCap (k : ℕ) (x : Size) :=
  (2*k + 2) + x.n^2 + (k+3)*(x.n+1) +
    (k+1)^2 + (k+1) + x.n*(k+1) + 2 + (x.s+1) + x.n^2

theorem scalarCap_poly (k : ℕ) : Poly (scalarCap k) := by
  unfold scalarCap
  repeat' first | exact Poly.s | exact Poly.n | apply Poly.const | apply Poly.add |
    apply Poly.mul

namespace Problem
open Header
variable {k : ℕ} (p : Problem k)

def scaleIndex := rationalFilterLog (4 * 2^spectrum k p.size / cutoffRat k p.width)
def accuracyIndex := rationalFilterLog (1 / p.toleranceQ)

noncomputable def filterQ :=
  filterPoly (4 * (2 : ℚ)^spectrum k p.size) p.scaleIndex p.accuracyIndex

theorem indices :
    p.scaleIndex = filterLog ((p.range:ℝ) / cutoffRadius ((1/2 : ℝ)^p.width) k) ∧
    p.accuracyIndex = filterLog (1 / (p.toleranceQ:ℝ)) := by
  rw [range,spectralRadius_cast]
  exact rational_indices k (spectrum k p.size) p.width p.size.d p.size.t
    (Nat.zero_lt_of_lt p.lt) p.code.one_le_radius

theorem filterQ_cast :
    p.filterQ.map (algebraMap ℚ ℝ) =
      filterPoly (p.range:ℝ) (filterLog ((p.range:ℝ) / cutoffRadius ((1/2 : ℝ)^p.width) k))
        (filterLog (1 / (p.toleranceQ:ℝ))) := by
  rw [filterQ,filterPoly_cast,p.indices.1,p.indices.2]
  simp [range,Perturb.spectralRadius,spectrum]

theorem filter_bounds :
    p.scaleIndex ≤ scales k p.size ∧ p.accuracyIndex ≤ accuracy k p.size ∧
    p.filterQ.natDegree ≤ filterDegree k p.size ∧
    ∀ i, RatBits (coeffCap k p.size) (p.filterQ.coeff i) := by
  rw [filterQ,p.indices.1,p.indices.2,toleranceQ,Fast.eta_cast,range,spectralRadius_cast]
  exact quantitative_filter_bounds k (spectrum k p.size) p.width p.size.d p.size.t
    (Nat.zero_lt_of_lt p.lt) p.code.one_le_radius p.radius_bound

noncomputable def filterWord : List Bool :=
  array rational (n := p.filterQ.natDegree+1) (fun i => p.filterQ.coeff i.val)

theorem filter_word_poly (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k, p.filterWord.length ≤ p.size.total^j := by
  obtain ⟨j,hj⟩ := ((filterDegree_poly k).add (Poly.const 1)).mul
    (((Poly.const 4).mul (coeffCap_poly k)).add (Poly.const 3))
  refine ⟨j,fun p => ?_⟩
  have h := p.filter_bounds
  refine (array_bound (f := rational) (n := p.filterQ.natDegree+1)
    (fun i => p.filterQ.coeff i.val) (fun i => rational_bound (h.2.2.2 i.val))).trans ?_
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right h.2.2.1 1)).trans (hj p.size)

/-- Charge every bisection question for every chart, even on a branch where
the first one is feasible. We count scalar tests, not operations on reals. -/
theorem scalar_count_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (r : Params p.size.n k),
      p.branchCount * Fintype.card (SystemIndex p.size.n k) *
        scalarCount p.size.n k p.size.s r.a r.b ≤ p.size.total^j := by
  obtain ⟨j,hj⟩ := ((calls_poly k).mul (systems_poly k)).mul (scalarCap_poly k)
  refine ⟨j,fun p r => ?_⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul p.count_bound
    (systemIndex_card_le k (le_refl (p.size.n+1)))) (scalarCount_le r p.size.s)).trans (hj p.size)

/-- One solver per discrete chart suffices. Its remaining unknowns are
a tuple of length at most (k+1)(k+3), by Small.chartVars_le. -/
theorem correct_of_charts (hs : p.Symmetric)
    (tests : SystemIndex p.size.n k → Thresholds p.size.n → Bool)
    (ht : ∀ I q, tests I q = true ↔ ∃ x : Fin (chartVars I) → ℝ,
      ChartQuery (pencilAt p.C p.B p.exponent) p.scale p.range
        (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ p.size.d
        p.C p.B (fun j => sparsePoly (p.g j)) q I x) :
    OutputSpec p.size.d p.size.t p.objectiveR (p.answer (anyChart tests)) :=
  p.correct_of_decision hs (anyChart_decides ht)

end Problem
end FairPCA.Complexity
