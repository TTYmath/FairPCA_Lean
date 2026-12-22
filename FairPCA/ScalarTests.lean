import FairPCA.SmallSystems
import FairPCA.NormCheck
import FairPCA.Objective

/-!
# Scalar relations for a fixed chart

Each comparison is now a scalar equality or inequality. The rational matrix
expressions in the columns and the filter are kept as matrix operations.
The description does not implement a decision algorithm for those relations.
-/

noncomputable section
namespace FairPCA.Small
open Matrix Bisection
variable {n k a b d s : ℕ} {W R δ η : ℝ} {M : (Fin k → ℝ) → Sq ℝ n}

structure ScalarValid (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (p : Params n k) : Prop where
  box : ∀ i, -W ≤ p.w i ∧ p.w i ≤ W
  cut : -(R/2) ≤ p.θ ∧ p.θ ≤ R/2
  symm : ∀ i j, p.shifted M j i = p.shifted M i j
  gap : ∀ j : Fin (n+1),
    0 < (signPoly ((p.shifted M)^2 - δ^2 • (1 : Sq ℝ n))).coeff j.val
  upper : ∀ j : Fin (n+1),
    0 ≤ (signPoly (R^2 • (1 : Sq ℝ n) - (p.shifted M)^2)).coeff j.val
  chartsX : ∀ i, ∀ j : Fin (n+1),
    0 < (signPoly (p.drop.gram (p.shifted M) i)).coeff j.val
  chartsY : ∀ i, ∀ j : Fin (n+1),
    0 < (signPoly (p.take.gram (p.shifted M) i)).coeff j.val
  orthX : ∀ i j, ((p.drop.matrix (p.shifted M)).transpose * p.drop.matrix (p.shifted M)) i j =
    (1 : Sq ℝ p.a) i j
  orthY : ∀ i j, ((p.take.matrix (p.shifted M)).transpose * p.take.matrix (p.shifted M)) i j =
    (1 : Sq ℝ p.b) i j
  pos : ∀ i, 0 < p.drop.μ i
  neg : ∀ i, p.take.μ i < 0
  eigX : ∀ i j, (p.shifted M * p.drop.matrix (p.shifted M)) i j =
    (p.drop.matrix (p.shifted M) * diagonal p.drop.μ) i j
  eigY : ∀ i j, (p.shifted M * p.take.matrix (p.shifted M)) i j =
    (p.take.matrix (p.shifted M) * diagonal p.take.μ) i j
  trace : -(1/2) < (p.approx M R δ η).trace - (d:ℝ) ∧
    (p.approx M R δ η).trace - (d:ℝ) < 1/2

theorem valid_iff_scalar {p : Params n k} :
    Valid M W R δ η d p ↔ ScalarValid M W R δ η d p := by
  constructor
  · intro h
    have hR : 0 ≤ R := by linarith [h.cut, abs_nonneg p.θ]
    exact ⟨fun i => abs_le.mp (h.box i), abs_le.mp h.cut,
      Matrix.ext_iff.mpr (isHermitian_iff_isSymm.mp h.symm),
      (gap_iff_coeff h.symm δ).mp h.gap, (operatorNorm_le_iff_coeff h.symm hR).mp h.upper,
      fun i => (correction_iff_coeff h.symm _ _).mp (h.chartsX i),
      fun i => (correction_iff_coeff h.symm _ _).mp (h.chartsY i),
      Matrix.ext_iff.mpr h.orthX, Matrix.ext_iff.mpr h.orthY, h.pos, h.neg,
      Matrix.ext_iff.mpr h.eigX, Matrix.ext_iff.mpr h.eigY, abs_lt.mp h.trace⟩
  · intro h
    have hR : 0 ≤ R := by linarith [h.cut.1, h.cut.2]
    have hA : (p.shifted M).IsHermitian := isHermitian_iff_isSymm.mpr (Matrix.ext h.symm)
    exact ⟨fun i => abs_le.mpr (h.box i), abs_le.mpr h.cut, hA,
      (gap_iff_coeff hA δ).mpr h.gap, (operatorNorm_le_iff_coeff hA hR).mpr h.upper,
      fun i => (correction_iff_coeff hA _ _).mpr (h.chartsX i),
      fun i => (correction_iff_coeff hA _ _).mpr (h.chartsY i),
      Matrix.ext h.orthX, Matrix.ext h.orthY, h.pos, h.neg,
      Matrix.ext h.eigX, Matrix.ext h.eigY, abs_lt.mpr h.trace⟩

theorem threshold_iff (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (P : Sq ℝ n) (r : ℝ) :
    r < objective C B g P ↔ ∀ j, r < (toReal C * P).trace +
      MvPolynomial.eval₂ (Rat.castHom ℝ) (measurements B P) (g j) := by
  rw [objective, ← sub_lt_iff_lt_add', Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, sub_lt_iff_lt_add']

def ScalarDecides (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (test : Thresholds n → Bool) : Prop :=
  ∀ q, test q = true ↔ ∃ p : Params n k, ScalarValid M W R δ η d p ∧
    (∀ j, (q none : ℝ) < (toReal C * p.approx M R δ η).trace +
      MvPolynomial.eval₂ (Rat.castHom ℝ) (measurements B (p.approx M R δ η)) (g j)) ∧
    ∀ i j, (q (some (i,j)) : ℝ) < p.approx M R δ η i j

theorem decides_iff_scalar {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : Fin (s+1) → MvPolynomial (Fin k) ℚ} {test : Thresholds n → Bool} :
    Decides M W R δ η d (objective C B g) test ↔ ScalarDecides M W R δ η d C B g test := by
  simp only [Decides, ScalarDecides, valid_iff_scalar, threshold_iff]

/-- Count scalar relations with multiplicity, including redundant entries of
symmetric matrices, the leading coefficients and all thresholds. -/
def scalarCount (n k s a b : ℕ) : ℕ :=
  (2*k + 2) + n^2 +
    ((n+1) + (n+1) + a*(n+1) + b*(n+1)) +
    (a^2 + b^2) + (a+b) + (n*a + n*b) + 2 + (s+1) + n^2

theorem scalarCount_le (p : Params n k) (s : ℕ) :
    scalarCount n k s p.a p.b ≤ (2*k + 2) + n^2 + (k+3)*(n+1) +
      (k+1)^2 + (k+1) + n*(k+1) + 2 + (s+1) + n^2 := by
  have hs := spectral_test_count p.few n
  have ho : p.a^2 + p.b^2 ≤ (k+1)^2 :=
    le_trans (b := (p.a+p.b)^2) (by nlinarith) (Nat.pow_le_pow_left p.few _)
  have he : n*p.a + n*p.b ≤ n*(k+1) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ p.few
  have hf := p.few
  unfold scalarCount
  omega

end FairPCA.Small
