import FairPCA.ScalarTests

/-!
Clearing all variable denominators in a chart of the spectral decision problem.
Each group of columns uses its own product of Gram determinants. The common
denominator for the surrogate is the determinant of the filter denominator
times the squares of those two products. All factors are strictly positive
on the domain of the coefficient tests, including the empty-column case.
-/

noncomputable section
namespace FairPCA.Small
open Matrix Bisection
variable {n k a d s : ℕ} {W R δ η : ℝ} {M : (Fin k → ℝ) → Sq ℝ n}
  {A : Sq ℝ n}

namespace Columns
variable (v : Columns n k a)

def den (A : Sq ℝ n) := ∏ j, (v.gram A j).det

/-- Adjugate times right-hand side, multiplied by the other determinants. -/
def num (A : Sq ℝ n) : Matrix (Fin n) (Fin a) ℝ :=
  Matrix.of fun i j =>
    (∏ l ∈ Finset.univ.erase j, (v.gram A l).det) *
    ((v.gram A j).adjugate *ᵥ (coordinateColumns (v.chart j) *ᵥ v.z j)) i

theorem den_pos (h : ∀ j, (v.gram A j).PosDef) : 0 < v.den A :=
  Finset.prod_pos fun j _ => (h j).det_pos

theorem num_eq (h : ∀ j, (v.gram A j).PosDef) :
    v.num A = v.den A • v.matrix A := by
  ext i j
  simp only [num, matrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.cramer_eq_adjugate_mulVec, ← Matrix.det_smul_inv_mulVec_eq_cramer _ _
    (isUnit_iff_ne_zero.mpr (h j).det_pos.ne'), Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [den, Finset.prod_erase_mul _ (fun l => (v.gram A l).det) (Finset.mem_univ j)]

theorem orth_iff (h : ∀ j, (v.gram A j).PosDef) :
    (v.matrix A)ᵀ * v.matrix A = 1 ↔
      ∀ i j, ((v.num A)ᵀ * v.num A) i j = v.den A ^ 2 * (1 : Sq ℝ a) i j := by
  rw [v.num_eq h, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two]
  have hn := pow_ne_zero 2 (v.den_pos h).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, mul_right_inj' hn, Matrix.ext_iff]

theorem eig_iff (h : ∀ j, (v.gram A j).PosDef) :
    A * v.matrix A = v.matrix A * diagonal v.μ ↔
      ∀ i j, (A * v.num A) i j = (v.num A * diagonal v.μ) i j := by
  rw [v.num_eq h, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_right_inj' (v.den_pos h).ne', Matrix.ext_iff]

end Columns

/-- Numerator of the matrix filter after a single multiplication by its determinant. -/
def filterNumerator (R : ℝ) (m h : ℕ) (A : Sq ℝ n) :=
  Polynomial.aeval A (filterPoly R m h) * (filterMatrixDen R m h A).adjugate

theorem filterNumerator_eq (hA : A.IsHermitian) (hR : 0 < R) (m h : ℕ) :
    filterNumerator R m h A = (filterMatrixDen R m h A).det • filterMatrix R m h A := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (filterMatrixDen_posDef hA hR m h).isUnit
  rw [filterNumerator, filterMatrix, Matrix.nonsing_inv_apply _ hu, Matrix.mul_smul,
    smul_smul, hu.mul_val_inv, one_smul]

namespace Params
variable (p : Params n k)

def fden (M : (Fin k → ℝ) → Sq ℝ n) (R δ η : ℝ) :=
  (filterMatrixDen R (filterLog (R/δ)) (filterLog (1/η)) (p.shifted M)).det

def commonDen (M : (Fin k → ℝ) → Sq ℝ n) (R δ η : ℝ) :=
  p.fden M R δ η * (p.drop.den (p.shifted M) ^ 2 * p.take.den (p.shifted M) ^ 2)

def numerator (M : (Fin k → ℝ) → Sq ℝ n) (R δ η : ℝ) : Sq ℝ n :=
  let A := p.shifted M
  let X := p.drop.num A
  let Y := p.take.num A
  let dx := p.drop.den A
  let dy := p.take.den A
  (dx^2 * dy^2) • filterNumerator R (filterLog (R/δ)) (filterLog (1/η)) A +
    p.fden M R δ η • (-(dy^2 • (X * Xᵀ)) + dx^2 • (Y * Yᵀ))

theorem commonDen_pos (hR : 0 < R) (ha : (p.shifted M).IsHermitian)
    (hx : ∀ j, (p.drop.gram (p.shifted M) j).PosDef)
    (hy : ∀ j, (p.take.gram (p.shifted M) j).PosDef) :
    0 < p.commonDen M R δ η :=
  mul_pos (filterMatrixDen_posDef ha hR _ _).det_pos
    (mul_pos (pow_pos (p.drop.den_pos hx) _) (pow_pos (p.take.den_pos hy) _))

theorem numerator_eq (hR : 0 < R) (ha : (p.shifted M).IsHermitian)
    (hx : ∀ j, (p.drop.gram (p.shifted M) j).PosDef)
    (hy : ∀ j, (p.take.gram (p.shifted M) j).PosDef) :
    p.numerator M R δ η = p.commonDen M R δ η • p.approx M R δ η := by
  unfold numerator
  simp only [filterNumerator_eq ha hR, p.drop.num_eq hx, p.take.num_eq hy,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, commonDen, approx, edit, fden]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  ring

end Params

/-- Homogenize a piece to its actual total degree with a new scalar input D. -/
def scaledPiece (g : MvPolynomial (Fin k) ℚ) (D : ℝ) (v : Fin k → ℝ) : ℝ :=
  ∑ e ∈ g.support, ((g.coeff e : ℚ) : ℝ) * D ^ (g.totalDegree - ∑ i ∈ e.support, e i) *
    ∏ i ∈ e.support, v i ^ e i

theorem scaledPiece_eq (g : MvPolynomial (Fin k) ℚ) (D : ℝ) (v : Fin k → ℝ) :
    scaledPiece g D (D • v) = D ^ g.totalDegree * MvPolynomial.eval₂ (Rat.castHom ℝ) v g := by
  rw [scaledPiece, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ i ∈ e.support, e i ≤ g.totalDegree := MvPolynomial.le_totalDegree he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Rat.coe_castHom]
  rw [← mul_assoc, mul_assoc ((g.coeff e : ℚ) : ℝ), ← pow_add, Nat.sub_add_cancel hd]
  ring

/-- The extra power preserves a linear trace term even for constant pieces. -/
def pieceTest (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : MvPolynomial (Fin k) ℚ)
    (D : ℝ) (N : Sq ℝ n) (c : ℝ) : Prop :=
  D ^ (g.totalDegree + 1) * c <
    D ^ g.totalDegree * (toReal C * N).trace + D * scaledPiece g D (measurements B N)

theorem pieceTest_iff (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : MvPolynomial (Fin k) ℚ)
    {D : ℝ} (hD : 0 < D) (P : Sq ℝ n) (c : ℝ) :
    pieceTest C B g D (D • P) c ↔
      c < (toReal C * P).trace + MvPolynomial.eval₂ (Rat.castHom ℝ) (measurements B P) g := by
  have hm : measurements B (D • P) = D • measurements B P := by
    funext i
    simp only [measurements, Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply]
  rw [pieceTest, hm, scaledPiece_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← mul_lt_mul_iff_right₀ (pow_pos hD (g.totalDegree + 1)) (b := c)]
  rw [pow_succ]
  ring_nf


structure ClearedValid (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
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
  orthX : ∀ i j, ((p.drop.num (p.shifted M)).transpose * p.drop.num (p.shifted M)) i j =
    p.drop.den (p.shifted M) ^ 2 * (1 : Sq ℝ p.a) i j
  orthY : ∀ i j, ((p.take.num (p.shifted M)).transpose * p.take.num (p.shifted M)) i j =
    p.take.den (p.shifted M) ^ 2 * (1 : Sq ℝ p.b) i j
  pos : ∀ i, 0 < p.drop.μ i
  neg : ∀ i, p.take.μ i < 0
  eigX : ∀ i j, (p.shifted M * p.drop.num (p.shifted M)) i j =
    (p.drop.num (p.shifted M) * diagonal p.drop.μ) i j
  eigY : ∀ i j, (p.shifted M * p.take.num (p.shifted M)) i j =
    (p.take.num (p.shifted M) * diagonal p.take.μ) i j
  trace : p.commonDen M R δ η * (-(1/2)) <
      (p.numerator M R δ η).trace - p.commonDen M R δ η * (d:ℝ) ∧
    (p.numerator M R δ η).trace - p.commonDen M R δ η * (d:ℝ) <
      p.commonDen M R δ η * (1/2)

theorem trace_clear_iff {D : ℝ} (hD : 0 < D) (P : Sq ℝ n) (d : ℕ) :
    |P.trace - (d : ℝ)| < 1/2 ↔
      D * (-(1/2)) < (D • P).trace - D*(d:ℝ) ∧
      (D • P).trace - D*(d:ℝ) < D*(1/2) := by
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_sub, mul_lt_mul_iff_right₀ hD,
    mul_lt_mul_iff_right₀ hD, abs_lt]

theorem valid_iff_cleared (hR : 0 < R) {p : Params n k} :
    Valid M W R δ η d p ↔ ClearedValid M W R δ η d p := by
  constructor
  · intro h
    have hs := valid_iff_scalar.mp h
    refine ⟨hs.box, hs.cut, hs.symm, hs.gap, hs.upper, hs.chartsX, hs.chartsY,
      (p.drop.orth_iff h.chartsX).mp h.orthX, (p.take.orth_iff h.chartsY).mp h.orthY,
      h.pos, h.neg, (p.drop.eig_iff h.chartsX).mp h.eigX,
      (p.take.eig_iff h.chartsY).mp h.eigY, ?_⟩
    rw [p.numerator_eq hR h.symm h.chartsX h.chartsY]
    exact (trace_clear_iff (p.commonDen_pos hR h.symm h.chartsX h.chartsY) _ d).mp h.trace
  · intro h
    have hA : (p.shifted M).IsHermitian := isHermitian_iff_isSymm.mpr (Matrix.ext h.symm)
    have hx : ∀ i, (p.drop.gram (p.shifted M) i).PosDef :=
      fun i => (correction_iff_coeff hA _ _).mpr (h.chartsX i)
    have hy : ∀ i, (p.take.gram (p.shifted M) i).PosDef :=
      fun i => (correction_iff_coeff hA _ _).mpr (h.chartsY i)
    refine ⟨fun i => abs_le.mpr (h.box i), abs_le.mpr h.cut, hA,
      (gap_iff_coeff hA δ).mpr h.gap, (operatorNorm_le_iff_coeff hA hR.le).mpr h.upper,
      hx, hy, (p.drop.orth_iff hx).mpr h.orthX, (p.take.orth_iff hy).mpr h.orthY,
      h.pos, h.neg, (p.drop.eig_iff hx).mpr h.eigX, (p.take.eig_iff hy).mpr h.eigY, ?_⟩
    have ht := h.trace
    rw [p.numerator_eq hR hA hx hy] at ht
    exact (trace_clear_iff (p.commonDen_pos hR hA hx hy) _ d).mpr ht

/-- Decision semantics using scalar tests with no chart-dependent denominators. -/
def ClearedDecides (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (test : Thresholds n → Bool) : Prop :=
  ∀ q, test q = true ↔ ∃ p : Params n k, ClearedValid M W R δ η d p ∧
    (∀ j, pieceTest C B (g j) (p.commonDen M R δ η) (p.numerator M R δ η) (q none : ℝ)) ∧
    ∀ i j, p.commonDen M R δ η * (q (some (i,j)) : ℝ) < p.numerator M R δ η i j

theorem decides_iff_cleared {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : Fin (s+1) → MvPolynomial (Fin k) ℚ} {test : Thresholds n → Bool} (hR : 0 < R) :
    Decides M W R δ η d (objective C B g) test ↔ ClearedDecides M W R δ η d C B g test := by
  unfold Decides ClearedDecides
  apply forall_congr'
  intro q
  apply iff_congr Iff.rfl
  apply exists_congr
  intro p
  rw [← valid_iff_cleared hR]
  apply and_congr_right
  intro hv
  have hd : 0 < p.commonDen M R δ η := p.commonDen_pos hR hv.symm hv.chartsX hv.chartsY
  rw [p.numerator_eq hR hv.symm hv.chartsX hv.chartsY, threshold_iff]
  simp only [pieceTest_iff _ _ _ hd, Matrix.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hd]

theorem scalarDecides_iff_cleared {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : Fin (s+1) → MvPolynomial (Fin k) ℚ} {test : Thresholds n → Bool} (hR : 0 < R) :
    ScalarDecides M W R δ η d C B g test ↔ ClearedDecides M W R δ η d C B g test :=
  decides_iff_scalar.symm.trans (decides_iff_cleared hR)

end FairPCA.Small
