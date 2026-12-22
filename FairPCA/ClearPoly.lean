import FairPCA.ClearTests

/-!
Polynomials over rational coefficients for the threshold, sign-polynomial
coefficients and both parts of the spectral filter. Arbitrary rational
polynomial substitutions can be used for the denominator, trace, measurements
and matrix. Evaluation at a real point is an instance of the ring maps below.
-/
noncomputable section
namespace FairPCA.Small

variable {σ : Type} {n k : ℕ}
local notation "P" => MvPolynomial σ ℚ

section Objective
open MvPolynomial

def scaledPiecePoly (g : MvPolynomial (Fin k) ℚ) (D : P) (v : Fin k → P) : P :=
  ∑ e ∈ g.support, C (g.coeff e) * D ^ (g.totalDegree - ∑ i ∈ e.support, e i) *
    ∏ i ∈ e.support, v i ^ e i

def piecePoly (g : MvPolynomial (Fin k) ℚ) (c : ℚ) (D a : P) (v : Fin k → P) : P :=
  D ^ g.totalDegree * a + D * scaledPiecePoly g D v - D ^ (g.totalDegree + 1) * C c

theorem map_C_rat (φ : P →+* ℝ) (c : ℚ) : φ (C c) = (c : ℝ) :=
  DFunLike.congr_fun (show φ.comp C = Rat.castHom ℝ from Subsingleton.elim _ _) c

theorem map_piecePoly (φ : P →+* ℝ) (g : MvPolynomial (Fin k) ℚ)
    (c : ℚ) (D a : P) (v : Fin k → P) :
    φ (piecePoly g c D a v) =
      φ D ^ g.totalDegree * φ a + φ D * scaledPiece g (φ D) (fun i => φ (v i)) -
      φ D ^ (g.totalDegree + 1) * (c : ℝ) := by
  simp only [piecePoly, scaledPiecePoly, scaledPiece, map_add, map_mul, map_sub, map_pow,
    map_sum, map_prod, map_C_rat]

theorem scaledPiecePoly_degree (g : MvPolynomial (Fin k) ℚ)
    {D : P} {v : Fin k → P} {b : ℕ} (hD : D.totalDegree ≤ b)
    (hv : ∀ i, (v i).totalDegree ≤ b) :
    (scaledPiecePoly g D v).totalDegree ≤ g.totalDegree * b := by
  apply totalDegree_finsetSum_le
  intro e he
  have hd : ∑ i ∈ e.support, e i ≤ g.totalDegree := MvPolynomial.le_totalDegree he
  apply (totalDegree_mul _ _).trans
  have hp : (∏ i ∈ e.support, v i ^ e i).totalDegree ≤ (∑ i ∈ e.support, e i) * b := by
    rw [Finset.sum_mul]
    exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
      (totalDegree_pow (v i) (e i)).trans (Nat.mul_le_mul_left _ (hv i)))
  apply (Nat.add_le_add (totalDegree_mul _ _) hp).trans
  rw [totalDegree_C, zero_add]
  apply (Nat.add_le_add_right ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hD)) _).trans
  rw [← Nat.add_mul, Nat.sub_add_cancel hd]

theorem piecePoly_degree (g : MvPolynomial (Fin k) ℚ) (c : ℚ)
    {D a : P} {v : Fin k → P} {b : ℕ} (hD : D.totalDegree ≤ b)
    (ha : a.totalDegree ≤ b) (hv : ∀ i, (v i).totalDegree ≤ b) :
    (piecePoly g c D a v).totalDegree ≤ (g.totalDegree + 1) * b := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    rw [Nat.add_mul, one_mul]
    apply max_le
    · exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hD)) ha)
    · rw [Nat.add_comm (g.totalDegree * b)]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hD (scaledPiecePoly_degree g hD hv))
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, add_zero]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hD)

def tracePoly (B : Sq ℚ n) (N : Sq P n) : P :=
  (B.map MvPolynomial.C * N).trace

theorem map_tracePoly (φ : P →+* ℝ) (B : Sq ℚ n) (N : Sq P n) :
    φ (tracePoly B N) = (toReal B * N.map φ).trace := by
  have hb : (B.map MvPolynomial.C).map φ = toReal B := by
    ext i j
    exact map_C_rat φ (B i j)
  rw [tracePoly, AddMonoidHom.map_trace, Matrix.map_mul, hb]

def objectivePoly (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : MvPolynomial (Fin k) ℚ)
    (D : P) (N : Sq P n) (c : ℚ) : P :=
  piecePoly g c D (tracePoly C N) (fun i => tracePoly (B i) N)

theorem map_objectivePoly_iff (φ : P →+* ℝ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : MvPolynomial (Fin k) ℚ) (D : P) (N : Sq P n) (c : ℚ) :
    0 < φ (objectivePoly C B g D N c) ↔ pieceTest C B g (φ D) (N.map φ) (c : ℝ) := by
  simp only [objectivePoly, map_piecePoly, sub_pos, map_tracePoly, pieceTest]
  rfl

theorem tracePoly_degree (B : Sq ℚ n) {N : Sq P n} {b : ℕ}
    (hN : ∀ i j, (N i j).totalDegree ≤ b) :
    (tracePoly B N).totalDegree ≤ b := by
  simp only [tracePoly, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact hN j i

theorem objectivePoly_degree (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : MvPolynomial (Fin k) ℚ)
    (c : ℚ) {D : P} {N : Sq P n} {b : ℕ} (hD : D.totalDegree ≤ b)
    (hN : ∀ i j, (N i j).totalDegree ≤ b) :
    (objectivePoly C B g D N c).totalDegree ≤ (g.totalDegree + 1) * b :=
  piecePoly_degree g c hD (tracePoly_degree C hN) (fun i => tracePoly_degree (B i) hN)

end Objective

section Matrices
open Polynomial

def signCoeffPoly (A : Sq P n) (j : ℕ) : P :=
  ((-1)^n * A.charpoly.comp (-X)).coeff j

theorem map_signCoeffPoly (φ : P →+* ℝ) (A : Sq P n) (j : ℕ) :
    φ (signCoeffPoly A j) = (signPoly (A.map φ)).coeff j := by
  rw [signCoeffPoly, ← coeff_map, signPoly, Matrix.charpoly_map]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
    Polynomial.map_comp, Polynomial.map_X]

def filterDenPoly (R : ℚ) (m h : ℕ) (A : Sq P n) : Sq P n :=
  aeval A (filterPoly R m h) + aeval (-A) (filterPoly R m h)

def filterNumPoly (R : ℚ) (m h : ℕ) (A : Sq P n) : Sq P n :=
  aeval A (filterPoly R m h) * (filterDenPoly R m h A).adjugate

theorem map_filterAeval (φ : P →+* ℝ) (R : ℚ) (m h : ℕ) (A : Sq P n) :
    (aeval A (filterPoly R m h)).map φ = aeval (A.map φ) (filterPoly (R : ℝ) m h) := by
  have hp : (filterPoly R m h).map (Rat.castHom ℝ) = filterPoly (R : ℝ) m h := by
    simp [filterPoly, Polynomial.map_prod]
  rw [← hp]
  exact map_aeval_eq_aeval_map (ψ := φ.mapMatrix) (φ := Rat.castHom ℝ)
    (Subsingleton.elim _ _) _ A

theorem map_filterDenPoly (φ : P →+* ℝ) (R : ℚ) (m h : ℕ) (A : Sq P n) :
    (filterDenPoly R m h A).map φ = filterMatrixDen (R : ℝ) m h (A.map φ) := by
  rw [filterDenPoly, filterMatrixDen, Matrix.map_add φ (_root_.map_add φ),
    map_filterAeval, map_filterAeval, Matrix.map_neg φ (_root_.map_neg φ)]

theorem map_filterNumPoly (φ : P →+* ℝ) (R : ℚ) (m h : ℕ) (A : Sq P n) :
    (filterNumPoly R m h A).map φ = filterNumerator (R : ℝ) m h (A.map φ) := by
  rw [filterNumPoly, filterNumerator, Matrix.map_mul, map_filterAeval,
    ← RingHom.mapMatrix_apply φ (filterDenPoly R m h A).adjugate,
    RingHom.map_adjugate, RingHom.mapMatrix_apply φ (filterDenPoly R m h A),
    map_filterDenPoly]

end Matrices
end FairPCA.Small
