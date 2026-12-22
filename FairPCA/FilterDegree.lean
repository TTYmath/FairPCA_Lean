import FairPCA.ClearPoly
import FairPCA.Degree

/-!
Total degrees in the real query variables. The sign test uses the formula
for characteristic coefficients in terms of principal minors. Composing a
univariate polynomial with a polynomial matrix costs at most the product
of their degrees, including at the zero polynomial and in dimension zero.
-/

noncomputable section
namespace FairPCA.Small

open Polynomial
variable {σ : Type} {n d : ℕ}
local notation "P" => MvPolynomial σ ℚ
variable {A : Sq (MvPolynomial σ ℚ) n}

private theorem neg_one_pow_degree (j : ℕ) :
    ((-1 : P) ^ j).totalDegree = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (MvPolynomial.totalDegree_pow _ _).trans
  rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_one, Nat.mul_zero]

theorem charpolyCoeff_degree (hA : Degree.Mat A d) (j : ℕ) :
    (A.charpoly.coeff j).totalDegree ≤ (n - j) * d := by
  by_cases hj : j ≤ n
  · have h := Matrix.charpoly_coeff_eq_sum_minors A (n-j)
      (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
    rw [Fintype.card_fin, Nat.sub_sub_self hj] at h
    rw [h]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [neg_one_pow_degree, zero_add]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro s hs
    have hs' := (Finset.mem_powersetCard.mp hs).2
    have hm : ∀ i l, ((A.submatrix (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)) i l).totalDegree ≤ d :=
      fun i l => hA i.val l.val
    simpa only [Fintype.card_coe, hs'] using Degree.det hm
  · have h : A.charpoly.natDegree < j := by
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, ← not_le]
    rw [coeff_eq_zero_of_natDegree_lt h, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

theorem signCoeffPoly_degree_sharp (hA : Degree.Mat A d) (j : ℕ) :
    (signCoeffPoly A j).totalDegree ≤ (n-j) * d := by
  have h₁ : (-1 : P[X]) ^ n = C ((-1 : P) ^ n) := by simp
  have h₂ : -(X : P[X]) = C (-1) * X := by
    rw [_root_.map_neg, _root_.map_one]
    exact (neg_one_mul (X : P[X])).symm
  rw [signCoeffPoly, h₁, h₂, coeff_C_mul, comp_C_mul_X_coeff]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [neg_one_pow_degree, zero_add]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [neg_one_pow_degree, add_zero]
  exact charpolyCoeff_degree hA j

theorem signCoeffPoly_degree (hA : Degree.Mat A d) (j : ℕ) :
    (signCoeffPoly A j).totalDegree ≤ n * d :=
  (signCoeffPoly_degree_sharp hA j).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

theorem aeval_degree (p : ℚ[X]) (hA : Degree.Mat A d) :
    Degree.Mat (aeval A p) (p.natDegree * d) := by
  intro i j
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro l hl
  rw [Matrix.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (hA.pow l i j).trans (Nat.mul_le_mul_right _ (Finset.mem_range_succ_iff.mp hl))

theorem filterAeval_degree (R : ℚ) (m h : ℕ) (hA : Degree.Mat A d) :
    Degree.Mat (aeval A (filterPoly R m h)) (2*h*(m+1)*d) := by
  simpa only [filterPoly_degree] using aeval_degree (filterPoly R m h) hA

theorem filterDenPoly_degree (R : ℚ) (m h : ℕ) (hA : Degree.Mat A d) :
    Degree.Mat (filterDenPoly R m h A) (2*h*(m+1)*d) :=
  (filterAeval_degree R m h hA).add (filterAeval_degree R m h hA.neg)

theorem filterNumPoly_degree (R : ℚ) (m h : ℕ) (hA : Degree.Mat A d) :
    Degree.Mat (filterNumPoly R m h A) ((n+1)*(2*h*(m+1)*d)) := by
  rw [Nat.add_mul n 1, one_mul, Nat.add_comm (n * _)]
  exact (filterAeval_degree R m h hA).mul (filterDenPoly_degree R m h hA).adjugate

theorem filterDetPoly_degree (R : ℚ) (m h : ℕ) (hA : Degree.Mat A d) :
    (filterDenPoly R m h A).det.totalDegree ≤ n * (2*h*(m+1)*d) :=
  (filterDenPoly_degree R m h hA).det

end FairPCA.Small
