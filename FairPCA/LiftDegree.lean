import FairPCA.LiftAlgebra

/-! # Degree growth in one Hermite projection

The common denominator and every Cramer numerator are determinants of
order n+l. Convolution only adds the input degree bounds. A final factor n
covers the characteristic coefficients of the cleared matrix. -/
noncomputable section
namespace FairPCA.Lift
open Polynomial Projection
variable {r b : ℕ} {f q : (Poly r)[X]}

private theorem shift_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b) (k i : ℕ) :
    ((f * X^k).coeff i).totalDegree ≤ b := by
  rw [coeff_mul_X_pow']
  split
  · apply hf
  · simp

private theorem derivative_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b) (i : ℕ) :
    ((derivative f).coeff i).totalDegree ≤ b := by
  rw [coeff_derivative]
  have h : ((i : Poly r) + 1).totalDegree = 0 := by
    rw [show (i : Poly r) + 1 = MvPolynomial.C ((i : ℚ) + 1) by simp,MvPolynomial.totalDegree_C]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [h,add_zero]; exact hf _)

theorem table_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b) (n l : ℕ) :
    Degree.Mat (table f n l) b := by
  intro i j
  rw [table,Matrix.of_apply]
  split
  · rw [coeff_X_pow]; split <;> simp
  · exact shift_degree hf _ _

theorem num_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b)
    (hq : ∀ i, (q.coeff i).totalDegree ≤ b) (n l i j : ℕ) :
    Degree.Mat (num f q n l i j) (b+b) := by
  intro a c
  rw [num,Matrix.of_apply]
  split
  · rw [coeff_mul]
    apply MvPolynomial.totalDegree_finsetSum_le
    intro p _
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (shift_degree hq _ _) (derivative_degree hf _))
  · exact (table_degree hf _ _ _ _).trans (Nat.le_add_right _ _)

theorem mat_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b)
    (hq : ∀ i, (q.coeff i).totalDegree ≤ b) (n l : ℕ) :
    Degree.Mat (mat f q n l) ((n+l)*(b+b)+((n+l)*b+b)) := by
  intro i j
  rw [mat,Matrix.of_apply,denom]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (num_degree hf hq _ _ _ _).det
      ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (table_degree hf _ _).det (hf _))))

theorem tests_degree (hf : ∀ i, (f.coeff i).totalDegree ≤ b)
    (hq : ∀ i, (q.coeff i).totalDegree ≤ b) (n l i : ℕ) :
    (tests f q n l i).totalDegree ≤ n*((n+l)*(b+b)+((n+l)*b+b)) :=
  (Small.charpolyCoeff_degree (mat_degree hf hq n l) i).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

end FairPCA.Lift
