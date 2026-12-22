-- Adapted from SmoothedSDPLean, SmoothedSDP/FLRecurrence.lean.
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Positivity

/-!
# Faddeev–LeVerrier recurrence over the rationals

We work with the coefficients of det(1 + X A), so the last coefficient
is the determinant without a sign correction. The polynomial form of
Jacobi's formula follows by differentiating each column in turn.
-/

namespace FairPCA.Machine.FL
open Matrix Polynomial Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable section

def pencil (A : Matrix I I ℚ) : Matrix I I ℚ[X] := 1 + (X : ℚ[X]) • A.map C

def B (A : Matrix I I ℚ) (k : ℕ) : Matrix I I ℚ :=
  (pencil A).adjugate.map (fun q => q.coeff k)

def coef (A : Matrix I I ℚ) (k : ℕ) : ℚ := (pencil A).det.coeff k

theorem derivative_det (M : Matrix I I ℚ[X]) :
    derivative M.det = (M.map derivative * M.adjugate).trace := by
  rw [trace_mul_comm, trace]
  have hc (i : I) : (M.adjugate * M.map derivative).diag i =
      (M.updateCol i (fun j => derivative (M j i))).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [hc, det_apply', derivative_sum, derivative_mul, derivative_intCast, zero_mul,
    zero_add, derivative_prod_finset, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ i), updateCol_self]
  congr 1
  exact prod_congr rfl fun j hj => (updateCol_ne (mem_erase.mp hj).1).symm

variable (A : Matrix I I ℚ)

private theorem pencil_zero :
    (constantCoeff : ℚ[X] →+* ℚ).mapMatrix (pencil A) = 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [pencil, Matrix.one_apply, h, smul_eq_mul, constantCoeff_apply]

theorem B_zero : B A 0 = 1 := by
  change (constantCoeff : ℚ[X] →+* ℚ).mapMatrix (pencil A).adjugate = _
  rw [RingHom.map_adjugate, pencil_zero, adjugate_one]

theorem coef_zero : coef A 0 = 1 := by
  change (constantCoeff : ℚ[X] →+* ℚ) (pencil A).det = _
  rw [RingHom.map_det, pencil_zero, det_one]

omit [Fintype I] in
private theorem pencil_derivative : (pencil A).map derivative = A.map C := by
  ext i j
  by_cases h : i = j <;>
    simp [pencil, h, smul_eq_mul, derivative_mul]

theorem coef_succ (k : ℕ) :
    coef A (k + 1) = (A * B A k).trace / ((k : ℚ) + 1) := by
  rw [eq_div_iff (by positivity), coef, ← coeff_derivative, derivative_det, pencil_derivative]
  simp only [trace, diag_apply, mul_apply, B, map_apply, finsetSum_coeff, coeff_C_mul]

theorem B_succ (k : ℕ) :
    B A (k + 1) = coef A (k + 1) • (1 : Matrix I I ℚ) - A * B A k := by
  rw [eq_sub_iff_add_eq]
  have hm : (pencil A).adjugate + (X : ℚ[X]) • (A.map C * (pencil A).adjugate) =
      (pencil A).det • (1 : Matrix I I ℚ[X]) := by
    rw [← mul_adjugate]
    unfold pencil
    rw [add_mul, one_mul, smul_mul_assoc]
  ext i j
  have h := congrArg (fun M : Matrix I I ℚ[X] => (M i j).coeff (k + 1)) hm
  by_cases hij : i = j <;>
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij,
      if_true, if_false, mul_zero, mul_one, coeff_zero, coeff_add, coeff_X_mul, mul_apply,
      finsetSum_coeff, coeff_C_mul, Matrix.map_apply, B, coef] using h

theorem coef_last : coef A (Fintype.card I) = A.det := by
  rw [coef, pencil, coeff_det_one_add_X_smul_eq_sum_minors,
    ← card_univ, powersetCard_self, sum_singleton]
  exact det_submatrix_equiv_self
    (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ univ) mem_univ) A

end

end FairPCA.Machine.FL
