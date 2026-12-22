import FairPCA.HermiteSolve

/-!
# A fixed-size formula for a real Hermite matrix entry

The triangular system from `HermiteSolve` is valid for real coefficients,
including the irrational specializations that occur in a projection.
Separating the dimensions from the arguments of `entry` lets us use
one rational expression throughout each degree stratum.
-/

noncomputable section
namespace FairPCA.Projection.Cramer
open Polynomial Matrix FairPCA.Hermite

def divisionMatrix (f : ℝ[X]) (l : ℕ) : Sq ℝ (f.natDegree + l) :=
  Matrix.of fun i j =>
    if j.val < f.natDegree then (X ^ j.val : ℝ[X]).coeff i.val
    else (f * X^(j.val - f.natDegree)).coeff i.val

theorem divisionMatrix_det {f : ℝ[X]} (hf : f ≠ 0) (l : ℕ) :
    (divisionMatrix f l).det ≠ 0 := by
  have ht : (divisionMatrix f l).BlockTriangular id := by
    intro i j hij
    change j.val < i.val at hij
    rw [divisionMatrix, Matrix.of_apply]
    split
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_mul_X_pow _ hf]; omega)
  rw [Matrix.det_of_upperTriangular ht]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [divisionMatrix, Matrix.of_apply]
  split
  · simp
  · rw [coeff_mul_X_pow', if_pos (by omega),
      show i.val - (i.val - f.natDegree) = f.natDegree by omega, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hf

def solution (f g : ℝ[X]) (l : ℕ) (j : Fin (f.natDegree+l)) : ℝ :=
  if j.val < f.natDegree then (g % f).coeff j.val
  else (g / f).coeff (j.val - f.natDegree)

theorem divisionMatrix_solution {f g : ℝ[X]} {l : ℕ} (hf : 0 < f.natDegree)
    (hg : g.natDegree < l) :
    divisionMatrix f l *ᵥ solution f g l = fun i => g.coeff i.val := by
  have hr := (g % f).as_sum_range_C_mul_X_pow' (natDegree_mod_lt _ hf.ne')
  have hq := (g / f).as_sum_range_C_mul_X_pow'
    ((natDegree_le_natDegree (degree_div_le g f)).trans_lt hg)
  have he := EuclideanDomain.mod_add_div g f
  rw [hr, hq, Finset.mul_sum] at he
  funext i
  change (∑ j, divisionMatrix f l i j * solution f g l j) = g.coeff i.val
  rw [Fin.sum_univ_add]
  have hc := congrArg (fun p : ℝ[X] => p.coeff i.val) he
  rw [coeff_add, finsetSum_coeff, finsetSum_coeff,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hc
  refine Eq.trans ?_ hc
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [divisionMatrix, Matrix.of_apply, solution, Fin.val_castAdd, if_pos j.isLt,
      coeff_C_mul]
    rw [mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [divisionMatrix, Matrix.of_apply, solution, Fin.val_natAdd,
      Nat.not_lt.mpr (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left]
    rw [mul_left_comm f, coeff_C_mul, mul_comm]

theorem remainder_cramer {f g : ℝ[X]} {l : ℕ} (hf : 0 < f.natDegree)
    (hg : g.natDegree < l) (i : Fin (f.natDegree+l)) (hi : i.val < f.natDegree) :
    (g % f).coeff i.val =
      ((divisionMatrix f l).updateCol i (fun j => g.coeff j.val)).det /
        (divisionMatrix f l).det := by
  have hn : f ≠ 0 := fun h => by simp [h] at hf
  rw [← cramer_apply, ← divisionMatrix_solution hf hg, cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (divisionMatrix_det hn _)]
  simp only [solution, if_pos hi]

def bound (f q : ℝ[X]) := q.natDegree + 3*f.natDegree + 1

def rhs (f q : ℝ[X]) (i j : Fin f.natDegree) :=
  q * X^(i.val+j.val) * derivative f

theorem rhs_bound (f q : ℝ[X]) (i j : Fin f.natDegree) :
    (rhs f q i j).natDegree < bound f q := by
  unfold rhs bound
  apply natDegree_mul_le.trans_lt
  apply (Nat.add_le_add natDegree_mul_le (natDegree_derivative_le f)).trans_lt
  rw [natDegree_X_pow]
  omega

def divisionTable (f : ℝ[X]) (d l : ℕ) : Sq ℝ (d+l) :=
  Matrix.of fun i j =>
    if j.val < d then (X ^ j.val : ℝ[X]).coeff i.val
    else (f * X^(j.val - d)).coeff i.val

def numerator (f q : ℝ[X]) (d l i j : ℕ) : Sq ℝ (d+l) :=
  Matrix.of fun a b =>
    if b.val = d - 1 then (q * X^(i+j) * derivative f).coeff a.val
    else divisionTable f d l a b

def entry (f q : ℝ[X]) (d l i j : ℕ) : ℝ :=
  (numerator f q d l i j).det / (divisionTable f d l).det / f.coeff d

end FairPCA.Projection.Cramer
