import FairPCA.VolumeSearch

/-! # Integer Faddeev–LeVerrier determinant evaluator

The polynomial proof adapts the rational recurrence from the local
SmoothedSDP project (FLRecurrence.lean). Working over ℤ proves each
division exact before the algorithm uses integer division. We compute
the coefficients of det(1 + XA) in increasing order.
-/

namespace FairPCA.VolumeSearch.FL
open Matrix Polynomial Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable section

def pencil (A : Matrix I I ℤ) : Matrix I I ℤ[X] := 1 + (X : ℤ[X]) • A.map C

def B (A : Matrix I I ℤ) (k : ℕ) : Matrix I I ℤ :=
  (pencil A).adjugate.map (fun q => q.coeff k)

def coef (A : Matrix I I ℤ) (k : ℕ) : ℤ := (pencil A).det.coeff k

theorem derivative_det (M : Matrix I I ℤ[X]) :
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

variable (A : Matrix I I ℤ)

private theorem pencil_zero :
    (constantCoeff : ℤ[X] →+* ℤ).mapMatrix (pencil A) = 1 := by
  ext i j
  by_cases h : i = j <;>
    simp [pencil, Matrix.one_apply, h, smul_eq_mul, constantCoeff_apply]

theorem B_zero : B A 0 = 1 := by
  change (constantCoeff : ℤ[X] →+* ℤ).mapMatrix (pencil A).adjugate = _
  rw [RingHom.map_adjugate, pencil_zero, adjugate_one]

theorem coef_zero : coef A 0 = 1 := by
  change (constantCoeff : ℤ[X] →+* ℤ) (pencil A).det = _
  rw [RingHom.map_det, pencil_zero, det_one]

omit [Fintype I] in
private theorem pencil_derivative : (pencil A).map derivative = A.map C := by
  ext i j
  by_cases h : i = j <;>
    simp [pencil, h, smul_eq_mul, derivative_mul]

theorem coef_exact (k : ℕ) :
    coef A (k + 1) * ((k : ℤ) + 1) = (A * B A k).trace := by
  rw [coef, ← coeff_derivative, derivative_det, pencil_derivative]
  simp only [trace, diag_apply, mul_apply, B, map_apply, finsetSum_coeff, coeff_C_mul]

theorem coef_succ (k : ℕ) :
    coef A (k + 1) = (A * B A k).trace / ((k : ℤ) + 1) := by
  rw [← coef_exact, Int.mul_ediv_cancel _ (by omega)]

theorem B_succ (k : ℕ) :
    B A (k + 1) = coef A (k + 1) • (1 : Matrix I I ℤ) - A * B A k := by
  rw [eq_sub_iff_add_eq]
  have hm : (pencil A).adjugate + (X : ℤ[X]) • (A.map C * (pencil A).adjugate) =
      (pencil A).det • (1 : Matrix I I ℤ[X]) := by
    rw [← mul_adjugate]
    unfold pencil
    rw [add_mul, one_mul, smul_mul_assoc]
  ext i j
  have h := congrArg (fun M : Matrix I I ℤ[X] => (M i j).coeff (k + 1)) hm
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


variable {n : ℕ}

/-- Materialize entries to avoid repeated evaluation of matrix products. -/
@[noinline] def materialize (M : Sq ℤ n) : Sq ℤ n × ℕ :=
  let rows := Array.ofFn fun i => Array.ofFn fun j => M i j
  (Matrix.of fun i j =>
    let row := rows[i.val]'(by simp [rows])
    row[j.val]'(by simp [row, rows]), n)

-- Keep the matrix in a product until the table has been computed. A
-- matrix-valued definition alone can be eta-expanded by the compiler,
-- recomputing the entire array when reading a single entry.
@[simp] theorem materialize_eq (M : Sq ℤ n) : materialize M = (M,n) := by
  apply Prod.ext
  · ext i j
    simp [materialize]
  · rfl

def cache (M : Sq ℤ n) : Sq ℤ n := (materialize M).1

@[simp] theorem cache_eq (M : Sq ℤ n) : cache M = M := by
  simp [cache]

/-- A single product, one trace, one exact division and one matrix
update per round. Matrix entries are cached eagerly in arrays. -/
def compute (A : Sq ℤ n) : ℕ → Sq ℤ n × ℤ
  | 0 => (1, 1)
  | k+1 =>
    let prev := compute A k
    let prod := (materialize (A * prev.1)).1
    let c := prod.trace / ((k : ℤ) + 1)
    ((materialize (c • (1 : Sq ℤ n) - prod)).1, c)

theorem compute_spec (A : Sq ℤ n) (k : ℕ) :
    compute A k = (B A k, coef A k) := by
  induction k with
  | zero => rw [compute, B_zero, coef_zero]
  | succ k ih => simp only [compute, ih, materialize_eq, B_succ, coef_succ]

def det (A : Sq ℤ n) : ℤ := (compute (materialize A).1 n).2

theorem det_correct (A : Sq ℤ n) : det A = A.det := by
  rw [det, materialize_eq, compute_spec]
  simpa only [Fintype.card_fin] using coef_last A

def evaluator : Evaluator := ⟨fun _ A => det A, fun _ A => det_correct A⟩

end FairPCA.VolumeSearch.FL
