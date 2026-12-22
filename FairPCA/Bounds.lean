import FairPCA.Expr
import FairPCA.Recovery

/-!
# Computable objective bounds on the radius-two cube

The change of variables `X = 2 Y` reuses the certified expression bounds on
the unit cube. The common rational radius dominates both the objective
magnitude and a Lipschitz constant for the Euclidean operator norm.
-/

namespace FairPCA
open Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

theorem abs_entry_le_operatorNorm (A : Sq ℝ n) (i j : Fin n) :
    |A i j| ≤ operatorNorm A := by
  have h := l2_opNorm_mulVec A (PiLp.single 2 j (1 : ℝ))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  have he := (PiLp.norm_apply_le _ i).trans h
  change ‖(A *ᵥ Pi.single j 1) i‖ ≤ ‖A‖ at he
  rw [mulVec_single_one, col_apply, Real.norm_eq_abs] at he
  exact he

theorem entries_lt_two {P A : Sq ℝ n} {d : ℕ} (hp : IsProjector d P)
    (h : operatorNorm (A - P) < 1) : ∀ i j, |A i j| < 2 := by
  intro i j
  have he := (abs_entry_le_operatorNorm (A - P) i j).trans_lt h
  rw [Matrix.sub_apply] at he
  calc
    |A i j| = |(A i j - P i j) + P i j| := by rw [sub_add_cancel]
    _ ≤ |A i j - P i j| + |P i j| := abs_add_le _ _
    _ < 2 := by linarith [hp.entry_le i j]

namespace Expr

def doubled : Expr n → Expr n
  | .const c => .const c
  | .entry i j => .add (.entry i j) (.entry i j)
  | .add a b => .add a.doubled b.doubled
  | .mul a b => .mul a.doubled b.doubled
  | .neg a => .neg a.doubled
  | .max a b => .max a.doubled b.doubled

private noncomputable def halfMatrix (A : Sq ℝ n) : Sq ℝ n :=
  Matrix.of fun i j => A i j / 2

private theorem doubled_correct (e : Expr n) (A : Sq ℝ n) :
    e.doubled.evalR (halfMatrix A) = e.evalR A := by
  induction e with
  | entry i j => simp [doubled, evalR, halfMatrix, add_halves]
  | _ => simp_all [doubled, evalR]

private theorem halfMatrix_bound {A : Sq ℝ n} (hA : ∀ i j, |A i j| < 2) :
    ∀ i j, |halfMatrix A i j| ≤ 1 := by
  intro i j
  rw [halfMatrix, of_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [hA i j]

/-- An executable bound for arbitrary rational expression syntax. -/
def radius (e : Expr n) : ℚ := 1 + e.doubled.bound + e.doubled.lip

theorem one_le_radius (e : Expr n) : (1 : ℝ) ≤ e.radius := by
  exact_mod_cast (show (1 : ℚ) ≤ e.radius by
    unfold radius
    linarith [e.doubled.bound_nonneg, e.doubled.lip_nonneg])

theorem abs_lt_radius (e : Expr n) {A : Sq ℝ n} (hA : ∀ i j, |A i j| < 2) :
    |e.evalR A| < (e.radius : ℝ) := by
  rw [← doubled_correct e A]
  apply (e.doubled.eval_abs_le (halfMatrix_bound hA)).trans_lt
  exact_mod_cast (show e.doubled.bound < e.radius by
    unfold radius
    linarith [e.doubled.lip_nonneg])

theorem op_lip (e : Expr n) {A P : Sq ℝ n} (hA : ∀ i j, |A i j| < 2)
    (hP : ∀ i j, |P i j| < 2) :
    |e.evalR A - e.evalR P| ≤ (e.radius : ℝ) * operatorNorm (A - P) := by
  have hδ : 0 ≤ operatorNorm (A - P) := norm_nonneg _
  have he (i j) : |halfMatrix A i j - halfMatrix P i j| ≤ operatorNorm (A - P) := by
    have h := abs_entry_le_operatorNorm (A - P) i j
    rw [Matrix.sub_apply] at h
    rw [halfMatrix, halfMatrix, of_apply, of_apply, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [← doubled_correct e A, ← doubled_correct e P]
  apply (e.doubled.lip_bound (halfMatrix_bound hA) (halfMatrix_bound hP) hδ he).trans
  refine mul_le_mul_of_nonneg_right ?_ hδ
  exact_mod_cast (show e.doubled.lip ≤ e.radius by
    unfold radius
    linarith [e.doubled.bound_nonneg])

end Expr
end FairPCA
