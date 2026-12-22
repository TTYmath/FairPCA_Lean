import FairPCA.Expr
import FairPCA.Projectors

/-! An executable polynomial in the entries of a matrix whose zero set is *exactly*
the required real Grassmannian. This is a feasibility check only, not a
fixed-parameter reduction of quartics to quadratic maps. -/
namespace FairPCA
namespace Expr
variable {n m : ℕ}

def sumFin : {m : ℕ} → (Fin m → Expr n) → Expr n
  | 0, _ => .const 0
  | m+1, f => .add (f 0) (sumFin (m := m) fun i => f i.succ)

theorem eval_sumFin (P : Sq ℝ n) (f : Fin m → Expr n) :
    (sumFin f).evalR P = ∑ i, (f i).evalR P := by
  induction m with
  | zero => simp [sumFin,evalR]
  | succ m ih => rw [sumFin, evalR, Fin.sum_univ_succ, ih]

def diff (a b : Expr n) : Expr n := .add a (.neg b)

def square (a : Expr n) : Expr n := .mul a a

@[simp] theorem eval_diff (a b : Expr n) (P : Sq ℝ n) :
    (a.diff b).evalR P = a.evalR P - b.evalR P := by
  simp [diff, evalR, sub_eq_add_neg]

@[simp] theorem eval_square (a : Expr n) (P : Sq ℝ n) :
    a.square.evalR P = a.evalR P ^ 2 := by simp [square, evalR, sq]

end Expr

open Expr Matrix Finset
variable {n d : ℕ}

def residual (n d : ℕ) : Expr n :=
  .add (.square (.diff (sumFin fun i : Fin n => .entry i i) (.const d)))
    (sumFin fun i : Fin n => sumFin fun j : Fin n =>
      .add (.square (.diff (.entry j i) (.entry i j)))
        (.square (.diff (sumFin fun k : Fin n => .mul (.entry i k) (.entry k j)) (.entry i j))))

theorem eval_residual (P : Sq ℝ n) (d : ℕ) :
    (residual n d).evalR P =
      (P.trace - d)^2 + ∑ i, ∑ j, ((P j i - P i j)^2 + ((P * P) i j - P i j)^2) := by
  simp only [residual, evalR, eval_square, eval_diff, eval_sumFin, Matrix.mul_apply,
    Matrix.trace, Matrix.diag_apply, Rat.cast_natCast]

theorem residual_nonneg (P : Sq ℝ n) (d : ℕ) : 0 ≤ (residual n d).evalR P := by
  rw [eval_residual]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem residual_zero (P : Sq ℝ n) (d : ℕ) :
    (residual n d).evalR P = 0 ↔ IsProjector d P := by
  rw [eval_residual]
  constructor
  · intro hz
    have hn (i j : Fin n) : 0 ≤ (P j i - P i j)^2 + ((P * P) i j - P i j)^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hrow (i : Fin n) := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hn i j)
    obtain ⟨ht, hs⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => hrow i)).mp hz
    have he (i j : Fin n) : P j i = P i j ∧ (P * P) i j = P i j := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)).mp hs i (mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp hi j (mem_univ j)
      simpa [sub_eq_zero] using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hij
    exact ⟨Matrix.ext fun i j => (he i j).1, Matrix.ext fun i j => (he i j).2, by simpa [sub_eq_zero] using ht⟩
  · intro hp
    have hsym (i j : Fin n) : P j i = P i j := by
      exact congrArg (fun A : Sq ℝ n => A i j) hp.1
    simp [hp.2.1,hp.2.2,hsym]

end FairPCA
