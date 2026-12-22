import FairPCA.Basic

/-!
Rational expressions for objectives on the matrix cube. In particular
`min a b` can be written as the negative of the maximum of the two negatives.
The magnitude and Lipschitz estimates are computed separately, so large
constant offsets do not worsen the mesh size for additive objectives.
-/

namespace FairPCA

inductive Expr (n : ℕ) where
  | const (c : ℚ)
  | entry (i j : Fin n)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  | neg (a : Expr n)
  | max (a b : Expr n)
  deriving Repr

namespace Expr
variable {n : ℕ}

def evalQ (e : Expr n) (P : Sq ℚ n) : ℚ :=
  match e with
  | .const c => c
  | .entry i j => P i j
  | .add a b => a.evalQ P + b.evalQ P
  | .mul a b => a.evalQ P * b.evalQ P
  | .neg a => -a.evalQ P
  | .max a b => Max.max (a.evalQ P) (b.evalQ P)

noncomputable def evalR (e : Expr n) (P : Sq ℝ n) : ℝ :=
  match e with
  | .const c => c
  | .entry i j => P i j
  | .add a b => a.evalR P + b.evalR P
  | .mul a b => a.evalR P * b.evalR P
  | .neg a => -a.evalR P
  | .max a b => Max.max (a.evalR P) (b.evalR P)

def bound : Expr n → ℚ
  | .const c => |c|
  | .entry .. => 1
  | .add a b => a.bound + b.bound
  | .mul a b => a.bound * b.bound
  | .neg a => a.bound
  | .max a b => Max.max a.bound b.bound

def lip : Expr n → ℚ
  | .const _ => 0
  | .entry .. => 1
  | .add a b => a.lip + b.lip
  | .mul a b => a.bound * b.lip + a.lip * b.bound
  | .neg a => a.lip
  | .max a b => Max.max a.lip b.lip

theorem cast_eval (e : Expr n) (Q : Sq ℚ n) :
    (e.evalQ Q : ℝ) = e.evalR (toReal Q) := by
  induction e <;> simp_all [evalQ, evalR, toReal]

theorem continuous (e : Expr n) : Continuous e.evalR := by
  induction e with
  | const c => exact continuous_const
  | entry i j => exact (continuous_apply_apply i j)
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg
  | max a b ha hb => exact ha.max hb

theorem bound_nonneg (e : Expr n) : 0 ≤ e.bound := by
  induction e <;> simp only [bound] <;> positivity

theorem lip_nonneg (e : Expr n) : 0 ≤ e.lip := by
  induction e with
  | mul a b ha hb =>
    exact add_nonneg (mul_nonneg a.bound_nonneg hb) (mul_nonneg ha b.bound_nonneg)
  | _ => simp only [lip]; positivity

theorem eval_abs_le (e : Expr n) {P : Sq ℝ n} (hP : ∀ i j, |P i j| ≤ 1) :
    |e.evalR P| ≤ (e.bound : ℝ) := by
  induction e with
  | const c => simp [evalR, bound]
  | entry i j => simpa [evalR, bound] using hP i j
  | add a b ha hb =>
    simp only [evalR, bound, Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
    simp only [evalR, bound, Rat.cast_mul, abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  | neg a ha => simpa [evalR, bound] using ha
  | max a b ha hb =>
    simp only [evalR, bound, Rat.cast_max]
    simpa using (abs_max_sub_max_le_max (a.evalR P) (b.evalR P) 0 0).trans
      (max_le_max (by simpa using ha) (by simpa using hb) :
        Max.max |a.evalR P - 0| |b.evalR P - 0| ≤ Max.max (a.bound : ℝ) (b.bound : ℝ))

theorem lip_bound (e : Expr n) {P Q : Sq ℝ n} (hP : ∀ i j, |P i j| ≤ 1)
    (hQ : ∀ i j, |Q i j| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, |P i j - Q i j| ≤ δ) :
    |e.evalR P - e.evalR Q| ≤ (e.lip : ℝ) * δ := by
  induction e with
  | const c => simp [evalR, lip]
  | entry i j => simpa [evalR, lip] using h i j
  | add a b ha hb =>
    simp only [evalR, lip, Rat.cast_add, add_mul]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ha hb)
  | mul a b ha hb =>
    simp only [evalR, lip, Rat.cast_add, Rat.cast_mul]
    calc
      _ = |a.evalR P * (b.evalR P - b.evalR Q) + (a.evalR P - a.evalR Q) * b.evalR Q| := by
        congr 1
        ring
      _ ≤ |a.evalR P| * |b.evalR P - b.evalR Q| + |a.evalR P - a.evalR Q| * |b.evalR Q| := by
        simpa only [abs_mul] using abs_add_le (a.evalR P * (b.evalR P - b.evalR Q))
          ((a.evalR P - a.evalR Q) * b.evalR Q)
      _ ≤ (a.bound : ℝ) * (b.lip * δ) + (a.lip * δ) * (b.bound : ℝ) :=
        add_le_add (mul_le_mul (a.eval_abs_le hP) hb (abs_nonneg _)
          ((abs_nonneg _).trans (a.eval_abs_le hP)))
          (mul_le_mul ha (b.eval_abs_le hQ) (abs_nonneg _) ((abs_nonneg _).trans ha))
      _ = _ := by ring
  | neg a ha =>
    simp only [evalR, lip, neg_sub_neg, abs_sub_comm (a.evalR Q)]
    exact ha
  | max a b ha hb =>
    simp only [evalR, lip, Rat.cast_max]
    exact (abs_max_sub_max_le_max ..).trans <| max_le
      (ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
      (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ))

end Expr
end FairPCA
