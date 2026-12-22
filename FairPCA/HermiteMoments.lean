import FairPCA.Basic

/-! # Polynomial remainder formula for the Hermite matrix

The leading coefficient of the remainder of g f' modulo f, divided
by the leading coefficient of f, sums g over all roots of f with
multiplicity. This constructs the matrix over the input field.
-/

noncomputable section
namespace FairPCA.Hermite
open Polynomial

variable {K L : Type} [Field K] [Field L]

def moment (f g : K[X]) : K :=
  ((g * derivative f) % f).coeff (f.natDegree - 1) / f.leadingCoeff

def matrix (f q : K[X]) : Sq K f.natDegree :=
  Matrix.of fun i j => moment f (q * X^(i.val + j.val))

def signature {n : ℕ} (M : Sq ℝ n) : ℤ :=
  (sigPos M.toQuadraticForm' : ℤ) - (sigNeg M.toQuadraticForm' : ℤ)

theorem matrix_symm (f q : K[X]) : (matrix f q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matrix, Matrix.of_apply, Nat.add_comm j.val i.val]

theorem map_moment (φ : K →+* L) (f g : K[X]) :
    φ (moment f g) = moment (f.map φ) (g.map φ) := by
  rw [moment, moment, natDegree_map, leadingCoeff_map, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_mod, coeff_map, map_div₀]

theorem map_matrix_entry (φ : K →+* L) (f q : K[X]) (i j : Fin f.natDegree) :
    φ (matrix f q i j) =
      matrix (f.map φ) (q.map φ) (i.cast (natDegree_map φ).symm)
        (j.cast (natDegree_map φ).symm) := by
  simp only [matrix, Matrix.of_apply, map_moment, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Fin.val_cast]

private theorem remainder_step (g : K[X]) {f : K[X]} (hf : f ≠ 0) (z : K) :
    (g * derivative ((X - C z) * f)) % ((X - C z) * f) =
      C (g.eval z) * f + (X - C z) * ((g * derivative f) % f) := by
  have hn := mul_ne_zero (X_sub_C_ne_zero z) hf
  have hd : (X - C z) * f ∣
      g * derivative ((X - C z) * f) -
        (C (g.eval z) * f + (X - C z) * ((g * derivative f) % f)) := by
    obtain ⟨r,hr⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := g)
    refine ⟨r + (g * derivative f) / f, ?_⟩
    rw [derivative_mul, map_sub, derivative_X, derivative_C]
    linear_combination f * hr - (X - C z) * EuclideanDomain.mod_add_div (g * derivative f) f
  rw [Polynomial.mod_eq_of_dvd_sub hd]
  apply (Polynomial.mod_eq_self_iff hn).mpr
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · rw [degree_mul, degree_mul, degree_X_sub_C]
    exact WithBot.add_lt_add_right (degree_ne_bot.mpr hf) (degree_C_le.trans_lt zero_lt_one)
  · rw [degree_mul, degree_mul, degree_X_sub_C]
    exact WithBot.add_lt_add_left (by simp) (degree_mod_lt _ hf)

theorem moment_step (g : K[X]) {f : K[X]} (hf : f ≠ 0) (z : K) :
    moment ((X - C z) * f) g = g.eval z + moment f g := by
  rw [moment, moment, remainder_step g hf, natDegree_mul (X_sub_C_ne_zero _) hf,
    natDegree_X_sub_C, Nat.add_comm 1, Nat.add_sub_cancel, leadingCoeff_mul,
    leadingCoeff_X_sub_C, one_mul, coeff_add, coeff_C_mul, coeff_natDegree]
  have hz : ((g * derivative f) % f).coeff f.natDegree = 0 :=
    coeff_eq_zero_of_degree_lt (by rw [← degree_eq_natDegree hf]; exact degree_mod_lt _ hf)
  have hstep : ((X - C z) * ((g * derivative f) % f)).coeff f.natDegree =
      ((g * derivative f) % f).coeff (f.natDegree - 1) := by
    cases ha : f.natDegree with
    | zero =>
      rw [ha] at hz
      simp [hz]
    | succ d =>
      rw [ha] at hz
      rw [coeff_X_sub_C_mul, hz, mul_zero, sub_zero, Nat.succ_sub_one]
  rw [hstep, add_div, mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr hf)]

theorem moment_roots (f g : ℂ[X]) :
    moment f g = (f.roots.map (fun z => g.eval z)).sum := by
  by_cases hd : f.natDegree = 0
  · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hd
    simp [moment]
  obtain ⟨z,hz⟩ := (IsAlgClosed.splits f).exists_eval_eq_zero
    (fun h => hd (by simp [natDegree, h]))
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show f.IsRoot z from hz)
  have hn : f ≠ 0 := fun h => hd (by simp [h])
  have hp' : p ≠ 0 := fun h => hn (by rw [hp,h,mul_zero])
  rw [hp] at hn ⊢
  rw [moment_step g hp', moment_roots p g, roots_mul hn, roots_X_sub_C]
  simp
termination_by f.natDegree
decreasing_by
  rw [hp, natDegree_mul (X_sub_C_ne_zero _) hp', natDegree_X_sub_C]
  omega

end FairPCA.Hermite
