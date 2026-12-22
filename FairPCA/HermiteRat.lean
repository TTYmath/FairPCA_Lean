import FairPCA.Hermite

/-! # Hermite queries over a subfield of the reals

All matrix entries can be formed in the coefficient field before
extending scalars. In particular, rational inputs give a rational
matrix even when none of the real roots is rational.
-/

noncomputable section
namespace FairPCA.Hermite
open Polynomial

variable {K : Type} [Field K]

private def sized (n : ℕ) (f q : K[X]) : Sq K n :=
  Matrix.of fun i j => moment f (q * X^(i.val + j.val))

private theorem signature_sized {n : ℕ} (f q : ℝ[X]) (hn : f.natDegree = n) :
    signature (sized n f q) = ∑ x ∈ f.roots.toFinset, sign (q.eval x) := by
  subst n
  exact signature_real f q

theorem signature_map (φ : K →+* ℝ) (f q : K[X]) :
    signature ((matrix f q).map φ) =
      ∑ x ∈ (f.map φ).roots.toFinset, sign ((q.map φ).eval x) := by
  have he : (matrix f q).map φ = sized f.natDegree (f.map φ) (q.map φ) := by
    ext i j
    simp only [matrix, sized, Matrix.map_apply, Matrix.of_apply, map_moment,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rw [he]
  exact signature_sized _ _ (natDegree_map _)

theorem signature_rational (f q : ℚ[X]) :
    signature (toReal (matrix f q)) =
      ∑ x ∈ (f.map (Rat.castHom ℝ)).roots.toFinset, sign ((q.map (Rat.castHom ℝ)).eval x) :=
  signature_map _ _ _

end FairPCA.Hermite
