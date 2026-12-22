import FairPCA.ProjectionLocal

/-!
# Polynomial operations within a fixed specialization profile

On a fixed set, multiplying, differentiating and taking a fixed power
preserve the rational formula for each coefficient. These operations
require no additional sign tests.
-/

noncomputable section
namespace FairPCA.Projection
open Polynomial

def LocalPoly {r : ℕ} (s : Set (Point r)) (f : Point r → ℝ[X]) : Prop :=
  ∀ i, LocalRat s (fun x => (f x).coeff i)

namespace LocalPoly
variable {r : ℕ} {s : Set (Point r)} {f g : Point r → ℝ[X]}

theorem coeff (hf : LocalPoly s f) (i : ℕ) :
    LocalRat s (fun x => (f x).coeff i) := hf i

theorem congr (hf : LocalPoly s f) (he : ∀ x ∈ s, f x = g x) : LocalPoly s g :=
  fun i => (hf i).congr (fun x hx => congrArg (fun p : ℝ[X] => p.coeff i) (he x hx))

theorem one : LocalPoly s (fun _ => (1 : ℝ[X])) := by
  intro i
  by_cases hi : i = 0
  · simp only [coeff_one, if_pos hi]
    exact LocalRat.one
  · simp only [coeff_one, if_neg hi]
    exact LocalRat.zero

theorem X : LocalPoly s (fun _ => (Polynomial.X : ℝ[X])) := by
  intro i
  by_cases hi : 1 = i
  · simp only [coeff_X, if_pos hi]
    exact LocalRat.one
  · simp only [coeff_X, if_neg hi]
    exact LocalRat.zero

theorem C {a : Point r → ℝ} (ha : LocalRat s a) :
    LocalPoly s (fun x => Polynomial.C (a x)) := by
  intro i
  by_cases hi : i = 0
  · simp only [coeff_C, if_pos hi]
    exact ha
  · simp only [coeff_C, if_neg hi]
    exact LocalRat.zero

theorem sub (hf : LocalPoly s f) (hg : LocalPoly s g) : LocalPoly s (fun x => f x - g x) := by
  intro i
  simp only [coeff_sub]
  exact (hf i).sub (hg i)

theorem mul (hf : LocalPoly s f) (hg : LocalPoly s g) : LocalPoly s (fun x => f x * g x) := by
  intro i
  simp only [coeff_mul]
  exact LocalRat.sum (Finset.antidiagonal i)
    (f := fun x j => (f x).coeff j.1 * (g x).coeff j.2)
    (fun j _ => (hf j.1).mul (hg j.2))

theorem pow (hf : LocalPoly s f) (n : ℕ) : LocalPoly s (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem derivative (hf : LocalPoly s f) : LocalPoly s (fun x => Polynomial.derivative (f x)) := by
  intro i
  simp only [coeff_derivative]
  exact (hf (i+1)).mul ((LocalRat.natCast i).add LocalRat.one)

end LocalPoly
end FairPCA.Projection

