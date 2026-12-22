import FairPCA.ProjectionLocalPoly
import FairPCA.ProjectionProfiles

/-!
# Local rational formulas for the radius and query

On any set where a nonzero polynomial has fixed degree its leading
coefficient stays nonzero. The same rational radius formula therefore
works throughout the set. Query products need no such assumption.
-/
noncomputable section
namespace FairPCA.Projection
open Sample Polynomial SignQueries
open scoped Classical
variable {r m d : ℕ} {s : Set (Point r)}

theorem slice_local (p : Poly (r+1)) :
    LocalPoly s (fun x => slice (Rat.castHom ℝ) x p) := by
  intro i
  simp only [slice, coeff_map]
  exact LocalRat.value ((MvPolynomial.finSuccEquiv ℚ r p).coeff i)

theorem query_local (B : Family (r+1) m) (e : Pattern m) :
    LocalPoly s (fun x => queryPoly (family B x) e) := by
  unfold queryPoly
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact LocalPoly.one
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((slice_local (atomAt B i).2).pow (e i).val).mul ih

theorem radius_local {f : Point r → ℝ[X]} (hf : LocalPoly s f)
    (hn : ∀ x ∈ s, f x ≠ 0) (n : ℕ) (hd : ∀ x ∈ s, (f x).natDegree = n) :
    LocalRat s (fun x => radius (f x)) := by
  have hc (x) (hx : x ∈ s) : (f x).coeff n = (f x).leadingCoeff := by
    rw [← hd x hx,coeff_natDegree]
  have hne (x) (hx : x ∈ s) : (f x).coeff n ≠ 0 :=
    (hc x hx).symm ▸ leadingCoeff_ne_zero.mpr (hn x hx)
  have hsum := LocalRat.sum (s := s) (Finset.range n)
    (f := fun x i => 1 + ((f x).coeff i / (f x).coeff n)^2)
    (fun i _ => LocalRat.one.add (((hf i).div (hf n) hne).pow 2))
  refine (hsum.add LocalRat.one).congr ?_
  intro x hx
  simp only [radius,hd x hx,hc x hx]

end FairPCA.Projection
