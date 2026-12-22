import FairPCA.Degree
import FairPCA.PolyColumns

/-! # Total degrees in a fixed eigenvector chart

Each Gram entry is quadratic. In a numerator column, one adjugate
replaces exactly one determinant in the product. This gives a bound
of twice the product of the dimension and column count, plus one for
the right-hand side.
-/

namespace FairPCA.Small.PolyColumns
open Matrix MvPolynomial Degree
variable {σ : Type} {n k a : ℕ}
variable (v : PolyColumns σ n k a) {A : Sq (MvPolynomial σ ℚ) n}

theorem coordinates_degree (j : Fin a) : Mat (v.coordinates j) 0 :=
  fun i t => Mat.one i (v.chart j t)

theorem gram_degree (hA : Mat A 1) (hμ : ∀ i, (v.μ i).totalDegree ≤ 1)
    (j : Fin a) : Mat (v.gram A j) 2 := by
  have hs : Mat (v.μ j • (1 : Sq (MvPolynomial σ ℚ) n)) 1 :=
    Mat.one.scale (hμ j)
  have he := v.coordinates_degree j
  exact ((hA.sub hs).pow 2).add ((he.mul he.transpose).mono (by decide))

theorem den_degree (hA : Mat A 1) (hμ : ∀ i, (v.μ i).totalDegree ≤ 1) :
    (v.den A).totalDegree ≤ a * (n*2) := by
  have h := Degree.prod (s := Finset.univ) (f := fun i => (v.gram A i).det)
    (fun i _ => (v.gram_degree hA hμ i).det)
  simpa only [den, Finset.card_univ, Fintype.card_fin] using h

theorem num_degree_sharp (hA : Mat A 1) (hμ : ∀ i, (v.μ i).totalDegree ≤ 1)
    (hz : ∀ i t, (v.z i t).totalDegree ≤ 1) :
    Mat (v.num A) (a*(n*2) + 1) := by
  intro i j
  have hp := Degree.prod (s := Finset.univ.erase j) (f := fun l => (v.gram A l).det)
    (fun l _ => (v.gram_degree hA hμ l).det)
  have hc : (Finset.univ.erase j).card + 1 = a := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ j)
  have hx := (v.coordinates_degree j).mulVec (hz j)
  have hr := (v.gram_degree hA hμ j).adjugate.mulVec hx i
  rw [num, Matrix.of_apply]
  apply (totalDegree_mul _ _).trans
  apply (Nat.add_le_add hp hr).trans
  have he := congrArg (fun x => x * (n*2)) hc
  rw [Nat.add_mul, one_mul] at he
  omega

theorem num_degree (hA : Mat A 1) (hμ : ∀ i, (v.μ i).totalDegree ≤ 1)
    (hz : ∀ i t, (v.z i t).totalDegree ≤ 1) :
    Mat (v.num A) (a*(n*2) + (n*2+1)) :=
  (v.num_degree_sharp hA hμ hz).mono (by omega)

end FairPCA.Small.PolyColumns
