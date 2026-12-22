import FairPCA.MatrixHeight
import FairPCA.PolyColumns

/-! # Coefficient bounds for the cleared coordinate charts

The eigenvalue and coordinate parameters are variables of weight zero.
Only the shifted input matrix depends on the data height. The bounds
are polynomial in the dimension, column count and input weight.
-/

namespace FairPCA.Small.PolyColumns

open Matrix Height
variable {σ : Type} {n k a D w : ℕ}

def gramHeight (n w : ℕ) := 2*(w+1+n)+1
def detHeight (n w : ℕ) := n * gramHeight n w + n*n
def denHeight (n a w : ℕ) := a * detHeight n w
def numHeight (n a w : ℕ) := denHeight n a w + (detHeight n w + n + n)

theorem gramHeight_mono {m v : ℕ} (hn : n ≤ m) (hw : w ≤ v) :
    gramHeight n w ≤ gramHeight m v := by
  unfold gramHeight
  gcongr

theorem detHeight_mono {m v : ℕ} (hn : n ≤ m) (hw : w ≤ v) :
    detHeight n w ≤ detHeight m v := by
  unfold detHeight gramHeight
  gcongr

theorem denHeight_mono {m b v : ℕ} (hn : n ≤ m) (ha : a ≤ b) (hw : w ≤ v) :
    denHeight n a w ≤ denHeight m b v :=
  Nat.mul_le_mul ha (detHeight_mono hn hw)

theorem numHeight_mono {m b v : ℕ} (hn : n ≤ m) (ha : a ≤ b) (hw : w ≤ v) :
    numHeight n a w ≤ numHeight m b v :=
  Nat.add_le_add (denHeight_mono hn ha hw)
    (Nat.add_le_add (Nat.add_le_add (detHeight_mono hn hw) hn) hn)

variable (v : PolyColumns σ n k a) {A : Sq (MvPolynomial σ ℚ) n}

theorem coordinates_height (j : Fin a) : Mat D (v.coordinates j) 0 :=
  fun i t => Mat.one i (v.chart j t)

theorem gram_height (hA : Mat D A w) (hμ : ∀ i, Good D (v.μ i) 0)
    (j : Fin a) : Mat D (v.gram A j) (gramHeight n w) := by
  have hs : Mat D (v.μ j • (1 : Sq (MvPolynomial σ ℚ) n)) w :=
    (Mat.one.scale (hμ j)).mono (Nat.zero_le _)
  have he := v.coordinates_height (D := D) j
  exact ((hA.sub hs).pow 2).add ((he.mul he.transpose).mono (by omega))

theorem den_height (hA : Mat D A w) (hμ : ∀ i, Good D (v.μ i) 0) :
    Good D (v.den A) (denHeight n a w) := by
  have h := Good.prod Finset.univ (fun i => (v.gram A i).det)
    (fun i _ => (v.gram_height hA hμ i).det)
  simpa only [den, denHeight, detHeight, Finset.card_univ, Fintype.card_fin] using h

/-- Excluding the current column from the product leaves room for its
adjugate in the same budget of a determinant factors. -/
theorem num_height_sharp (hA : Mat D A w) (hμ : ∀ i, Good D (v.μ i) 0)
    (hz : ∀ i t, Good D (v.z i t) 0) :
    Mat D (v.num A) (denHeight n a w + n + n) := by
  intro i j
  have hp := Good.prod (Finset.univ.erase j) (fun l => (v.gram A l).det)
    (fun l _ => (v.gram_height hA hμ l).det)
  have hc : (Finset.univ.erase j).card + 1 = a := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ j)
  have hx := (v.coordinates_height j).mulVec (hz j)
  have hr := (v.gram_height hA hμ j).adjugate.mulVec hx i
  rw [num, Matrix.of_apply]
  apply (hp.mul hr).mono
  have he := congrArg (fun x => x * detHeight n w) hc
  rw [Nat.add_mul, one_mul] at he
  unfold denHeight detHeight
  unfold detHeight at he
  omega

theorem num_height (hA : Mat D A w) (hμ : ∀ i, Good D (v.μ i) 0)
    (hz : ∀ i t, Good D (v.z i t) 0) :
    Mat D (v.num A) (numHeight n a w) :=
  (v.num_height_sharp hA hμ hz).mono (by unfold numHeight; omega)

end FairPCA.Small.PolyColumns
