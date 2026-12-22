import FairPCA.PolyTests
import FairPCA.FilterHeight
import FairPCA.ColumnHeight

/-! # Common coefficient bound for the cleared matrix and denominator

The two sets of correction columns share a budget of k+1 determinants.
Their squared denominators enter together, so the column counts need
only be charged once before doubling the resulting weight.
-/

namespace FairPCA.Systems

open Small Height Matrix
variable {σ : Type} {n k a b m h D w u : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

def clearedWeight (n k F w u : ℕ) :=
  let t := u + F*(w+n) + (F+1) + 1
  t + (n*t+n*n) + 2*PolyColumns.denHeight n (k+1) w + 4*n + (k+1) + 1 + 1

theorem clearedWeight_mono {n' k' F F' w' u' : ℕ}
    (hn : n ≤ n') (hk : k ≤ k') (hF : F ≤ F') (hw : w ≤ w') (hu : u ≤ u') :
    clearedWeight n k F w u ≤ clearedWeight n' k' F' w' u' := by
  unfold clearedWeight PolyColumns.denHeight PolyColumns.detHeight PolyColumns.gramHeight
  dsimp only
  gcongr

theorem num_den_height (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b)
    {A : Sq P(σ) n} (R : ℚ) (hA : Mat D A w)
    (hx : ∀ i, Good D (X.μ i) 0) (hxz : ∀ i j, Good D (X.z i j) 0)
    (hy : ∀ i, Good D (Y.μ i) 0) (hyz : ∀ i j, Good D (Y.z i j) 0)
    (hf : a+b ≤ k+1) {F : ℕ} (hF : 2*h*(m+1) ≤ F)
    (hp : ∀ i, Good D (MvPolynomial.C ((filterPoly R m h).coeff i) : P(σ)) u) :
    Good D (clearedDen X Y A R m h) (clearedWeight n k F w u) ∧
    Mat D (clearedNum X Y A R m h) (clearedWeight n k F w u) := by
  let t := u + F*(w+n) + (F+1) + 1
  have ht : filterDenWeight n m h w u ≤ t := by
    unfold filterDenWeight t
    gcongr
  have hdet := ((filterDenPoly_height R m h hA hp).mono ht).det
  have hnum : Mat D (filterNumPoly R m h A) (t+(n*t+n*n)+n) := by
    apply (filterNumPoly_height R m h hA hp).mono
    unfold filterNumWeight
    dsimp only
    gcongr
  have hxy : PolyColumns.denHeight n a w + PolyColumns.denHeight n b w ≤
      PolyColumns.denHeight n (k+1) w := by
    unfold PolyColumns.denHeight
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hf
  have hx' := (X.den_height hA hx).pow 2
  have hy' := (Y.den_height hA hy).pow 2
  have hc := hx'.mul hy'
  have hX := X.num_height_sharp hA hx hxz
  have hY := Y.num_height_sharp hA hy hyz
  have hr : Mat D (-(Y.den A ^ 2 • (X.num A * (X.num A)ᵀ)) +
      X.den A ^ 2 • (Y.num A * (Y.num A)ᵀ))
      (2*PolyColumns.denHeight n (k+1) w + 4*n + (k+1) + 1) :=
    (((hX.mul hX.transpose).scale hy').neg.mono (by omega)).add
      (((hY.mul hY.transpose).scale hx').mono (by omega))
  change Good D _ (t+(n*t+n*n)+2*PolyColumns.denHeight n (k+1) w+4*n+(k+1)+1+1) ∧
    Mat D _ (t+(n*t+n*n)+2*PolyColumns.denHeight n (k+1) w+4*n+(k+1)+1+1)
  refine ⟨(hdet.mul hc).mono (by omega), ?_⟩
  exact ((hnum.scale hc).mono (by omega)).add ((hr.scale hdet).mono (by omega))

end FairPCA.Systems
