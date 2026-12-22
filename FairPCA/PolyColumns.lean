import FairPCA.ClearTests

/-! # Polynomial coordinate charts for the eigenvector corrections

The coordinate choices are discrete. Every entry of the cleared
numerator and denominator in a fixed chart is a rational polynomial.
Evaluation commutes with these formulas even at singular Gram matrices.
-/

noncomputable section
namespace FairPCA.Small
open Matrix

structure PolyColumns (σ : Type) (n k a : ℕ) where
  μ : Fin a → MvPolynomial σ ℚ
  chart : Fin a → (Fin (min n (k+1)) ↪o Fin n)
  z : Fin a → Fin (min n (k+1)) → MvPolynomial σ ℚ

namespace PolyColumns

variable {σ : Type} {n k a : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ
variable (v : PolyColumns σ n k a)

def real (φ : P(σ) →+* ℝ) : Columns n k a where
  μ := fun j => φ (v.μ j)
  chart := v.chart
  z := fun j t => φ (v.z j t)

def coordinates (j : Fin a) : Matrix (Fin n) (Fin (min n (k+1))) P(σ) :=
  (1 : Sq P(σ) n).submatrix id (v.chart j)

def gram (A : Sq P(σ) n) (j : Fin a) : Sq P(σ) n :=
  (A - v.μ j • (1 : Sq P(σ) n)) ^ 2 + v.coordinates j * (v.coordinates j)ᵀ

def den (A : Sq P(σ) n) : P(σ) := ∏ j, (v.gram A j).det

def num (A : Sq P(σ) n) : Matrix (Fin n) (Fin a) P(σ) :=
  Matrix.of fun i j =>
    (∏ l ∈ Finset.univ.erase j, (v.gram A l).det) *
    ((v.gram A j).adjugate *ᵥ (v.coordinates j *ᵥ v.z j)) i

variable (φ : P(σ) →+* ℝ) (A : Sq P(σ) n)

theorem map_coordinates (j : Fin a) :
    (v.coordinates j).map φ = coordinateColumns (v.chart j) := by
  change ((1 : Sq P(σ) n).map φ).submatrix id (v.chart j) = _
  rw [Matrix.map_one φ φ.map_zero φ.map_one]
  rfl

theorem map_gram (j : Fin a) :
    (v.gram A j).map φ = (v.real φ).gram (A.map φ) j := by
  have hs : (v.μ j • (1 : Sq P(σ) n)).map φ = φ (v.μ j) • (1 : Sq ℝ n) := by
    ext i l
    by_cases h : i = l <;> simp [h]
  rw [gram, Matrix.map_add φ φ.map_add, Matrix.map_pow, Matrix.map_sub φ φ.map_sub,
    hs, Matrix.map_mul, Matrix.transpose_map, map_coordinates]
  rfl

theorem map_den : φ (v.den A) = (v.real φ).den (A.map φ) := by
  simp only [den, Columns.den, map_prod, RingHom.map_det, RingHom.mapMatrix_apply, map_gram]

theorem map_num : (v.num A).map φ = (v.real φ).num (A.map φ) := by
  ext i j
  have hright : φ ∘ (v.coordinates j *ᵥ v.z j) =
      coordinateColumns (v.chart j) *ᵥ (v.real φ).z j := by
    funext l
    rw [Function.comp_apply, RingHom.map_mulVec, map_coordinates]
    rfl
  have hadj : (v.gram A j).adjugate.map φ = ((v.real φ).gram (A.map φ) j).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, map_gram]
  simp only [num, Columns.num, Matrix.map_apply, Matrix.of_apply, φ.map_mul, map_prod,
    RingHom.map_det, RingHom.mapMatrix_apply, map_gram, RingHom.map_mulVec, hadj, hright]
  rfl

end PolyColumns
end FairPCA.Small
