import FairPCA.ProjectionLocalEntry
import FairPCA.FilterDegree
import FairPCA.SampleTime

/-! # Polynomial signature tests with a fixed Cramer denominator

The sampler's degree is known only on the branch being examined.
Every formula below is a polynomial, hence evaluable even off that branch.
On the branch, clearing both Cramer denominators scales the Hermite
matrix by the square of a nonzero scalar and preserves its signature.
-/
noncomputable section
namespace FairPCA.Lift
open Polynomial Projection

variable {K L : Type} [CommRing K] [CommRing L]

def table (f : K[X]) (n l : ℕ) : Sq K (n+l) :=
  Matrix.of fun a b =>
    if b.val < n then (X ^ b.val : K[X]).coeff a.val
    else (f * X^(b.val - n)).coeff a.val

def num (f q : K[X]) (n l i j : ℕ) : Sq K (n+l) :=
  Matrix.of fun a b =>
    if b.val = n - 1 then (q * X^(i+j) * derivative f).coeff a.val
    else table f n l a b

def denom (f : K[X]) (n l : ℕ) := (table f n l).det * f.coeff n

def mat (f q : K[X]) (n l : ℕ) : Sq K n :=
  Matrix.of fun i j => (num f q n l i.val j.val).det * denom f n l

def tests (f q : K[X]) (n l i : ℕ) : K := (mat f q n l).charpoly.coeff i

theorem map_table (φ : K →+* L) (f : K[X]) (n l : ℕ) :
    (table f n l).map φ = table (f.map φ) n l := by
  ext a b
  simp only [Matrix.map_apply,table, Matrix.of_apply]
  split
  · simp only [coeff_X_pow,apply_ite φ,map_one,map_zero]
  · simp only [← coeff_map, Polynomial.map_mul, Polynomial.map_pow,Polynomial.map_X]

theorem map_num (φ : K →+* L) (f q : K[X]) (n l i j : ℕ) :
    (num f q n l i j).map φ = num (f.map φ) (q.map φ) n l i j := by
  ext a b
  simp only [Matrix.map_apply,num, Matrix.of_apply]
  split
  · simp only [← coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      derivative_map]
  · exact congrArg (fun M => M a b) (map_table φ f n l)

theorem map_mat (φ : K →+* L) (f q : K[X]) (n l : ℕ) :
    (mat f q n l).map φ = mat (f.map φ) (q.map φ) n l := by
  ext i j
  simp only [Matrix.map_apply,mat,Matrix.of_apply,denom,map_mul,φ.map_det,RingHom.mapMatrix_apply,map_num,
    map_table,coeff_map]

theorem map_tests (φ : K →+* L) (f q : K[X]) (n l i : ℕ) :
    φ (tests f q n l i) = tests (f.map φ) (q.map φ) n l i := by
  simp only [tests, ← coeff_map, ← Matrix.charpoly_map, map_mat]

private theorem signature_scale {n : ℕ} (A : Sq ℝ n) {u : ℝ} (hu : u ≠ 0) :
    Hermite.signature ((u*u) • A) = Hermite.signature A := by
  let e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := u • LinearMap.id
  have hs : Function.Surjective e := fun x => ⟨u⁻¹ • x, smul_inv_smul₀ hu x⟩
  have he (x : Fin n → ℝ) :
      ((u*u) • A).toQuadraticForm' x = A.toQuadraticForm' (e x) := by
    change ((u*u) • A).toBilin' x x = A.toBilin' (u • x) (u • x)
    simp only [Matrix.toBilin'_apply',Matrix.smul_mulVec,Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_assoc]
  have hp := Hermite.sigPos_eq _ _ e hs he
  have hm := Hermite.sigPos_eq (-((u*u) • A).toQuadraticForm') (-A.toQuadraticForm')
    e hs (fun x => by simp only [QuadraticMap.neg_apply,he])
  exact congrArg₂ (fun p m : ℕ => (p : ℤ) - (m : ℤ)) hp hm

theorem mat_spec (f q : ℝ[X]) {n l : ℕ} (hn : f.natDegree = n) (hne : f ≠ 0)
    (hl : Cramer.bound f q ≤ l) :
    (mat f q n l).IsSymm ∧
      Hermite.signature (mat f q n l) = Hermite.signature (Hermite.matrix f q) := by
  subst n
  let t := denom f f.natDegree l
  have hd : (table f f.natDegree l).det ≠ 0 := Cramer.divisionMatrix_det hne l
  have hc : f.coeff f.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hne
  have ht : t ≠ 0 := mul_ne_zero hd hc
  have hm : mat f q f.natDegree l = (t*t) • Hermite.matrix f q := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, cramer_padded f q hl]
    let a := (num f q f.natDegree l i.val j.val).det
    change a * t = t*t * (a / (table f f.natDegree l).det / f.coeff f.natDegree)
    rw [div_div]
    change a * t = t*t * (a/t)
    field_simp
  rw [hm]
  exact ⟨(Hermite.matrix_symm f q).smul _, signature_scale _ ht⟩

end FairPCA.Lift
