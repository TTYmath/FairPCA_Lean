import FairPCA.FilterMatrix
import FairPCA.Spectral

/-! The positive projector acts on arbitrary eigenframes, regardless of
multiplicity. This links the polynomial filter with a chosen common basis. -/

noncomputable section
namespace FairPCA
open Matrix Unitary

variable {n m a b : ℕ} {A : Sq ℝ n}

theorem positiveProjector_mul (hA : A.IsHermitian) (X : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin m → ℝ) (hx : A * X = X * diagonal μ) :
    positiveProjector hA * X = X * diagonal (fun j => positiveStep (μ j)) := by
  let U := hA.eigenvectorUnitary
  let Z := star (U : Sq ℝ n) * X
  have hx' : (U : Sq ℝ n) * Z = X := by
    unfold Z
    rw [← Matrix.mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]
  have hz : diagonal hA.eigenvalues * Z = Z * diagonal μ := by
    have he := congrArg (fun T => star (U : Sq ℝ n) * T) hx
    conv_lhs at he =>
      rw [← spectralHom_eigenvalues hA, spectralHom_apply]
    change star (U : Sq ℝ n) * ((U.val * diagonal hA.eigenvalues * star U.val) * X) =
      star (U : Sq ℝ n) * (X * diagonal μ) at he
    rw [Matrix.mul_assoc _ (diagonal hA.eigenvalues), Matrix.mul_assoc U.val,
      ← Matrix.mul_assoc (star U.val) U.val, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.mul_assoc _ (star U.val), ← Matrix.mul_assoc (star U.val) X] at he
    exact he
  have hf : diagonal (fun i => positiveStep (hA.eigenvalues i)) * Z =
      Z * diagonal (fun j => positiveStep (μ j)) := by
    ext i j
    have he := congrArg (fun T => T i j) hz
    simp only [diagonal_mul, mul_diagonal] at he ⊢
    by_cases h : Z i j = 0
    · simp [h]
    · rw [mul_right_cancel₀ h (he.trans (mul_comm _ _)), mul_comm]
  rw [positiveProjector_eq, spectralHom_apply, Matrix.mul_assoc, Matrix.mul_assoc]
  change U.val * (diagonal _ * Z) = _
  rw [hf, ← Matrix.mul_assoc, hx']

theorem positiveProjector_common_basis {M U : Sq ℝ n} (β : Fin n → ℝ) (θ : ℝ)
    (hA : (M - θ • (1 : Sq ℝ n)).IsHermitian) (hU : U * Uᵀ = 1)
    (hM : M = U * diagonal β * Uᵀ) :
    positiveProjector hA = U * coordProj (above β θ) * Uᵀ := by
  have hx : (M - θ • (1 : Sq ℝ n)) * U = U * diagonal (fun j => β j - θ) := by
    rw [Matrix.sub_mul, hM, Matrix.mul_assoc _ Uᵀ U, mul_eq_one_comm.mp hU,
      Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  have he := positiveProjector_mul hA U _ hx
  have hed : diagonal (fun j => positiveStep (β j - θ)) = coordProj (above β θ) := by
    simp only [positiveStep, sub_pos, coordProj, mem_above]
  rw [hed] at he
  rw [← he, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Projector identities for removal and addition of orthonormal frames. -/
theorem edit_projector {P : Sq ℝ n} (hp : Pᵀ = P) (hP : P * P = P)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (hpx : P * X = X) (hpy : P * Y = 0) :
    let T := P - X * Xᵀ + Y * Yᵀ
    Tᵀ = T ∧ T * T = T := by
  have hxp : Xᵀ * P = Xᵀ := by
    simpa only [transpose_mul, hp] using congrArg Matrix.transpose hpx
  have hyp : Yᵀ * P = 0 := by
    simpa only [transpose_mul, hp, transpose_zero] using congrArg Matrix.transpose hpy
  have hxy : Xᵀ * Y = 0 := by
    rw [← hxp, Matrix.mul_assoc, hpy, Matrix.mul_zero]
  have hyx : Yᵀ * X = 0 := by
    rw [← hpx, ← Matrix.mul_assoc, hyp, Matrix.zero_mul]
  intro T
  have htp : T * P = P - X * Xᵀ := by
    simp only [T, Matrix.add_mul, Matrix.sub_mul, hP, Matrix.mul_assoc, hxp, hyp,
      Matrix.mul_zero, add_zero]
  have htx : T * X = 0 := by
    simp only [T, Matrix.add_mul, Matrix.sub_mul, hpx, Matrix.mul_assoc, hX, hyx,
      Matrix.mul_zero, Matrix.mul_one, sub_self, add_zero]
  have hty : T * Y = Y := by
    simp only [T, Matrix.add_mul, Matrix.sub_mul, hpy, Matrix.mul_assoc, hY, hxy,
      Matrix.mul_zero, Matrix.mul_one, sub_self, zero_add]
  constructor
  · simp only [T, transpose_add, transpose_sub, transpose_mul, transpose_transpose, hp]
  · change T * (P - X * Xᵀ + Y * Yᵀ) = T
    rw [Matrix.mul_add, Matrix.mul_sub, htp, ← Matrix.mul_assoc T X, htx, Matrix.zero_mul,
      sub_zero, ← Matrix.mul_assoc T Y, hty]

theorem corrected_positiveProjector (hA : A.IsHermitian)
    (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (μ : Fin a → ℝ) (ν : Fin b → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, ν j < 0)
    (hx : A * X = X * diagonal μ) (hy : A * Y = Y * diagonal ν) :
    let T := positiveProjector hA - X * Xᵀ + Y * Yᵀ
    Tᵀ = T ∧ T * T = T := by
  refine edit_projector (Matrix.isHermitian_iff_isSymm.mp (positiveProjector_isHermitian hA))
    (positiveProjector_idempotent hA) X Y hX hY ?_ ?_
  · simpa only [positiveStep, if_pos (hμ _), diagonal_one, Matrix.mul_one]
      using positiveProjector_mul hA X μ hx
  · simpa only [positiveStep, if_neg (not_lt.mpr (hν _).le), diagonal_zero, Matrix.mul_zero]
      using positiveProjector_mul hA Y ν hy

end FairPCA
