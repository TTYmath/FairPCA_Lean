import FairPCA.Recovery
import FairPCA.Spectral

/-!
From the chosen common orthogonal basis to the shifted matrix assumptions of the
rational filter, and back to a projector of the selected rank.
-/

noncomputable section
namespace FairPCA
open Matrix Unitary
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

private def orthogonalUnit {U : Sq ℝ n} (hU : U * Uᵀ = 1) : unitary (Sq ℝ n) :=
  ⟨U, by
    change star U * U = 1 ∧ U * star U = 1
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact ⟨mul_eq_one_comm.mp hU, hU⟩⟩

private def orthogonalHom {U : Sq ℝ n} (hU : U * Uᵀ = 1) :
    (Fin n → ℝ) →ₐ[ℝ] Sq ℝ n :=
  (conjStarAlgAut ℝ _ (orthogonalUnit hU)).toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℝ)

private theorem orthogonalHom_apply {U : Sq ℝ n} (hU : U * Uᵀ = 1) (v : Fin n → ℝ) :
    orthogonalHom hU v = U * diagonal v * Uᵀ := by
  change U * diagonal v * star U = _
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

private theorem orthogonalHom_norm {U : Sq ℝ n} (hU : U * Uᵀ = 1) (v : Fin n → ℝ) :
    operatorNorm (orthogonalHom hU v) = ‖v‖ := by
  let V := orthogonalUnit hU
  change ‖V.val * diagonal v * star V.val‖ = _
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]

theorem shifted_spectral_bounds {M U : Sq ℝ n} (β : Fin n → ℝ) (θ : ℝ) {δ R : ℝ}
    (hU : U * Uᵀ = 1) (hM : M = U * diagonal β * Uᵀ) (hR : 0 < R) (hδ : 0 < δ)
    (hβ : ∀ i, |β i| ≤ R / 4) (hθ : |θ| ≤ R / 2) (hgap : ∀ i, δ < |β i - θ|) :
    (M - θ • (1 : Sq ℝ n)).IsHermitian ∧
      ((M - θ • (1 : Sq ℝ n)) ^ 2 - δ ^ 2 • (1 : Sq ℝ n)).PosDef ∧
      operatorNorm (M - θ • (1 : Sq ℝ n)) ≤ R := by
  let v := β - θ • (1 : Fin n → ℝ)
  have hv (i : Fin n) : v i = β i - θ := by simp [v]
  have he : M - θ • (1 : Sq ℝ n) = orthogonalHom hU v := by
    unfold v
    rw [map_sub, map_smul, map_one, orthogonalHom_apply, hM]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · rw [orthogonalHom_apply, Matrix.isHermitian_iff_isSymm]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_transpose, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  · have hid : orthogonalHom hU v ^ 2 - δ ^ 2 • (1 : Sq ℝ n) =
        orthogonalHom hU (v ^ 2 - δ ^ 2 • (1 : Fin n → ℝ)) := by
      conv_rhs => rw [map_sub, map_pow, map_smul, map_one]
    rw [hid, orthogonalHom_apply, ← conjTranspose_eq_transpose_of_trivial U]
    apply PosDef.mul_mul_conjTranspose_same
    · apply PosDef.diagonal
      intro i
      simpa only [Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one, sub_pos, sq_lt_sq, abs_of_pos hδ, hv] using hgap i
    · exact Matrix.vecMul_injective_iff_isUnit.mpr ⟨⟨U, Uᵀ, hU, mul_eq_one_comm.mp hU⟩, rfl⟩
  · rw [orthogonalHom_norm, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs, hv]
    exact (abs_sub _ _).trans (by linarith [hβ i])

theorem rotated_coordProj_isProjector {U : Sq ℝ n} (hU : U * Uᵀ = 1)
    (T : Finset (Fin n)) : IsProjector T.card (U * coordProj T * Uᵀ) := by
  obtain ⟨hs, hi, ht⟩ := coordProj_isProjector T
  refine ⟨?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_transpose, transpose_mul, hs, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc _ Uᵀ, ← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ U,
      mul_eq_one_comm.mp hU, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U,
      hi]
  · rw [trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul, ht]

end FairPCA
