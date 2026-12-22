import FairPCA.Filter

/-!
The matrix filter is defined by polynomial evaluation and an ordinary matrix inverse.
The spectral theorem identifies this formula with the scalar filter on the eigenvalues.
All norms in this file are the Euclidean operator norm.
-/

noncomputable section
namespace FairPCA
open Matrix Polynomial Unitary
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- Diagonal matrices conjugated by the orthogonal eigenbasis of A. -/
def spectralHom (hA : A.IsHermitian) : (ι → ℝ) →ₐ[ℝ] Matrix ι ι ℝ :=
  (conjStarAlgAut ℝ _ hA.eigenvectorUnitary).toAlgEquiv.toAlgHom.comp (diagonalAlgHom ℝ)

theorem spectralHom_apply (hA : A.IsHermitian) (v : ι → ℝ) :
    spectralHom hA v = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal v *
      star (hA.eigenvectorUnitary : Matrix ι ι ℝ) := rfl

theorem spectralHom_eigenvalues (hA : A.IsHermitian) : spectralHom hA hA.eigenvalues = A := by
  simpa only [spectralHom_apply, RCLike.ofReal_real_eq_id, Function.id_comp, conjStarAlgAut_apply] using hA.spectral_theorem.symm

theorem spectralHom_norm (hA : A.IsHermitian) (v : ι → ℝ) :
    ‖spectralHom hA v‖ = ‖v‖ := by
  rw [spectralHom_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

theorem spectralHom_posDef (hA : A.IsHermitian) (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (spectralHom hA v).PosDef := by
  rw [spectralHom_apply, star_eq_conjTranspose]
  exact (PosDef.diagonal hv).mul_mul_conjTranspose_same
    (vecMul_injective_iff_isUnit.mpr Unitary.isUnit_coe)

theorem spectralHom_inv (hA : A.IsHermitian) (v : ι → ℝ) (hv : ∀ i, v i ≠ 0) :
    (spectralHom hA v)⁻¹ = spectralHom hA v⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have hid : v * v⁻¹ = 1 := by
    funext i
    exact mul_inv_cancel₀ (hv i)
  rw [← map_mul, hid, map_one]

theorem spectralHom_aeval (hA : A.IsHermitian) (v : ι → ℝ) (p : ℝ[X]) :
    aeval (spectralHom hA v) p = spectralHom hA (fun i => p.eval (v i)) := by
  rw [aeval_algHom_apply]
  congr 1
  funext i
  exact (aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℝ) i) v p).symm

/-- Actual denominator of the rational matrix expression, before inversion. -/
def filterMatrixDen (R : ℝ) (m h : ℕ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  aeval A (filterPoly R m h) + aeval (-A) (filterPoly R m h)

def filterMatrix (R : ℝ) (m h : ℕ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  aeval A (filterPoly R m h) * (filterMatrixDen R m h A)⁻¹

theorem filterMatrixDen_eq (hA : A.IsHermitian) (R : ℝ) (m h : ℕ) :
    filterMatrixDen R m h A = spectralHom hA (fun i =>
      filterProduct R m h (hA.eigenvalues i) + filterProduct R m h (-hA.eigenvalues i)) := by
  unfold filterMatrixDen
  conv_lhs => rw [← spectralHom_eigenvalues hA, ← map_neg, spectralHom_aeval, spectralHom_aeval]
  simp only [filterPoly_eval, ← map_add, Pi.neg_apply]
  rfl

theorem filterMatrixDen_posDef (hA : A.IsHermitian) {R : ℝ} (hR : 0 < R) (m h : ℕ) :
    (filterMatrixDen R m h A).PosDef := by
  rw [filterMatrixDen_eq hA]
  exact spectralHom_posDef hA _ fun i => filterDenominator_pos hR m h _

theorem filterMatrix_eq (hA : A.IsHermitian) {R : ℝ} (hR : 0 < R) (m h : ℕ) :
    filterMatrix R m h A = spectralHom hA (fun i => rationalFilter R m h (hA.eigenvalues i)) := by
  unfold filterMatrix
  rw [filterMatrixDen_eq hA, spectralHom_inv _ _ (fun i => (filterDenominator_pos hR m h _).ne')]
  conv_lhs =>
    arg 1
    rw [← spectralHom_eigenvalues hA, spectralHom_aeval]
  simp only [filterPoly_eval, ← map_mul, rationalFilter, div_eq_mul_inv]
  rfl

/-- Spectral projection onto the strictly positive eigenvalues. -/
def positiveProjector (hA : A.IsHermitian) : Matrix ι ι ℝ := hA.cfc positiveStep

theorem positiveProjector_eq (hA : A.IsHermitian) :
    positiveProjector hA = spectralHom hA (fun i => positiveStep (hA.eigenvalues i)) := by
  simp only [positiveProjector, IsHermitian.cfc, RCLike.ofReal_real_eq_id, Function.id_comp]
  rfl

theorem positiveProjector_idempotent (hA : A.IsHermitian) :
    positiveProjector hA * positiveProjector hA = positiveProjector hA := by
  rw [positiveProjector_eq, ← map_mul]
  congr 1
  funext i
  simp [positiveStep]

/-- Operator norm error, for the explicit rational formula and logarithmic parameters. -/
theorem filterMatrix_approx (hA : A.IsHermitian) {R δ η : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hmin : ∀ i, δ ≤ |hA.eigenvalues i|) (hmax : ∀ i, |hA.eigenvalues i| ≤ R) :
    ‖filterMatrix R (filterLog (R / δ)) (filterLog (1 / η)) A - positiveProjector hA‖ ≤ η := by
  rw [filterMatrix_eq hA hR, positiveProjector_eq, ← map_sub, spectralHom_norm]
  apply (pi_norm_le_iff_of_nonneg hη.le).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact rationalFilter_approx hR hδ hη (hmin i) (hmax i)

theorem spectralHom_isHermitian (hA : A.IsHermitian) (v : ι → ℝ) :
    (spectralHom hA v).IsHermitian := by
  rw [spectralHom_apply, star_eq_conjTranspose]
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul,
    (isHermitian_diagonal v).eq, mul_assoc]

theorem positiveProjector_isHermitian (hA : A.IsHermitian) :
    (positiveProjector hA).IsHermitian := by
  rw [positiveProjector_eq]
  exact spectralHom_isHermitian hA _

theorem spectralHom_posDef_iff (hA : A.IsHermitian) (v : ι → ℝ) :
    (spectralHom hA v).PosDef ↔ ∀ i, 0 < v i := by
  refine ⟨fun h => ?_, spectralHom_posDef hA v⟩
  have hv := h.conjTranspose_mul_mul_same (B := hA.eigenvectorUnitary.val)
    (mulVec_injective_iff_isUnit.mpr Unitary.isUnit_coe)
  rw [spectralHom_apply, ← star_eq_conjTranspose, mul_assoc _ (diagonal v),
    ← mul_assoc _ (hA.eigenvectorUnitary : Matrix ι ι ℝ), Unitary.coe_star_mul_self,
    one_mul, mul_assoc, Unitary.coe_star_mul_self, mul_one] at hv
  exact posDef_diagonal_iff.mp hv

/-- The matrix inequality used to impose the exclusion interval in Section 3. -/
theorem filter_gap_iff (hA : A.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ) :
    (A ^ 2 - δ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef ↔ ∀ i, δ < |hA.eigenvalues i| := by
  have hid : A ^ 2 - δ ^ 2 • (1 : Matrix ι ι ℝ) =
      spectralHom hA (hA.eigenvalues ^ 2 - δ ^ 2 • (1 : ι → ℝ)) := by
    rw [map_sub, map_pow, map_smul, map_one, spectralHom_eigenvalues]
  rw [hid, spectralHom_posDef_iff]
  simp only [Pi.sub_apply, Pi.pow_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    sub_pos, sq_lt_sq, abs_of_nonneg hδ]

theorem abs_eigenvalue_le_norm (hA : A.IsHermitian) (i : ι) :
    |hA.eigenvalues i| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  rw [← spectralHom_norm hA, spectralHom_eigenvalues]

theorem filterMatrix_approx_of_posDef (hA : A.IsHermitian) {R δ η : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hgap : (A ^ 2 - δ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) (hmax : ‖A‖ ≤ R) :
    ‖filterMatrix R (filterLog (R / δ)) (filterLog (1 / η)) A - positiveProjector hA‖ ≤ η := by
  refine filterMatrix_approx hA hR hδ hη (fun i => ((filter_gap_iff hA hδ.le).mp hgap i).le) ?_
  exact fun i => (abs_eigenvalue_le_norm hA i).trans hmax

theorem spectralHom_trace (hA : A.IsHermitian) (v : ι → ℝ) :
    (spectralHom hA v).trace = ∑ i, v i := by
  rw [spectralHom_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

theorem abs_trace_le_of_isHermitian (hA : A.IsHermitian) :
    |A.trace| ≤ Fintype.card ι * ‖A‖ := by
  have ht := spectralHom_trace hA hA.eigenvalues
  rw [spectralHom_eigenvalues] at ht
  rw [ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ _ ‖A‖ (fun i _ => abs_eigenvalue_le_norm hA i)

theorem idempotent_trace_eq_rank (hp : A * A = A) : A.trace = (A.rank : ℝ) := by
  let f := Matrix.toLin' A
  have hf : IsIdempotentElem f := by
    change (Matrix.toLin' A).comp (Matrix.toLin' A) = Matrix.toLin' A
    rw [← Matrix.toLin'_mul, hp]
  have ht := (LinearMap.IsIdempotentElem.isProj_range f hf).trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι)] at ht
  have hrep : LinearMap.toMatrix (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι) f = A := by
    unfold f
    rw [← Matrix.toLin_eq_toLin']
    exact LinearEquiv.apply_symm_apply _ _
  rw [hrep] at ht
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι),
    Matrix.toLin_eq_toLin']
  exact ht

/-- Integrality of the trace turns the strict half-unit test into exact rank. -/
theorem trace_test_iff_rank {P Q : Matrix ι ι ℝ} (d : ℕ)
    (hp : P * P = P) (herr : |Q.trace - P.trace| < 1 / 2) :
    |Q.trace - (d : ℝ)| < 1 / 2 ↔ P.rank = d := by
  rw [idempotent_trace_eq_rank hp] at herr
  refine ⟨fun ht => ?_, fun hd => hd ▸ herr⟩
  rw [abs_lt] at ht herr
  rcases lt_trichotomy P.rank d with h | h | h
  · have h' : (P.rank : ℝ) + 1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · exact h
  · have h' : (d : ℝ) + 1 ≤ P.rank := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

/-- The approximation error is unchanged by the common correction C.
Once the corrected exact projector is idempotent, the rational trace test
recovers its rank. -/
theorem corrected_filter_rank (hA : A.IsHermitian) {R δ η : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    (hgap : (A ^ 2 - δ ^ 2 • (1 : Matrix ι ι ℝ)).PosDef) (hmax : ‖A‖ ≤ R)
    (hsmall : Fintype.card ι * η < 1 / 2) (C : Matrix ι ι ℝ) (d : ℕ)
    (hp : (positiveProjector hA + C) * (positiveProjector hA + C) = positiveProjector hA + C) :
    let Q := filterMatrix R (filterLog (R / δ)) (filterLog (1 / η)) A + C
    let P := positiveProjector hA + C
    ‖Q - P‖ ≤ η ∧ |Q.trace - P.trace| ≤ Fintype.card ι * η ∧
      (|Q.trace - (d : ℝ)| < 1 / 2 ↔ P.rank = d) := by
  intro Q P
  have hn : ‖Q - P‖ ≤ η := by
    unfold Q P
    rw [add_sub_add_right_eq_sub]
    exact filterMatrix_approx_of_posDef hA hR hδ hη hgap hmax
  have hsymm : (Q - P).IsHermitian := by
    unfold Q P
    rw [add_sub_add_right_eq_sub, filterMatrix_eq hA hR]
    exact (spectralHom_isHermitian hA _).sub (positiveProjector_isHermitian hA)
  have ht : |Q.trace - P.trace| ≤ Fintype.card ι * η := by
    rw [← trace_sub]
    exact (abs_trace_le_of_isHermitian hsymm).trans (mul_le_mul_of_nonneg_left hn (by positivity))
  exact ⟨hn, ht, trace_test_iff_rank d hp (ht.trans_lt hsmall)⟩

end FairPCA
