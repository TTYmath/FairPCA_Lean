import FairPCA.Basic

/-! # Coordinates for the correction vectors

Select coordinates by reducing the dimension of the subspace they fail to
detect. For a symmetric matrix N the Gram matrix of N stacked above Eᵀ
is precisely N² + EEᵀ, yielding the inverse formula from Section 3.
-/

namespace FairPCA

open Matrix

variable {n k q : ℕ}

/-- A subspace is separated from the zero vector by at most its dimension
many coordinate functionals. -/
theorem separating_coordinates (V : Submodule ℝ (Fin n → ℝ)) :
    ∃ s : Finset (Fin n), s.card ≤ Module.finrank ℝ V ∧
      ∀ x ∈ V, (∀ i ∈ s, x i = 0) → x = 0 := by
  by_cases h : ∀ x ∈ V, x = 0
  · exact ⟨∅, by simp, fun x hx _ => h x hx⟩
  push Not at h
  obtain ⟨x, hx, hx0⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! ha
    exact hx0 (funext ha)
  let p : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let U := V ⊓ LinearMap.ker p
  have hUV : U < V := by
    refine lt_of_le_not_ge inf_le_left (fun hVU => ?_)
    exact hi (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (hVU hx)).2)
  have hdim := Submodule.finrank_lt_finrank_of_lt hUV
  obtain ⟨s, hs, hsep⟩ := separating_coordinates U
  refine ⟨insert i s, (Finset.card_insert_le i s).trans ?_, ?_⟩
  · exact (Nat.succ_le_succ hs).trans hdim
  · intro y hy hzero
    exact hsep y ⟨hy, LinearMap.mem_ker.mpr (hzero i (Finset.mem_insert_self i s))⟩
      (fun j hj => hzero j (Finset.mem_insert_of_mem hj))
termination_by Module.finrank ℝ V

/-- The specified columns of the identity, indexed in increasing order. -/
def coordinateColumns (e : Fin q ↪o Fin n) : Matrix (Fin n) (Fin q) ℝ :=
  (1 : Sq ℝ n).submatrix id e

theorem coordinateColumns_read (e : Fin q ↪o Fin n) (w : Fin n → ℝ) :
    (coordinateColumns e)ᵀ *ᵥ w = w ∘ e := by
  funext j
  simp [coordinateColumns, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Pad the separating set to exactly `min n (k+1)` coordinates, preserving
its separating property. -/
theorem exists_coordinateColumns (V : Submodule ℝ (Fin n → ℝ))
    (h : Module.finrank ℝ V ≤ k + 1) :
    ∃ e : Fin (min n (k + 1)) ↪o Fin n,
      ∀ w ∈ V, (coordinateColumns e)ᵀ *ᵥ w = 0 → w = 0 := by
  obtain ⟨s, hs, hsep⟩ := separating_coordinates V
  have hcard : s.card ≤ min n (k + 1) :=
    le_min (by simpa using s.card_le_univ) (hs.trans h)
  obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ s) hcard (by simp)
  refine ⟨t.orderEmbOfFin ht, ?_⟩
  intro w hw hzero
  rw [coordinateColumns_read] at hzero
  apply hsep w hw
  intro i hi
  have hi' : i ∈ Set.range (t.orderEmbOfFin ht) := by
    rw [Finset.range_orderEmbOfFin]
    exact hst hi
  obtain ⟨j, rfl⟩ := hi'
  exact congrFun hzero j

/-- The matrix in the eigenvector equations of Section 3. -/
def correctionMatrix (N : Sq ℝ n) (E : Matrix (Fin n) (Fin q) ℝ) : Sq ℝ n :=
  N ^ 2 + E * Eᵀ

theorem correctionMatrix_posDef_iff {N : Sq ℝ n} (hsym : Nᵀ = N)
    (E : Matrix (Fin n) (Fin q) ℝ) :
    (correctionMatrix N E).PosDef ↔
      ∀ w, N *ᵥ w = 0 → Eᵀ *ᵥ w = 0 → w = 0 := by
  constructor
  · intro h w hN hE
    apply Matrix.mulVec_injective_of_isUnit h.isUnit
    rw [correctionMatrix, pow_two, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hN, hE, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]
  · intro h
    have hinj : Function.Injective (Matrix.fromRows N Eᵀ).mulVec := by
      intro x y hxy
      rw [Matrix.fromRows_mulVec, Matrix.fromRows_mulVec] at hxy
      apply sub_eq_zero.mp
      apply h <;> rw [Matrix.mulVec_sub, sub_eq_zero] <;> funext i
      · exact congrFun hxy (Sum.inl i)
      · exact congrFun hxy (Sum.inr i)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows,
      Matrix.transpose_transpose, hsym, Matrix.fromCols_mul_fromRows, correctionMatrix,
      pow_two] using Matrix.PosDef.conjTranspose_mul_self _ hinj

theorem correction_recover {N : Sq ℝ n} {E : Matrix (Fin n) (Fin q) ℝ}
    (h : (correctionMatrix N E).PosDef) {w : Fin n → ℝ} (hw : N *ᵥ w = 0) :
    w = (correctionMatrix N E)⁻¹ *ᵥ (E *ᵥ (Eᵀ *ᵥ w)) := by
  have hSw : correctionMatrix N E *ᵥ w = E *ᵥ (Eᵀ *ᵥ w) := by
    rw [correctionMatrix, pow_two, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      hw, Matrix.mulVec_zero, zero_add, Matrix.mulVec_mulVec]
  rw [← hSw, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit),
    Matrix.one_mulVec]

/-- The same ordered set of coordinates recovers every vector of the
eigenspace. Apply this to N = M − μI. -/
theorem correction_coordinates {N : Sq ℝ n} (hsym : Nᵀ = N)
    (hdim : Module.finrank ℝ (LinearMap.ker N.mulVecLin) ≤ k + 1) :
    ∃ e : Fin (min n (k + 1)) ↪o Fin n,
      let E := coordinateColumns e
      let S := correctionMatrix N E
      S.PosDef ∧ ∀ w, N *ᵥ w = 0 →
        w = S⁻¹ *ᵥ (E *ᵥ (Eᵀ *ᵥ w)) := by
  obtain ⟨e, he⟩ := exists_coordinateColumns _ hdim
  have hS := (correctionMatrix_posDef_iff hsym (coordinateColumns e)).mpr
    (fun w hw => he w (LinearMap.mem_ker.mpr hw))
  exact ⟨e, hS, fun _ hw => correction_recover hS hw⟩

/-- Rank formulation of the multiplicity hypothesis. -/
theorem correction_coordinates_of_rank {N : Sq ℝ n} (hsym : Nᵀ = N)
    (hrank : n - k - 1 ≤ N.rank) :
    ∃ e : Fin (min n (k + 1)) ↪o Fin n,
      let E := coordinateColumns e
      let S := correctionMatrix N E
      S.PosDef ∧ ∀ w, N *ᵥ w = 0 →
        w = S⁻¹ *ᵥ (E *ᵥ (Eᵀ *ᵥ w)) := by
  apply correction_coordinates hsym
  have h := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  change n - k - 1 ≤ Module.finrank ℝ (LinearMap.range N.mulVecLin) at hrank
  omega

end FairPCA
