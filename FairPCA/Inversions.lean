import FairPCA.Spectral

/-!
# Negative directions and the inversion bound

The second-order multiplier theorem is external to this argument. We take the
subspace in its conclusion as input, with the scalar direction constrained to
vanish. The injection into its quotient uses that scalar coordinate as well as
every strict inversion.
-/

namespace FairPCA
open Finset Module
noncomputable section

variable {n k : ℕ}

def skewDirections (n : ℕ) : Submodule ℝ (Sq ℝ n) where
  carrier := {K | K.transpose = -K}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change A.transpose = -A at hA
    change B.transpose = -B at hB
    change (A + B).transpose = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' := by
    intro r A hA
    change A.transpose = -A at hA
    change (r • A).transpose = -(r • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- The second variation in the common eigenbasis. -/
def spectralHessian (β : Fin n → ℝ) (P : Finset (Fin n)) (K : skewDirections n) : ℝ :=
  2 * ∑ p ∈ P ×ˢ Pᶜ, (β p.1 - β p.2) * (K.val p.2 p.1)^2

private def inversionBlock (β : Fin n → ℝ) (P : Finset (Fin n)) :
    (↥(inversions β P) → ℝ) →ₗ[ℝ] Sq ℝ n where
  toFun x := Matrix.of fun i j => if h : (i, j) ∈ inversions β P then x ⟨(i,j), h⟩ else 0
  map_add' x y := by
    ext i j
    by_cases h : (i,j) ∈ inversions β P <;> simp only [Matrix.of_apply, Matrix.add_apply,
      h, ↓reduceDIte, Pi.add_apply, add_zero]
  map_smul' c x := by
    ext i j
    by_cases h : (i,j) ∈ inversions β P <;> simp only [Matrix.of_apply, Matrix.smul_apply,
      h, ↓reduceDIte, Pi.smul_apply, smul_zero, RingHom.id_apply]

/-- One independent skew direction for each inversion. -/
def inversionDirections (β : Fin n → ℝ) (P : Finset (Fin n)) :
    (↥(inversions β P) → ℝ) →ₗ[ℝ] skewDirections n where
  toFun x := ⟨(inversionBlock β P x).transpose - inversionBlock β P x, by
    change Matrix.transpose (_ - _) = -(_ - _)
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]⟩
  map_add' x y := by
    apply Subtype.ext
    change (inversionBlock β P (x+y)).transpose - inversionBlock β P (x+y) = _ + _
    rw [map_add, Matrix.transpose_add, add_sub_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    change (inversionBlock β P (c • x)).transpose - inversionBlock β P (c • x) = c • _
    rw [map_smul, Matrix.transpose_smul, smul_sub]

theorem inversionDirections_entry (β : Fin n → ℝ) (P : Finset (Fin n))
    (x : ↥(inversions β P) → ℝ) {i j : Fin n} (hj : j ∉ P) :
    (inversionDirections β P x).val j i =
      if h : (i,j) ∈ inversions β P then x ⟨(i,j), h⟩ else 0 := by
  have hrev : (j,i) ∉ inversions β P := fun h => hj (mem_inversions.mp h).1
  change ((inversionBlock β P x).transpose - inversionBlock β P x) j i = _
  rw [Matrix.sub_apply, Matrix.transpose_apply]
  simp only [inversionBlock, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    hrev, ↓reduceDIte, sub_zero]

theorem spectralHessian_neg (β : Fin n → ℝ) (P : Finset (Fin n))
    (x : ↥(inversions β P) → ℝ) (hx : x ≠ 0) :
    spectralHessian β P (inversionDirections β P x) < 0 := by
  apply mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2)
  apply sum_neg'
  · rintro ⟨i,j⟩ hij
    obtain ⟨_, hj⟩ := mem_product.mp hij
    rw [inversionDirections_entry β P x (mem_compl.mp hj)]
    by_cases h : (i,j) ∈ inversions β P
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mem_inversions.mp h).2.2.le) (sq_nonneg _)
    · rw [dif_neg h, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · have hne : ∃ y, x y ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨⟨⟨i,j⟩, hij⟩, hne⟩ := hne
    obtain ⟨hi, hj, hβ⟩ := mem_inversions.mp hij
    refine ⟨(i,j), mem_product.mpr ⟨hi, mem_compl.mpr hj⟩, ?_⟩
    rw [inversionDirections_entry β P x hj, dif_pos hij]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hβ) (sq_pos_of_ne_zero hne)

/-- A nonnegative subspace of codimension at most `k` among the skew directions
allows at most `k` inversions. -/
theorem inversions_le_of_nonnegative (β : Fin n → ℝ) (P : Finset (Fin n))
    (S : Submodule ℝ (skewDirections n))
    (hcodim : finrank ℝ (↥(skewDirections n) ⧸ S) ≤ k)
    (hpos : ∀ K ∈ S, 0 ≤ spectralHessian β P K) :
    (inversions β P).card ≤ k := by
  have hinj : Function.Injective (S.mkQ.comp (inversionDirections β P)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hmem := (Submodule.Quotient.mk_eq_zero S).mp hx
    by_contra hne
    exact (spectralHessian_neg β P x hne).not_ge (hpos _ hmem)
  have hn := (LinearMap.finrank_le_finrank_of_injective hinj).trans hcodim
  rwa [finrank_pi, Fintype.card_coe] at hn

/-- The scalar multiplier coordinate uses exactly one of the `k + 1` available
dimensions. No codimension assumption in skew directions alone is needed. -/
theorem inversions_le_of_second_order (β : Fin n → ℝ) (P : Finset (Fin n))
    (S : Submodule ℝ (↥(skewDirections n) × ℝ))
    (hcodim : finrank ℝ ((↥(skewDirections n) × ℝ) ⧸ S) ≤ k + 1)
    (hscalar : ∀ v ∈ S, v.2 = 0)
    (hpos : ∀ v ∈ S, 0 ≤ spectralHessian β P v.1) :
    (inversions β P).card ≤ k := by
  let L := (inversionDirections β P).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hinj : Function.Injective (S.mkQ.comp L) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, r⟩ hx
    have hmem : (inversionDirections β P x, r) ∈ S :=
      (Submodule.Quotient.mk_eq_zero S).mp hx
    have hK := hpos (inversionDirections β P x, r) hmem
    have hr := hscalar (inversionDirections β P x, r) hmem
    apply Prod.ext
    · change x = 0
      by_contra hne
      exact (spectralHessian_neg β P x hne).not_ge hK
    · exact hr
  have hn := (LinearMap.finrank_le_finrank_of_injective hinj).trans hcodim
  rw [finrank_prod, finrank_pi, Fintype.card_coe, finrank_self] at hn
  exact Nat.le_of_succ_le_succ hn

private theorem sum_cross_terms (P : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (hzero : ∀ i j, (i ∈ P ↔ j ∈ P) → f i j = 0) :
    (∑ i, ∑ j, f i j) = ∑ i ∈ P, ∑ j ∈ Pᶜ, (f i j + f j i) := by
  rw [← sum_add_sum_compl P]
  simp only [sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact hzero i j (iff_of_true hi (by simpa using hj))
  · rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro i hi
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    exact hzero i j (iff_of_false (mem_compl.mp hi) hj)

/-- The algebraic double commutator yields the exact Hessian formula.
This identity needs only skew symmetry and the two diagonal matrices. -/
theorem spectralHessian_eq_double_commutator (β : Fin n → ℝ) (P : Finset (Fin n))
    (K : skewDirections n) :
    spectralHessian β P K =
      -(Matrix.diagonal β * (K.val * (K.val * coordProj P - coordProj P * K.val) -
        (K.val * coordProj P - coordProj P * K.val) * K.val)).trace := by
  let D := K.val * coordProj P - coordProj P * K.val
  let f := fun i j => -(β i * (K.val i j * D j i - D i j * K.val j i))
  have hzero (i j) (hij : i ∈ P ↔ j ∈ P) : f i j = 0 := by
    unfold f D coordProj
    by_cases h : j ∈ P <;> simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hij, h]
  have htr : -(Matrix.diagonal β * (K.val * D - D * K.val)).trace =
      ∑ i, ∑ j, f i j := by
    unfold f
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Matrix.sub_apply]
    simp only [Matrix.mul_apply, ← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
  rw [htr, sum_cross_terms P f hzero, spectralHessian, sum_product, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hskew : K.val i j = -K.val j i := by
    change K.val.transpose j i = (-K.val) j i
    rw [show K.val.transpose = -K.val from K.property]
  unfold f D coordProj
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hi,
    mem_compl.mp hj, ↓reduceIte, hskew]
  ring

section CommonBasis
open Matrix

variable {d : ℕ} {M P : Sq ℝ n}

/-- The skew first variation vanishes only if the symmetric matrices commute. -/
theorem commute_of_stationary (hM : M.IsSymm) (hP : P.IsSymm)
    (hstat : ∀ K : skewDirections n, ((M * P - P * M) * K.val).trace = 0) :
    M * P = P * M := by
  let A := M * P - P * M
  have ha : A.transpose = -A := by
    unfold A
    rw [transpose_sub, transpose_mul, transpose_mul, hP.eq, hM.eq, neg_sub]
  have hsk : A.transpose ∈ skewDirections n := by
    change A.transpose.transpose = -A.transpose
    rw [transpose_transpose, ha, neg_neg]
  apply sub_eq_zero.mp
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  rw [conjTranspose_eq_transpose_of_trivial]
  exact hstat ⟨A.transpose, hsk⟩

private theorem eigenvalue_in_range (hM : M.IsHermitian)
    {v : Fin n → ℝ} {μ : ℝ} (hv : v ≠ 0) (he : M *ᵥ v = μ • v) :
    μ ∈ Set.range hM.eigenvalues := by
  have heig : Module.End.HasEigenvector (toLinAlgEquiv' M) μ v :=
    ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  rw [← hM.spectrum_real_eq_range_eigenvalues, ← AlgEquiv.spectrum_eq toLinAlgEquiv']
  exact (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum

/-- Choose a shift avoiding all differences in the finite spectrum of M.
An eigenvector of M+aP must then lie in the image or the kernel of P. -/
private theorem exists_separating_shift (hM : M.IsHermitian) (hid : P * P = P)
    (hc : M * P = P * M) :
    ∃ a : ℝ, ∀ (v : Fin n → ℝ) (μ : ℝ), (M + a • P) *ᵥ v = μ • v →
      (P *ᵥ v = 0 ∨ P *ᵥ v = v) := by
  obtain ⟨a, ha⟩ := (Set.finite_range
    (fun p : Fin n × Fin n => hM.eigenvalues p.1 - hM.eigenvalues p.2)).exists_notMem
  refine ⟨a, ?_⟩
  intro v μ hv
  rw [add_mulVec, smul_mulVec] at hv
  have hm : M *ᵥ v = μ • v - a • (P *ᵥ v) := eq_sub_of_add_eq hv
  have him : M *ᵥ (P *ᵥ v) = (μ - a) • (P *ᵥ v) := by
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, hm, mulVec_sub, mulVec_smul,
      mulVec_smul, mulVec_mulVec, hid, sub_smul]
  have hker : M *ᵥ (v - P *ᵥ v) = μ • (v - P *ᵥ v) := by
    rw [mulVec_sub, hm, him, sub_smul, smul_sub]
    abel
  by_contra! hn
  obtain ⟨i, hi⟩ := eigenvalue_in_range hM (sub_ne_zero.mpr (Ne.symm hn.2)) hker
  obtain ⟨j, hj⟩ := eigenvalue_in_range hM hn.1 him
  exact ha ⟨(i,j), by dsimp; rw [hi, hj]; ring⟩

private theorem diagonalize_of_columns {A U : Sq ℝ n} {w : Fin n → ℝ}
    (hU : U * U.transpose = 1) (h : ∀ j, A *ᵥ U.col j = w j • U.col j) :
    A = U * diagonal w * U.transpose := by
  have he : A * U = U * diagonal w := by
    ext i j
    rw [mul_diagonal, mul_comm]
    exact congrFun (h j) i
  rw [← he, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Simultaneous diagonalization of a symmetric matrix and a commuting projector.
The selected set has the specified cardinality. -/
theorem common_eigenbasis (hM : M.IsSymm) (hP : IsProjector d P)
    (hc : M * P = P * M) :
    ∃ (U : Sq ℝ n) (β : Fin n → ℝ) (S : Finset (Fin n)), U * U.transpose = 1 ∧
      M = U * diagonal β * U.transpose ∧ P = U * coordProj S * U.transpose ∧ S.card = d := by
  obtain ⟨a, ha⟩ := exists_separating_shift (isHermitian_iff_isSymm.mpr hM) hP.2.1 hc
  have hP' : P.IsSymm := hP.1
  have hA := isHermitian_iff_isSymm.mpr (hM.add (hP'.smul a))
  let U : Sq ℝ n := hA.eigenvectorUnitary
  have hU : U * U.transpose = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact hA.eigenvectorUnitary.property.2
  have hcol (j : Fin n) : (M + a • P) *ᵥ U.col j = hA.eigenvalues j • U.col j := by
    unfold U
    rw [hA.eigenvectorUnitary_col_eq]
    exact hA.mulVec_eigenvectorBasis j
  let S := univ.filter (fun j => P *ᵥ U.col j = U.col j)
  let w := fun j => if j ∈ S then (1 : ℝ) else 0
  have hw (j) : P *ᵥ U.col j = w j • U.col j := by
    by_cases hj : P *ᵥ U.col j = U.col j
    · simp [w, S, hj]
    · have hz := (ha _ _ (hcol j)).resolve_right hj
      simp [w, S, hz]
  have hdp : P = U * coordProj S * U.transpose := diagonalize_of_columns hU hw
  refine ⟨U, fun j => hA.eigenvalues j - a * w j, S, hU, ?_, hdp, ?_⟩
  · apply diagonalize_of_columns hU
    intro j
    have hj := hcol j
    rw [add_mulVec, smul_mulVec, hw, smul_smul] at hj
    rw [sub_smul]
    exact eq_sub_of_add_eq hj
  · have ht := hP.2.2
    rw [hdp, trace_mul_cycle, mul_eq_one_comm.mp hU, one_mul, (coordProj_isProjector S).2.2] at ht
    exact Nat.cast_injective (R := ℝ) ht

private def conjugateBy (U A : Sq ℝ n) : Sq ℝ n := U * A * U.transpose

private theorem conjugateBy_mul {U : Sq ℝ n} (hU : U * U.transpose = 1) (A B : Sq ℝ n) :
    conjugateBy U A * conjugateBy U B = conjugateBy U (A * B) := by
  unfold conjugateBy
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.transpose U, mul_eq_one_comm.mp hU, Matrix.one_mul]

private theorem conjugateBy_sub (U A B : Sq ℝ n) :
    conjugateBy U A - conjugateBy U B = conjugateBy U (A - B) := by
  unfold conjugateBy
  rw [Matrix.mul_sub, Matrix.sub_mul]

private theorem trace_conjugateBy {U : Sq ℝ n} (hU : U * U.transpose = 1) (A : Sq ℝ n) :
    (conjugateBy U A).trace = A.trace := by
  unfold conjugateBy
  rw [trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul]

private def rotateSkew (U : Sq ℝ n) : skewDirections n →ₗ[ℝ] skewDirections n where
  toFun K := ⟨conjugateBy U K.val, by
    change (U * K.val * U.transpose).transpose = -(U * K.val * U.transpose)
    rw [transpose_mul, transpose_mul, transpose_transpose,
      show K.val.transpose = -K.val from K.property, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]⟩
  map_add' K L := by
    apply Subtype.ext
    change U * (K.val + L.val) * U.transpose = _ + _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c K := by
    apply Subtype.ext
    change U * (c • K.val) * U.transpose = c • _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- Algebraic second variation of the negative linear objective under conjugation. -/
def secondVariation (M P : Sq ℝ n) (K : skewDirections n) : ℝ :=
  -(M * (K.val * (K.val * P - P * K.val) - (K.val * P - P * K.val) * K.val)).trace

private theorem secondVariation_rotate {U : Sq ℝ n} (hU : U * U.transpose = 1)
    (A B : Sq ℝ n) (K : skewDirections n) :
    secondVariation (conjugateBy U A) (conjugateBy U B) (rotateSkew U K) =
      secondVariation A B K := by
  unfold secondVariation
  rw [show (rotateSkew U K).val = conjugateBy U K.val from rfl]
  simp only [conjugateBy_mul hU, conjugateBy_sub, trace_conjugateBy hU]

private theorem codim_comap_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) (L : V →ₗ[ℝ] V) :
    finrank ℝ (V ⧸ S.comap L) ≤ finrank ℝ (V ⧸ S) := by
  have hd := (S.mkQ.comp L).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at hd
  have hq := (S.comap L).finrank_quotient_add_finrank
  have hl := (S.mkQ.comp L).range.finrank_le
  omega

/-- The linear algebra of Lemma 1 starting with the multiplier conditions
in the original basis. The hypotheses concern stationarity, the dimension of
the second-order subspace, the vanishing scalar coordinate and nonnegativity
of the double commutator there. The common basis and inversion bound follow. -/
theorem spectral_structure_of_second_order (hM : M.IsSymm) (hP : IsProjector d P)
    (hstat : ∀ K : skewDirections n, ((M * P - P * M) * K.val).trace = 0)
    (S : Submodule ℝ (↥(skewDirections n) × ℝ))
    (hcodim : finrank ℝ ((↥(skewDirections n) × ℝ) ⧸ S) ≤ k + 1)
    (hscalar : ∀ v ∈ S, v.2 = 0)
    (hpos : ∀ v ∈ S, 0 ≤ secondVariation M P v.1) :
    M * P = P * M ∧ ∃ (U : Sq ℝ n) (β : Fin n → ℝ) (T : Finset (Fin n)),
      U * U.transpose = 1 ∧ M = U * diagonal β * U.transpose ∧
      P = U * coordProj T * U.transpose ∧ T.card = d ∧ (inversions β T).card ≤ k := by
  have hc := commute_of_stationary hM hP.1 hstat
  obtain ⟨U, β, T, hU, hβ, hT, hd⟩ := common_eigenbasis hM hP hc
  refine ⟨hc, U, β, T, hU, hβ, hT, hd, ?_⟩
  let L := (rotateSkew U).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  apply inversions_le_of_second_order β T (S.comap L) ((codim_comap_le S L).trans hcodim)
  · exact fun v hv => hscalar (L v) hv
  · intro v hv
    have h := hpos (L v) hv
    change 0 ≤ secondVariation M P (rotateSkew U v.1) at h
    rw [hβ, hT] at h
    change 0 ≤ secondVariation (conjugateBy U (diagonal β))
      (conjugateBy U (coordProj T)) (rotateSkew U v.1) at h
    rw [secondVariation_rotate hU] at h
    rw [spectralHessian_eq_double_commutator]
    exact h

/-- The correction vectors taken from U are orthonormal. -/
theorem orthogonal_col_dotProduct {U : Sq ℝ n} (hU : U * U.transpose = 1)
    (i j : Fin n) : U.col i ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  change (U.transpose * U) i j = _
  rw [mul_eq_one_comm.mp hU, one_apply]

theorem orthogonal_col_eigen {U : Sq ℝ n} {β : Fin n → ℝ}
    (hU : U * U.transpose = 1) (hM : M = U * diagonal β * U.transpose)
    (i : Fin n) : M *ᵥ U.col i = β i • U.col i := by
  rw [← mulVec_single_one, mulVec_mulVec, hM, Matrix.mul_assoc, mul_eq_one_comm.mp hU,
    Matrix.mul_one, ← mulVec_mulVec, diagonal_mulVec_single, mul_one]
  ext j
  rw [mulVec_single, mulVec_single_one]
  simp [mul_comm]

/-- Exact lifted decomposition in the ambient space. The two sums consist
of rank-one outer products of columns of U. -/
theorem rotated_coordProj_corrections (U : Sq ℝ n) (T H : Finset (Fin n)) :
    U * coordProj T * U.transpose = U * coordProj H * U.transpose -
      (∑ i ∈ H \ T, vecMulVec (U.col i) (U.col i)) +
      (∑ i ∈ T \ H, vecMulVec (U.col i) (U.col i)) := by
  rw [coordProj_corrections T H, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
    Matrix.sub_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose, coordVector, mulVec_single_one]

theorem rank_orthogonal_conjugate {U : Sq ℝ n} (hU : U * U.transpose = 1)
    (A : Sq ℝ n) : (U * A * U.transpose).rank = A.rank := by
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · have he : U.transpose * (U * A * U.transpose) * U = A := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU, one_mul,
        Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.mul_one]
    conv_lhs => rw [← he]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The few-swaps rank estimate is independent of the orthogonal change of basis. -/
theorem rotated_few_swaps {U : Sq ℝ n} (hU : U * U.transpose = 1)
    (β : Fin n → ℝ) (T : Finset (Fin n)) (hP : P = U * coordProj T * U.transpose)
    (hinv : (inversions β T).card ≤ k) :
    ∃ H, IsTop β T H ∧ (H \ T).card ^ 2 ≤ (inversions β T).card ∧
      (P - U * coordProj H * U.transpose).rank = 2 * (H \ T).card ∧
      (P - U * coordProj H * U.transpose).rank ≤ 2 * Nat.sqrt k := by
  obtain ⟨H, htop, hr, he, hle⟩ := few_swaps β T hinv
  refine ⟨H, htop, hr, ?_⟩
  rw [hP, ← Matrix.sub_mul, ← Matrix.mul_sub, rank_orthogonal_conjugate hU]
  exact ⟨he, hle⟩

/-- In an arbitrary common eigenbasis, the spectral threshold determines an
exact decomposition of P with at most `k+1` orthonormal eigenvector corrections. -/
theorem rotated_spectral_reduction {U : Sq ℝ n} {β : Fin n → ℝ}
    {T : Finset (Fin n)} (hU : U * U.transpose = 1)
    (hM : M = U * diagonal β * U.transpose) (hP : P = U * coordProj T * U.transpose)
    (hT : T.Nonempty) {γ R : ℝ} (hγ : 0 < γ) (hR : γ ≤ R / 4)
    (hβ : ∀ i, |β i| ≤ R / 4) (hw : WindowBound β γ k)
    (hinv : (inversions β T).card ≤ k) :
    ∃ θ : ℝ, |θ| ≤ R / 2 ∧ (∀ i, cutoffRadius γ k < |β i - θ|) ∧
      (above β θ \ T).card * (T \ above β θ).card ≤ k ∧
      (above β θ \ T).card + (T \ above β θ).card ≤ k + 1 ∧
      (∀ i ∈ above β θ \ T, θ < β i) ∧ (∀ i ∈ T \ above β θ, β i < θ) ∧
      (∀ i, M *ᵥ U.col i = β i • U.col i) ∧
      (∀ i j, U.col i ⬝ᵥ U.col j = if i = j then 1 else 0) ∧
      P = U * coordProj (above β θ) * U.transpose -
        (∑ i ∈ above β θ \ T, vecMulVec (U.col i) (U.col i)) +
        (∑ i ∈ T \ above β θ, vecMulVec (U.col i) (U.col i)) := by
  obtain ⟨θ, hθ, hg, _, _, hp, hs, hl, _⟩ := spectral_reduction β T hT hγ hR hβ hw hinv
  exact ⟨θ, hθ, hg, hp, hs, fun _ hi => mem_above.mp (mem_sdiff.mp hi).1, hl,
    orthogonal_col_eigen hU hM, orthogonal_col_dotProduct hU,
    hP.trans (rotated_coordProj_corrections U T _)⟩

end CommonBasis

end
end FairPCA
