import FairPCA.Projectors

/-!
# Spectral structure in a common eigenbasis

Indices in `P` are selected by the projector. The eigenvalues need not be sorted.
All counts are counts of indices, so repeated eigenvalues count with multiplicity.
-/

open Finset
namespace FairPCA

noncomputable section

variable {n k : ℕ}

/-- The selected index is the first member of an inversion. -/
def inversions (β : Fin n → ℝ) (P : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (P ×ˢ Pᶜ).filter fun ij => β ij.1 < β ij.2

@[simp] theorem mem_inversions {β : Fin n → ℝ} {P : Finset (Fin n)} {i j : Fin n} :
    (i, j) ∈ inversions β P ↔ i ∈ P ∧ j ∉ P ∧ β i < β j := by
  simp [inversions, and_assoc]

/-- Every selected replacement pairs with every skipped, higher-ranked direction. -/
theorem correction_product_le (β : Fin n → ℝ) (P T : Finset (Fin n))
    (h : ∀ i ∈ P \ T, ∀ j ∈ T \ P, β i < β j) :
    (T \ P).card * (P \ T).card ≤ (inversions β P).card := by
  rw [mul_comm, ← card_product]
  apply card_le_card
  rintro ⟨i, j⟩ hij
  obtain ⟨hi, hj⟩ := mem_product.mp hij
  exact mem_inversions.mpr ⟨(mem_sdiff.mp hi).1, (mem_sdiff.mp hj).2, h i hi j hj⟩

/-- The balance of removals and additions, in a form without truncated subtraction. -/
theorem correction_balance (P T : Finset (Fin n)) :
    (T \ P).card + P.card = (P \ T).card + T.card := by
  rw [card_sdiff_add_card, card_sdiff_add_card, union_comm]

/-- The common-basis matrix of an orthogonal coordinate projection. -/
def coordProj (P : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i ∈ P then 1 else 0

theorem rank_coordProj (P : Finset (Fin n)) : (coordProj P).rank = P.card := by
  unfold coordProj
  rw [Matrix.rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  by_cases h : i ∈ P <;> simp [h]

theorem rank_coordProj_sub (P T : Finset (Fin n)) :
    (coordProj P - coordProj T).rank = (P \ T).card + (T \ P).card := by
  have hd : Disjoint (P \ T) (T \ P) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  unfold coordProj
  rw [Matrix.diagonal_sub, Matrix.rank_diagonal, Fintype.card_subtype,
    ← card_union_of_disjoint hd]
  congr 1
  ext i
  by_cases h : i ∈ P <;> by_cases g : i ∈ T <;> simp [h, g]

/-- A top set is weakly ordered across its boundary, and on ties it favors `P`. -/
def IsTop (β : Fin n → ℝ) (P T : Finset (Fin n)) : Prop :=
  T.card = P.card ∧
  (∀ i ∉ T, ∀ j ∈ T, β i ≤ β j) ∧
  (∀ i ∈ P \ T, ∀ j ∈ T \ P, β i < β j)

private theorem exists_upper_set {α : Type*} [LinearOrder α] (w : Fin n → α)
    (d : ℕ) (hd : d ≤ n) :
    ∃ T : Finset (Fin n), T.card = d ∧ ∀ i ∉ T, ∀ j ∈ T, w i ≤ w j := by
  induction d with
  | zero => exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨T, hT, htop⟩ := ih (by omega)
    have hn : Tᶜ.Nonempty := by
      rw [← card_pos, card_compl, Fintype.card_fin, hT]
      omega
    obtain ⟨x, hx, hmax⟩ := Tᶜ.exists_max_image w hn
    refine ⟨insert x T, by rw [card_insert_of_notMem (mem_compl.mp hx), hT], ?_⟩
    intro i hi j hj
    have hi' : i ∉ T := fun h => hi (mem_insert_of_mem h)
    rcases mem_insert.mp hj with rfl | hj
    · exact hmax i (mem_compl.mpr hi')
    · exact htop i hi' j hj

theorem exists_top (β : Fin n → ℝ) (P : Finset (Fin n)) : ∃ T, IsTop β P T := by
  let w := fun i => toLex (β i, if i ∈ P then (1 : ℕ) else 0)
  obtain ⟨T, hT, htop⟩ := exists_upper_set w P.card
    (by simpa using card_le_univ P)
  refine ⟨T, hT, fun i hi j hj => (Prod.Lex.le_iff'.mp (htop i hi j hj)).1, ?_⟩
  intro i hi j hj
  obtain ⟨hiP, hiT⟩ := mem_sdiff.mp hi
  obtain ⟨hjT, hjP⟩ := mem_sdiff.mp hj
  have h := Prod.Lex.le_iff.mp (htop i hiT j hjT)
  simpa [w, hiP, hjP] using h

/-- With inversion budget `k`, the rank difference is twice the number of swaps.
Use budget `k - 1` after reducing the number of measurements for Fair PCA. -/
theorem few_swaps (β : Fin n → ℝ) (P : Finset (Fin n))
    (hinv : (inversions β P).card ≤ k) :
    ∃ T, IsTop β P T ∧
      (T \ P).card ^ 2 ≤ (inversions β P).card ∧
      (coordProj P - coordProj T).rank = 2 * (T \ P).card ∧
      (coordProj P - coordProj T).rank ≤ 2 * Nat.sqrt k := by
  obtain ⟨T, hT⟩ := exists_top β P
  have he := card_sdiff_comm hT.1.symm
  have hs := correction_product_le β P T hT.2.2
  rw [he, ← pow_two] at hs
  refine ⟨T, hT, hs, ?_, ?_⟩
  · rw [rank_coordProj_sub, he, two_mul]
  · rw [rank_coordProj_sub, he, ← two_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_sqrt'.mpr (hs.trans hinv))

/-- The upper spectral set for the open half-line `(θ, ∞)`. -/
def above (β : Fin n → ℝ) (θ : ℝ) : Finset (Fin n) :=
  univ.filter fun i => θ < β i

@[simp] theorem mem_above {β : Fin n → ℝ} {θ : ℝ} {i : Fin n} :
    i ∈ above β θ ↔ θ < β i := by simp [above]

/-- The indices in the closed interval `[b,b+γ]`. -/
def window (β : Fin n → ℝ) (b γ : ℝ) : Finset (Fin n) :=
  univ.filter fun i => b ≤ β i ∧ β i ≤ b + γ

@[simp] theorem mem_window {β : Fin n → ℝ} {b γ : ℝ} {i : Fin n} :
    i ∈ window β b γ ↔ b ≤ β i ∧ β i ≤ b + γ := by simp [window]

def WindowBound (β : Fin n → ℝ) (γ : ℝ) (k : ℕ) : Prop :=
  ∀ b, (window β b γ).card ≤ k + 1

def cutoffRadius (γ : ℝ) (k : ℕ) : ℝ := γ / (4 * (k + 2 : ℝ))

theorem cutoffRadius_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < cutoffRadius γ k := by
  unfold cutoffRadius
  positivity

/-- The `k + 2` closed subintervals of radius `δ` centered at `b + (4q + 2)δ`
are disjoint. If each met the spectrum, there would be too many indices in the window. -/
theorem exists_gap (β : Fin n → ℝ) {b γ : ℝ} (hγ : 0 < γ)
    (hw : (window β b γ).card ≤ k + 1) :
    ∃ θ : ℝ, b < θ ∧ θ ≤ b + γ ∧ ∀ i, cutoffRadius γ k < |β i - θ| := by
  let δ := cutoffRadius γ k
  have hδ : 0 < δ := cutoffRadius_pos hγ k
  have he : 4 * (k + 2 : ℝ) * δ = γ := by
    unfold δ cutoffRadius
    exact mul_div_cancel₀ _ (by positivity)
  let c := fun q : Fin (k + 2) => b + (4 * (q.val : ℝ) + 2) * δ
  have hc (q : Fin (k + 2)) : b + δ ≤ c q ∧ c q + δ ≤ b + γ := by
    have hq : (q.val : ℝ) + 1 ≤ (k : ℝ) + 2 := by exact_mod_cast q.isLt
    unfold c
    constructor
    · linarith only [hδ, mul_nonneg (Nat.cast_nonneg (α := ℝ) q.val) hδ.le]
    · linarith only [hδ, he, mul_le_mul_of_nonneg_right hq hδ.le]
  by_contra h
  have hbad (q : Fin (k + 2)) : ∃ i, |β i - c q| ≤ δ := by
    by_contra! hq
    exact h ⟨c q, by linarith [(hc q).1], by linarith [(hc q).2], hq⟩
  choose f hf using hbad
  have hf' (q) := abs_sub_le_iff.mp (hf q)
  have maps : Set.MapsTo f ↑(univ : Finset (Fin (k + 2))) ↑(window β b γ) := by
    intro q _
    exact mem_window.mpr ⟨by linarith [(hc q).1, (hf' q).2],
      by linarith [(hc q).2, (hf' q).1]⟩
  have small : (window β b γ).card < (univ : Finset (Fin (k + 2))).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨p, _, q, _, hpq, hfe⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  have sep (i j : Fin (k + 2)) (hij : i < j) : f i ≠ f j := by
    have hlt : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hi := (hf' i).1
    have hj := (hf' j).2
    intro hsame
    rw [hsame] at hi
    unfold c at hi hj
    linarith only [hi, hj, hδ, mul_le_mul_of_nonneg_right hlt hδ.le]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact sep p q hlt hfe
  · exact sep q p hgt hfe.symm

/-- The cutoff lies just above the minimum eigenvalue in a top set of size `P.card`. -/
theorem exists_spectral_cutoff (β : Fin n → ℝ) (P : Finset (Fin n))
    (hP : P.Nonempty) {γ R : ℝ} (hγ : 0 < γ) (hR : γ ≤ R / 4)
    (hβ : ∀ i, |β i| ≤ R / 4) (hw : WindowBound β γ k) :
    ∃ θ : ℝ, |θ| ≤ R / 2 ∧ (∀ i, cutoffRadius γ k < |β i - θ|) ∧
      (above β θ).card ≤ P.card ∧ P.card ≤ (above β θ).card + (k + 1) := by
  obtain ⟨T, hT, ht, _⟩ := exists_top β P
  have hn : T.Nonempty := card_pos.mp (hT.symm ▸ hP.card_pos)
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image β hn
  obtain ⟨θ, hlow, hhigh, hgap⟩ := exists_gap β hγ (hw (β j))
  have sub : above β θ ⊆ T := by
    intro i hi
    by_contra hout
    exact (ht i hout j hj).not_gt (hlow.trans (mem_above.mp hi))
  have lost : T \ above β θ ⊆ window β (β j) γ := by
    intro i hi
    obtain ⟨hiT, hiθ⟩ := mem_sdiff.mp hi
    exact mem_window.mpr ⟨hmin i hiT, (le_of_not_gt (mt mem_above.mpr hiθ)).trans hhigh⟩
  refine ⟨θ, ?_, hgap, (card_le_card sub).trans_eq hT, ?_⟩
  · obtain ⟨hl, hu⟩ := abs_le.mp (hβ j)
    rw [abs_le]
    constructor <;> linarith
  · have := (card_le_card lost).trans (hw (β j))
    have := card_sdiff_add_card_eq_card sub
    omega

theorem correction_count {a b : ℕ} (hab : a * b ≤ k) (hle : a ≤ b)
    (hgap : b ≤ a + (k + 1)) : a + b ≤ k + 1 := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.succ_mul, Nat.mul_succ] at hab
      omega

/-- Every removal above the cutoff is strictly better than every addition below it. -/
theorem few_corrections (β : Fin n → ℝ) (P : Finset (Fin n)) (θ : ℝ)
    (hinv : (inversions β P).card ≤ k)
    (hup : (above β θ).card ≤ P.card) (hlo : P.card ≤ (above β θ).card + (k + 1)) :
    (above β θ \ P).card * (P \ above β θ).card ≤ k ∧
    (above β θ \ P).card + (P \ above β θ).card ≤ k + 1 := by
  have hprod := correction_product_le β P (above β θ) (by
    intro i hi j hj
    exact (le_of_not_gt (mt mem_above.mpr (mem_sdiff.mp hi).2)).trans_lt
      (mem_above.mp (mem_sdiff.mp hj).1))
  have heq := correction_balance P (above β θ)
  exact ⟨hprod.trans hinv, correction_count (hprod.trans hinv) (by omega) (by omega)⟩

/-- Coordinate eigenvectors in the common eigenbasis. -/
def coordVector (i : Fin n) : Fin n → ℝ := Pi.single i 1

theorem coordVector_eigen (β : Fin n → ℝ) (i : Fin n) :
    (Matrix.diagonal β).mulVec (coordVector i) = β i • coordVector i := by
  rw [coordVector, Matrix.diagonal_mulVec_single]
  ext j
  by_cases h : j = i <;> simp [h]

theorem coordProj_isProjector (P : Finset (Fin n)) : IsProjector P.card (coordProj P) := by
  unfold IsProjector coordProj
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i ∈ P <;> simp [hi]
  · rw [Matrix.trace_diagonal, ← sum_filter]
    simp

theorem coordProj_sum (P : Finset (Fin n)) :
    coordProj P = ∑ i ∈ P, Matrix.vecMulVec (coordVector i) (coordVector i) := by
  ext i j
  rw [coordProj, Matrix.diagonal_apply, Matrix.sum_apply]
  simp only [Matrix.vecMulVec_apply, coordVector, Pi.single_apply, ite_mul, one_mul,
    zero_mul, sum_ite_eq]
  by_cases h : i = j <;> by_cases g : i ∈ P <;> simp [h, g, Ne.symm]

/-- The decomposition in equation (3), before undoing the common change of basis. -/
theorem coordProj_corrections (P T : Finset (Fin n)) :
    coordProj P = coordProj T -
      (∑ i ∈ T \ P, Matrix.vecMulVec (coordVector i) (coordVector i)) +
      (∑ i ∈ P \ T, Matrix.vecMulVec (coordVector i) (coordVector i)) := by
  rw [← coordProj_sum, ← coordProj_sum]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ P <;> by_cases hj : i ∈ T <;> simp [coordProj, hi, hj]
  · simp [coordProj, hij]

/-- Spectral reduction with the exact threshold gap and correction budget. -/
theorem spectral_reduction (β : Fin n → ℝ) (P : Finset (Fin n))
    (hP : P.Nonempty) {γ R : ℝ} (hγ : 0 < γ) (hR : γ ≤ R / 4)
    (hβ : ∀ i, |β i| ≤ R / 4) (hw : WindowBound β γ k)
    (hinv : (inversions β P).card ≤ k) :
    ∃ θ : ℝ, |θ| ≤ R / 2 ∧ (∀ i, cutoffRadius γ k < |β i - θ|) ∧
      (above β θ).card ≤ P.card ∧ P.card ≤ (above β θ).card + (k + 1) ∧
      (above β θ \ P).card * (P \ above β θ).card ≤ k ∧
      (above β θ \ P).card + (P \ above β θ).card ≤ k + 1 ∧
      (∀ i ∈ P \ above β θ, β i < θ) ∧
      coordProj P = coordProj (above β θ) -
        (∑ i ∈ above β θ \ P, Matrix.vecMulVec (coordVector i) (coordVector i)) +
        (∑ i ∈ P \ above β θ, Matrix.vecMulVec (coordVector i) (coordVector i)) := by
  obtain ⟨θ, hθ, hgap, hu, hl⟩ := exists_spectral_cutoff β P hP hγ hR hβ hw
  obtain ⟨hprod, hsum⟩ := few_corrections β P θ hinv hu hl
  refine ⟨θ, hθ, hgap, hu, hl, hprod, hsum, ?_, coordProj_corrections P _⟩
  intro i hi
  have hle := le_of_not_gt (mt mem_above.mpr (mem_sdiff.mp hi).2)
  exact lt_of_le_of_ne hle (sub_ne_zero.mp (abs_pos.mp ((cutoffRadius_pos hγ k).trans (hgap i))))

section UniformGap

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-- For a fixed set of `k+2` indices the spread of their eigenvalues has a
strictly positive minimum on the compact parameter set. -/
private theorem spread_lower_bound (β : X → Fin n → ℝ) (hB : IsCompact B)
    (hne : B.Nonempty) (hc : ∀ i, ContinuousOn (fun x => β x i) B)
    (hm : ∀ x ∈ B, WindowBound (β x) 0 k)
    (S : Finset (Fin n)) (hS : S.card = k + 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ B, ∀ b γ, S ⊆ window (β x) b γ → ε ≤ γ := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  let g := fun i x => β x i
  let spread := fun x => (S.sup' hn g) x - (S.inf' hn g) x
  have hcont : ContinuousOn spread B :=
    (ContinuousOn.finset_sup' (f := g) hn (fun i _ => hc i)).sub
      (ContinuousOn.finset_inf' (f := g) hn (fun i _ => hc i))
  obtain ⟨y, hy, hmin⟩ := hB.exists_isMinOn hne hcont
  refine ⟨spread y, ?_, ?_⟩
  · by_contra! h
    unfold spread at h
    rw [Finset.sup'_apply, Finset.inf'_apply, sub_nonpos] at h
    have sub : S ⊆ window (β y) (S.inf' hn (β y)) 0 := by
      intro i hi
      rw [mem_window, add_zero]
      exact ⟨inf'_le _ hi, (le_sup' (β y) hi).trans h⟩
    have := (card_le_card sub).trans (hm y hy _)
    omega
  · intro x hx b γ hsub
    refine (hmin hx).trans ?_
    unfold spread
    rw [Finset.sup'_apply, Finset.inf'_apply]
    have hl : b ≤ S.inf' hn (β x) :=
      le_inf' hn _ (fun i hi => (mem_window.mp (hsub hi)).1)
    have hu : S.sup' hn (β x) ≤ b + γ :=
      sup'_le hn _ (fun i hi => (mem_window.mp (hsub hi)).2)
    change S.sup' hn (β x) - S.inf' hn (β x) ≤ γ
    linarith

/-- The uniform closed-window bound in Section 2. The hypotheses are continuity
of each eigenvalue and the pointwise multiplicity bound (the case `γ = 0`).
No ordering of the indexed eigenvalues is necessary. -/
theorem uniform_window_bound (β : X → Fin n → ℝ) (hB : IsCompact B)
    (hc : ∀ i, ContinuousOn (fun x => β x i) B)
    (hm : ∀ x ∈ B, WindowBound (β x) 0 k) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ B, WindowBound (β x) γ k := by
  by_cases hne : B.Nonempty
  case neg => exact ⟨1, one_pos, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩
  let sets := (univ : Finset (Fin n)).powersetCard (k + 2)
  have joint (T : Finset (Finset (Fin n))) (hT : T ⊆ sets) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ S ∈ T, ∀ x ∈ B, ∀ b γ, S ⊆ window (β x) b γ → ε ≤ γ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert S T _ ih =>
      obtain ⟨hS, hT'⟩ := insert_subset_iff.mp hT
      obtain ⟨a, ha, h₁⟩ := spread_lower_bound β hB hne hc hm S (mem_powersetCard.mp hS).2
      obtain ⟨b, hb, h₂⟩ := ih hT'
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro U hU x hx z γ hsub
      rcases mem_insert.mp hU with rfl | hU
      · exact (min_le_left _ _).trans (h₁ x hx z γ hsub)
      · exact (min_le_right _ _).trans (h₂ U hU x hx z γ hsub)
  obtain ⟨ε, hε, hall⟩ := joint sets Subset.rfl
  refine ⟨min 1 (ε / 2), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro x hx b
  by_contra! h
  obtain ⟨S, hsub, hS⟩ := exists_subset_card_eq (show k + 2 ≤ _ from h)
  have hmem : S ∈ sets := mem_powersetCard.mpr ⟨subset_univ _, hS⟩
  have := (hall S hmem x hx _ _ hsub).trans (min_le_right _ _)
  linarith

/-- In an orthogonal eigenbasis, the shifted rank bound directly bounds each
eigenvalue multiplicity. -/
theorem multiplicity_of_shift_rank {M U : Sq ℝ n} {β : Fin n → ℝ}
    (hU : U * U.transpose = 1) (hdiag : M = U * Matrix.diagonal β * U.transpose)
    (hr : ∀ μ : ℝ, n - k - 1 ≤ (M - μ • (1 : Sq ℝ n)).rank) :
    WindowBound β 0 k := by
  intro μ
  have h : M - μ • (1 : Sq ℝ n) =
      U * Matrix.diagonal (fun i => β i - μ) * U.transpose := by
    have hd : Matrix.diagonal (fun i => β i - μ) =
        Matrix.diagonal β - μ • (1 : Sq ℝ n) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      simp
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hU, hdiag]
  have hle := hr μ
  rw [h] at hle
  have hd := (hle.trans (Matrix.rank_mul_le_left _ _)).trans (Matrix.rank_mul_le_right _ _)
  rw [Matrix.rank_diagonal, Fintype.card_subtype] at hd
  have hc : (univ.filter fun i => β i - μ ≠ 0) = (window β μ 0)ᶜ := by
    ext i
    simp [sub_ne_zero, ← le_antisymm_iff, eq_comm]
  rw [hc] at hd
  have hsum := card_add_card_compl (window β μ 0)
  rw [Fintype.card_fin] at hsum
  omega

theorem orthogonal_mem_cube {U : Sq ℝ n} (hU : U * U.transpose = 1) :
    U ∈ cube n := by
  intro i j
  have hrow : ∑ l, (U i l)^2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun Q : Sq ℝ n => Q i i) hU
  have hs : (U i j)^2 ≤ 1 := by
    rw [← hrow]
    exact single_le_sum (f := fun l => (U i l)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (U i j - 1), sq_nonneg (U i j + 1)]

/-- A common gap for a continuous matrix family under the shifted rank bound.
We compactify the choice of eigenbasis by adjoining the orthogonal matrix to the
parameter. This gives the bound for every diagonalization, including repeated
eigenvalues and arbitrary labelings, without choosing continuous eigenvectors. -/
theorem uniform_window_of_shift_rank (M : X → Sq ℝ n) (hB : IsCompact B)
    (hc : Continuous M)
    (hr : ∀ x ∈ B, ∀ μ : ℝ, n - k - 1 ≤ (M x - μ • (1 : Sq ℝ n)).rank) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ x ∈ B, ∀ (U : Sq ℝ n) (β : Fin n → ℝ),
      U * U.transpose = 1 → M x = U * Matrix.diagonal β * U.transpose → WindowBound β γ k := by
  let e := fun p : X × Sq ℝ n => (p.2.transpose * M p.1 * p.2).diag
  let D := (B ×ˢ cube n) ∩ {p : X × Sq ℝ n | p.2 * p.2.transpose = 1 ∧
    M p.1 = p.2 * Matrix.diagonal (e p) * p.2.transpose}
  have hU : Continuous (fun p : X × Sq ℝ n => p.2) := continuous_snd
  have hM : Continuous (fun p : X × Sq ℝ n => M p.1) := hc.comp continuous_fst
  have he : Continuous e := ((hU.matrix_transpose.matrix_mul hM).matrix_mul hU).matrix_diag
  have hD : IsCompact D := by
    apply (hB.prod (compact_cube n)).inter_right
    exact (isClosed_eq (hU.matrix_mul hU.matrix_transpose) continuous_const).inter
      (isClosed_eq hM ((hU.matrix_mul he.matrix_diagonal).matrix_mul hU.matrix_transpose))
  have hm : ∀ p ∈ D, WindowBound (e p) 0 k := by
    intro p hp
    exact multiplicity_of_shift_rank hp.2.1 hp.2.2 (hr p.1 hp.1.1)
  obtain ⟨γ, hγ, hu, hw⟩ := uniform_window_bound e hD
    (fun i => ((continuous_apply i).comp he).continuousOn) hm
  refine ⟨γ, hγ, hu, ?_⟩
  intro x hx U β ho hdiag
  have heq : e (x,U) = β := by
    change (U.transpose * M x * U).diag = β
    have ho' := mul_eq_one_comm.mp ho
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho', Matrix.one_mul,
      Matrix.mul_assoc, ho', Matrix.mul_one, Matrix.diag_diagonal]
  have hmem : (x,U) ∈ D := by
    refine ⟨⟨hx, orthogonal_mem_cube ho⟩, ho, ?_⟩
    rw [heq]
    exact hdiag
  exact heq ▸ hw (x,U) hmem

end UniformGap

end
end FairPCA
