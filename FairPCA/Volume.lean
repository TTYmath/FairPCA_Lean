import FairPCA.Recovery

/-! # A local volume certificate for rational column recovery

Every failed cofactor test yields an exchange more than doubling the
minor volume. A passing minor gives a polynomial loss in the projection
error, allowing a tighter input tolerance. No running-time assertion is
made here for finding a nonzero initial minor or implementing the swaps.
-/

namespace FairPCA
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n d : ℕ}

private theorem mulVec_abs_le {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}
    {x : ι → ℝ} {a b : ℝ} (ha : ∀ i j, |A i j| ≤ a) (ha₀ : 0 ≤ a)
    (hb : ∀ i, |x i| ≤ b) (i : ι) :
    |(A *ᵥ x) i| ≤ Fintype.card ι * (a * b) := by
  change |∑ j, A i j * x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun j => |A i j * x j|) (a * b) (fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (ha i j) (hb j) (abs_nonneg _) ha₀)

/-- A bordered minor estimate from the cofactor bound and a rank-deficient
comparison matrix, using the maximal coordinate of a null vector. -/
theorem volume_det_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {B C : Matrix ι ι ℝ} {a b : ℝ} (hs : C.det = 0)
    (ha : ∀ i j, |B.adjugate i j| ≤ a) (ha₀ : 0 ≤ a)
    (hb : ∀ i j, |B i j - C i j| ≤ b) (hb₀ : 0 ≤ b) :
    |B.det| ≤ (Fintype.card ι : ℝ)^2 * a * b := by
  obtain ⟨x, hx, hcx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨i, Finset.mem_univ i⟩
  have hk₀ : 0 < |x k| := (abs_pos.mpr hi).trans_le (hk i (Finset.mem_univ _))
  have hbound := mulVec_abs_le ha ha₀
    (mulVec_abs_le (A := B - C) hb hb₀ (x := x) (fun j => hk j (Finset.mem_univ _))) k
  rw [Matrix.sub_mulVec, hcx, sub_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul] at hbound
  exact (mul_le_mul_iff_left₀ hk₀).mp (hbound.trans_eq (by ring))

def borderIdx (r : Fin d → Fin n) (i : Fin n) : Fin d ⊕ Unit → Fin n :=
  Sum.elim r (fun _ => i)

def borderMinor (Y : Sq ℝ n) (r c : Fin d → Fin n) (i j : Fin n) :=
  Y.submatrix (borderIdx r i) (borderIdx c j)

theorem border_det {Y : Sq ℝ n} {r c : Fin d → Fin n}
    (hu : (Y.submatrix r c).det ≠ 0) (i j : Fin n) :
    (borderMinor Y r c i j).det = (Y.submatrix r c).det *
      (Y - Y.submatrix id c * (Y.submatrix r c)⁻¹ * Y.submatrix r id) i j := by
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hu)
  have he : borderMinor Y r c i j =
      Matrix.fromBlocks (Y.submatrix r c) (Y.submatrix r (fun _ : Unit => j))
        (Y.submatrix (fun _ : Unit => i) c) (Y.submatrix (fun _ : Unit => i) (fun _ : Unit => j)) := by
    ext a b
    cases a <;> cases b <;> rfl
  rw [he, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_unique (n := Unit)]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.submatrix_apply, id_eq]

/-- A local volume condition, testing all cofactors of all one-row and
one-column extensions of the chosen minor. -/
def VolumeStable (Y : Sq ℝ n) (r c : Fin d → Fin n) : Prop :=
  (Y.submatrix r c).det ≠ 0 ∧ ∀ i j a b,
    |(borderMinor Y r c i j).adjugate a b| ≤ 2 * |(Y.submatrix r c).det|

theorem volume_interpolation {Y P : Sq ℝ n} {r c : Fin d → Fin n} {δ : ℝ}
    (hv : VolumeStable Y r c) (hp : IsProjector d P)
    (he : ∀ i j, |Y i j - P i j| ≤ δ) (hδ : 0 ≤ δ) (i j : Fin n) :
    |(Y - Y.submatrix id c * (Y.submatrix r c)⁻¹ * Y.submatrix r id) i j| ≤
      2 * ((d : ℝ) + 1)^2 * δ := by
  have hs : (borderMinor P r c i j).det = 0 := by
    by_contra h
    have hr : (borderMinor P r c i j).rank ≤ P.rank :=
      Matrix.rank_submatrix_le P _ _
    rw [Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)), hp.rank_eq] at hr
    simp at hr
  have hb := volume_det_bound hs (hv.2 i j) (by positivity)
    (fun a b => he (borderIdx r i a) (borderIdx c j b)) hδ
  rw [border_det hv.1, abs_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Nat.cast_add, Nat.cast_one] at hb
  exact (mul_le_mul_iff_right₀ (abs_pos.mpr hv.1)).mp (hb.trans_eq (by ring))

theorem volume_columns {Y P : Sq ℝ n} {r c : Fin d → Fin n} {δ : ℝ}
    (hn : 0 < n) (hv : VolumeStable Y r c) (hp : IsProjector d P)
    (he : ∀ i j, |Y i j - P i j| ≤ δ) (hδ : 0 ≤ δ) :
    let V := Y.submatrix id c
    LinearIndependent ℝ V.col ∧ IsProjector d (frameProjector V) ∧
      ‖(1 - frameProjector V) * Y‖ ≤ n * (2 * ((d : ℝ) + 1)^2 * δ) := by
  intro V
  have hinj : Function.Injective V.mulVec := by
    intro x y hxy
    apply Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv.1))
    funext j
    exact congrFun hxy (r j)
  have hpos : (Vᵀ * V).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self V hinj
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hQ := isProjector_frameProjector V hdet.ne_zero
  refine ⟨Matrix.mulVec_injective_iff.mp hinj, hQ, ?_⟩
  let B := V * (Y.submatrix r c)⁻¹ * Y.submatrix r id
  have hzero : (1 - frameProjector V) * B = 0 := by
    have hfix : frameProjector V * V = V := by
      rw [frameProjector, Matrix.mul_assoc V, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
        Matrix.mul_one]
    rw [show B = V * (Y.submatrix r c)⁻¹ * Y.submatrix r id from rfl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.sub_mul, hfix, Matrix.one_mul,
      sub_self, Matrix.zero_mul, Matrix.zero_mul]
  have hb : ‖Y - B‖ ≤ n * (2 * ((d : ℝ) + 1)^2 * δ) := by
    apply frobenius_of_entries hn (by positivity)
    intro i j
    rw [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)]
    exact volume_interpolation hv hp he hδ i j
  have hr := residual_norm_le hQ (Y - B)
  rw [Matrix.mul_sub, hzero, sub_zero] at hr
  exact hr.trans hb

/-- A failed cofactor check specifies an exchange giving more than twice
the current volume. The new minor drops one row and one column of the
bordered matrix. -/
theorem volume_improvement {Y : Sq ℝ n} {r c : Fin d → Fin n}
    (hu : (Y.submatrix r c).det ≠ 0) (hbad : ¬VolumeStable Y r c) :
    ∃ r' c' : Fin d → Fin n,
      2 * |(Y.submatrix r c).det| < |(Y.submatrix r' c').det| := by
  unfold VolumeStable at hbad
  rw [and_iff_right hu] at hbad
  push Not at hbad
  obtain ⟨i, j, a, b, hab⟩ := hbad
  let e : Fin (d + 1) ≃ (Fin d ⊕ Unit) := Fintype.equivOfCardEq (by simp)
  let u := (e.symm b).succAbove
  let v := (e.symm a).succAbove
  refine ⟨borderIdx r i ∘ e ∘ u, borderIdx c j ∘ e ∘ v, ?_⟩
  have h := Matrix.adjugate_fin_succ_eq_det_submatrix
    ((borderMinor Y r c i j).submatrix e e) (e.symm a) (e.symm b)
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply,
    e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hab
  exact hab

/-- A nonzero initial minor suffices for existence. -/
theorem exists_volume_stable {Y : Sq ℝ n} {r c : Fin d → Fin n}
    (hu : (Y.submatrix r c).det ≠ 0) :
    ∃ r' c' : Fin d → Fin n, VolumeStable Y r' c' := by
  classical
  let f := fun z : (Fin d → Fin n) × (Fin d → Fin n) => |(Y.submatrix z.1 z.2).det|
  obtain ⟨⟨s,t⟩, _, h⟩ := Finset.exists_max_image Finset.univ f
    ⟨(r,c), Finset.mem_univ _⟩
  have hp : 0 < |(Y.submatrix s t).det| :=
    (abs_pos.mpr hu).trans_le (h (r,c) (Finset.mem_univ _))
  refine ⟨s, t, ?_⟩
  by_contra hbad
  obtain ⟨s', t', hgt⟩ := volume_improvement (abs_pos.mp hp) hbad
  exact (not_lt_of_ge (h (s', t') (Finset.mem_univ _))) (lt_trans (by linarith) hgt)

private theorem entry_le_frobenius (A : Sq ℝ n) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, frobenius_sq_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    ← pow_two]
  exact (Finset.single_le_sum (f := fun k => (A i k)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, (A l k)^2)
      (fun l _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Rational recovery with the explicit loss factor from local volume
selection. All columns are selected directly from the input matrix. -/
theorem volume_recovery {Y : Sq ℚ n} {P : Sq ℝ n} {r c : Fin d → Fin n}
    (hn : 0 < n) (hv : VolumeStable (toReal Y) r c) (hp : IsProjector d P) :
    let V := Y.submatrix id c
    LinearIndependent ℝ (V.map (Rat.castHom ℝ)).col ∧
    IsProjector d (frameProjector V) ∧
    ‖toReal (frameProjector V) - P‖ ≤
      Real.sqrt 2 * (1 + 2 * n * ((d : ℝ) + 1)^2) * ‖toReal Y - P‖ := by
  intro V
  let X := (toReal Y).submatrix id c
  obtain ⟨hind, hQ, hres⟩ := volume_columns hn hv hp
    (entry_le_frobenius (toReal Y - P)) (norm_nonneg _)
  have hpos : (Xᵀ * X).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self X (Matrix.mulVec_injective_iff.mpr hind)
  obtain ⟨hq, heq⟩ := rational_frame_cast V
    (((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero)
  refine ⟨hind, hq, ?_⟩
  rw [heq]
  change ‖frameProjector X - P‖ ≤ _
  rw [projector_distance hp hQ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let B := 1 - frameProjector X
  calc
    ‖B * P‖ = ‖B * (P - toReal Y) + B * toReal Y‖ := by
      rw [Matrix.mul_sub, sub_add_cancel]
    _ ≤ ‖B * (P - toReal Y)‖ + ‖B * toReal Y‖ := norm_add_le _ _
    _ ≤ ‖P - toReal Y‖ + n * (2 * ((d : ℝ) + 1)^2 * ‖toReal Y - P‖) :=
      add_le_add (residual_norm_le hQ _) hres
    _ = _ := by rw [norm_sub_rev P]; ring


private theorem independent_columns_of_rank {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hr : d ≤ A.rank) : ∃ c : Fin d → Fin n, LinearIndependent ℝ (A.submatrix id c).col := by
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℝ A.col
  letI : Fintype κ := Fintype.ofInjective a ha
  have hc : Fintype.card (Fin d) ≤ Fintype.card κ := by
    rw [Fintype.card_fin, linearIndependent_iff_card_eq_finrank_span.mp hind,
      Set.finrank, hspan, ← Matrix.rank_eq_finrank_span_cols]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨a ∘ e, hind.comp e e.injective⟩

/-- A rank lower bound ensures a nonzero seed minor, by choosing
independent columns and then independent rows. -/
theorem nonzero_minor_of_rank {Y : Sq ℝ n} (hr : d ≤ Y.rank) :
    ∃ r c : Fin d → Fin n, (Y.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := independent_columns_of_rank Y hr
  have ht : d ≤ (Y.submatrix id c)ᵀ.rank := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have he := linearIndependent_iff_card_eq_finrank_span.mp hc
    rw [Fintype.card_fin, Set.finrank] at he
    exact he.le
  obtain ⟨r, h⟩ := independent_columns_of_rank _ ht
  refine ⟨r, c, ?_⟩
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr h))).ne_zero

theorem volume_stable_of_rank {Y : Sq ℝ n} (hr : d ≤ Y.rank) :
    ∃ r c : Fin d → Fin n, VolumeStable Y r c := by
  obtain ⟨_, _, h⟩ := nonzero_minor_of_rank hr
  exact exists_volume_stable h

end FairPCA
