import FairPCA.Basic

/-! # Rational approximation of fixed-rank orthogonal projectors

Split an idempotent through its range and express the orthogonal projector
as a rational function of a frame. Rational frames near the given one retain
invertible Gram matrices, so the approximating projectors have exactly the
prescribed trace.
-/

namespace FairPCA

open Matrix Topology Filter

variable {n d : ℕ}

/-- Split an idempotent through coordinates on its range. Taking the trace
identifies the number of coordinates, including for the zero projector. -/
private theorem split_projector {P : Sq ℝ n} (hP : IsProjector d P) :
    ∃ (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin d) (Fin n) ℝ),
      X * Y = P ∧ Y * X = 1 := by
  let f := Matrix.toLin' P
  let m := Module.finrank ℝ (LinearMap.range f)
  let e : LinearMap.range f ≃ₗ[ℝ] Fin m → ℝ :=
    (Module.finBasis ℝ (LinearMap.range f)).equivFun
  let u := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp f.rangeRestrict
  have hfix (x : LinearMap.range f) : f.rangeRestrict x.val = x := by
    obtain ⟨x, y, rfl⟩ := x
    apply Subtype.ext
    change (Matrix.toLin' P) ((Matrix.toLin' P) y) = (Matrix.toLin' P) y
    rw [← Matrix.toLin'_mul_apply, hP.2.1]
  have huv : u.comp v = f := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = f x
    rw [e.symm_apply_apply]
    rfl
  have hvu : v.comp u = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change e (f.rangeRestrict (e.symm x).val) = x
    rw [hfix, e.apply_symm_apply]
  let X := LinearMap.toMatrix' u
  let Y := LinearMap.toMatrix' v
  have hXY : X * Y = P := by
    rw [show X * Y = LinearMap.toMatrix' (u.comp v) from
      (LinearMap.toMatrix'_comp u v).symm, huv]
    exact LinearMap.toMatrix'_toLin' P
  have hYX : Y * X = 1 := by
    rw [show Y * X = LinearMap.toMatrix' (v.comp u) from
      (LinearMap.toMatrix'_comp v u).symm, hvu, LinearMap.toMatrix'_id]
  have hdim : d = m := by
    have ht := hP.2.2
    rw [← hXY, Matrix.trace_mul_comm, hYX, Matrix.trace_one, Fintype.card_fin] at ht
    exact Nat.cast_injective ht.symm
  subst d
  exact ⟨X, Y, hXY, hYX⟩

variable {K : Type} [Field K]

/-- Projection onto the columns of a frame when its Gram matrix is invertible. -/
noncomputable def frameProjector (X : Matrix (Fin n) (Fin d) K) : Sq K n :=
  X * ((Xᵀ * X)⁻¹ * Xᵀ)

theorem isProjector_frameProjector (X : Matrix (Fin n) (Fin d) K)
    (h : (Xᵀ * X).det ≠ 0) : IsProjector d (frameProjector X) := by
  have hinv : (Xᵀ * X)⁻¹ * Xᵀ * X = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  unfold frameProjector
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc X _ X, hinv, Matrix.mul_one]
  · rw [Matrix.trace_mul_comm, hinv, Matrix.trace_one, Fintype.card_fin]

/-- Symmetry forces the left inverse in the splitting to be the usual
Gram matrix formula. In particular, the Gram matrix is nonsingular. -/
theorem exists_projector_frame {P : Sq ℝ n} (hP : IsProjector d P) :
    ∃ X : Matrix (Fin n) (Fin d) ℝ, (Xᵀ * X).det ≠ 0 ∧ frameProjector X = P := by
  obtain ⟨X, Y, hXY, hYX⟩ := split_projector hP
  have hPX : P * X = X := by
    rw [← hXY, Matrix.mul_assoc, hYX, Matrix.mul_one]
  have hXtP : Xᵀ * P = Xᵀ := by
    simpa only [Matrix.transpose_mul, hP.1] using congrArg Matrix.transpose hPX
  have hgram : Xᵀ * X * Y = Xᵀ := by
    rw [Matrix.mul_assoc, hXY, hXtP]
  have hinv : Xᵀ * X * (Y * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, hgram, ← Matrix.transpose_mul, hYX, Matrix.transpose_one]
  have hdet := Matrix.isUnit_det_of_right_inverse hinv
  refine ⟨X, hdet.ne_zero, ?_⟩
  have hY : (Xᵀ * X)⁻¹ * Xᵀ = Y := by
    exact (congrArg ((Xᵀ * X)⁻¹ * ·) hgram.symm).trans
      (Matrix.nonsing_inv_mul_cancel_left _ _ hdet)
  rw [frameProjector, hY, hXY]

/-- Multiplication of rectangular real matrices is jointly continuous. -/
private theorem continuousAt_rect_mul {T : Type} [TopologicalSpace T] {x : T} {k : ℕ}
    {A : T → Matrix (Fin n) (Fin d) ℝ} {B : T → Matrix (Fin d) (Fin k) ℝ}
    (ha : ContinuousAt A x) (hb : ContinuousAt B x) :
    ContinuousAt (fun y => A y * B y) x := by
  have hc : Continuous (fun p : Matrix (Fin n) (Fin d) ℝ × Matrix (Fin d) (Fin k) ℝ =>
      p.1 * p.2) := continuous_fst.matrix_mul continuous_snd
  exact hc.continuousAt.comp (ha.prodMk hb)

private theorem continuous_gram :
    Continuous (fun X : Matrix (Fin n) (Fin d) ℝ => Xᵀ * X) :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

theorem continuousAt_frameProjector (X : Matrix (Fin n) (Fin d) ℝ)
    (h : (Xᵀ * X).det ≠ 0) : ContinuousAt frameProjector X := by
  have hr : ContinuousAt Ring.inverse (Xᵀ * X).det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ h
  have hi : ContinuousAt (fun Y : Matrix (Fin n) (Fin d) ℝ => (Yᵀ * Y)⁻¹) X :=
    (continuousAt_matrix_inv _ hr).comp
      (f := fun Y : Matrix (Fin n) (Fin d) ℝ => Yᵀ * Y) continuous_gram.continuousAt
  exact continuousAt_rect_mul continuousAt_id
    (continuousAt_rect_mul hi continuous_id.matrix_transpose.continuousAt)

private theorem dense_rational_frames :
    DenseRange (fun X : Matrix (Fin n) (Fin d) ℚ => X.map (Rat.castHom ℝ)) :=
  DenseRange.piMap fun _ : Fin n =>
    DenseRange.piMap fun _ : Fin d => Rat.isDenseEmbedding_coe_real.dense

/-- Casting a rational frame to the reals commutes with projection. The
nonsingularity assumption is made on the real frame, where openness applies. -/
theorem rational_frame_cast (X : Matrix (Fin n) (Fin d) ℚ)
    (h : ((X.map (Rat.castHom ℝ))ᵀ * X.map (Rat.castHom ℝ)).det ≠ 0) :
    IsProjector d (frameProjector X) ∧
      toReal (frameProjector X) = frameProjector (X.map (Rat.castHom ℝ)) := by
  let f := Rat.castHom ℝ
  have hgram : (Xᵀ * X).map f = (X.map f)ᵀ * X.map f := by
    rw [Matrix.map_mul, Matrix.transpose_map]
  have hdet : (Xᵀ * X).det ≠ 0 := by
    intro hz
    apply h
    rw [← hgram]
    exact (f.map_det _).symm.trans ((congrArg f hz).trans (map_zero f))
  have hinv : ((Xᵀ * X)⁻¹).map f = ((X.map f)ᵀ * X.map f)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hgram, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
    exact Matrix.map_one f (map_zero f) (map_one f)
  refine ⟨isProjector_frameProjector _ hdet, ?_⟩
  unfold toReal frameProjector
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hinv]

/-- Rational symmetric idempotents of trace `d` are dense in the real
Grassmannian of trace `d`. -/
theorem rational_dense {P : Sq ℝ n} (hP : IsProjector d P) :
    P ∈ closure {X : Sq ℝ n | ∃ Q : Sq ℚ n, IsProjector d Q ∧ toReal Q = X} := by
  obtain ⟨X, hdet, rfl⟩ := exists_projector_frame hP
  rw [mem_closure_iff_nhds]
  intro U hU
  have h₁ : {Y : Matrix (Fin n) (Fin d) ℝ | (Yᵀ * Y).det ≠ 0} ∈ 𝓝 X :=
    continuous_gram.matrix_det.continuousAt.eventually_ne hdet
  have h₂ := (continuousAt_frameProjector X hdet).preimage_mem_nhds hU
  obtain ⟨Y, hY, hYU⟩ := dense_rational_frames.mem_nhds (inter_mem h₁ h₂)
  exact ⟨_, hYU, frameProjector Y, rational_frame_cast Y hY⟩

end FairPCA
