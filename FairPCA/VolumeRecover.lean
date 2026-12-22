import FairPCA.VolumeBits
import FairPCA.VolumeDet

/-! # Executable rational recovery with local exchanges

The selection stage clears dyadic denominators once. All determinants,
including those for the final adjugate, use the integer trace recurrence.
The stricter tolerance absorbs the local volume estimate.
-/

namespace FairPCA.VolumeSearch
open Matrix
open scoped Matrix.Norms.Frobenius

variable {n d l : ℕ}

/-- Input after l entry-bisection steps. -/
def clearDyadic (l : ℕ) (Y : Sq ℚ n) : Sq ℤ n :=
  Matrix.of fun i j => ((2 : ℚ)^l * Y i j).num

def Dyadic (l : ℕ) (Y : Sq ℚ n) : Prop :=
  ∃ T : Sq ℤ n, (∀ i j, (T i j).natAbs ≤ 2^(l+1)) ∧
    (∀ i j, (T i j : ℝ) = (2:ℝ)^l * toReal Y i j)

theorem clear_spec {Y : Sq ℚ n} (h : Dyadic l Y) :
    Scaled (clearDyadic l Y) (toReal Y) (2^l) ∧ Bounded (clearDyadic l Y) (l+1) ∧
    ∀ i j, ((clearDyadic l Y i j) : ℚ) = 2^l * Y i j := by
  obtain ⟨T, hb, he⟩ := h
  have hq (i j) : ((T i j) : ℚ) = 2^l * Y i j := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact he i j
  have ht : clearDyadic l Y = T := by
    rw [clearDyadic]
    ext i j
    rw [Matrix.of_apply, ← hq, Rat.num_intCast]
  rw [ht]
  refine ⟨⟨by positivity, he⟩, ?_, hq⟩
  intro i j
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hb i j

/-- Compute every cofactor once by replacing one row with a unit vector. -/
def cofactors (G : Sq ℤ d) : Sq ℤ d :=
  Matrix.of fun i j => FL.det (G.updateRow j (Pi.single i 1))

theorem cofactors_eq (G : Sq ℤ d) : cofactors G = G.adjugate := by
  rw [cofactors]
  ext i j
  rw [Matrix.of_apply, FL.det_correct, Matrix.adjugate_apply]

/-- The rational projector is a quotient of one integer matrix by one
integer. The inputs to the final divisions require no nested inverses. -/
def finish (V : Matrix (Fin n) (Fin d) ℤ) : Sq ℚ n :=
  let G := (FL.materialize (Vᵀ * V)).1
  let den := FL.det G
  let adj := (FL.materialize (cofactors G)).1
  let num := (FL.materialize (V * adj * Vᵀ)).1
  (den : ℚ)⁻¹ • num.map (Int.castRingHom ℚ)

theorem finish_eq (V : Matrix (Fin n) (Fin d) ℤ) :
    finish V = frameProjector (V.map (Int.castRingHom ℚ)) := by
  let f := Int.castRingHom ℚ
  let G := Vᵀ * V
  have hadj : G.adjugate.map f = ((V.map f)ᵀ * V.map f).adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
    unfold G
    rw [Matrix.map_mul, Matrix.transpose_map]
  have hdet : (G.det : ℚ) = ((V.map f)ᵀ * V.map f).det := by
    change f G.det = _
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    unfold G
    rw [Matrix.map_mul, Matrix.transpose_map]
  simp only [finish, FL.materialize_eq, FL.det_correct, cofactors_eq]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hadj, hdet,
    frameProjector, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]

private theorem frame_smul (V : Matrix (Fin n) (Fin d) ℚ) (a : ℚ) (ha : a ≠ 0) :
    frameProjector (a • V) = frameProjector V := by
  rw [frameProjector, frameProjector, Matrix.transpose_smul,
    Matrix.smul_mul a Vᵀ, Matrix.mul_smul Vᵀ, smul_smul]
  by_cases h : IsUnit (Vᵀ * V).det
  · letI : Invertible (a*a) := invertibleOfNonzero (mul_ne_zero ha ha)
    rw [Matrix.inv_smul _ _ h, invOf_eq_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show a * (a * a)⁻¹ * a = 1 by field_simp, one_smul]
  · have hzero : ¬IsUnit ((a * a) • (Vᵀ * V)).det := by
      rw [isUnit_iff_ne_zero, not_ne_iff] at h
      rw [Matrix.det_smul, h, mul_zero, isUnit_iff_ne_zero, not_ne_iff]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hzero,
      Matrix.nonsing_inv_apply_not_isUnit _ h]
    simp

/-- Search and return an exact rank-d rational projector when supplied
with the stated rank and dyadic bounds. -/
def recover (d l : ℕ) (Y : Sq ℚ n) : Sq ℚ n :=
  let T := (FL.materialize (clearDyadic l Y)).1
  match (run FL.evaluator T d (l+1)).key with
  | none => 0
  | some q => finish (T.submatrix id q.2)

theorem recover_frame {Y : Sq ℚ n} (hr : d ≤ (toReal Y).rank) (hc : Dyadic l Y) :
    ∃ q : Key n d, VolumeStable (toReal Y) q.1 q.2 ∧
      recover d l Y = frameProjector (Y.submatrix id q.2) := by
  obtain ⟨hs,hb,hq⟩ := clear_spec hc
  obtain ⟨q, he, hv⟩ := run_stable FL.evaluator hs hb hr
  have ht : ((clearDyadic l Y).submatrix id q.2).map (Int.castRingHom ℚ) =
      (2:ℚ)^l • Y.submatrix id q.2 := by
    ext i j
    exact hq i (q.2 j)
  refine ⟨q, hv, ?_⟩
  simp only [recover, FL.materialize_eq, he, finish_eq, ht]
  exact frame_smul _ _ (by positivity)

/-- Local volume selection requires a polynomially smaller mesh. The
denominator grows by the factor 1 + 2n(d+1)². -/
theorem recover_spec {Y : Sq ℚ n} {P : Sq ℝ n} {ε R η : ℝ}
    (hn : 0 < n) (hr : d ≤ (toReal Y).rank) (hP : IsProjector d P)
    (hc : ∃ T : Sq ℤ n, (∀ i j, (T i j).natAbs ≤ 2^(l+1)) ∧
      (∀ i j, (T i j : ℝ) = (2:ℝ)^l * toReal Y i j))
    (hε : 0 ≤ ε) (hR : 0 < R)
    (hη : η ≤ ε / (32 * n * R * (1 + 2*n*((d:ℝ)+1)^2)))
    (hY : ‖toReal Y - P‖ ≤ 2 * Real.sqrt n * η) :
    IsProjector d (recover d l Y) ∧ ‖toReal (recover d l Y) - P‖ ≤ ε / (4*R) := by
  obtain ⟨q, hv, he⟩ := recover_frame hr (show Dyadic l Y from hc)
  rw [he]
  obtain ⟨_, hq, hdist⟩ := volume_recovery hn hv hP
  refine ⟨hq, hdist.trans ?_⟩
  let C := 1 + 2 * n * ((d : ℝ) + 1)^2
  have hC : 0 < C := by unfold C; positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : Real.sqrt 2 ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : Real.sqrt n ≤ n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), sq]
    exact le_mul_of_one_le_left (by positivity) hn'
  have he' : ‖toReal Y - P‖ ≤ 2 * n * (ε / (32 * n * R * C)) :=
    hY.trans ((mul_le_mul_of_nonneg_left hη (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (div_nonneg hε (by positivity))))
  calc
    _ ≤ 2 * C * (2 * n * (ε / (32 * n * R * C))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ hC.le) he' (norm_nonneg _) (by positivity)
    _ = ε / (8 * R) := by field_simp; ring
    _ ≤ ε / (4 * R) := by gcongr; norm_num

end FairPCA.VolumeSearch
