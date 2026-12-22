import FairPCA.MinorBasis

/-!
An elementary proof of the uniform perturbation rank bound. In the reciprocal
parameter z = 1/u, the unperturbed pencil at z = 0 consists of the powers of D.
For each r-subset T, a polynomial vanishing exactly on the complementary
nodes gives a test vector. The resulting matrix of principal minors is diagonal
at z = 0. Its determinant therefore excludes just finitely many z, uniformly
over all nonzero vectors of pencil coefficients.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix Polynomial Filter Topology
variable {n m r k : ℕ}

/-- The entries 1 through n of the diagonal perturbation. -/
def node (i : Fin n) : ℝ := (i.val : ℝ) + 1

theorem node_injective : Function.Injective (node (n := n)) := by
  intro i j he
  apply Fin.ext
  exact_mod_cast add_right_cancel he

def D (n : ℕ) := diagonal (node (n := n))

def diagPowers (n m : ℕ) (j : Fin m) : Matrix (Fin n) (Fin n) ℝ := D n ^ j.val

def probePoly (T : Samples n r) : ℝ[X] := ∏ i ∈ T.valᶜ, (X - C (node i))

def probe (m : ℕ) (T : Samples n r) (j : Fin m) : ℝ := (probePoly T).coeff j.val

theorem probePoly_degree (T : Samples n r) : (probePoly T).natDegree = n - r := by
  unfold probePoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [Finset.card_compl, sample_size T]

theorem probePoly_ne_zero_iff (T : Samples n r) (i : Fin n) :
    (probePoly T).eval (node i) ≠ 0 ↔ i ∈ T.val := by
  simp only [probePoly, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_ne_zero_iff,
    sub_ne_zero, Ne, node_injective.eq_iff, Finset.mem_compl]
  constructor
  · intro h
    by_contra hi
    exact h i hi rfl
  · intro hi j hj he
    exact hj (he ▸ hi)

theorem probe_pencil (T : Samples n r) (hsize : m + r = n + 1) :
    pencil (diagPowers n m) (probe m T) =
      diagonal (fun i => (probePoly T).eval (node i)) := by
  have hcard : r ≤ n := by
    have := T.val.card_le_univ
    rwa [Fintype.card_fin, sample_size] at this
  have hdeg : (probePoly T).natDegree < m := by rw [probePoly_degree]; omega
  ext i l
  by_cases he : i = l
  · subst l
    simp only [pencil, of_apply, diagPowers, D, diagonal_pow, diagonal_apply_eq,
      Pi.pow_apply, eval_eq_sum_range' hdeg, probe]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp [pencil, diagPowers, D, diagonal_pow, diagonal_apply_ne _ he]

theorem probe_minor_ne_zero_iff (T S : Samples n r) (hsize : m + r = n + 1) :
    principalMinor (pencil (diagPowers n m) (probe m T)) S ≠ 0 ↔ T = S := by
  rw [probe_pencil T hsize, principalMinor, submatrix_diagonal _ _ Subtype.val_injective,
    det_diagonal, Finset.prod_ne_zero_iff]
  simp only [Function.comp_apply, probePoly_ne_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h
    apply Subtype.ext
    symm
    exact Finset.eq_of_subset_of_card_le (fun i hi => h ⟨i, hi⟩)
      (by rw [sample_size T, sample_size S])
  · rintro rfl i
    exact i.property

theorem probe_det_ne_zero (hsize : m + r = n + 1) :
    (testMatrix (diagPowers n m) (probe m (r := r))).det ≠ 0 := by
  let M := testMatrix (diagPowers n m) (probe m (r := r))
  have he (T S : Samples n r) : M T S ≠ 0 ↔ T = S := probe_minor_ne_zero_iff T S hsize
  have hdiag : M = diagonal (fun S => M S S) := by
    ext T S
    by_cases h : T = S
    · subst S
      rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ h]
      exact not_not.mp (mt (he T S).mp h)
  change M.det ≠ 0
  rw [hdiag, det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun S _ => (he S S).mpr rfl

/-- An affine pencil of matrix families, in the variable z. -/
def affine (G H : Fin m → Matrix (Fin n) (Fin n) ℝ) (z : ℝ) :=
  fun j => G j + z • H j

def minorPoly (G H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m → ℝ) (S : Samples n r) : ℝ[X] :=
  (Matrix.of fun i l : S.val =>
    ∑ j, (C (G j i.val l.val) + X * C (H j i.val l.val)) * C (y j)).det

theorem minorPoly_eval (G H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m → ℝ) (S : Samples n r) (z : ℝ) :
    evalRingHom z (minorPoly G H y S) = principalMinor (pencil (affine G H z) y) S := by
  rw [minorPoly, RingHom.map_det, RingHom.mapMatrix_apply, principalMinor]
  congr 1
  ext i l
  simp only [Matrix.map_apply, of_apply, map_sum, map_mul, map_add]
  simp [pencil, affine]

/-- One univariate polynomial, independent of the pencil coefficients y. -/
def testPoly (G H : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Samples n r → Fin m → ℝ) :
    ℝ[X] := (Matrix.of fun T S => minorPoly G H (x T) S).det

theorem testPoly_eval (G H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (z : ℝ) :
    (testPoly G H x).eval z = (testMatrix (affine G H z) x).det := by
  change evalRingHom z (testPoly G H x) = _
  rw [testPoly, RingHom.map_det, RingHom.mapMatrix_apply, testMatrix]
  congr 1
  ext T S
  simp only [Matrix.map_apply, of_apply, minorPoly_eval]

theorem affine_eventually_rank (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsize : m + r = n + 1) :
    ∀ᶠ z : ℝ in cofinite, ∀ y : Fin m → ℝ, y ≠ 0 →
      r ≤ (pencil (affine (diagPowers n m) H z) y).rank := by
  let p := testPoly (diagPowers n m) H (probe m (r := r))
  have hp : p ≠ 0 := by
    have he : p.eval 0 ≠ 0 := by
      have hz : affine (diagPowers n m) H 0 = diagPowers n m := by
        funext j
        simp [affine]
      unfold p
      rw [testPoly_eval, hz]
      exact probe_det_ne_zero hsize
    exact fun h => he (by simp [h])
  have hgood : ∀ᶠ z : ℝ in cofinite, p.eval z ≠ 0 := by
    rw [eventually_cofinite]
    simpa [Polynomial.IsRoot] using finite_setOf_isRoot hp
  filter_upwards [hgood] with z hz y hy
  apply rank_of_testMatrix_det _ (probe m (r := r)) (by omega) _ y hy
  rwa [← testPoly_eval]

theorem reciprocal_pencil (G H : Fin m → Matrix (Fin n) (Fin n) ℝ) {u : ℝ} (hu : u ≠ 0)
    (y : Fin m → ℝ) :
    pencil (affine G H u⁻¹) (u • y) = pencil (affine H G u) y := by
  ext i l
  simp only [pencil, affine, of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp
  ring

/-- For all sufficiently small positive u, all nonzero pencil combinations
simultaneously have rank at least n + 1 - m. No symmetry assumption is needed. -/
theorem uniform_rank (H : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ y : Fin m → ℝ, y ≠ 0 →
      n + 1 - m ≤ (pencil (affine H (diagPowers n m) u) y).rank := by
  by_cases h : m ≤ n + 1
  · have hg := affine_eventually_rank (r := n + 1 - m) H (by omega)
    have hlarge := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually
      (hg.filter_mono atTop_le_cofinite)
    filter_upwards [hlarge, self_mem_nhdsWithin] with u hgood hu y hy
    have hu' : u ≠ 0 := ne_of_gt hu
    have hr := hgood (u • y) (smul_ne_zero hu' hy)
    rwa [reciprocal_pencil _ _ hu'] at hr
  · filter_upwards with u y hy
    omega

theorem pencil_eq_sum (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (y : Fin m → ℝ) :
    pencil H y = ∑ j, y j • H j := by
  ext i l
  simp [pencil, Matrix.sum_apply, mul_comm]

/-- The note indexes B from 1. The exponent of B i with zero-based indices is i + 2. -/
def perturbed (C : Matrix (Fin n) (Fin n) ℝ) (B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ) (w : Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C + u • D n + ∑ i, w i • (B i + u • D n ^ (i.val + 2))

def family (C : Matrix (Fin n) (Fin n) ℝ) (B : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Fin (k + 2) → Matrix (Fin n) (Fin n) ℝ :=
  Fin.cons 1 (Fin.cons C B)

def weights (u μ : ℝ) (w : Fin k → ℝ) : Fin (k + 2) → ℝ :=
  Fin.cons (-μ / (1 + u)) (Fin.cons 1 w)

theorem weights_ne_zero (u μ : ℝ) (w : Fin k → ℝ) : weights u μ w ≠ 0 := by
  intro he
  have h := congrFun he (Fin.succ (0 : Fin (k + 1)))
  simp [weights] at h

theorem pencil_shift (C : Matrix (Fin n) (Fin n) ℝ) (B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    {u : ℝ} (hu : 0 < u) (w : Fin k → ℝ) (μ : ℝ) :
    pencil (affine (family C B) (diagPowers n (k + 2)) u) (weights u μ w) =
      perturbed C B u w - μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [pencil_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [family, affine, diagPowers, weights, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, pow_zero, zero_add, pow_one, one_smul, perturbed]
  have he : (-μ / (1 + u)) • (1 + u • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      -(μ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [show (1 : Matrix (Fin n) (Fin n) ℝ) + u • 1 = (1 + u) •
        (1 : Matrix (Fin n) (Fin n) ℝ) by rw [add_smul, one_smul], smul_smul,
      div_mul_cancel₀ _ (by positivity), neg_smul]
  rw [he]
  abel

/-- The simultaneous bound from Section 2, including every real shift μ. -/
theorem perturbed_rank (C : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (w : Fin k → ℝ) (μ : ℝ),
      n - k - 1 ≤ (perturbed C B u w - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  filter_upwards [uniform_rank (family C B), self_mem_nhdsWithin] with u h hu w μ
  have hr := h (weights u μ w) (weights_ne_zero u μ w)
  rw [pencil_shift C B hu] at hr
  omega

theorem ker_finrank_le_of_rank {A : Matrix (Fin n) (Fin n) ℝ} (h : n - k - 1 ≤ A.rank) :
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ k + 1 := by
  have ht := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at ht
  unfold Matrix.rank at h
  omega

theorem perturbed_nullity (C : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ (w : Fin k → ℝ) (μ : ℝ), Module.finrank ℝ
      (LinearMap.ker (perturbed C B u w - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) ≤ k + 1 := by
  filter_upwards [perturbed_rank C B] with u h w μ
  exact ker_finrank_le_of_rank (h w μ)

/-- Dyadic existence for any prescribed size envelope. This does not bound the exponent. -/
theorem dyadic_perturbation (C : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k → Matrix (Fin n) (Fin n) ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ a : ℕ, (1 / 2 : ℝ) ^ a < b ∧ ∀ (w : Fin k → ℝ) (μ : ℝ),
      n - k - 1 ≤ (perturbed C B ((1 / 2 : ℝ) ^ a) w -
        μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  have hlim : Tendsto (fun a : ℕ => (1 / 2 : ℝ) ^ a) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun a => pow_pos (by norm_num : (0 : ℝ) < 1 / 2) a⟩
  exact ((hlim.eventually (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb))).and
    (hlim.eventually (perturbed_rank C B))).exists

end FairPCA.Perturb
