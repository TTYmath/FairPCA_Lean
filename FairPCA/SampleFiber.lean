import FairPCA.Sample
import FairPCA.BlockDegree

/-!
# One-coordinate sampling for the compiled sign tests

Fix the values of variables 1 through r and sample variable 0. The number
of candidate roots is uniform even when specialization makes a polynomial
vanish or decreases its degree. Sampling commutes with embeddings of fields,
so a univariate block admits a sampling polynomial over the rationals.
-/
noncomputable section
namespace FairPCA.Sample
open Systems Polynomial
open scoped Classical
variable {r m d : ℕ} {K L : Type} [Field K] [Field L]

def mapTests (φ : K →+* L) (s : Tests K) : Tests L :=
  s.map fun a => (a.1, a.2.map φ)

theorem product_map (φ : K →+* L) (s : Tests K) :
    product (mapTests φ s) = (product s).map φ := by
  induction s with
  | nil => simp [mapTests, product]
  | cons a s ih =>
    change product ((a.1, a.2.map φ) :: mapTests φ s) = _
    rw [product, product, ih, Polynomial.map_mul]
    simp only [Polynomial.map_eq_zero]
    split <;> simp

theorem radius_map (φ : K →+* L) (f : K[X]) :
    radius (f.map φ) = φ (radius f) := by
  simp only [radius, natDegree_map_eq_of_injective φ.injective, leadingCoeff_map_of_injective
    φ.injective, coeff_map, map_add, map_sum, map_one, map_pow, map_div₀]

theorem sample_map (φ : K →+* L) (s : Tests K) :
    sample (mapTests φ s) = (sample s).map φ := by
  simp only [sample, sampleAt, boundary, product_map, radius_map, ← map_neg, ← map_C,
    ← map_X (f := φ), ← Polynomial.map_sub, ← Polynomial.map_mul, derivative_map]

def slice (φ : ℚ →+* K) (x : Fin r → K) (f : MvPolynomial (Fin (r+1)) ℚ) : K[X] :=
  (MvPolynomial.finSuccEquiv ℚ r f).map (MvPolynomial.eval₂Hom φ x)

theorem slice_degree (φ : ℚ →+* K) (x : Fin r → K) (f : MvPolynomial (Fin (r+1)) ℚ) :
    (slice φ x f).natDegree ≤ f.totalDegree := by
  exact natDegree_map_le.trans
    ((MvPolynomial.natDegree_finSuccEquiv f).le.trans (MvPolynomial.degreeOf_le_totalDegree _ _))

theorem slice_eval (φ : ℚ →+* K) (x : Fin r → K) (t : K)
    (f : MvPolynomial (Fin (r+1)) ℚ) :
    (slice φ x f).eval t = MvPolynomial.eval₂Hom φ (Fin.cons t x) f := by
  unfold slice
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add a b ha hb => rw [map_add, Polynomial.map_add, eval_add, ha, hb, map_add]
  | mul_X a i ha =>
    rw [map_mul, Polynomial.map_mul, eval_mul, ha, map_mul]
    cases i using Fin.cases with
    | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
    | succ i => simp [MvPolynomial.finSuccEquiv_X_succ]

def fiber (φ : ℚ →+* K) (x : Fin r → K) (B : Block (Fin (r+1)) m) : Tests K :=
  B.atoms.map fun a => (a.1, slice φ x a.2)

@[simp] theorem fiber_length (φ : ℚ →+* K) (x : Fin r → K)
    (B : Block (Fin (r+1)) m) : (fiber φ x B).length = m := by
  simp [fiber, B.count]

theorem fiber_degree (φ : ℚ →+* K) (x : Fin r → K)
    {B : Block (Fin (r+1)) m} (hd : B.Bounded d) :
    ∀ a ∈ fiber φ x B, a.2.natDegree ≤ d := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact (slice_degree φ x b.2).trans (hd b hb)

theorem fiber_sample_degree [CharZero K] (φ : ℚ →+* K) (x : Fin r → K)
    {B : Block (Fin (r+1)) m} (hd : B.Bounded d) :
    (sample (fiber φ x B)).natDegree ≤ 2*(m*d)+3 := by
  simpa using sample_degree _ (fiber_degree φ x hd)

theorem fiber_sample_count [CharZero K] (φ : ℚ →+* K) (x : Fin r → K)
    {B : Block (Fin (r+1)) m} (hd : B.Bounded d) :
    (sample (fiber φ x B)).roots.toFinset.card ≤ 2*(m*d)+3 :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (fiber_sample_degree φ x hd))

theorem fiber_holds (x : Fin r → ℝ) (t : ℝ) (B : Block (Fin (r+1)) m) :
    holds (fiber (Rat.castHom ℝ) x B) t ↔
      B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x)) := by
  simp only [holds, fiber, List.forall_mem_map, slice_eval, Block.Holds]

theorem sat_iff_roots (B : Block (Fin (r+1)) m) :
    B.sat ↔ ∃ x : Fin r → ℝ, ∃ t ∈ (sample (fiber (Rat.castHom ℝ) x B)).roots,
      B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x)) := by
  simp_rw [← fiber_holds, ← feasible_iff_roots, fiber_holds]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨Fin.tail x,x 0,by rwa [Fin.cons_self_tail]⟩
  · rintro ⟨x,t,h⟩
    exact ⟨Fin.cons t x,h⟩

theorem fiber_map (φ : ℚ →+* K) (ψ : K →+* L) (x : Fin r → K)
    (B : Block (Fin (r+1)) m) :
    mapTests ψ (fiber φ x B) = fiber (ψ.comp φ) (ψ ∘ x) B := by
  have he : ψ.comp (MvPolynomial.eval₂Hom φ x) =
      MvPolynomial.eval₂Hom (ψ.comp φ) (ψ ∘ x) :=
    RingHom.ext fun f => MvPolynomial.eval₂_comp_left ψ φ x f
  simp only [mapTests, fiber, List.map_map, Function.comp_def, slice, map_map]
  rw [he]
  rfl

/-- The one-variable case uses rational coefficients throughout construction. -/
def univariate (B : Block (Fin 1) m) : Tests ℚ :=
  fiber (RingHom.id ℚ) (0 : Fin 0 → ℚ) B

theorem univariate_map (B : Block (Fin 1) m) :
    mapTests (Rat.castHom ℝ) (univariate B) = fiber (Rat.castHom ℝ) (0 : Fin 0 → ℝ) B := by
  rw [univariate, fiber_map, RingHom.comp_id]
  congr 1
  exact Subsingleton.elim _ _

theorem sat_iff_univariate (B : Block (Fin 1) m) :
    B.sat ↔ ∃ t ∈ ((sample (univariate B)).map (Rat.castHom ℝ)).roots,
      holds (mapTests (Rat.castHom ℝ) (univariate B)) t := by
  rw [← sample_map, univariate_map, sat_iff_roots]
  simp_rw [fiber_holds]
  constructor
  · rintro ⟨x,h⟩
    rwa [Subsingleton.elim x (0 : Fin 0 → ℝ)] at h
  · exact fun h => ⟨0,h⟩

theorem univariate_degree {B : Block (Fin 1) m} (hd : B.Bounded d) :
    (sample (univariate B)).natDegree ≤ 2*(m*d)+3 :=
  fiber_sample_degree _ _ hd

end FairPCA.Sample
