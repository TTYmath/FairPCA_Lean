import Mathlib

/-!
A rank certificate by interpolation of principal minors.
The rows of the test matrix evaluate the principal minors of a linear pencil
at a specified list of coefficient vectors. If this matrix is invertible,
the minors span all homogeneous polynomials of their degree.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix Module MvPolynomial

variable {n m r : ℕ}

abbrev Samples (n r : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard r)

theorem sample_size (S : Samples n r) : S.val.card = r :=
  (Finset.mem_powersetCard.mp S.property).2

theorem samples_card (n r : ℕ) : Fintype.card (Samples n r) = n.choose r := by
  simp [Samples]

/-- Stars and bars, expressed as a linear equivalence on homogeneous forms. -/
def formEquiv (m r : ℕ) :
    homogeneousSubmodule (Fin m) ℝ r ≃ₗ[ℝ] (Sym (Fin m) r →₀ ℝ) := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  refine (Finsupp.supportedEquivFinsupp _).trans (Finsupp.domLCongr ?_)
  exact (Sym.equivNatSum (Fin m) r).symm

theorem form_finrank (m r : ℕ) :
    finrank ℝ (homogeneousSubmodule (Fin m) ℝ r) = (m + r - 1).choose r := by
  rw [(formEquiv m r).finrank_eq, finrank_finsupp_self, Sym.card_sym_eq_choose, Fintype.card_fin]

def pencil (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (y : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l => ∑ j, H j i l * y j

def principalMinor (A : Matrix (Fin n) (Fin n) ℝ) (S : Samples n r) : ℝ :=
  (A.submatrix (fun i : S.val => i.val) (fun i : S.val => i.val)).det

def minorForm (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (S : Samples n r) :
    MvPolynomial (Fin m) ℝ :=
  (Matrix.of fun i l : S.val => ∑ j, C (H j i.val l.val) * X j).det

theorem minorForm_eval (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (S : Samples n r)
    (y : Fin m → ℝ) :
    eval y (minorForm H S) = principalMinor (pencil H y) S := by
  rw [minorForm, RingHom.map_det, RingHom.mapMatrix_apply, principalMinor]
  congr 1
  ext i l
  simp [pencil]

theorem minorForm_homogeneous (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (S : Samples n r) :
    (minorForm H S).IsHomogeneous r := by
  rw [minorForm, det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hg : (∏ i : S.val, ∑ j, C (H j (σ i).val i.val) * X j).IsHomogeneous
      (∑ _i : S.val, 1) := by
    exact IsHomogeneous.prod _ _ (fun _ => 1) fun i _ =>
      IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _
  have hc : (∑ _i : S.val, 1 : ℕ) = r := by simp [sample_size S]
  rw [hc] at hg
  simpa only [map_intCast, Matrix.of_apply] using hg.C_mul (↑(Equiv.Perm.sign σ) : ℤ)

def testMatrix (H : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Samples n r → Fin m → ℝ) :
    Matrix (Samples n r) (Samples n r) ℝ :=
  Matrix.of fun T S => principalMinor (pencil H (x T)) S

theorem minor_rank_le {A : Matrix (Fin n) (Fin n) ℝ} {S : Samples n r}
    (h : principalMinor A S ≠ 0) : r ≤ A.rank := by
  have hr := A.rank_submatrix_le (fun i : S.val => i.val) (fun i : S.val => i.val)
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)),
    Fintype.card_coe, sample_size S] at hr
  exact hr

/-- Interpolation coefficients for the coordinate power yⱼʳ. -/
def minorCoeffs (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (j : Fin m) : Samples n r → ℝ :=
  (testMatrix H x)⁻¹ *ᵥ (fun T => (x T j) ^ r)

/-- Inverting the test matrix recovers the coordinate powers identically in y. -/
theorem minor_expansion (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (hsize : m + r - 1 = n)
    (hdet : (testMatrix H x).det ≠ 0) (j : Fin m) (y : Fin m → ℝ) :
    y j ^ r = ∑ S, principalMinor (pencil H y) S * minorCoeffs H x j S := by
  let W := homogeneousSubmodule (Fin m) ℝ r
  letI : FiniteDimensional ℝ W := Module.Finite.equiv (formEquiv m r).symm
  let p : Samples n r → W := fun S => ⟨minorForm H S, minorForm_homogeneous H S⟩
  let L : (Samples n r → ℝ) →ₗ[ℝ] W :=
    { toFun := fun c => ∑ S, c S • p S
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  have he (c : Samples n r → ℝ) (z : Fin m → ℝ) :
      eval z (L c).val = ∑ S, principalMinor (pencil H z) S * c S := by
    simp [L, p, Algebra.smul_def, minorForm_eval, mul_comm]
  have hinj : Function.Injective L := by
    intro c d h
    apply Matrix.mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det (testMatrix H x)).mpr (isUnit_iff_ne_zero.mpr hdet))
    funext T
    exact (he c (x T)).symm.trans ((congrArg (fun w : W => eval (x T) w.val) h).trans (he d (x T)))
  have hdim : finrank ℝ (Samples n r → ℝ) = finrank ℝ W := by
    rw [finrank_pi, samples_card, form_finrank, hsize]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨c, hc⟩ := hsurj ⟨X j ^ r, isHomogeneous_X_pow j r⟩
  have hrep (z : Fin m → ℝ) : z j ^ r = ∑ S, principalMinor (pencil H z) S * c S := by
    simpa [hc] using he c z
  have heq : (fun T => (x T j) ^ r) = testMatrix H x *ᵥ c :=
    funext fun T => hrep (x T)
  rw [minorCoeffs, heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  exact hrep y

theorem rank_of_testMatrix_det (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (hsize : m + r - 1 = n)
    (hdet : (testMatrix H x).det ≠ 0) (y : Fin m → ℝ) (hy : y ≠ 0) :
    r ≤ (pencil H y).rank := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  by_contra hlt
  have hz (S : Samples n r) : principalMinor (pencil H y) S = 0 := by
    by_contra hn
    exact hlt (minor_rank_le hn)
  have hzero := minor_expansion H x hsize hdet j y
  simp [hz, pow_ne_zero r hj] at hzero

end FairPCA.Perturb
