import FairPCA.PerturbationBound

/-! Quantitative lower bound on principal minors, uniform in the shifted pencil. -/

noncomputable section
namespace FairPCA.Perturb
open Matrix
variable {n m r k : ℕ}

/-- The ℓ¹ norm of the coefficient vector for yⱼʳ. -/
def coeffMass (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ S, |minorCoeffs H x j S|

theorem minor_bound (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) (hsize : m + r = n + 1)
    (hdet : (testMatrix H x).det ≠ 0) (j : Fin m) (y : Fin m → ℝ) (hy : y j ≠ 0) :
    0 < coeffMass H x j ∧ ∃ S : Samples n r,
      |y j| ^ r / coeffMass H x j ≤ |principalMinor (pencil H y) S| := by
  have hr : r ≤ n := by have hj := j.isLt; omega
  have hs : Nonempty (Samples n r) :=
    Fintype.card_pos_iff.mp (by rw [samples_card]; exact Nat.choose_pos hr)
  let f (S : Samples n r) := |principalMinor (pencil H y) S|
  obtain ⟨S, _, hS⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hpow : |y j| ^ r ≤ f S * coeffMass H x j := by
    rw [← abs_pow, minor_expansion H x (by omega) hdet, coeffMass, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro T hT
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hS T hT) (abs_nonneg _)
  have hmass : 0 < coeffMass H x j := by
    by_contra! he
    have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ f S from abs_nonneg _) he
    exact (pow_pos (abs_pos.mpr hy) r).not_ge (hpow.trans hn)
  exact ⟨hmass, S, (div_le_iff₀ hmass).mpr hpow⟩

/-- Coefficient mass for the fixed entry of the perturbed pencil (the C term). -/
def shiftedMass (C : Matrix (Fin n) (Fin n) ℝ) (B : Fin k → Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ) (u : ℝ) : ℝ :=
  coeffMass (affine (diagPowers n (k + 2)) (family C B) u⁻¹)
    (probe (k + 2) (r := r)) (Fin.succ 0)

/-- The uniform bound applies to all multipliers and all shifts at once. -/
theorem bounded_dyadic_minor (C : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k → Matrix (Fin n) (Fin n) ℝ) (a₀ : ℕ) (hsize : k + 2 + r = n + 1) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + r * n.choose (k + 1) ∧
      let u := (1 / 2 : ℝ) ^ a
      0 < shiftedMass C B r u ∧ ∀ (w : Fin k → ℝ) (μ : ℝ), ∃ S : Samples n r,
        u ^ r / shiftedMass C B r u ≤
          |principalMinor (perturbed C B u w - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) S| := by
  obtain ⟨a, hl, hu, ht, _⟩ := bounded_dyadic_rank (family C B) hsize a₀
  have hc : n.choose r = n.choose (k + 1) := by
    rw [show r = n - (k + 1) by omega, Nat.choose_symm (by omega)]
  rw [hc] at hu
  refine ⟨a, hl, hu, ?_⟩
  intro u
  have hu' : 0 < u := by unfold u; positivity
  let H := affine (diagPowers n (k + 2)) (family C B) u⁻¹
  have hd : (testMatrix H (probe (k + 2) (r := r))).det ≠ 0 := by
    unfold H u
    rwa [← testPoly_eval, one_div, inv_pow, inv_inv]
  have hb (w : Fin k → ℝ) (μ : ℝ) :=
    minor_bound H (probe (k + 2) (r := r)) hsize hd (Fin.succ 0) (u • weights u μ w)
      (by simpa [weights] using hu'.ne')
  refine ⟨(hb 0 0).1, fun w μ => ?_⟩
  obtain ⟨S, hs⟩ := (hb w μ).2
  refine ⟨S, ?_⟩
  unfold H at hs
  rw [reciprocal_pencil _ _ hu'.ne', pencil_shift _ _ hu'] at hs
  simpa only [shiftedMass, Pi.smul_apply, smul_eq_mul, weights, Fin.cons_succ,
    Fin.cons_zero, mul_one, abs_of_pos hu'] using hs

end FairPCA.Perturb
