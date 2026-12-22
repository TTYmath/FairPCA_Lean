import FairPCA.QuantGap
import FairPCA.Sparse

/-!
# Bounds on the multipliers for sparse input

Each sparse term is differentiated by Mathlib's formal partial derivative.
The exponent estimate allows repeated monomials. The last theorem applies
to all convex combinations of these gradients, in particular to any
combination supported on the active pieces.
-/

namespace FairPCA.Perturb
open Matrix Finset MvPolynomial

variable {n k s d L ℓ m y : ℕ}

/-- A bit bound for the perturbed measurements at a projector. -/
def measurementExponent (n k L : ℕ) : ℕ := n + (n + (L + n * (k + 2) + 1))

/-- A bit bound for each multiplier, assuming at most m terms in each
polynomial and every individual power at most ℓ. -/
def multiplierExponent (n k L ℓ m : ℕ) : ℕ :=
  m + (L + ℓ + measurementExponent n k L * ℓ * k)

/-- Measurements in the perturbed problem. -/
noncomputable def perturbedMeasurements (B : Fin k → Sq ℚ n) (u : ℝ) (P : Sq ℝ n) :
    Fin k → ℝ :=
  fun i => ((toReal (B i) + u • D n ^ (i.val + 2)) * P).trace

theorem perturbedMeasurements_bound {B : Fin k → Sq ℚ n} {u : ℝ} {P : Sq ℝ n}
    (hB : ∀ t i j, |(B t i j : ℝ)| ≤ 2^L) (hu : |u| ≤ 1) (hp : IsProjector d P)
    (i : Fin k) :
    |perturbedMeasurements B u P i| ≤ (2 : ℝ)^measurementExponent n k L := by
  have hA := shifted_data_bound (A := toReal (B i)) hu (hB i)
    (by omega : i.val + 2 ≤ k + 2)
  unfold perturbedMeasurements measurementExponent
  rw [Matrix.trace]
  apply abs_sum_exp _ (by rw [Fintype.card_fin]; exact card_le_exp n)
  intro l
  rw [Matrix.diag_apply, Matrix.mul_apply]
  apply abs_sum_exp _ (by rw [Fintype.card_fin]; exact card_le_exp n)
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hp.entry_le j l)).trans (hA l j)

/-- A single monomial of the sparse encoding, evaluated after differentiation. -/
private theorem term_derivative_bound (p : Term k) (i : Fin k) {v : Fin k → ℝ}
    (hc : |(p.coeff : ℝ)| ≤ 2^L) (he : ∀ j, p.powers j ≤ ℓ)
    (hv : ∀ j, |v j| ≤ (2 : ℝ)^y) :
    |eval₂ (Rat.castHom ℝ) v (pderiv i (C p.coeff * ∏ j, X j ^ p.powers j))| ≤
      (2 : ℝ)^(L + ℓ + y * ℓ * k) := by
  let f := Finsupp.equivFunOnFinite.symm p.powers
  have hf (j) : f j = p.powers j := rfl
  have hm : C p.coeff * ∏ j, (X j : MvPolynomial (Fin k) ℚ) ^ p.powers j =
      monomial f p.coeff := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  rw [hm, pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply abs_mul_exp
  · change |((p.coeff * ↑(f i) : ℚ) : ℝ)| ≤ _
    rw [Rat.cast_mul, Rat.cast_natCast]
    apply abs_mul_exp hc
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.cast_le.mpr (show f i ≤ ℓ from he i)).trans (card_le_exp ℓ)
  · rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _j : Fin k, (2 : ℝ)^(y * ℓ) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
        intro j _
        rw [abs_pow, pow_mul]
        refine (pow_le_pow_left₀ (abs_nonneg _) (hv j) _).trans ?_
        apply pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        rw [Finsupp.tsub_apply, hf]
        exact (Nat.sub_le _ _).trans (he j)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin, pow_mul 2 (y * ℓ) k]

/-- A coordinate of the formal gradient of a sparse polynomial. -/
noncomputable def sparseGradient (g : Sparse k) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  eval₂ (Rat.castHom ℝ) v (pderiv i (sparsePoly g))

private theorem sparseGradient_sum_bound (g : Sparse k) (i : Fin k) {v : Fin k → ℝ}
    (hc : ∀ p ∈ g, |(p.coeff : ℝ)| ≤ 2^L) (he : ∀ p ∈ g, ∀ j, p.powers j ≤ ℓ)
    (hv : ∀ j, |v j| ≤ (2 : ℝ)^y) :
    |sparseGradient g v i| ≤ g.length * (2 : ℝ)^(L + ℓ + y * ℓ * k) := by
  induction g with
  | nil => simp [sparseGradient, sparsePoly]
  | cons p g ih =>
    have ht := term_derivative_bound p i (hc p (by simp)) (he p (by simp)) hv
    have htail := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))
      (fun q hq => he q (List.mem_cons_of_mem _ hq))
    have hsplit : sparsePoly (p :: g) =
        C p.coeff * (∏ j, X j ^ p.powers j) + sparsePoly g := by simp [sparsePoly]
    rw [sparseGradient, hsplit, map_add, eval₂_add]
    apply (abs_add_le _ _).trans
    refine (add_le_add ht htail).trans_eq ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem sparseGradient_bound (g : Sparse k) (i : Fin k) {v : Fin k → ℝ}
    (hm : g.length ≤ m) (hc : ∀ p ∈ g, |(p.coeff : ℝ)| ≤ 2^L)
    (he : ∀ p ∈ g, ∀ j, p.powers j ≤ ℓ) (hv : ∀ j, |v j| ≤ (2 : ℝ)^y) :
    |sparseGradient g v i| ≤ (2 : ℝ)^(m + (L + ℓ + y * ℓ * k)) := by
  rw [pow_add]
  refine (sparseGradient_sum_bound g i hc he hv).trans ?_
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hm).trans (card_le_exp m)) (by positivity)

/-- A box valid for every convex combination of the gradients evaluated at
the perturbed measurements. The box is independent of u as long as |u| ≤ 1. -/
theorem convex_multiplier_bound {B : Fin k → Sq ℚ n} {u : ℝ} {P : Sq ℝ n}
    (g : Fin (s+1) → Sparse k)
    (hB : ∀ t i j, |(B t i j : ℝ)| ≤ 2^L) (hu : |u| ≤ 1) (hp : IsProjector d P)
    (hm : ∀ j, (g j).length ≤ m)
    (hc : ∀ j, ∀ p ∈ g j, |(p.coeff : ℝ)| ≤ 2^L)
    (he : ∀ j, ∀ p ∈ g j, ∀ i, p.powers i ≤ ℓ)
    {α : Fin (s+1) → ℝ} (hα : ∀ j, 0 ≤ α j) (hs : ∑ j, α j = 1)
    {w : Fin k → ℝ}
    (hw : ∀ i, w i = ∑ j, α j * sparseGradient (g j) (perturbedMeasurements B u P) i)
    (i : Fin k) : |w i| ≤ (2 : ℝ)^multiplierExponent n k L ℓ m := by
  rw [hw]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, α j * (2 : ℝ)^multiplierExponent n k L ℓ m := by
      refine sum_le_sum (fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (hα j)]
      exact mul_le_mul_of_nonneg_left
        (sparseGradient_bound (g j) i (hm j) (hc j) (he j)
          (perturbedMeasurements_bound hB hu hp)) (hα j)
    _ = _ := by rw [← sum_mul, hs, one_mul]

end FairPCA.Perturb
