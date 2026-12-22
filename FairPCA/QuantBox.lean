import FairPCA.Main
import FairPCA.MultiplierHeight
import FairPCA.MinorBits

/-!
# A simultaneous quantitative spectral box

The exponents depend on the input heights and the initial perturbation
exponent. No compactness or quantifier-elimination argument is used to choose
the window width. The multiplier hypothesis below retains the second-order
condition at an optimizer and explicitly identifies the coefficient vector
as a convex combination of formal gradients.
-/

namespace FairPCA.Perturb
open Matrix Finset

variable {n k s d L w ℓ m : ℕ}

def windowExponent (n k L w a₀ : ℕ) : ℕ :=
  gapExponent n (pencilSpectralExponent n k L w) (minorBits n k L a₀)

/-- The code for the multiplier and spectral radii uses integers. -/
def spectralRadius (n k L w : ℕ) : ℕ := 4 * 2 ^ pencilSpectralExponent n k L w

theorem spectralRadius_cast (n k L w : ℕ) :
    (spectralRadius n k L w : ℝ) = 4 * (2 : ℝ)^pencilSpectralExponent n k L w := by
  simp [spectralRadius]

theorem spectralRadius_ge_four (n k L w : ℕ) : 4 ≤ spectralRadius n k L w :=
  Nat.le_mul_of_pos_right _ (by positivity)

/-- A quantitative certificate for a specified dyadic candidate. When
the order of the relevant minors is zero, the minor premise is vacuous. -/
theorem spectral_box_of_dyadic_minor (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ a : ℕ)
    {W : ℝ} (hW : W ≤ 2^w) (hC : ∀ i j, RatBits L (C i j))
    (hB : ∀ t i j, RatBits L (B t i j))
    (hmin : k + 1 < n → ∀ y (μ : ℝ), ∃ S : Samples n (n - k - 1),
      (1/2 : ℝ)^minorBits n k L a₀ ≤
        |principalMinor (pencilAt C B a y - μ • (1 : Sq ℝ n)) S|) :
    (∀ y (μ : ℝ), n - k - 1 ≤ (pencilAt C B a y - μ • (1 : Sq ℝ n)).rank) ∧
      SpectralBox (pencilAt C B a) W (spectralRadius n k L w)
        ((1/2 : ℝ)^windowExponent n k L w a₀) := by
  let b := pencilSpectralExponent n k L w
  have hb (y : Fin k → ℝ) (hy : ∀ i, |y i| ≤ W)
      (U : Sq ℝ n) (β : Fin n → ℝ) (ho : U * U.transpose = 1)
      (he : pencilAt C B a y = U * diagonal β * U.transpose) :
      (∀ i, |β i| ≤ (spectralRadius n k L w : ℝ) / 4) ∧ ∀ i, |β i| ≤ (2 : ℝ)^b := by
    have hu : |(1/2 : ℝ)^a| ≤ 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^a)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hβ := perturbed_eigenvalue_bound (C := toReal C) (B := fun i => toReal (B i))
      hu (fun i j => (hC i j).abs_cast_le) (fun t i j => (hB t i j).abs_cast_le)
      (fun i => (hy i).trans hW) ho he
    rw [spectralRadius_cast, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact ⟨hβ, hβ⟩
  by_cases hn : n ≤ k + 1
  · refine ⟨fun y μ => ?_, ?_⟩
    · omega
    · intro y hy U β ho he
      refine ⟨(hb y hy U β ho he).1, ?_⟩
      intro z
      exact (card_le_univ _).trans ((Fintype.card_fin n).le.trans hn)
  · have hsize : k + 2 + (n - k - 1) = n + 1 := by omega
    have hmin := hmin (by omega)
    constructor
    · intro y μ
      obtain ⟨S, hs⟩ := hmin y μ
      exact minor_rank_le (S := S) (abs_pos.mp (lt_of_lt_of_le (by positivity) hs))
    · intro y hy U β ho he
      obtain ⟨h₁, h₂⟩ := hb y hy U β ho he
      exact ⟨h₁, window_of_dyadic_minor hsize (hmin y) ho he h₂⟩

/-- A single perturbation works for all shifts, multipliers and choices of
orthogonal eigenbasis. For n ≤ k+1 the rank and window bounds are automatic. -/
theorem quantitative_spectral_box (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ)
    {W : ℝ} (hW : W ≤ 2^w) (hC : ∀ i j, RatBits L (C i j))
    (hB : ∀ t i j, RatBits L (B t i j)) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) ∧
      (∀ y (μ : ℝ), n - k - 1 ≤ (pencilAt C B a y - μ • (1 : Sq ℝ n)).rank) ∧
      SpectralBox (pencilAt C B a) W (spectralRadius n k L w)
        ((1/2 : ℝ)^windowExponent n k L w a₀) := by
  by_cases hn : n ≤ k + 1
  · exact ⟨a₀, le_rfl, Nat.le_add_right _ _,
      spectral_box_of_dyadic_minor C B a₀ a₀ hW hC hB (by omega)⟩
  · have hsize : k + 2 + (n - k - 1) = n + 1 := by omega
    obtain ⟨a, ha, hu, hmin⟩ := dyadic_minor_bits C B a₀ hsize hC hB
    exact ⟨a, ha, hu, spectral_box_of_dyadic_minor C B a₀ a hW hC hB (fun _ => hmin)⟩

/-- This analytic input asks only for a convex gradient representation and
the second-order conditions. Its coefficient bound follows below. -/
def GradientMultiplier (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → Sparse k) (d a : ℕ) : Prop :=
  let f := lossAt C B (fun j => encodeSparse (g j)) a
  ∃ (P : Sq ℝ n) (v : Fin k → ℝ) (α : Fin (s+1) → ℝ),
    IsProjector d P ∧ (∀ Z, IsProjector d Z → f Z ≤ f P) ∧
    (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧
    (∀ i, v i = ∑ j, α j * sparseGradient (g j)
      (perturbedMeasurements B ((1/2 : ℝ)^a) P) i) ∧
    Multiplier k (pencilAt C B a v) P

theorem GradientMultiplier.bounded {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : Fin (s+1) → Sparse k} {a : ℕ} (h : GradientMultiplier C B g d a)
    (hB : ∀ t i j, RatBits L (B t i j)) (hm : ∀ j, (g j).length ≤ m)
    (hc : ∀ j, ∀ q ∈ g j, RatBits L q.coeff)
    (he : ∀ j, ∀ q ∈ g j, ∀ i, q.powers i ≤ ℓ) :
    OptimalMultiplier (pencilAt C B a) ((2 : ℝ)^multiplierExponent n k L ℓ m)
      (lossAt C B (fun j => encodeSparse (g j)) a) d := by
  obtain ⟨P, v, α, hp, hopt, hα, hs, hv, hmp⟩ := h
  have hu : |(1/2 : ℝ)^a| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^a)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨P, v, hp, hopt, convex_multiplier_bound g (fun t i j => (hB t i j).abs_cast_le)
    hu hp hm (fun j q hq => (hc j q hq).abs_cast_le) he hα hs hv, hmp⟩

end FairPCA.Perturb
