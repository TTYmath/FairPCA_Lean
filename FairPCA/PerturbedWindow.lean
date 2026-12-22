import FairPCA.PerturbationBound
import FairPCA.Spectral

/-! The common dyadic perturbation and spectral window on a compact multiplier set. -/

noncomputable section
namespace FairPCA.Perturb
open Matrix Filter Topology
variable {n k : ℕ}

theorem continuous_perturbed (C : Sq ℝ n) (B : Fin k → Sq ℝ n) (u : ℝ) :
    Continuous (perturbed C B u) := by
  unfold perturbed
  fun_prop

theorem window_mono {β : Fin n → ℝ} {γ δ : ℝ} (h : WindowBound β γ k) (hle : δ ≤ γ) :
    WindowBound β δ k := by
  intro b
  refine le_trans (Finset.card_le_card ?_) (h b)
  intro i hi
  obtain ⟨hlo, hhi⟩ := mem_window.mp hi
  exact mem_window.mpr ⟨hlo, hhi.trans (add_le_add_right hle b)⟩

/-- Both dyadic exponents are independent of the multiplier and the eigenbasis.
Only the perturbation exponent a is quantitatively bounded here. -/
theorem common_dyadic_window (C : Sq ℝ n) (B : Fin k → Sq ℝ n)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) (a₀ : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ a b : ℕ, a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) ∧
      (1 / 2 : ℝ) ^ b ≤ 1 ∧ (1 / 2 : ℝ) ^ b ≤ R / 4 ∧
      (∀ (w : Fin k → ℝ) (μ : ℝ), n - k - 1 ≤
        (perturbed C B ((1 / 2 : ℝ) ^ a) w - μ • (1 : Sq ℝ n)).rank) ∧
      ∀ w ∈ K, ∀ (U : Sq ℝ n) (β : Fin n → ℝ),
        U * U.transpose = 1 →
        perturbed C B ((1 / 2 : ℝ) ^ a) w = U * diagonal β * U.transpose →
        WindowBound β ((1 / 2 : ℝ) ^ b) k := by
  obtain ⟨a, hl, hu, hr⟩ := bounded_dyadic_perturbation C B a₀
  obtain ⟨γ, hγ, hg, hw⟩ := uniform_window_of_shift_rank (k := k)
    (perturbed C B ((1 / 2 : ℝ) ^ a)) hK (continuous_perturbed _ _ _) (fun w _ => hr w)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨b, hb⟩ := (hlim.eventually (gt_mem_nhds (lt_min hγ (by positivity : 0 < R / 4)))).exists
  obtain ⟨hbγ, hbR⟩ := lt_min_iff.mp hb
  exact ⟨a, b, hl, hu, hbγ.le.trans hg, hbR.le, hr, fun w hK U β hU he =>
    window_mono (hw w hK U β hU he) hbγ.le⟩

/-- The compact box used for the multipliers in the note. -/
theorem common_box_window (C : Sq ℝ n) (B : Fin k → Sq ℝ n) (W : ℝ)
    (a₀ : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ a b : ℕ, a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) ∧
      (1 / 2 : ℝ) ^ b ≤ 1 ∧ (1 / 2 : ℝ) ^ b ≤ R / 4 ∧
      ∀ (w : Fin k → ℝ), (∀ i, |w i| ≤ W) →
        ∀ (U : Sq ℝ n) (β : Fin n → ℝ), U * U.transpose = 1 →
          perturbed C B ((1 / 2 : ℝ) ^ a) w = U * diagonal β * U.transpose →
          WindowBound β ((1 / 2 : ℝ) ^ b) k := by
  let K := Set.Icc (fun _ : Fin k => -W) (fun _ => W)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨a, b, hl, hu, hb, hbR, _, hw⟩ := common_dyadic_window C B hK a₀ hR
  exact ⟨a, b, hl, hu, hb, hbR, fun w h => hw w
    ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩⟩

end FairPCA.Perturb
