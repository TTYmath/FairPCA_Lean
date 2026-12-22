import FairPCA.Filtered
import FairPCA.PerturbLoss

/-! # The polynomial objective and the spectral reduction

Compare the unconditional but exhaustive solver in FairPCA.Theorem.
This module isolates the analytic and decision hypotheses of the faster
approach. A bound on a number of tests is not a bit-time bound. -/
noncomputable section
namespace FairPCA
open Matrix Perturb Bisection
variable {k n d s : ℕ}

theorem uniform_spectral_radius {M : (Fin k → ℝ) → Sq ℝ n} (hc : Continuous M)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) :
    ∃ r : ℕ, 4 ≤ r ∧ ∀ w ∈ K, ∀ (U : Sq ℝ n) (β : Fin n → ℝ),
      U * U.transpose = 1 → M w = U * diagonal β * U.transpose →
      ∀ i, |β i| ≤ (r : ℝ) / 4 := by
  let e := fun p : (Fin k → ℝ) × Sq ℝ n => (p.2.transpose * M p.1 * p.2).diag
  have hU : Continuous (fun p : (Fin k → ℝ) × Sq ℝ n => p.2) := continuous_snd
  have hM : Continuous (fun p : (Fin k → ℝ) × Sq ℝ n => M p.1) := hc.comp continuous_fst
  have he : Continuous e := ((hU.matrix_transpose.matrix_mul hM).matrix_mul hU).matrix_diag
  obtain ⟨C,hC⟩ := (hK.prod (compact_cube n)).exists_bound_of_continuousOn he.continuousOn
  obtain ⟨r,hr⟩ := exists_nat_gt (4*C)
  refine ⟨r+4,by omega,?_⟩
  intro w hw U β ho hdiag i
  have heq : e (w,U) = β := by
    change (U.transpose * M w * U).diag = β
    have ho' := mul_eq_one_comm.mp ho
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ho', Matrix.one_mul,
      Matrix.mul_assoc, ho', Matrix.mul_one, Matrix.diag_diagonal]
  have hb := hC (w,U) ⟨hw,orthogonal_mem_cube ho⟩
  rw [heq] at hb
  have hi : |β i| ≤ C := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm β i).trans hb
  push_cast
  linarith

def pencilAt (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a : ℕ) :=
  perturbed (toReal C) (fun i => toReal (B i)) ((1/2 : ℝ)^a)

def lossAt (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (p : Fin (s+1) → PolyCode k) (a : ℕ) :=
  perturbedObjective C B (fun j => (p j).poly) ((1/2 : ℝ)^a)

/-- The remaining analytic premise is a bounded second-order multiplier
at a perturbed optimizer. All cutoffs, rank tests, losses, filters and
search widths are chosen simultaneously. The query bound only prices calls. -/
theorem theorem1_spectral (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (p : Fin (s+1) → PolyCode k) (hd : 0 < d) (hdn : d < n) (t : ℕ) (W : ℚ)
    (hap : ∀ a, initialExponent t C B p ≤ a →
       a ≤ initialExponent t C B p + (n - k - 1) * n.choose (k + 1) →
       OptimalMultiplier (pencilAt C B a) W (lossAt C B p a) d) :
    let e := objectiveCode C B p
    let f := objective C B (fun j => (p j).poly)
    ∃ a b r : ℕ, initialExponent t C B p ≤ a ∧
      a ≤ initialExponent t C B p + (n - k - 1) * n.choose (k + 1) ∧ 4 ≤ r ∧
      (∀ w (μ : ℝ), n-k-1 ≤ (pencilAt C B a w - μ • (1 : Sq ℝ n)).rank) ∧
      queries n e.radius t ≤ (1 + n^2) * (t + radiusBits e.radius + 2*n + 7) ∧
      ∀ test, Decides (pencilAt C B a) W r (cutoffRadius ((1/2:ℝ)^b) k)
        (precision n e.radius t) d f test →
        OutputSpec d t f (runSearch e t test (selectProjector hdn.le)) := by
  intro e f
  let K := Set.Icc (fun _ : Fin k => -(W : ℝ)) (fun _ => (W : ℝ))
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨a,b,ha,hu,hb,_,hloss,hrank,hw⟩ :=
    objective_rank_window_explicit d t C B p hK (R := 4) (by norm_num)
  obtain ⟨r,hr,hβ⟩ := uniform_spectral_radius
    (M := pencilAt C B a) (continuous_perturbed _ _ _) hK
  refine ⟨a,b,r,ha,hu,hr,hrank,queries_le _ _ _,?_⟩
  intro test ht
  have hγ : 0 < (1/2:ℝ)^b := by positivity
  have hR : (1/2:ℝ)^b ≤ (r:ℝ) / 4 := by
    have : (4:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have box : SpectralBox (pencilAt C B a) W r ((1/2:ℝ)^b) := by
    intro w h U β ho hm
    have hwK : w ∈ K := ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
    exact ⟨hβ w hwK U β ho hm, hw w hwK U β ho hm⟩
  have he : e.evalR = f := objectiveCode_correct C B p
  rw [← he] at ht ⊢
  apply spectral_search_correct e hd hdn (hap a ha hu) hγ hR box _ ht (exhaustive_recovery_spec hdn.le)
  rw [he]
  exact hloss

end FairPCA
