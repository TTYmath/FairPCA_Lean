import FairPCA.Shift
import FairPCA.Witness

/-! # From a second-order multiplier and an exact decision oracle to a rational answer -/
noncomputable section
namespace FairPCA
open Matrix Bisection
variable {n k d t : ℕ} {M : (Fin k → ℝ) → Sq ℝ n} {W R δ η γ : ℝ}

theorem Witness.valid (x : Witness M W R δ) (d : ℕ) (hR : 0 < R) (hδ : 0 < δ)
    (hη : 0 < η) (hsmall : n * η < (1:ℝ)/2) :
    operatorNorm (x.surrogate η - x.exactP) ≤ η ∧
      (x.Accepted d η ↔ x.T.card = d) := by
  obtain ⟨hs,hgap,hn⟩ := shifted_spectral_bounds x.β x.θ x.orth x.diagonalizes
    hR hδ x.spectral x.threshold x.gap
  have hp : IsProjector x.T.card x.exactP := rotated_coordProj_isProjector x.orth x.T
  have he : x.exactP = positiveProjector hs + x.correction := x.exactP_eq hs
  have hi : (positiveProjector hs + x.correction) * (positiveProjector hs + x.correction) =
      positiveProjector hs + x.correction := by rw [← he]; exact hp.2.1
  have h := corrected_filter_rank hs hR hδ hη hgap hn (by simpa using hsmall)
    x.correction d hi
  dsimp only at h
  rw [← he, hp.rank_eq] at h
  exact ⟨h.1,h.2.2⟩

abbrev Admissible (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ) :=
  {x : Witness M W R δ // x.Accepted d η}

def represented (x : Admissible M W R δ η d) := x.1.exactP
def filtered (x : Admissible M W R δ η d) := x.1.surrogate η

/-- The decision problem as a predicate on rational lower bounds. -/
def Decides (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (f : Sq ℝ n → ℝ) (test : Thresholds n → Bool) :=
  oracleSpec (values (filtered (M := M) (W := W) (R := R) (δ := δ) (η := η) (d := d)) f) test

/-- Required second-order input only at one perturbed optimizer. -/
def OptimalMultiplier (M : (Fin k → ℝ) → Sq ℝ n) (W : ℝ) (g : Sq ℝ n → ℝ) (d : ℕ) : Prop :=
  ∃ (P : Sq ℝ n) (w : Fin k → ℝ), IsProjector d P ∧
    (∀ Z : Sq ℝ n, IsProjector d Z → g Z ≤ g P) ∧
    (∀ i, |w i| ≤ W) ∧ Multiplier k (M w) P

theorem filtered_systems {f g : Sq ℝ n → ℝ}
    (hd : 0 < d) (hm : OptimalMultiplier M W g d)
    (hγ : 0 < γ) (hR : γ ≤ R / 4) (hbox : SpectralBox M W R γ)
    (hη : 0 < η) (hsmall : n * η < (1:ℝ)/2)
    (hloss : ∀ Z, IsProjector d Z → |g Z - f Z| ≤ (1 / (2 : ℝ)^t) / 8) :
    Systems d t (represented (M := M) (W := W) (R := R)
      (δ := cutoffRadius γ k) (η := η) (d := d)) filtered f g η := by
  have hδ := cutoffRadius_pos hγ k
  have hpos : 0 < R := by linarith
  have hv := fun x : Witness M W R (cutoffRadius γ k) => x.valid d hpos hδ hη hsmall
  refine ⟨?_, fun x => (hv x.val).1, hloss, ?_⟩
  · intro x
    have hp : IsProjector x.val.T.card x.val.exactP :=
      rotated_coordProj_isProjector x.val.orth x.val.T
    rw [(hv x.val).2.mp x.property] at hp
    exact hp
  · obtain ⟨P,w,hp,hopt,hb,hmp⟩ := hm
    obtain ⟨x,he,hc⟩ := witness_of_multiplier hd hp hb hmp hγ hR hbox
    refine ⟨⟨x,(hv x).2.mpr hc⟩,?_⟩
    change ∀ Z, IsProjector d Z → g Z ≤ g x.exactP
    rwa [he]

theorem spectral_search_correct {g : Sq ℝ n → ℝ} {test : Thresholds n → Bool}
    {recover : Sq ℚ n → Sq ℚ n} (e : Expr n) (hd : 0 < d) (hdn : d < n)
    (hm : OptimalMultiplier M W g d)
    (hγ : 0 < γ) (hR : γ ≤ R / 4) (hbox : SpectralBox M W R γ)
    (hloss : ∀ Z, IsProjector d Z → |g Z - e.evalR Z| ≤ (1 / (2 : ℝ)^t) / 8)
    (ht : Decides M W R (cutoffRadius γ k) (precision n e.radius t) d e.evalR test)
    (hrec : RecoverySpec d recover) :
    OutputSpec d t e.evalR (runSearch e t test recover) := by
  obtain ⟨hη,_,hsmall⟩ := precision_bounds (Nat.zero_lt_of_lt hdn) e.one_le_radius t
  exact runSearch_correct e hdn (filtered_systems hd hm hγ hR hbox hη hsmall hloss) ht hrec

end FairPCA
