import FairPCA.Oracle
import FairPCA.FilterAction
import FairPCA.Inversions

/-! # Semantics of the spectral search

A witness describes one common eigenbasis. It gives a specification for
a decision procedure, not a fixed-variable encoding of that procedure.
Only the corrections, never the whole eigenbasis, need to be encoded in
the paper's proposed polynomial systems. -/
noncomputable section
namespace FairPCA
open Matrix Module
variable {n k d : ℕ} {M : (Fin k → ℝ) → Sq ℝ n} {W R δ η γ : ℝ}

structure Witness (M : (Fin k → ℝ) → Sq ℝ n) (W R δ : ℝ) where
  w : Fin k → ℝ
  U : Sq ℝ n
  β : Fin n → ℝ
  θ : ℝ
  T : Finset (Fin n)
  box : ∀ i, |w i| ≤ W
  orth : U * U.transpose = 1
  diagonalizes : M w = U * diagonal β * U.transpose
  spectral : ∀ i, |β i| ≤ R / 4
  threshold : |θ| ≤ R / 2
  gap : ∀ i, δ < |β i - θ|
  few : (above β θ \ T).card + (T \ above β θ).card ≤ k+1

namespace Witness

def shift (x : Witness M W R δ) : Sq ℝ n := M x.w - x.θ • (1 : Sq ℝ n)
def exactP (x : Witness M W R δ) : Sq ℝ n := x.U * coordProj x.T * x.U.transpose
def correction (x : Witness M W R δ) : Sq ℝ n :=
  x.U * (coordProj x.T - coordProj (above x.β x.θ)) * x.U.transpose

theorem correction_sum (x : Witness M W R δ) :
    x.correction = x.U *
      (-(∑ i ∈ above x.β x.θ \ x.T, vecMulVec (coordVector i) (coordVector i)) +
        (∑ i ∈ x.T \ above x.β x.θ, vecMulVec (coordVector i) (coordVector i))) *
        x.U.transpose := by
  unfold correction
  rw [coordProj_corrections x.T (above x.β x.θ)]
  congr 2
  abel

theorem exactP_eq (x : Witness M W R δ) (h : x.shift.IsHermitian) :
    x.exactP = positiveProjector h + x.correction := by
  erw [positiveProjector_common_basis x.β x.θ h x.orth x.diagonalizes]
  unfold exactP correction
  rw [Matrix.mul_sub,Matrix.sub_mul]
  abel

def surrogate (η : ℝ) (x : Witness M W R δ) : Sq ℝ n :=
  filterMatrix R (filterLog (R / δ)) (filterLog (1 / η)) x.shift + x.correction

def Accepted (d : ℕ) (η : ℝ) (x : Witness M W R δ) : Prop :=
  |(x.surrogate η).trace - (d : ℝ)| < 1 / 2

end Witness

/-- The exact second-order conditions required of one maximizing projector.
Deriving them for a nonsmooth objective is a separate obligation. -/
def Multiplier (k : ℕ) (H P : Sq ℝ n) : Prop :=
  H.IsSymm ∧ (∀ K : skewDirections n, ((H * P - P * H) * K.val).trace = 0) ∧
    ∃ S : Submodule ℝ (↥(skewDirections n) × ℝ),
      finrank ℝ ((↥(skewDirections n) × ℝ) ⧸ S) ≤ k + 1 ∧ (∀ v ∈ S, v.2 = 0) ∧
        ∀ v ∈ S, 0 ≤ secondVariation H P v.1

def SpectralBox (M : (Fin k → ℝ) → Sq ℝ n) (W R γ : ℝ) : Prop :=
  ∀ w, (∀ i, |w i| ≤ W) → ∀ U : Sq ℝ n, ∀ β : Fin n → ℝ,
    U * U.transpose = 1 → M w = U * diagonal β * U.transpose →
      (∀ i, |β i| ≤ R / 4) ∧ WindowBound β γ k

theorem witness_of_multiplier (hd : 0 < d) {P : Sq ℝ n} (hp : IsProjector d P)
    {w : Fin k → ℝ} (hb : ∀ i, |w i| ≤ W) (hm : Multiplier k (M w) P)
    (hγ : 0 < γ) (hR : γ ≤ R / 4) (hbox : SpectralBox M W R γ) :
    ∃ x : Witness M W R (cutoffRadius γ k), x.exactP = P ∧ x.T.card = d := by
  obtain ⟨hM,hs,S,hc,hv,hpos⟩ := hm
  obtain ⟨_,U,β,T,hU,he,hP,hT,hi⟩ :=
    spectral_structure_of_second_order hM hp hs S hc hv hpos
  obtain ⟨hβ,hw⟩ := hbox w hb U β hU he
  have hne : T.Nonempty := Finset.card_pos.mp (hT.symm ▸ hd)
  obtain ⟨θ,hθ,hgap,_,_,_,hf,_⟩ := spectral_reduction β T hne hγ hR hβ hw hi
  exact ⟨⟨w,U,β,θ,T,hb,hU,he,hβ,hθ,hgap,hf⟩,hP.symm,hT⟩

end FairPCA
