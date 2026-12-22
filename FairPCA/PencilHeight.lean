import FairPCA.MatrixHeight
import FairPCA.PolyTests

/-! # Coefficient bounds for the shifted, perturbed pencil

Powers of the fixed diagonal have exponent at most k+1. The dyadic
perturbation has the same assumed weight bound as the rational input
matrices. The shift and the pencil parameters are variables.
-/

namespace FairPCA.Systems
open Height
variable {σ : Type} {D n k u : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

def pencilWeight (n k u : ℕ) := (k+2)*(n+n)+u+1+k+1+1

theorem pencilWeight_mono {m l v : ℕ} (hn : n ≤ m) (hk : k ≤ l) (hu : u ≤ v) :
    pencilWeight n k u ≤ pencilWeight m l v := by
  unfold pencilWeight
  gcongr

theorem nat_height (D z : ℕ) : Good D (z : P(σ)) z := by
  induction z with
  | zero => rw [Nat.cast_zero]; exact Good.zero D
  | succ z ih =>
    rw [Nat.cast_succ]
    exact ih.add ((Good.one D).mono (Nat.zero_le _))

theorem nodal_height (D : ℕ) : Mat D (nodal σ n) n := by
  apply Mat.diagonal
  intro i
  rw [← Nat.cast_succ]
  exact (nat_height D (i.val+1)).mono i.isLt

theorem pencil_height {C : Sq ℚ n} {B : Fin k → Sq ℚ n} {e : ℕ}
    {w : Fin k → P(σ)} {θ : P(σ)}
    (hC : Mat D (rationalMatrix C : Sq P(σ) n) u)
    (hB : ∀ i, Mat D (rationalMatrix (B i) : Sq P(σ) n) u)
    (he : Good D (lit ((1/2:ℚ)^e) : P(σ)) u)
    (hw : ∀ i, Good D (w i) 0) (ht : Good D θ 0) :
    Mat D (pencilPoly C B e w θ) (pencilWeight n k u) := by
  let t := (k+2)*(n+n)+u
  have hD := nodal_height (σ := σ) (n := n) D
  have hu : u ≤ t := Nat.le_add_left _ _
  have hd : n+u ≤ t := by
    unfold t
    rw [Nat.add_mul]
    omega
  have hs : (Finset.univ : Finset (Fin k)).card ≤ 2^k := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_two_pow_self.le
  unfold pencilPoly pencilWeight
  dsimp only
  refine (((hC.mono hu).add ((hD.scale he).mono hd)).mono (Nat.le_add_right _ k)
    |>.add (Mat.sum _ _ ?_ hs)).sub ((Mat.one.scale ht).mono (Nat.zero_le _))
  intro i _
  have hp : (i.val+2)*(n+n)+u ≤ t :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  exact (((hB i).mono hu).add (((hD.pow (i.val+2)).scale he).mono hp)).scale (hw i)

end FairPCA.Systems
