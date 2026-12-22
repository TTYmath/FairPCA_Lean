import Mathlib

/-! # Matrix conventions for the Fair PCA note -/

namespace FairPCA

abbrev Sq (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- The paper's real Grassmannian, also used for its exact rational points. -/
def IsProjector {K : Type} [Field K] {n : ℕ} (d : ℕ) (P : Sq K n) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = (d : K)

noncomputable def toReal {n : ℕ} (P : Sq ℚ n) : Sq ℝ n := P.map (Rat.castHom ℝ)

end FairPCA
