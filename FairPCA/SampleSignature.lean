import FairPCA.SampleVariations
import FairPCA.HermiteInertia
import FairPCA.FilterMatrix

/-!
# Computing a symmetric matrix signature from coefficient signs

A symmetric matrix has a real-rooted characteristic polynomial. Subtracting
the sign variation count at -X from the one at X computes the signature,
including repeated eigenvalues and allowing a singular matrix.
-/
noncomputable section
namespace FairPCA.Sample
open Polynomial Matrix
variable {n : ℕ}

theorem signature_eigenvalues {A : Sq ℝ n} (hA : A.IsHermitian) :
    Hermite.signature A = ∑ i, Hermite.sign (hA.eigenvalues i) := by
  let U : Sq ℝ n := hA.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  have hdiag : U * diagonal hA.eigenvalues * Uᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact spectralHom_eigenvalues hA
  refine Hermite.signature_of_diagonal A _ Uᵀ.mulVecLin ?_ ?_
  · exact fun z => ⟨U *ᵥ z, by rw [mulVecLin_apply, mulVec_mulVec, hu, one_mulVec]⟩
  · intro z
    change A.toBilin' z z = _
    rw [Matrix.toBilin'_apply']
    conv_lhs => rw [← hdiag, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, mulVecLin_apply]
    exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem sign_sum (s : Multiset ℝ) :
    (s.map Hermite.sign).sum =
      (s.countP (0 < ·) : ℤ) - ((s.map (fun x => -x)).countP (0 < ·) : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons,
      Multiset.countP_cons, Multiset.countP_cons]
    simp only [neg_pos, Hermite.sign, Nat.cast_add]
    split_ifs <;> norm_num <;> first | ring | linarith

theorem signature_eq_variations {A : Sq ℝ n} (hA : A.IsSymm) :
    Hermite.signature A = (A.charpoly.signVariations : ℤ) -
      ((A.charpoly.comp (-X)).signVariations : ℤ) := by
  have hh : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  have hv := variations_exact hh.splits_charpoly
  rw [signature_eigenvalues hh, hv.1, hv.2, ← sign_sum,
    hh.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_map_val]
  rfl

theorem variations_rat (p : ℚ[X]) :
    (p.map (Rat.castHom ℝ)).signVariations = p.signVariations := by
  have hs (x : ℚ) : SignType.sign ((Rat.castHom ℝ) x) = SignType.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [sign_neg hx, sign_neg (by simpa using hx : (Rat.castHom ℝ) x < 0)]
    · simp
    · rw [sign_pos hx, sign_pos (by simpa using hx : 0 < (Rat.castHom ℝ) x)]
  simp only [signVariations, coeffList, degree_map, List.map_map, Function.comp_def, coeff_map, hs]

/-- Formula over the input field, with no test on real algebraic roots. -/
def signatureQ (A : Sq ℚ n) : ℤ :=
  (A.charpoly.signVariations : ℤ) - ((A.charpoly.comp (-X)).signVariations : ℤ)

theorem signatureQ_correct {A : Sq ℚ n} (hA : A.IsSymm) :
    signatureQ A = Hermite.signature (toReal A) := by
  have hh : (toReal A).IsSymm := by
    change A.transpose.map (Rat.castHom ℝ) = _
    rw [show A.transpose = A from hA]
    rfl
  rw [signature_eq_variations hh, signatureQ, toReal, Matrix.charpoly_map, variations_rat]
  have he := variations_rat (A.charpoly.comp (-X))
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X] at he
  rw [he]

end FairPCA.Sample
