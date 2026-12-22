import FairPCA.HermiteMoments

/-! # Signature of a diagonal representation with redundant coordinates

The evaluation map at the distinct roots is surjective, but repeated
roots make it noninjective. Its kernel contributes only zero directions.
-/

noncomputable section
namespace FairPCA.Hermite
open QuadraticMap QuadraticForm

section Pullback
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

theorem sigPos_le (Q : QuadraticForm ℝ V) (P : QuadraticForm ℝ W)
    (f : V →ₗ[ℝ] W) (hf : ∀ x, Q x = P (f x)) : sigPos Q ≤ sigPos P := by
  obtain ⟨S,hs,hp⟩ := exists_finrank_eq_sigPos_and_posDef Q
  let g := f.comp S.subtype
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    by_contra h
    have ht : 0 < P (g x) := by
      rw [show g x = f x from rfl, ← hf]
      exact hp x h
    rw [hx, P.map_zero] at ht
    exact lt_irrefl _ ht
  rw [← hs, ← LinearMap.finrank_range_of_inj hi]
  apply le_sigPos_of_posDef
  rintro ⟨y,x,rfl⟩ hy
  change 0 < P (f x)
  rw [← hf]
  apply hp
  intro hz
  apply hy
  exact Subtype.ext (by simp [hz])

theorem sigPos_eq (Q : QuadraticForm ℝ V) (P : QuadraticForm ℝ W)
    (f : V →ₗ[ℝ] W) (hs : Function.Surjective f) (hf : ∀ x, Q x = P (f x)) :
    sigPos Q = sigPos P := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine le_antisymm (sigPos_le Q P f hf) (sigPos_le P Q g ?_)
  intro y
  rw [hf, ← LinearMap.comp_apply, hg, LinearMap.id_apply]

end Pullback

def sign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sign_mul_pos {x : ℝ} (hx : 0 < x) (y : ℝ) : sign (x*y) = sign y := by
  unfold sign
  simp only [mul_pos_iff_of_pos_left hx, mul_neg_iff, hx, not_lt_of_ge hx.le,
    false_and, or_false, true_and]

theorem sign_neg (x : ℝ) : sign (-x) = -sign x := by
  unfold sign
  split_ifs <;> norm_num <;> linarith

theorem signature_of_diagonal {n : ℕ} {ι : Type} [Fintype ι]
    (M : Sq ℝ n) (w : ι → ℝ) (f : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hs : Function.Surjective f)
    (hf : ∀ x, M.toQuadraticForm' x = ∑ i, w i * (f x i)^2) :
    signature M = ∑ i, sign (w i) := by
  classical
  let Q := M.toQuadraticForm'
  let P := weightedSumSquares ℝ w
  have hQ (x) : Q x = P (f x) := by
    simpa only [P, Q, weightedSumSquares_apply, smul_eq_mul, pow_two] using hf x
  have hp := sigPos_eq Q P f hs hQ
  have hn : sigNeg Q = sigNeg P := sigPos_eq (-Q) (-P) f hs (fun x => by
    simp only [QuadraticMap.neg_apply, hQ])
  change (sigPos Q : ℤ) - (sigNeg Q : ℤ) = _
  rw [hp, hn, sigPos_weightedSumSquares, sigNeg_weightedSumSquares]
  have he (x : ℝ) : sign x = (if 0 < x then 1 else 0) - (if x < 0 then 1 else 0) := by
    unfold sign
    split_ifs <;> norm_num
    linarith
  simp only [he, Finset.sum_sub_distrib, Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_subtype, Set.mem_setOf_eq]

end FairPCA.Hermite
