import FairPCA.SampleSignature

/-!
# A bounded-sum formula for polynomial sign changes

For each coefficient j, check all smaller indices i. Exactly the last
nonzero coefficient before j can contribute. A product of zero tests
skips gaps without any unbounded index search.
-/
namespace FairPCA.Sample
open Polynomial

def jump (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  ∑ i : Fin j, if f i.val * f j < 0 then
    ∏ k : Fin j, if i.val < k.val then 1 - f k.val / f k.val else 1
    else 0

private theorem jump_zero {f : ℕ → ℚ} {j : ℕ} (h : f j = 0) : jump f j = 0 := by
  simp [jump,h]

private theorem jump_congr {f g : ℕ → ℚ} {j : ℕ} (h : ∀ i ≤ j, f i = g i) :
    jump f j = jump g j := by
  unfold jump
  exact Finset.sum_congr rfl fun i _ => by
    rw [h _ i.isLt.le, h _ le_rfl]
    split
    · exact Finset.prod_congr rfl fun k _ => by rw [h _ k.isLt.le]
    · rfl

private theorem sign_opp (x y : ℚ) (hx : x ≠ 0) :
    SignType.sign x = -SignType.sign y ↔ y*x < 0 := by
  rcases hx.lt_or_gt with hx | hx
  · rw [sign_neg hx, neg_inj, eq_comm, sign_eq_one_iff]
    exact ⟨fun hy => mul_neg_of_pos_of_neg hy hx, fun h =>
      lt_of_not_ge fun hy => h.not_ge (mul_nonneg_of_nonpos_of_nonpos hy hx.le)⟩
  · rw [sign_pos hx, ← neg_inj, neg_neg, eq_comm, sign_eq_neg_one_iff]
    exact ⟨fun hy => mul_neg_of_neg_of_pos hy hx, fun h =>
      lt_of_not_ge fun hy => h.not_ge (mul_nonneg hy hx.le)⟩

private theorem jump_last {p : ℚ[X]} (hp : p ≠ 0) :
    jump p.coeff p.natDegree =
      if SignType.sign p.leadingCoeff = -SignType.sign p.eraseLead.leadingCoeff
      then 1 else 0 := by
  simp only [sign_opp _ _ (leadingCoeff_ne_zero.mpr hp)]
  have hlow (i : Fin p.natDegree) : p.coeff i.val = p.eraseLead.coeff i.val :=
    (eraseLead_coeff_of_ne _ i.isLt.ne).symm
  by_cases he : p.eraseLead = 0
  · rw [he]
    simp only [jump, hlow, he, leadingCoeff_zero, coeff_zero, zero_mul, lt_self_iff_false,
      if_false, Finset.sum_const_zero]
  have hlt := p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he
  let b : Fin p.natDegree := ⟨p.eraseLead.natDegree,hlt⟩
  have hb : p.coeff b.val = p.eraseLead.leadingCoeff := hlow b
  have hz (i : Fin p.natDegree) (hi : b < i) : p.coeff i.val = 0 := by
    rw [hlow]
    exact coeff_eq_zero_of_natDegree_lt hi
  rw [jump, Finset.sum_eq_single b]
  · rw [hb, coeff_natDegree]
    split
    · exact Finset.prod_eq_one fun i _ => by
        split
        · next h => rw [hz i h]; simp
        · rfl
    · rfl
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · split
      · exact Finset.prod_eq_zero (Finset.mem_univ b) (by
          rw [if_pos (show i.val < b.val from hl), hb, div_self (leadingCoeff_ne_zero.mpr he),
            sub_self])
      · rfl
    · simp [hz i hg]
  · simp

theorem jumps_eq_variations (p : ℚ[X]) (n : ℕ) (hn : p.natDegree ≤ n) :
    ∑ j : Fin (n+1), jump p.coeff j.val = (p.signVariations : ℚ) := by
  induction n generalizing p with
  | zero =>
    have hC (a : ℚ) : (C a).signVariations = 0 := signVariations_monomial 0 a
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn), hC]
    simp [jump]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rcases hn.eq_or_lt with he | hl
    · have hp : p ≠ 0 := fun h => by simp [h] at he
      have hlt := eraseLead_natDegree_le p
      have hinit : (∑ j : Fin (n+1), jump p.coeff j.val) = p.eraseLead.signVariations := by
        refine Eq.trans ?_ (ih p.eraseLead (by omega))
        exact Finset.sum_congr rfl fun j _ => jump_congr fun i hi =>
          (eraseLead_coeff_of_ne _ (by omega)).symm
      rw [hinit, ← he, jump_last hp, signVariations_eq_eraseLead_add_ite hp]
      push_cast
      split <;> simp
    · rw [jump_zero (coeff_eq_zero_of_natDegree_lt hl), add_zero]
      exact ih p (by omega)

theorem coeff_alt (p : ℚ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1)^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [monomial_comp, neg_eq_neg_one_mul (X : ℚ[X]), mul_pow, ← map_one C,
      ← map_neg C, ← map_pow C, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = k
    · simp [h,mul_comm]
    · simp [h,Ne.symm h]

end FairPCA.Sample
