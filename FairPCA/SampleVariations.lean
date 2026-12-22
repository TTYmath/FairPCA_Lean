import Mathlib

/-!
# Exact sign variation counts for real-rooted polynomials

Compare the sign variations at X and at -X. For adjacent powers the two
variation increments sum to at most one, while a gap of at least two
can pay for both. Descartes' two upper bounds must then be equalities
whenever all the roots are real, counted with multiplicity.
-/
namespace FairPCA.Sample
open Polynomial

private theorem eraseLead_alt (p : ℝ[X]) :
    (p.comp (-X)).eraseLead = p.eraseLead.comp (-X) := by
  have h (q : ℝ[X]) : q.eraseLead = q - C q.leadingCoeff * X^q.natDegree :=
    eq_sub_iff_add_eq.mpr q.eraseLead_add_C_mul_X_pow
  rw [h, h p, sub_comp, mul_comp, pow_comp, C_comp, X_comp, comp_neg_X_leadingCoeff_eq,
    natDegree_comp, natDegree_neg, natDegree_X, mul_one, map_mul, map_pow, map_neg, map_one,
    neg_eq_neg_one_mul (X : ℝ[X]), mul_pow]
  ring

private theorem same_step_impossible {a b : ℝ} {n : ℕ} (ha : a ≠ 0)
    (h : SignType.sign a = -SignType.sign b) :
    SignType.sign ((-1)^(n+1)*a) ≠ -SignType.sign ((-1)^n*b) := by
  have hne : SignType.sign a ≠ 0 := sign_eq_zero_iff.not.mpr ha
  rw [pow_succ]
  rcases neg_one_pow_eq_or ℝ n with he | he
  · rw [he, one_mul, one_mul, neg_one_mul, Left.sign_neg, ← h]
    exact SignType.neg_eq_self_iff.not.mpr hne
  · rw [he, neg_mul_neg, one_mul, one_mul, neg_one_mul, Left.sign_neg]
    intro hh
    rw [neg_neg] at hh
    have hn : -SignType.sign a = SignType.sign a := by
      nth_rw 1 [hh]
      exact h.symm
    exact hne (SignType.neg_eq_self_iff.mp hn)

private theorem variations_le_aux (N : ℕ) (p : ℝ[X]) (hn : p.natDegree ≤ N) :
    p.signVariations + (p.comp (-X)).signVariations + p.natTrailingDegree ≤ p.natDegree := by
  induction N generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn), C_comp]
    have h (a : ℝ) : signVariations (C a) = 0 := signVariations_monomial 0 a
    rw [h, Nat.zero_add]
    exact natTrailingDegree_le_natDegree _
  | succ N ih =>
    by_cases hp : p = 0
    · simp [hp]
    have hp' : p.comp (-X) ≠ 0 := comp_neg_X_eq_zero_iff.not.mpr hp
    rw [signVariations_eq_eraseLead_add_ite hp,
        signVariations_eq_eraseLead_add_ite hp', eraseLead_alt]
    by_cases hq : p.eraseLead = 0
    · simpa [hq,hp,hp'] using natTrailingDegree_le_natDegree p
    have hlt := p.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right hq
    have hind := ih p.eraseLead (by omega)
    have htr : p.natTrailingDegree ≤ p.eraseLead.natTrailingDegree := by
      apply natTrailingDegree_le_of_ne_zero
      rw [← eraseLead_coeff_of_ne _
        ((natTrailingDegree_le_natDegree p.eraseLead).trans_lt hlt).ne]
      exact coeff_natTrailingDegree_eq_zero.not.mpr hq
    by_cases ha : p.natDegree = p.eraseLead.natDegree + 1
    · rw [comp_neg_X_leadingCoeff_eq, comp_neg_X_leadingCoeff_eq, ha]
      by_cases hh : SignType.sign p.leadingCoeff = -SignType.sign p.eraseLead.leadingCoeff
      · rw [if_pos hh, if_neg (same_step_impossible (leadingCoeff_ne_zero.mpr hp) hh)]
        omega
      · rw [if_neg hh]
        split <;> omega
    · split_ifs <;> omega

theorem variations_le (p : ℝ[X]) :
    p.signVariations + (p.comp (-X)).signVariations + p.natTrailingDegree ≤ p.natDegree :=
  variations_le_aux p.natDegree p le_rfl

private theorem count_signs (s : Multiset ℝ) :
    s.countP (0 < ·) + (s.map (fun x => -x)).countP (0 < ·) + s.count 0 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons,
      Multiset.count_cons, Multiset.card_cons]
    simp only [neg_pos]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [if_neg hx.not_gt, if_pos hx, if_neg hx.ne']
      omega
    · simp only [lt_self_iff_false, if_false, if_true]
      omega
    · rw [if_pos hx, if_neg hx.not_gt, if_neg hx.ne]
      omega

theorem variations_exact {p : ℝ[X]} (hp : p.Splits) :
    p.signVariations = p.roots.countP (0 < ·) ∧
      (p.comp (-X)).signVariations = (p.roots.map (fun x => -x)).countP (0 < ·) := by
  have hp₁ := roots_countP_pos_le_signVariations p
  have hp₂ := roots_countP_pos_le_signVariations (p.comp (-X))
  rw [roots_comp_neg_X] at hp₂
  have he := count_signs p.roots
  rw [count_roots, rootMultiplicity_eq_natTrailingDegree', ← hp.natDegree_eq_card_roots] at he
  have h := variations_le p
  omega

end FairPCA.Sample
