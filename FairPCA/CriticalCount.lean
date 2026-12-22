import FairPCA.Basic

/-! # A cardinality bound for separated leading powers

On the common zero set of Xᵢ^D − Gᵢ with totalDegree Gᵢ < D, replacing
a factor Xᵢ^D strictly decreases total degree. The resulting D^r monomials
span all functions on any finite set of distinct solutions.
-/

namespace FairPCA.Critical
open MvPolynomial
noncomputable section

variable {r D : ℕ} {ι : Type} (x : ι → Fin r → ℝ)

def values (p : MvPolynomial (Fin r) ℝ) : ι → ℝ := fun j => eval (x j) p

def boxMonomial (m : Fin r → Fin D) : MvPolynomial (Fin r) ℝ :=
  monomial (Finsupp.equivFunOnFinite.symm (fun i => (m i).val)) 1

theorem reduce (G : Fin r → MvPolynomial (Fin r) ℝ)
    (hd : ∀ i, (G i).totalDegree < D)
    (he : ∀ j i, (x j i)^D = eval (x j) (G i))
    (p : MvPolynomial (Fin r) ℝ) :
    values x p ∈ Submodule.span ℝ (Set.range (fun m : Fin r → Fin D => values x (boxMonomial m))) := by
  let S := Submodule.span ℝ (Set.range (fun m : Fin r → Fin D => values x (boxMonomial m)))
  have h (d : ℕ) (f : MvPolynomial (Fin r) ℝ) (hf : f.totalDegree ≤ d) : values x f ∈ S := by
    induction d using Nat.strong_induction_on generalizing f with
    | h d ih =>
      have hv : values x f = ∑ e ∈ f.support, values x (monomial e (coeff e f)) := by
        ext j
        simpa only [values, Finset.sum_apply, map_sum] using congrArg (eval (x j)) f.as_sum
      rw [hv]
      apply S.sum_mem
      intro e hem
      by_cases hbox : ∀ i, e i < D
      · let m : Fin r → Fin D := fun i => ⟨e i,hbox i⟩
        have hm : boxMonomial m = monomial e 1 := by
          unfold boxMonomial
          rw [show (fun i => (m i).val) = Finsupp.equivFunOnFinite e from rfl,
            Equiv.symm_apply_apply]
        have hmon : values x (monomial e (coeff e f)) = (coeff e f) • values x (boxMonomial m) := by
          rw [hm]
          ext j
          simpa [values] using congrArg (eval (x j))
            (C_mul_monomial (a := coeff e f) (a' := 1) (s := e)).symm
        rw [hmon]
        exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self m))
      · push Not at hbox
        obtain ⟨i,hi⟩ := hbox
        obtain ⟨u,hu⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
        rw [add_comm] at hu
        have hsum := (le_totalDegree hem).trans hf
        rw [hu,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hsum
        let g := monomial u (coeff e f) * G i
        have hg : g.totalDegree < d := by
          apply lt_of_le_of_lt (totalDegree_mul _ _)
          exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt
            (totalDegree_monomial_le u (coeff e f)) (hd i)) hsum
        have hval : values x (monomial e (coeff e f)) = values x g := by
          ext j
          simp only [values,g,map_mul]
          rw [hu,monomial_add_single,map_mul,map_pow,eval_X,he]
        rw [hval]
        exact ih _ hg _ le_rfl
  exact h _ p le_rfl

variable [Fintype ι]

theorem interpolate (hx : Function.Injective x) (y : ι → ℝ) :
    ∃ p, values x p = y := by
  classical
  have separate (i j : ι) : ∃ p : MvPolynomial (Fin r) ℝ,
      eval (x i) p = 1 ∧ (j ≠ i → eval (x j) p = 0) := by
    by_cases h : j = i
    · exact ⟨1, map_one _, fun hn => (hn h).elim⟩
    have hne : x i ≠ x j := hx.ne (Ne.symm h)
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
    refine ⟨(X a - C (x j a)) * C (x i a - x j a)⁻¹,?_,?_⟩
    · simp [sub_ne_zero.mpr ha]
    · simp
  choose L hL hzero using separate
  refine ⟨∑ i, C (y i) * ∏ j, L i j,?_⟩
  ext j
  simp only [values,map_sum,map_mul,eval_C,map_prod]
  rw [Finset.sum_eq_single j]
  · simp [hL]
  · intro i _ hne
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hzero i j hne.symm),mul_zero]
  · simp

theorem count (hx : Function.Injective x) (G : Fin r → MvPolynomial (Fin r) ℝ)
    (hd : ∀ i, (G i).totalDegree < D)
    (he : ∀ j i, (x j i)^D = MvPolynomial.eval (x j) (G i)) :
    Fintype.card ι ≤ D^r := by
  have h : Submodule.span ℝ (Set.range (fun m : Fin r → Fin D => values x (boxMonomial m))) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨p,rfl⟩ := interpolate x hx y
    exact reduce x G hd he p
  simpa only [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin] using finrank_le_of_span_eq_top h

theorem finite {s : Set (Fin r → ℝ)} (G : Fin r → MvPolynomial (Fin r) ℝ)
    (hd : ∀ i, (G i).totalDegree < D)
    (he : ∀ y ∈ s, ∀ i, (y i)^D = MvPolynomial.eval y (G i)) : s.Finite := by
  by_contra hinf
  obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hinf (D^r+1)
  have h := count (fun y : ↥t => y.val) Subtype.val_injective G hd
    (fun y => he y.val (ht y.property))
  rw [Fintype.card_coe,hc] at h
  exact Nat.not_succ_le_self _ h

theorem ncard {s : Set (Fin r → ℝ)} (G : Fin r → MvPolynomial (Fin r) ℝ)
    (hd : ∀ i, (G i).totalDegree < D)
    (he : ∀ y ∈ s, ∀ i, (y i)^D = MvPolynomial.eval y (G i)) : s.ncard ≤ D^r := by
  letI := (finite G hd he).fintype
  rw [← Set.fintypeCard_eq_ncard]
  exact count (fun y : ↥s => y.val) Subtype.val_injective G hd (fun y => he y.val y.property)

end
end FairPCA.Critical
