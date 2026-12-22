import FairPCA.Resources

/-!
# Total degrees and number of monomials

Each sparse input term has at most k times the maximum coordinate
degree. For the output of a polynomial construction on a chart, an
upper bound on total degree gives a bound on its support size.
-/
namespace FairPCA.Complexity
open MvPolynomial Small

theorem sparsePoly_degree_of_powers {k d : ℕ} (g : Sparse k)
    (h : ∀ q ∈ g, ∀ i, q.powers i ≤ d) :
    (sparsePoly g).totalDegree ≤ k * d := by
  induction g with
  | nil => simp [sparsePoly]
  | cons q l ih =>
    have htail : (sparsePoly l).totalDegree ≤ k * d :=
      ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    rw [show sparsePoly (q :: l) =
        C q.coeff * (∏ i, (X i) ^ q.powers i) + sparsePoly l from rfl]
    refine (totalDegree_add _ _).trans (max_le ?_ htail)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin k, d := Finset.sum_le_sum fun i _ => by
        rw [totalDegree_X_pow]
        exact h q (List.mem_cons_self ..) i
      _ = k * d := by simp

theorem sparsePoly_degree {k : ℕ} (p : Problem k) (j : Fin (p.size.s+1)) :
    (sparsePoly (p.g j)).totalDegree ≤ k * p.size.degree :=
  sparsePoly_degree_of_powers _ (p.hb.powers j)

/-- Encode the exponent vector of every supported monomial as a tuple of
bounded natural numbers. This also covers a zero polynomial or no variables. -/
theorem monomial_count {r d : ℕ} (f : MvPolynomial (Fin r) ℚ) (hf : f.totalDegree ≤ d) :
    f.support.card ≤ (d+1)^r := by
  let encode : ↥f.support → Fin r → Fin (d+1) :=
    fun m i => ⟨m.val i, Nat.lt_succ_of_le
      (degreeOf_le_iff.mp ((degreeOf_le_totalDegree f i).trans hf) m.val m.property)⟩
  have hinj : Function.Injective encode := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj

/-- Fixed k bounds the number of independent exponents in a chart. -/
theorem chart_monomial_count {n k d : ℕ} (I : SystemIndex n k)
    (f : MvPolynomial (Fin (chartVars I)) ℚ) (hf : f.totalDegree ≤ d) :
    f.support.card ≤ (d+1)^((k+1)*(k+3)) :=
  (monomial_count f hf).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (chartVars_le I))

theorem chart_power_poly (k : ℕ) {D : Size → ℕ} (hD : Poly D) :
    ∃ e : ℕ, ∀ (x : Size) (I : SystemIndex x.n k),
      (D x + 1)^(chartVars I) ≤ x.total^e := by
  obtain ⟨e,he⟩ := (hD.add (Poly.const 1)).pow ((k+1)*(k+3))
  exact ⟨e, fun x I =>
    (Nat.pow_le_pow_right (Nat.succ_pos (D x)) (chartVars_le I)).trans (he x)⟩

/-- A polynomial degree bound yields one uniform support bound for all
charts and all polynomials satisfying the degree bound. -/
theorem chart_monomial_count_poly (k : ℕ) {D : Size → ℕ} (hD : Poly D) :
    ∃ e : ℕ, ∀ (x : Size) (I : SystemIndex x.n k)
      (f : MvPolynomial (Fin (chartVars I)) ℚ),
      f.totalDegree ≤ D x → f.support.card ≤ x.total^e := by
  obtain ⟨e,he⟩ := chart_power_poly k hD
  exact ⟨e, fun x I f hf => (monomial_count f hf).trans (he x I)⟩

end FairPCA.Complexity
