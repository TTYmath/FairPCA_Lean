import FairPCA.BitTheorem

/-!
# Polynomial output length for every feasible rank

The endpoint ranks have a single feasible real matrix and a rational
representative whose entries use one bit per numerator and denominator.
The general size bound therefore extends to all d ≤ n. The final theorem
instantiates the sparse objective with one coordinate per group.
-/
namespace FairPCA.Complexity
open Matrix Perturb
open scoped Matrix.Norms.Frobenius
variable {n d k L : ℕ}

theorem rank_zero_unique {P : Sq ℝ n} (h : IsProjector 0 P) : P = 0 := by
  have he : ‖P‖ ^ 2 = 0 := by
    rw [frobenius_sq_trace, h.1, h.2.1, h.2.2, Nat.cast_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem rank_full_unique {P : Sq ℝ n} (h : IsProjector n P) : P = 1 := by
  have h0 : IsProjector 0 (1-P) := by
    refine ⟨by rw [transpose_sub, transpose_one, h.1], ?_, ?_⟩
    · rw [Matrix.sub_mul, one_mul, Matrix.mul_sub, mul_one, h.2.1, sub_self, sub_zero]
    · rw [trace_sub, trace_one, Fintype.card_fin, h.2.2, sub_self, Nat.cast_zero]
  exact (sub_eq_zero.mp (rank_zero_unique h0)).symm

private theorem sole_output {Q : Sq ℚ n} (hq : IsProjector d Q)
    (hu : ∀ P : Sq ℝ n, IsProjector d P → P = toReal Q)
    (t : ℕ) (f : Sq ℝ n → ℝ) : OutputSpec d t f Q := by
  refine ⟨hq, hq.rank_eq, hq.real, hq.real.rank_eq, toReal Q, hq.real,
    fun P hp => (congrArg f (hu P hp)).le, ?_, ?_⟩
  · rw [sub_self]
  · rw [sub_self]; positivity

theorem zero_output (t : ℕ) (f : Sq ℝ n → ℝ) : OutputSpec 0 t f 0 := by
  have h : IsProjector 0 (0 : Sq ℚ n) := by simp [IsProjector]
  exact sole_output h (fun _ hp => (rank_zero_unique hp).trans (rank_zero_unique h.real).symm) t f

theorem full_output (t : ℕ) (f : Sq ℝ n → ℝ) : OutputSpec n t f 1 := by
  have h : IsProjector n (1 : Sq ℚ n) := by simp [IsProjector]
  exact sole_output h (fun _ hp => (rank_full_unique hp).trans (rank_full_unique h.real).symm) t f

theorem zero_length (n : ℕ) :
    (Problem.Header.matrix (0 : Sq ℚ n)).length ≤ n * (n * 7) :=
  Problem.Header.matrix_bound (L := 1) (fun _ _ => by simp [RatBits])

theorem one_length (n : ℕ) :
    (Problem.Header.matrix (1 : Sq ℚ n)).length ≤ n * (n * 7) := by
  apply Problem.Header.matrix_bound (L := 1)
  intro i j
  rw [Matrix.one_apply]
  split <;> simp [RatBits]

/-- Uniform output length for all legal sizes. The exponent is chosen
before the rank, precision, input bounds and matrix data. -/
theorem polynomial_output_all_ranks (k : ℕ) :
    ∃ j : ℕ, ∀ (x : Size) (C : Sq ℚ x.n) (B : Fin k → Sq ℚ x.n)
        (g : Fin (x.s+1) → Sparse k),
      InputBounds C B g x.L x.degree → C.IsSymm → (∀ i, (B i).IsSymm) →
      ∃ Q : Sq ℚ x.n, OutputSpec x.d x.t (objective C B (fun i => sparsePoly (g i))) Q ∧
        (Problem.Header.matrix Q).length ≤ x.total^j := by
  obtain ⟨j,hj⟩ := Problem.polynomial_output k
  obtain ⟨e,he⟩ := Poly.n.mul (Poly.n.mul (Poly.const 7))
  refine ⟨max j e, fun x C B g hb hC hB => ?_⟩
  have hx : 0 < x.total := lt_of_lt_of_le (by decide : 0 < 2) x.two
  have hEnd := (he x).trans (Nat.pow_le_pow_right hx (le_max_right j e))
  by_cases hz : x.d = 0
  · rw [hz]
    exact ⟨0, zero_output _ _, (zero_length x.n).trans hEnd⟩
  rcases x.hd.eq_or_lt with hf | hi
  · rw [hf]
    exact ⟨1, full_output _ _, (one_length x.n).trans hEnd⟩
  · let p : Problem k := ⟨x,C,B,g,hb,Nat.pos_of_ne_zero hz,hi⟩
    obtain ⟨Q,hQ,hL⟩ := hj p ⟨hC,hB⟩
    exact ⟨Q,hQ,hL.trans (Nat.pow_le_pow_right hx (le_max_left j e))⟩

/-- One variable as a list with a single monomial. -/
def groupCoordinate (i : Fin k) : Sparse k :=
  [⟨1,fun j => if j = i then 1 else 0⟩]

theorem groupCoordinate_poly (i : Fin k) :
    sparsePoly (groupCoordinate i) = MvPolynomial.X i := by
  simp only [groupCoordinate, sparsePoly, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, map_one, one_mul]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

theorem group_bounds {B : Fin (k+1) → Sq ℚ n}
    (hb : ∀ l i j, RatBits L (B l i j)) :
    InputBounds 0 B groupCoordinate (L+1) 1 := by
  constructor
  · intro i j
    simp [RatBits]
  · intro l i j
    exact ⟨Nat.le_succ_of_le (hb l i j).1, Nat.le_succ_of_le (hb l i j).2⟩
  · intro j q hq
    simp [groupCoordinate] at hq
    subst q
    simp [RatBits]
  · intro j q hq i
    simp [groupCoordinate] at hq
    subst q
    dsimp; split <;> decide
  · intro j
    simp [groupCoordinate]

/-- For each fixed positive number k+1 of groups, every legal rank admits
a rational projector with dyadic loss ≤ 2⁻ᵗ and polynomial encoded length. -/
theorem fairPCA_polynomial_output (k : ℕ) :
    ∃ j : ℕ, ∀ (n d L t : ℕ) (B : Fin (k+1) → Sq ℚ n),
      d ≤ n → (∀ i, (B i).IsSymm) → (∀ l i j, RatBits L (B l i j)) →
      ∃ Q : Sq ℚ n, OutputSpec d t (fairValue B) Q ∧
        (Problem.Header.matrix Q).length ≤ (n + (k+1) + L + t + 4)^j := by
  obtain ⟨j,hj⟩ := polynomial_output_all_ranks (k+1)
  refine ⟨j,fun n d L t B hd hB hb => ?_⟩
  let x : Size := ⟨n,k,d,L+1,1,t,hd⟩
  obtain ⟨Q,hQ,hL⟩ := hj x 0 B groupCoordinate (group_bounds hb) (by simp [Matrix.IsSymm]) hB
  have ht : x.total = n + (k+1) + L + t + 4 := by unfold Size.total x; dsimp; omega
  refine ⟨Q,?_,by rw [← ht]; exact hL⟩
  simpa only [groupCoordinate_poly, fair_specialization] using hQ

end FairPCA.Complexity
