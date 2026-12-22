import FairPCA.FairTime
import FairPCA.GridComplete

/-! # Fair PCA in polynomial bit time

For a fixed number of measurements there is one deterministic binary
multitape transducer and one exponent for every dimension, feasible rank,
precision and rational input. The feasibility machine is proved to exist
in GridComplete. No solver or intermediate complexity bound is an input
to these statements. -/
namespace FairPCA.Complexity
open Machine

/-- Theorem 1. The number of pieces is x.s + 1. The time bound counts
the numerical degree and precision, as in the paper. -/
theorem theorem1 (k : ℕ) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (x : Size) (C : Sq ℚ x.n)
        (A : Fin k → Sq ℚ x.n) (g : Fin (x.s+1) → Sparse k),
      InputBounds C A g x.L x.degree → C.IsSymm → (∀ i, (A i).IsSymm) →
      ∃ Q : Sq ℚ x.n, OutputSpec x.d x.t (objective C A (fun i => sparsePoly (g i))) Q ∧
        Multitape.Writes M (allHeader x C A g) (x.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨S⟩ := Uniform.Grid.nonempty_solver ((k+1)*(k+3))
  exact polynomial_time_all_of_grid k S

/-- The same conclusion measured in the actual number of input bits. -/
theorem theorem1_length (k : ℕ) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (x : Size) (C : Sq ℚ x.n)
        (A : Fin k → Sq ℚ x.n) (g : Fin (x.s+1) → Sparse k),
      InputBounds C A g x.L x.degree → C.IsSymm → (∀ i, (A i).IsSymm) →
      ∃ Q : Sq ℚ x.n, OutputSpec x.d x.t (objective C A (fun i => sparsePoly (g i))) Q ∧
        Multitape.Writes M (allHeader x C A g) ((allHeader x C A g).length^j)
          (Problem.Header.matrix Q) := by
  obtain ⟨M,j,hj⟩ := theorem1 k
  refine ⟨M,j,fun x C A g hb hc ha => ?_⟩
  have hl : x.total ≤ (allHeader x C A g).length := by
    simp only [Size.total,allHeader,Problem.Header.dimensions,Problem.Header.unary,
      List.length_cons,List.length_append,List.length_replicate,List.length_nil]
    omega
  obtain ⟨Q,hQ,w,hw,hy⟩ := hj x C A g hb hc ha
  exact ⟨Q,hQ,w,hw.mono (Nat.pow_le_pow_left hl j),hy⟩

/-- Standard Fair PCA with k+1 groups. The fixed group count is
absorbed into the exponent. Both ranks 0 and n are included. -/
theorem fairPCA_time (k : ℕ) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (n d L t : ℕ) (B : Fin (k+1) → Sq ℚ n)
        (hd : d ≤ n), (∀ i, (B i).IsSymm) → (∀ l i j, Perturb.RatBits L (B l i j)) →
      ∃ Q : Sq ℚ n, OutputSpec d t (fairValue B) Q ∧
        Multitape.Writes M (fairHeader L t B hd) ((n+L+t+2)^j)
          (Problem.Header.matrix Q) := by
  obtain ⟨S⟩ := Uniform.Grid.nonempty_solver ((k+2)*(k+4))
  obtain ⟨M,j,hj⟩ := fairPCA_time_of_grid k S
  refine ⟨M,(k+5)*j,fun n d L t B hd hs hb => ?_⟩
  obtain ⟨Q,hQ,w,hw,hy⟩ := hj n d L t B hd hs hb
  refine ⟨Q,hQ,w,hw.mono ?_,hy⟩
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have ht : k+4 ≤ (n+L+t+2)^(k+4) :=
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
  have hu : n+L+t+2 ≤ (n+L+t+2)^(k+4) :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [show k+5 = k+4+1 from rfl,pow_succ]
  exact le_trans (by omega : n+(k+1)+L+t+4 ≤ (n+L+t+2)^(k+4)*2)
    (Nat.mul_le_mul_left _ (by omega))

/-- The same Fair PCA guarantee written as an inequality against every
real rank-d orthogonal projector. No optimal value or witness is an input. -/
theorem fairPCA_explicit (k : ℕ) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (n d L t : ℕ) (B : Fin (k+1) → Sq ℚ n)
        (hd : d ≤ n), (∀ i, (B i).IsSymm) → (∀ l i j, Perturb.RatBits L (B l i j)) →
      ∃ Q : Sq ℚ n, Q.transpose = Q ∧ Q * Q = Q ∧ Q.rank = d ∧ (toReal Q).rank = d ∧
        (∀ P : Sq ℝ n, P.transpose = P → P * P = P → P.rank = d →
          (Finset.univ.inf' Finset.univ_nonempty (fun i => (toReal (B i) * P).trace)) ≤
          (Finset.univ.inf' Finset.univ_nonempty (fun i => (toReal (B i) * toReal Q).trace))
            + 1 / (2 : ℝ)^t) ∧
        Multitape.Writes M (fairHeader L t B hd) ((n+L+t+2)^j)
          (Problem.Header.matrix Q) := by
  obtain ⟨M,j,hj⟩ := fairPCA_time k
  refine ⟨M,j,fun n d L t B hd hs hb => ?_⟩
  obtain ⟨Q,hQ,hw⟩ := hj n d L t B hd hs hb
  obtain ⟨hq,hr,_,hr',Z,_,hmax,_,he⟩ := hQ
  refine ⟨Q,hq.1,hq.2.1,hr,hr',?_,hw⟩
  intro P hp hi hpr
  have hP : IsProjector d P := ⟨hp,hi,by rw [idempotent_trace_eq_rank hi,hpr]⟩
  change fairValue B P ≤ fairValue B (toReal Q) + 1 / (2 : ℝ)^t
  exact (hmax P hP).trans (sub_le_iff_le_add'.mp he)

end FairPCA.Complexity
