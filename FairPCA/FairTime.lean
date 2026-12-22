import FairPCA.GridTime
import FairPCA.TapeEndpoints

/-! # Reduction to fixed-dimensional real feasibility

One fixed-variable real feasibility procedure suffices for all ranks,
including both endpoints. For fixed k the transducer and its time exponent
are chosen before n, d, the precision, or the data. PaperTheorem applies this reduction to the
solver constructed in GridComplete. -/
namespace FairPCA.Complexity
open Machine

theorem polynomial_time_all_of_grid (k : ℕ) (S : Uniform.Grid.Solver ((k+1)*(k+3))) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (x : Size) (C : Sq ℚ x.n)
        (A : Fin k → Sq ℚ x.n) (g : Fin (x.s+1) → Sparse k),
      InputBounds C A g x.L x.degree → C.IsSymm → (∀ i, (A i).IsSymm) →
      ∃ Q : Sq ℚ x.n, OutputSpec x.d x.t (objective C A (fun i => sparsePoly (g i))) Q ∧
        Multitape.Writes M (allHeader x C A g) (x.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨B⟩ := programs_of_grid (k := k) S
  exact polynomial_time_all_of_programs k B

theorem fairPCA_time_of_grid (k : ℕ) (S : Uniform.Grid.Solver ((k+2)*(k+4))) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (n d L t : ℕ) (B : Fin (k+1) → Sq ℚ n)
        (hd : d ≤ n), (∀ i, (B i).IsSymm) → (∀ l i j, Perturb.RatBits L (B l i j)) →
      ∃ Q : Sq ℚ n, OutputSpec d t (fairValue B) Q ∧
        Multitape.Writes M (fairHeader L t B hd) ((n+(k+1)+L+t+4)^j)
          (Problem.Header.matrix Q) := by
  obtain ⟨A⟩ := programs_of_grid (k := k+1) S
  exact fairPCA_time_of_programs k A

end FairPCA.Complexity

