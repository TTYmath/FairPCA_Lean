import FairPCA.PaperTheorem

/-! # Two groups competing for one dimension

The groups care about opposite coordinate axes. A half-half projector
achieves 1/2 for both. This applies the same verified machine to every
precision and checks the guarantee separately for each diagonal entry. -/
namespace FairPCA.Example
open Complexity Machine

def axes (i : Fin 2) : Sq ℚ 2 :=
  Matrix.diagonal (fun j => if i = j then 1 else 0)

private theorem axes_symmetric (i : Fin 2) : (axes i).IsSymm := by
  simp [axes,Matrix.IsSymm]

private theorem axes_bits (l i j : Fin 2) : Perturb.RatBits 1 (axes l i j) := by
  unfold axes
  rw [Matrix.diagonal_apply]
  split_ifs <;> simp [Perturb.RatBits]

private theorem axis_score (P : Sq ℝ 2) (i : Fin 2) :
    (toReal (axes i) * P).trace = P i i := by
  fin_cases i <;> simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,toReal,axes,Matrix.diagonal_apply]

private theorem balanced : IsProjector 1 (Matrix.of fun _ _ : Fin 2 => (1/2 : ℝ)) := by
  refine ⟨rfl,?_,?_⟩
  · ext i j
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  · norm_num [Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two]

theorem two_groups :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ t : ℕ,
      ∃ Q : Sq ℚ 2, IsProjector 1 Q ∧ Q.rank = 1 ∧
        (∀ i : Fin 2, 1/2 - 1/(2:ℝ)^t ≤ (toReal Q) i i) ∧
        Multitape.Writes M (fairHeader 1 t axes (show 1 ≤ 2 by decide))
          ((2+1+t+2)^j) (Problem.Header.matrix Q) := by
  obtain ⟨M,j,h⟩ := fairPCA_time 1
  refine ⟨M,j,fun t => ?_⟩
  obtain ⟨Q,hQ,hw⟩ := h 2 1 1 t axes (by decide) axes_symmetric axes_bits
  obtain ⟨hq,hr,_,_,P,_,hmax,_,hgap⟩ := hQ
  refine ⟨Q,hq,hr,?_,hw⟩
  intro i
  have hhalf : 1/2 ≤ fairValue axes P := by
    refine le_trans ?_ (hmax _ balanced)
    unfold fairValue
    apply Finset.le_inf'
    intro a _
    rw [axis_score]
    exact le_rfl
  have hi : fairValue axes (toReal Q) ≤ (toReal Q) i i := by
    rw [← axis_score (toReal Q) i]
    unfold fairValue
    exact Finset.inf'_le _ (Finset.mem_univ i)
  linarith

#print axioms two_groups
end FairPCA.Example
