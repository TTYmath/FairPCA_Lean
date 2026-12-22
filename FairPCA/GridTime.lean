import FairPCA.TapeAssemble
import FairPCA.TapeCharts
import FairPCA.ThresholdBits

/-! # A uniform bit reduction to a sign solver

Every chart, all rational tests, and the complete adaptive control and
output programs are implemented here. The only hypothesis is a machine
deciding arbitrary fixed-dimensional polynomial signs from a finite table.
Its time is measured in the length of its own binary input. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Systems Small Bisection
open Complexity (Problem variableCap)
open scoped Classical
variable {α : Type} {c : Ctx α} {k : ℕ}
  {p : α → Problem k} {q : ∀ a, Thresholds (p a).size.n}

set_option maxHeartbeats 800000 in
theorem QueryData.answer (h : QueryData c p q) (S : Grid.Solver (variableCap k)) :
    Fast c (fun a => [Batch.accepts ((p a).batch (q a))]) := by
  obtain ⟨j,hj⟩ := Complexity.degreeCap_poly k
  have hp := readHeader (p := p) h.header
  let F := fun a (I : SystemIndex (p a).size.n k) => ((p a).restrictions (q a) I).sat
  have hf : Fast c (fun a => [decide (∃ I, F a I)]) := by
    refine existsChart hp.n (fun a => (p a).pos.trans (p a).lt) F ?_
    intro β u r hr I hI
    have hd := (h.header.count.pow j).pull hr
    have hw := (h.pull hr).assemble hI hd
    refine Grid.Solver.apply S (fun b => chartVars_le (I b)) (B := fun b =>
      (p (r b)).restrictions (q (r b)) (I b)) ?_ hw
    intro b
    exact ((p (r b)).restrictions_degree _ _).mono ((hj _).trans
      (Nat.pow_le_pow_left (p (r b)).total_le_length _))
  refine hf.congr fun a => ?_
  apply congrArg (fun t => [t])
  apply Bool.eq_iff_iff.mpr
  simp [Batch.accepts_iff,Batch.feasible,Problem.batch,Problem.systemAt,F]

end FairPCA.Machine.Uniform

namespace FairPCA.Complexity
open Systems Machine Bisection

theorem programs_of_grid {k : ℕ} (S : Uniform.Grid.Solver (variableCap k)) :
    Nonempty (Programs k) := by
  obtain ⟨P,u,hP⟩ := Uniform.prepare_machine k
  obtain ⟨F,w,hF⟩ := finish_machine k
  obtain ⟨hh,hv,hm⟩ := Stage.parsed k
  have h : Uniform.QueryData (Stage.ctx k) Stage.p Stage.q := ⟨hh,hv,hm⟩
  obtain ⟨Q,v,hQ⟩ := h.answer S
  obtain ⟨j,hj⟩ := (Poly.total.pow u).add ((Poly.total.pow v).add (Poly.total.pow w))
  refine ⟨⟨P,Q,F,j,?_,?_,?_⟩⟩
  · exact fun p _ => (hP p).mono ((Nat.le_add_right _ _).trans (hj p.size))
  · intro p _
    refine ⟨fun q => Batch.accepts (p.batch q),(p.test_iff _).mp p.batch_decides,?_⟩
    intro bs q hq
    exact (hQ ⟨p,bs,q,.inl hq⟩).mono ((Nat.le_add_right _ _).trans
      ((Nat.le_add_left _ _).trans (hj p.size)))
  · exact fun p _ bs q hq => (hF p bs q hq).mono ((Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans (hj p.size)))

theorem polynomial_time_of_grid (k : ℕ) (S : Uniform.Grid.Solver ((k+1)*(k+3))) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Multitape.Writes M p.header (p.size.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨B⟩ := programs_of_grid (k := k) S
  exact polynomial_time_of_programs k B

end FairPCA.Complexity

