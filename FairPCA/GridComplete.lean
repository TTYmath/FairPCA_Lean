import FairPCA.EliminateTape
import FairPCA.LiftGrid
import FairPCA.RecStep

/-! # A uniform binary machine for fixed-dimensional real feasibility

Indexing the projected polynomials, evaluating them on rational points,
and interpreting their signs all take polynomial time. The branch decoder
works on arbitrary sign vectors. Correctness is required only on realized
vectors. The dimension cap is fixed before choosing a machine. -/
namespace FairPCA.Machine.Uniform
open Projection SignQueries

theorem RecSigns.projection_time (r : ℕ) : RecSigns.ProjectorTime r := by
  intro α c m d B S _ hm hd hb ha hS
  obtain ⟨hw,ht⟩ := RecSigns.build_access hm hd hb ha hS
  refine ⟨fun a => RecSigns.build (hb a) (S a),hw,ht,?_⟩
  intro β u s hs v hv
  have hE := Signs.DB.rows_fast hm hS
  exact RecSigns.answers_fast (hm.pull hs) (hd.pull hs) (hE.size.pull hs) hv

theorem Grid.nonempty_solver (R : ℕ) : Nonempty (Grid.Solver R) :=
  RecSigns.solver_of_projection R (RecSigns.reads R) RecSigns.projection_time

open scoped Classical in
theorem Grid.fixed_dimensional_feasibility (R : ℕ) :
    ∃ (M : Tape.T) (j : ℕ), ∀ {r m d : ℕ} (hr : r ≤ R)
      (B : Systems.Block (Fin r) m), B.Bounded d →
        Tape.Runs M (Grid.input hr d B) (((Grid.input hr d B).length + 2)^j) [decide B.sat] := by
  obtain ⟨S⟩ := Grid.nonempty_solver R
  exact ⟨S.program,S.exponent,S.solves⟩

end FairPCA.Machine.Uniform
