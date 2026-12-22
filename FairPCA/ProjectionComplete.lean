import FairPCA.ProjectionAuxWidth

/-! # Sign projection without a projection hypothesis

The choice below witnesses the algebraic theorem. The width bound is
on this same choice at every extension step. This choice is used only
for the width result. See Eliminate, EliminateTape and GridComplete for
the uniform machine proof with an explicit decoder. -/
noncomputable section
namespace FairPCA.Projection
open SignQueries Critical
open scoped Classical
variable {r m d : ℕ}

def degreeCap (B : Family r m) := B.atoms.toFinset.sup fun a => a.2.totalDegree

theorem degreeCap_spec (B : Family r m) : B.Bounded (degreeCap B) := by
  intro a ha
  exact Finset.le_sup (f := fun a => a.2.totalDegree) (List.mem_toFinset.mpr ha)

theorem degreeCap_le {B : Family r m} (hd : B.Bounded d) : degreeCap B ≤ d :=
  Finset.sup_le (fun a ha => hd a (List.mem_toFinset.mp ha))

def project : Build :=
  fun B S => (projection_width (degreeCap_spec B) S).choose

theorem project_width {B : Family (r+1) m} (hd : B.Bounded d) (S : List (Pattern m)) :
    (project B S).width ≤ widthCap m d (globalRows S).length := by
  refine (projection_width (degreeCap_spec B) S).choose_spec.trans ?_
  have he := degreeCap_le hd
  unfold widthCap
  gcongr

def patterns (B : Family r m) := solve project r m B

theorem patterns_exact (B : Family r m) :
    Exact B (patterns B) ∧ (patterns B).Nodup :=
  solve_correct project B

theorem patterns_bound {B : Family r m} (hd : B.Bounded d) :
    (patterns B).length ≤ cap r m d :=
  solve_bound project hd

theorem projection_step_width {B : Family (r+1) (m+1)} (hd : B.Bounded d) :
    (project B (SignQueries.expand (patterns (shorter B)))).width ≤
      widthCap (m+1) d (3 * cap (r+1) m d) := by
  have he : (globalRows (SignQueries.expand (patterns (shorter B)))).length ≤
      3 * cap (r+1) m d := step_rows_bound project hd
  refine (project_width hd _).trans ?_
  unfold widthCap
  gcongr

theorem sat_iff_patterns (B : Family r m) :
    B.sat ↔ (patterns B).any (Sample.accept B) = true :=
  sat_iff project B

end FairPCA.Projection
