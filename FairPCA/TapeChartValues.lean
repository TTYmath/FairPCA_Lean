import FairPCA.TapeGridSolver
import FairPCA.TapeBox
import FairPCA.TapeChartTuple
import FairPCA.TapeColumns

/-! Computing the coordinate indices in the chart used by the symbolic
compiler. Both empty sets of corrections and n ≤ k+1 are allowed. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems

open Small ChartData
variable {n : α → ℕ} {k : ℕ} {I : ∀ a, SystemIndex (n a) k}
  {φ : ∀ a, MvPolynomial (Fin (chartVars (I a))) ℚ →+* ℚ}

theorem N.minConst (hn : N c n) (k : ℕ) : N c (fun a => min (n a) k) := by
  refine ((hn.le (N.fixed c k)).cond hn (N.fixed c k)).congr ?_
  intro a
  by_cases h : n a ≤ k
  · simp [h]
  · simp [h,min_eq_right (le_of_not_ge h)]

theorem ChartAccess.vars (h : ChartAccess c I) (hn : N c n) :
    N c (fun a => chartVars (I a)) :=
  (N.fixed c (k+1)).add ((h.a.add h.b).mul (hn.minConst (k+1)).succ)

theorem ChartAccess.headValues (hφ : Grid.Values c φ) :
    HeadValues c φ (fun a => w (I a)) (fun a => θ (I a)) := by
  constructor
  · intro β u r hr i hi
    exact hφ.get _ hr (fun b => headIndex (I (r b)) (Fin.castAdd 1 (i b))) hi
  · exact hφ.get id (u := c) ⟨Fast.input _,fun _ => rfl⟩
      (fun a => headIndex (I a) (Fin.natAdd k 0)) (N.fixed c (k+0))

theorem ChartAccess.left (h : ChartAccess c I) (hn : N c n) (hφ : Grid.Values c φ) :
    ColumnAccess c φ (fun a => leftColumns (I a)) := by
  have hv := hn.minConst (k+1)
  refine ⟨h.a,hv,?_,fun r hr i hi j hj => h.drop r hr i j hi hj,?_⟩
  · intro β u r hr i hi
    refine hφ.get r hr (fun b => rowIndex (I (r b))
      (Fin.castAdd (I (r b)).1.val.2 (i b)) 0) ?_
    exact (N.fixed u (k+1)).add ((N.fixed u 0).add ((hv.succ.pull hr).mul hi.val))
  · intro β u r hr i hi j hj
    refine hφ.get r hr (fun b => rowIndex (I (r b))
      (Fin.castAdd (I (r b)).1.val.2 (i b)) (j b).succ) ?_
    exact (N.fixed u (k+1)).add (hj.val.succ.add ((hv.succ.pull hr).mul hi.val))

theorem ChartAccess.right (h : ChartAccess c I) (hn : N c n) (hφ : Grid.Values c φ) :
    ColumnAccess c φ (fun a => rightColumns (I a)) := by
  have hv := hn.minConst (k+1)
  refine ⟨h.b,hv,?_,fun r hr i hi j hj => h.take r hr i j hi hj,?_⟩
  · intro β u r hr i hi
    refine hφ.get r hr (fun b => rowIndex (I (r b))
      (Fin.natAdd (I (r b)).1.val.1 (i b)) 0) ?_
    exact (N.fixed u (k+1)).add ((N.fixed u 0).add
      ((hv.succ.pull hr).mul ((h.a.pull hr).add hi.val)))
  · intro β u r hr i hi j hj
    refine hφ.get r hr (fun b => rowIndex (I (r b))
      (Fin.natAdd (I (r b)).1.val.1 (i b)) (j b).succ) ?_
    exact (N.fixed u (k+1)).add (hj.val.succ.add
      ((hv.succ.pull hr).mul ((h.a.pull hr).add hi.val)))

end FairPCA.Machine.Uniform

