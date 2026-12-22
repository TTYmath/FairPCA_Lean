-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformClosure.lean.
import FairPCA.Machine.TapeMap
import FairPCA.Machine.UniformPoly

/-! Concrete machines for the closure rules. -/
namespace FairPCA.Machine.Uniform
open Tape

theorem closure : Closure where
  seq F G := ⟨seq F G,fun hf hg => seq_runs hf hg⟩
  fork F G := ⟨fork F G,fun hf hg => fork_runs F G hf hg⟩
  batch A := ⟨batch A,fun hs => batch_runs hs⟩

/-- Read the top of the designated output stack at the last transition.
No extra transitions are needed. -/
def finish {δ : Type} (decode : Option Bool → δ) (M : T) : BitMachine.Machine δ where
  State := M.State
  Stack := M.Stack
  input := M.input
  start := M.start
  next q v := match M.next q v with
    | .inl _ => .inl (decode (v M.input))
    | .inr s => .inr s

theorem finish_exec {δ : Type} (decode : Option Bool → δ) {M : T} {q v t y}
    (he : Exec M q v t y) :
    BitMachine.Exec (finish decode M) q v t (decode y.head?) := by
  induction he with
  | halt h => apply BitMachine.Exec.halt; simp [finish,h,BitMachine.top] at *
  | step h _ ih =>
    refine .step ?_ ih
    simp only [finish,h]

theorem finish_runs {δ : Type} (decode : Option Bool → δ) {M : T} {x y : W} {t : ℕ}
    (he : Runs M x t y) :
    BitMachine.Runs (finish decode M) x t (decode y.head?) := finish_exec decode he

end FairPCA.Machine.Uniform
