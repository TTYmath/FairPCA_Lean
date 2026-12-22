import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Basic

/-!
# Binary stack machines

The control and stack index sets are finite. In one transition the control
sees the top bit of every nonempty stack and the emptiness flags. It can
halt, or change control state and issue a single local action per stack.
The final transition counts as one step.
-/

namespace FairPCA.Machine.BitMachine

inductive Action
  | stay
  | pop
  | push (b : Bool)

def Action.apply : Action → List Bool → List Bool
  | .stay, xs => xs
  | .pop, xs => xs.tail
  | .push b, xs => b :: xs

abbrev Stacks (ι : Type) := ι → List Bool
abbrev View (ι : Type) := ι → Option Bool
abbrev Commands (ι : Type) := ι → Action

def top {ι : Type} (v : Stacks ι) : View ι := fun i => (v i).head?

def advance {ι : Type} (v : Stacks ι) (c : Commands ι) : Stacks ι :=
  fun i => (c i).apply (v i)

structure Machine (α : Type) where
  State : Type
  Stack : Type
  [finiteState : Fintype State]
  [finiteStack : Fintype Stack]
  [decStack : DecidableEq Stack]
  start : State
  input : Stack
  next : State → View Stack → α ⊕ (State × Commands Stack)

attribute [instance] Machine.finiteState Machine.finiteStack Machine.decStack

variable {α : Type} {M : Machine α} {x : List Bool} {t t' : ℕ} {a a' : α}

def initial (M : Machine α) (x : List Bool) : Stacks M.Stack :=
  fun i => if i = M.input then x else []

/-- A finite execution certificate. The index is an upper bound on the
number of transitions. A transition itself never sees the index. -/
inductive Exec (M : Machine α) : M.State → Stacks M.Stack → ℕ → α → Prop
  | halt {q v t a} (h : M.next q (top v) = .inl a) : Exec M q v (t + 1) a
  | step {q v t a q' c} (h : M.next q (top v) = .inr (q', c))
      (e : Exec M q' (advance v c) t a) : Exec M q v (t + 1) a

theorem Exec.mono {q v} (e : Exec M q v t a) (htt : t ≤ t') : Exec M q v t' a := by
  induction e generalizing t' with
  | halt h =>
    cases t' with
    | zero => omega
    | succ _ => exact .halt h
  | step h _ ih =>
    cases t' with
    | zero => omega
    | succ _ => exact .step h (ih (by omega))

theorem Exec.unique {q v} (e : Exec M q v t a) (e' : Exec M q v t' a') : a = a' := by
  induction e generalizing t' with
  | halt h =>
    cases e' with
    | halt h' => exact Sum.inl.inj (h.symm.trans h')
    | step h' _ => cases h.symm.trans h'
  | step h _ ih =>
    cases e' with
    | halt h' => cases h.symm.trans h'
    | step h' e' =>
      cases Sum.inr.inj (h.symm.trans h')
      exact ih e'

/-- One binary input stack, all other stacks empty. -/
def Runs (M : Machine α) (x : List Bool) (t : ℕ) (a : α) : Prop :=
  Exec M M.start (initial M x) t a

theorem Runs.mono (e : Runs M x t a) (htt : t ≤ t') : Runs M x t' a :=
  Exec.mono e htt

theorem Runs.unique (e : Runs M x t a) (e' : Runs M x t' a') : a = a' :=
  Exec.unique e e'

end FairPCA.Machine.BitMachine
