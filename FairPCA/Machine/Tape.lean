import FairPCA.Machine.BitMachine
import FairPCA.Machine.Word

/-!
# Binary word transducers

The designated stack carries both the input and the output. The other
stacks begin empty and need not be empty at termination.
-/

namespace FairPCA.Machine.Tape

open BitMachine (Machine Stacks top advance initial)

abbrev T := Machine Unit

inductive Exec (M : T) : M.State → Stacks M.Stack → ℕ → W → Prop
  | halt {q v t} (h : M.next q (top v) = .inl ()) : Exec M q v (t + 1) (v M.input)
  | step {q v t y q' c} (h : M.next q (top v) = .inr (q', c))
      (e : Exec M q' (advance v c) t y) : Exec M q v (t + 1) y

def Runs (M : T) (x : W) (t : ℕ) (y : W) : Prop :=
  Exec M M.start (initial M x) t y

variable {M : T} {q : M.State} {v : Stacks M.Stack} {x y z : W} {t u : ℕ}

theorem Exec.mono (e : Exec M q v t y) (htu : t ≤ u) : Exec M q v u y := by
  induction e generalizing u with
  | halt h =>
    cases u with
    | zero => omega
    | succ _ => exact .halt h
  | step h _ ih =>
    cases u with
    | zero => omega
    | succ _ => exact .step h (ih (by omega))

theorem Exec.unique (e : Exec M q v t y) (e' : Exec M q v u z) : y = z := by
  induction e generalizing u with
  | halt h =>
    cases e' with
    | halt => rfl
    | step h' _ => cases h.symm.trans h'
  | step h _ ih =>
    cases e' with
    | halt h' => cases h.symm.trans h'
    | step h' e' =>
      cases Sum.inr.inj (h.symm.trans h')
      exact ih e'

theorem advance_length {ι : Type} (s : Stacks ι) (c : BitMachine.Commands ι) (i : ι) :
    (advance s c i).length ≤ (s i).length + 1 := by
  unfold advance
  cases c i <;> simp [BitMachine.Action.apply]
  omega

theorem Exec.length_le (e : Exec M q v t y) : y.length ≤ (v M.input).length + t := by
  induction e with
  | halt => omega
  | @step _ v _ _ _ c _ _ ih =>
    have := advance_length v c M.input
    omega

theorem Runs.mono (e : Runs M x t y) (htu : t ≤ u) : Runs M x u y := Exec.mono e htu

theorem Runs.unique (e : Runs M x t y) (e' : Runs M x u z) : y = z := Exec.unique e e'

theorem Runs.length_le (e : Runs M x t y) : y.length ≤ x.length + t := by
  simpa [initial] using Exec.length_le e

end FairPCA.Machine.Tape
