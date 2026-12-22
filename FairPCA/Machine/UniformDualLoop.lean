import FairPCA.Machine.TapeCompose

namespace FairPCA.Machine.Binary
def unary (k : ℕ) := List.replicate k true ++ [false]
end FairPCA.Machine.Binary

/-!
# Unary iteration of a binary stack transducer

The initial word contains a framed unary count followed by the accumulator.
After each invocation its auxiliary stacks are cleared in parallel, while
the designated stack keeps the next accumulator.
-/

namespace FairPCA.Machine.Tape
open BitMachine (Stacks View Commands Action top advance initial)

variable (A : T)
namespace Iterate

inductive Phase
  | mark | digit | skip | check | clear
  deriving Fintype

abbrev Stack := Option A.Stack
abbrev State := Phase ⊕ A.State

def store (w : W) (u : Stacks A.Stack) : Stacks (Stack A)
  | none => w
  | some i => u i

def cmd (a : Action) (c : Commands A.Stack) : Commands (Stack A)
  | none => a
  | some i => c i

def load (a : Action) := cmd A a (fun i => if i = A.input then .pop else .stay)

def clearCmd := cmd A .stay (fun i => if i = A.input then .stay else .pop)

def next (q : State A) (v : View (Stack A)) :
    Unit ⊕ (State A × Commands (Stack A)) :=
  match q with
  | .inl .mark => .inr (.inl .digit, load A .stay)
  | .inl .digit =>
    if v (some A.input) = some true then .inr (.inl .mark, load A (.push true))
    else .inr (.inl .skip, load A .stay)
  | .inl .skip => .inr (.inl .check, load A .stay)
  | .inl .check =>
    if v none = none then .inl () else .inr (.inr A.start, cmd A .pop (fun _ => .stay))
  | .inl .clear =>
    if ∀ i, i ≠ A.input → v (some i) = none then .inr (.inl .check, fun _ => .stay)
    else .inr (.inl .clear, clearCmd A)
  | .inr s =>
    match A.next s (fun i => v (some i)) with
    | .inl _ => .inr (.inl .clear, fun _ => .stay)
    | .inr (s', c) => .inr (.inr s', cmd A .stay c)

end Iterate

abbrev loopMachine : T where
  Stack := Iterate.Stack A
  State := Iterate.State A
  input := some A.input
  start := .inl .mark
  next := Iterate.next A

namespace Iterate
variable {A} {w x y z : W} {t k s : ℕ}

theorem cmd_step (w : W) (u : Stacks A.Stack) (a : Action) (c : Commands A.Stack) :
    advance (store A w u) (cmd A a c) = store A (a.apply w) (advance u c) := by
  funext i
  cases i <;> rfl

theorem load_step (w x : W) (b : Bool) (a : Action) :
    advance (store A w (initial A (b :: x))) (load A a) = store A (a.apply w) (initial A x) := by
  rw [load, cmd_step]
  congr 1
  funext i
  by_cases hi : i = A.input <;> simp [advance, initial, hi, Action.apply]

theorem clean {u : Stacks A.Stack} (hu : ∀ i, i ≠ A.input → (u i).length ≤ k)
    (h : Exec (loopMachine A) (.inl .check) (store A w (initial A (u A.input))) s z) :
    Exec (loopMachine A) (.inl .clear) (store A w u) (s + k + 1) z := by
  have step {u : Stacks A.Stack} (he : ∀ i, i ≠ A.input → (u i).head? = none)
      (h : Exec (loopMachine A) (.inl .check) (store A w (initial A (u A.input))) s z) :
      Exec (loopMachine A) (.inl .clear) (store A w u) (s + 1) z := by
    have hi : initial A (u A.input) = u := by
      funext i
      by_cases hi : i = A.input
      · simp [initial, hi]
      · simpa [initial, hi, eq_comm] using he i hi
    rw [hi] at h
    apply Exec.step (M := loopMachine A) (q' := .inl .check) (c := fun _ => .stay) _ h
    simp only [loopMachine, next, top, if_pos he]
  induction k generalizing u with
  | zero =>
    exact step (fun i hi => by
      have ha : u i = [] := List.eq_nil_of_length_eq_zero (by have := hu i hi; omega)
      rw [ha]
      rfl) h
  | succ k ih =>
    by_cases he : ∀ i, i ≠ A.input → (u i).head? = none
    · exact (step he h).mono (by omega)
    rw [← Nat.add_assoc]
    apply Exec.step (M := loopMachine A) (q' := .inl .clear) (c := clearCmd A)
    · simp only [loopMachine, next, top, store, if_neg he]
    · rw [clearCmd, cmd_step]
      apply ih
      · intro i hi
        have := hu i hi
        simp only [advance, if_neg hi, Action.apply, List.length_tail]
        omega
      · simpa [advance, Action.apply] using h

theorem invoke {q : A.State} {u : Stacks A.Stack} (e : Exec A q u t y)
    (hu : ∀ i, i ≠ A.input → (u i).length ≤ k)
    (h : Exec (loopMachine A) (.inl .check) (store A w (initial A y)) s z) :
    Exec (loopMachine A) (.inr q) (store A w u) (s + k + 2 * t + 1) z := by
  induction e generalizing k with
  | @halt q u t he =>
    apply Exec.step (M := loopMachine A) (q' := .inl .clear) (c := fun _ => .stay)
    · unfold loopMachine
      unfold top at he
      simp only [next, top, store]
      rw [he]
    · exact (clean hu h).mono (by omega)
  | @step q u t y q' c he _ ih =>
    apply Exec.step (M := loopMachine A) (q' := .inr q') (c := cmd A .stay c)
    · unfold loopMachine
      unfold top at he
      simp only [next, top, store]
      rw [he]
    · rw [cmd_step]
      exact (ih (fun i hi => (advance_length u c i).trans (Nat.succ_le_succ (hu i hi))) h).mono
        (by omega)

theorem rounds (f : ℕ → W) (l : ℕ) (ht : ∀ i < l, Runs A (f i) t (f (i + 1))) :
    Exec (loopMachine A) (.inl .check)
      (store A (List.replicate l true) (initial A (f 0))) (l * (2 * t + 2) + 1) (f l) := by
  induction l generalizing f with
  | zero =>
    rw [Nat.zero_mul]
    simpa [loopMachine, store, initial] using (Exec.halt (M := loopMachine A) (q := .inl .check)
      (v := store A (List.replicate 0 true) (initial A (f 0))) (t := 0) rfl)
  | succ l ih =>
    have hi := ih (fun i => f (i + 1)) (fun i hi => ht (i + 1) (by omega))
    have he := invoke (k := 0) (A := A) (ht 0 (by omega))
      (fun i h => by simp [initial, h]) hi
    rw [Nat.succ_mul, List.replicate_succ]
    apply Exec.step (M := loopMachine A) (q' := .inr A.start) (c := cmd A .pop (fun _ => .stay))
    · rfl
    · rw [cmd_step]
      exact he.mono (by omega)

theorem read {l : ℕ}
    (h : Exec (loopMachine A) (.inl .check) (store A (List.replicate l true ++ w)
      (initial A x)) t z) :
    Exec (loopMachine A) (.inl .mark)
      (store A w (initial A (pair (Binary.unary l) x))) (t + 2 * l + 3) z := by
  induction l generalizing w with
  | zero =>
    change Exec (loopMachine A) (.inl .mark)
      (store A w (initial A (true :: false :: false :: x))) (t + 0 + 3) _
    apply Exec.step (M := loopMachine A) (q' := .inl .digit) (c := load A .stay) rfl
    rw [load_step]
    apply Exec.step (M := loopMachine A) (q' := .inl .skip) (c := load A .stay)
    · simp [loopMachine, next, top, store, initial]
    · rw [load_step]
      apply Exec.step (M := loopMachine A) (q' := .inl .check) (c := load A .stay) rfl
      rw [load_step]
      exact h
  | succ l ih =>
    rw [show Binary.unary (l + 1) = true :: Binary.unary l by
      simp [Binary.unary, List.replicate_succ]]
    change Exec (loopMachine A) (.inl .mark)
      (store A w (initial A (true :: true :: pair (Binary.unary l) x))) _ _
    rw [show t + 2 * (l + 1) + 3 = t + 2 * l + 3 + 1 + 1 by omega]
    apply Exec.step (M := loopMachine A) (q' := .inl .digit) (c := load A .stay) rfl
    rw [load_step]
    apply Exec.step (M := loopMachine A) (q' := .inl .mark) (c := load A (.push true))
    · simp [loopMachine, next, top, store, initial]
    · rw [load_step]
      apply ih
      simpa [List.replicate_succ', Action.apply] using h

end Iterate

theorem loop_runs {A : T} (f : ℕ → W) (l t : ℕ) (ht : ∀ i < l, Runs A (f i) t (f (i + 1))) :
    Runs (loopMachine A) (pair (Binary.unary l) (f 0)) (l * (2 * t + 2) + 1 + 2 * l + 3)
      (f l) := by
  have h := Iterate.rounds f l ht
  have hinit (x) : initial (loopMachine A) x = Iterate.store A [] (initial A x) := by
    funext i
    cases i <;> simp [initial, loopMachine, Iterate.store]
  rw [Runs, hinit]
  apply Iterate.read
  simpa using h

end FairPCA.Machine.Tape
