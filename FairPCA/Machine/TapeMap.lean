-- Adapted from SmoothedSDPLean, SmoothedSDP/TapeMap.lean.
import FairPCA.Machine.TapeCompose

/-!
# Reuse of one word transducer over a framed list

One scratch stack reverses each incoming item. The output stack collects
the framed images in reverse. Between items all stacks of the component
are emptied in parallel by inspecting only the emptiness flags.
-/

namespace FairPCA.Machine.Tape
open BitMachine (Stacks View Commands Action top advance initial)
open Fan (changeIO)

variable (A : T)

namespace Batch

inductive Phase
  | read | bit | send | emit | value | clear | finish
  deriving Fintype

abbrev Stack := Option Bool ⊕ A.Stack
abbrev State := Phase ⊕ A.State

def hold (x y r : W) (u : Stacks A.Stack) : Stacks (Stack A)
  | .inl none => x
  | .inl (some false) => y
  | .inl (some true) => r
  | .inr i => u i

def store (x y r a : W) (u : Stacks A.Stack) := hold A x y r (changeIO A u a)

def edit (a b c d : Action) : Commands (Stack A)
  | .inl none => a
  | .inl (some false) => b
  | .inl (some true) => c
  | .inr i => if i = A.input then d else .stay

def inner (c : Commands A.Stack) : Commands (Stack A)
  | .inl _ => .stay
  | .inr i => c i

def next (q : State A) (v : View (Stack A)) : Unit ⊕ (State A × Commands (Stack A)) :=
  match q with
  | .inl .read =>
    match v (.inl none) with
    | none => .inr (.inl .finish, fun _ => .stay)
    | some false => .inr (.inl .send, edit A .pop .stay .stay .stay)
    | some true => .inr (.inl .bit, edit A .pop .stay .stay .stay)
  | .inl .bit =>
    match v (.inl none) with
    | none => .inl ()
    | some b => .inr (.inl .read, edit A .pop (.push b) .stay .stay)
  | .inl .send =>
    match v (.inl (some false)) with
    | none => .inr (.inr A.start, fun _ => .stay)
    | some b => .inr (.inl .send, edit A .stay .pop .stay (.push b))
  | .inr q' =>
    match A.next q' (fun i => v (.inr i)) with
    | .inl _ => .inr (.inl .emit, fun _ => .stay)
    | .inr (q'', c) => .inr (.inr q'', inner A c)
  | .inl .emit =>
    match v (.inr A.input) with
    | none => .inr (.inl .clear, edit A .stay .stay (.push false) .stay)
    | some _ => .inr (.inl .value, edit A .stay .stay (.push true) .stay)
  | .inl .value =>
    match v (.inr A.input) with
    | none => .inl ()
    | some b => .inr (.inl .emit, edit A .stay .stay (.push b) .pop)
  | .inl .clear =>
    if ∀ i, v (.inr i) = none then .inr (.inl .read, fun _ => .stay)
    else .inr (.inl .clear, inner A (fun _ => .pop))
  | .inl .finish =>
    match v (.inl (some true)) with
    | none => .inl ()
    | some b => .inr (.inl .finish, edit A (.push b) .stay .pop .stay)

end Batch

abbrev batch : T where
  State := Batch.State A
  Stack := Batch.Stack A
  input := .inl none
  start := .inl .read
  next := Batch.next A

namespace Batch

variable {A} {u : Stacks A.Stack} {x y z r : W} {t k s : ℕ}

theorem edit_step (x y r a : W) (u : Stacks A.Stack) (p q b c : Action) :
    advance (store A x y r a u) (edit A p q b c) =
      store A (p.apply x) (q.apply y) (b.apply r) (c.apply a) u := by
  funext i
  rcases i with ((_ | (_ | _)) | i)
  · rfl
  · rfl
  · rfl
  · by_cases hi : i = A.input <;> simp [advance, store, edit, hold, hi, changeIO, Action.apply]

theorem inner_step (x y r : W) (u : Stacks A.Stack) (c : Commands A.Stack) :
    advance (hold A x y r u) (inner A c) = hold A x y r (advance u c) := by
  funext i
  rcases i with ((_ | (_ | _)) | i) <;> rfl

abbrev blank (A : T) := fun _ : A.Stack => ([] : W)

theorem finish_exec (A : T) (x r : W) :
    Exec (batch A) (.inl .finish) (store A x [] r [] (blank A)) (r.length + 1)
      (r.reverse ++ x) := by
  induction r generalizing x with
  | nil => exact .halt rfl
  | cons b r ih =>
    rw [List.length_cons]
    apply Exec.step (M := batch A) (q' := .inl .finish)
      (c := edit A (.push b) .stay .pop .stay) rfl
    rw [edit_step]
    simpa [Action.apply] using ih (b :: x)

theorem clear_blank (h : Exec (batch A) (.inl .read) (hold A x [] r (blank A)) t z) :
    Exec (batch A) (.inl .clear) (hold A x [] r (blank A)) (t + 1) z := by
  apply Exec.step (M := batch A) (q' := .inl .read) (c := fun _ => .stay) _ h
  simp [batch, next, top, blank]

theorem clear_exec (hu : ∀ i, (u i).length ≤ k)
    (h : Exec (batch A) (.inl .read) (hold A x [] r (blank A)) t z) :
    Exec (batch A) (.inl .clear) (hold A x [] r u) (t + k + 1) z := by
  induction k generalizing u with
  | zero =>
    have he : u = blank A := funext fun i => List.eq_nil_of_length_eq_zero (by
      have := hu i; omega)
    rw [he]
    exact clear_blank h
  | succ k ih =>
    by_cases he : ∀ i, (u i).head? = none
    · have hblank : u = blank A := funext fun i => by
        have hh := he i
        simpa [blank] using hh
      rw [hblank]
      exact (clear_blank h).mono (by omega)
    · rw [← Nat.add_assoc]
      apply Exec.step (M := batch A) (q' := .inl .clear) (c := inner A fun _ => .pop)
      · unfold batch
        simp only [next, top, hold]
        rw [if_neg he]
      · rw [inner_step]
        apply ih
        intro i
        have := hu i
        simp [advance, Action.apply]
        omega

theorem emit_exec (x r y : W) (u : Stacks A.Stack)
    (h : Exec (batch A) (.inl .clear) (store A x [] ((frame y).reverse ++ r) [] u) t z) :
    Exec (batch A) (.inl .emit) (store A x [] r y u) (t + 2 * y.length + 1) z := by
  induction y generalizing r with
  | nil =>
    apply Exec.step (M := batch A) (q' := .inl .clear) (c := edit A .stay .stay (.push false) .stay)
    · simp [batch, next, top, store, hold, changeIO]
    · rw [edit_step]; exact h
  | cons b y ih =>
    rw [List.length_cons, show t + 2 * (y.length + 1) + 1 = (t + 2 * y.length + 1) + 1 + 1 by omega]
    apply Exec.step (M := batch A) (q' := .inl .value)
      (c := edit A .stay .stay (.push true) .stay)
    · simp [batch, next, top, store, hold, changeIO]
    · rw [edit_step]
      apply Exec.step (M := batch A) (q' := .inl .emit) (c := edit A .stay .stay (.push b) .pop)
      · simp [batch, next, top, store, hold, changeIO, Action.apply]
      · rw [edit_step]
        apply ih (b :: true :: r)
        simpa [frame] using h

theorem invoke {q : A.State} (e : Exec A q u t y) (hu : ∀ i, (u i).length ≤ k)
    (h : Exec (batch A) (.inl .read) (hold A x [] ((frame y).reverse ++ r) (blank A)) s z) :
    Exec (batch A) (.inr q) (hold A x [] r u)
      (s + (k + t) + 1 + 2 * y.length + 1 + t) z := by
  induction e generalizing k with
  | @halt q u t he =>
    apply Exec.step (M := batch A) (q' := .inl .emit) (c := fun _ => .stay)
    · unfold batch
      unfold top at he
      simp only [next, top, hold]
      rw [he]
    · have hio : ∀ i, (changeIO A u [] i).length ≤ k := by
        intro i
        by_cases hi : i = A.input
        · simp [changeIO, hi]
        · simpa [changeIO, hi] using hu i
      have hc := clear_exec hio h
      have hm := emit_exec x r (u A.input) u hc
      rw [store, Fan.changeIO_self] at hm
      exact hm.mono (by change _ ≤ _ + t; omega)
  | @step q u t y q' c he _ ih =>
    apply Exec.step (M := batch A) (q' := .inr q') (c := inner A c)
    · unfold batch
      unfold top at he
      simp only [next, top, hold]
      rw [he]
    · rw [inner_step]
      have hv (i) := (advance_length u c i).trans (Nat.succ_le_succ (hu i))
      exact (ih hv h).mono (by change _ ≤ _ + t; omega)

theorem send_exec (x y r a : W)
    (h : Exec (batch A) (.inr A.start) (store A x [] r (y.reverse ++ a) (blank A)) t z) :
    Exec (batch A) (.inl .send) (store A x y r a (blank A)) (t + y.length + 1) z := by
  induction y generalizing a with
  | nil => exact .step rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := batch A) (q' := .inl .send) (c := edit A .stay .pop .stay (.push b)) rfl
    rw [edit_step]
    apply ih (b :: a)
    simpa using h

theorem read_exec (x y r a : W)
    (h : Exec (batch A) (.inl .send) (store A x (a.reverse ++ y) r [] (blank A)) t z) :
    Exec (batch A) (.inl .read) (store A (pair a x) y r [] (blank A))
      (t + 2 * a.length + 1) z := by
  induction a generalizing y with
  | nil =>
    apply Exec.step (M := batch A) (q' := .inl .send) (c := edit A .pop .stay .stay .stay) rfl
    rw [edit_step]; exact h
  | cons b a ih =>
    rw [List.length_cons, show t + 2 * (a.length + 1) + 1 = (t + 2 * a.length + 1) + 1 + 1 by omega]
    apply Exec.step (M := batch A) (q' := .inl .bit) (c := edit A .pop .stay .stay .stay) rfl
    rw [edit_step]
    apply Exec.step (M := batch A) (q' := .inl .read)
      (c := edit A .pop (.push b) .stay .stay) rfl
    rw [edit_step]
    apply ih (b :: y)
    simpa using h

@[simp] theorem store_blank (A : T) (x y r : W) :
    store A x y r [] (blank A) = hold A x y r (blank A) := by
  unfold store
  have he : changeIO A (blank A) [] = blank A := by
    funext i
    simp [changeIO, blank]
  rw [he]

theorem item_exec {a : W} (hf : Runs A a t y)
    (h : Exec (batch A) (.inl .read) (hold A x [] ((frame y).reverse ++ r) (blank A)) s z) :
    Exec (batch A) (.inl .read) (hold A (pair a x) [] r (blank A))
      (s + 10 * (a.length + t + 1)) z := by
  have hi (i : A.Stack) : (initial A a i).length ≤ a.length := by
    by_cases hi : i = A.input <;> simp [initial, hi]
  let k := s + (a.length + t) + 1 + 2 * y.length + 1 + t
  have hv : Exec (batch A) (.inr A.start) (store A x [] r a (blank A)) k z :=
    invoke hf hi h
  have hs := send_exec (A := A) (t := k) (z := z) x a.reverse r [] (by simpa using hv)
  rw [List.length_reverse] at hs
  have hr := read_exec (A := A) (t := k + a.length + 1) (z := z) x [] r a (by simpa using hs)
  rw [store_blank] at hr
  have := hf.length_le
  exact hr.mono (by unfold k; omega)

def bound (xs : List W) (t : ℕ) := 20 * ((pack xs).length + (xs.length + 1) * (t + 1))

theorem list_exec {xs ys : List W} (hf : List.Forall₂ (fun i j => Runs A i t j) xs ys) (r : W) :
    Exec (batch A) (.inl .read) (hold A (pack xs) [] r (blank A)) (r.length + bound xs t)
      (r.reverse ++ pack ys) := by
  induction hf generalizing r with
  | nil =>
    have h := finish_exec A [] r
    rw [store_blank] at h
    have he : Exec (batch A) (.inl .read) (hold A [] [] r (blank A)) (r.length + 1 + 1)
        (r.reverse ++ []) := .step rfl h
    exact he.mono (by simp [bound]; omega)
  | @cons i j xs ys h _ ih =>
    have hi := item_exec (r := r) h (ih ((frame j).reverse ++ r))
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc, ← pair, ← pack_cons,
      ← pack_cons] at hi
    apply hi.mono
    have := h.length_le
    simp only [bound, pack_cons, pair_length, List.length_cons, List.length_append,
      List.length_reverse, frame_length, Nat.add_mul, Nat.one_mul]
    omega

end Batch

theorem batch_runs {A : T} {t : ℕ} {xs ys : List W}
    (hf : List.Forall₂ (fun i j => Runs A i t j) xs ys) :
    Runs (batch A) (pack xs) (20 * ((pack xs).length + (xs.length + 1) * (t + 1))) (pack ys) := by
  have he : initial (batch A) (pack xs) = Batch.hold A (pack xs) [] [] (Batch.blank A) := by
    funext i
    rcases i with ((_ | (_ | _)) | _) <;> simp [initial, batch, Batch.hold, Batch.blank]
  rw [Runs, he]
  simpa [Batch.bound] using Batch.list_exec hf []

end FairPCA.Machine.Tape
