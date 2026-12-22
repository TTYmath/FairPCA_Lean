import Mathlib.Tactic.DeriveFintype
import FairPCA.Machine.Tape
import Mathlib.Data.Fintype.Prod

/-!
# Sequential execution and simultaneous input copying
-/
namespace FairPCA.Machine.Tape
open BitMachine (Stacks View Commands Action top advance initial)

variable (F G : T)

namespace Chain

/-- The designated row and column intersect only at the shared I/O stack. -/
abbrev Stack := F.Stack × G.Stack
abbrev State := F.State ⊕ G.State

def left (c : Commands F.Stack) : Commands (Stack F G) :=
  fun ij => if ij.2 = G.input then c ij.1 else .stay

def right (c : Commands G.Stack) : Commands (Stack F G) :=
  fun ij => if ij.1 = F.input then c ij.2 else .stay

def next (q : State F G) (v : View (Stack F G)) :
    Unit ⊕ (State F G × Commands (Stack F G)) :=
  match q with
  | .inl f =>
    match F.next f (fun i => v (i, G.input)) with
    | .inl _ => .inr (.inr G.start, fun _ => .stay)
    | .inr (f', c) => .inr (.inl f', left F G c)
  | .inr g =>
    match G.next g (fun j => v (F.input, j)) with
    | .inl _ => .inl ()
    | .inr (g', c) => .inr (.inr g', right F G c)

end Chain

abbrev seq : T where
  State := Chain.State F G
  Stack := Chain.Stack F G
  input := (F.input, G.input)
  start := .inl F.start
  next := Chain.next F G

namespace Chain

variable {F G} {y z : W} {t s : ℕ}

theorem right_exec {g : G.State} {v : Stacks G.Stack} (h : Exec G g v t z)
    (w : Stacks (Stack F G)) (hw : ∀ j, w (F.input, j) = v j) :
    Exec (seq F G) (.inr g) w t z := by
  induction h generalizing w with
  | @halt g v t h =>
    rw [← hw]
    apply Exec.halt
    unfold seq
    unfold top at h
    simp only [next, top, hw]
    rw [h]
  | @step g v t z g' c h _ ih =>
    apply Exec.step (M := seq F G) (q' := .inr g') (c := right F G c)
    · unfold seq
      unfold top at h
      simp only [next, top, hw]
      rw [h]
    · apply ih
      intro j
      simp [advance, right, hw]

theorem left_exec {f : F.State} {u : Stacks F.Stack} (h : Exec F f u t y)
    (w : Stacks (Stack F G)) (hw : ∀ i, w (i, G.input) = u i)
    (hw' : ∀ j, j ≠ G.input → w (F.input, j) = []) (hg : Runs G y s z) :
    Exec (seq F G) (.inl f) w (t + s) z := by
  induction h generalizing w with
  | @halt f u t h =>
    rw [Nat.succ_add]
    apply Exec.step (M := seq F G) (q' := .inr G.start) (c := fun _ => .stay)
    · unfold seq
      unfold top at h
      simp only [next, top, hw]
      rw [h]
    · apply Exec.mono (t := s) _ (by omega)
      apply right_exec hg
      intro j
      change w (F.input, j) = initial G (u F.input) j
      by_cases hj : j = G.input
      · subst j; simp [initial, hw]
      · simp [initial, hw' _ hj, hj]
  | @step f u t y f' c h _ ih =>
    rw [Nat.succ_add]
    apply Exec.step (M := seq F G) (q' := .inl f') (c := left F G c)
    · unfold seq
      unfold top at h
      simp only [next, top, hw]
      rw [h]
    · apply ih _ _ _ hg
      · intro i
        simp [advance, left, hw]
      · intro j hj
        simp [advance, left, hj, Action.apply, hw' _ hj]

end Chain

variable {F G} {x y z : W} {t s : ℕ}

theorem seq_runs (hf : Runs F x t y) (hg : Runs G y s z) :
    Runs (seq F G) x (t + s) z := by
  apply Chain.left_exec hf _ _ _ hg
  · intro i
    simp [initial, seq]
  · intro j hj
    simp [initial, seq, hj]

variable (F G)

namespace Fan

inductive Phase
  | turn | copy | reverseRight | restore | reverseLeft | write | flag
  deriving Fintype

abbrev Stack := Bool ⊕ F.Stack ⊕ G.Stack
abbrev State := Phase ⊕ F.State ⊕ G.State

def hold (x y : W) (u : Stacks F.Stack) (v : Stacks G.Stack) : Stacks (Stack F G)
  | .inl false => x
  | .inl true => y
  | .inr (.inl i) => u i
  | .inr (.inr j) => v j

def changeIO (u : Stacks F.Stack) (x : W) : Stacks F.Stack :=
  fun i => if i = F.input then x else u i

@[simp] theorem changeIO_self (u : Stacks F.Stack) : changeIO F u (u F.input) = u := by
  funext i
  by_cases h : i = F.input <;> simp [changeIO, h]

def store (x y a b : W) (u : Stacks F.Stack) (v : Stacks G.Stack) :=
  hold F G x y (changeIO F u a) (changeIO G v b)

def edit (a b c d : Action) : Commands (Stack F G)
  | .inl false => a
  | .inl true => b
  | .inr (.inl i) => if i = F.input then c else .stay
  | .inr (.inr j) => if j = G.input then d else .stay

def left (c : Commands F.Stack) : Commands (Stack F G)
  | .inr (.inl i) => c i
  | _ => .stay

def right (c : Commands G.Stack) : Commands (Stack F G)
  | .inr (.inr j) => c j
  | _ => .stay

def next (q : State F G) (v : View (Stack F G)) :
    Unit ⊕ (State F G × Commands (Stack F G)) :=
  match q with
  | .inl .turn =>
    match v (.inl false) with
    | some b => .inr (.inl .turn, edit F G .pop (.push b) .stay .stay)
    | none => .inr (.inl .copy, fun _ => .stay)
  | .inl .copy =>
    match v (.inl true) with
    | some b => .inr (.inl .copy, edit F G .stay .pop (.push b) (.push b))
    | none => .inr (.inr (.inl F.start), fun _ => .stay)
  | .inr (.inl f) =>
    match F.next f (fun i => v (.inr (.inl i))) with
    | .inl _ => .inr (.inr (.inr G.start), fun _ => .stay)
    | .inr (f', c) => .inr (.inr (.inl f'), left F G c)
  | .inr (.inr g) =>
    match G.next g (fun j => v (.inr (.inr j))) with
    | .inl _ => .inr (.inl .reverseRight, fun _ => .stay)
    | .inr (g', c) => .inr (.inr (.inr g'), right F G c)
  | .inl .reverseRight =>
    match v (.inr (.inr G.input)) with
    | some b => .inr (.inl .reverseRight, edit F G .stay (.push b) .stay .pop)
    | none => .inr (.inl .restore, fun _ => .stay)
  | .inl .restore =>
    match v (.inl true) with
    | some b => .inr (.inl .restore, edit F G (.push b) .pop .stay .stay)
    | none => .inr (.inl .reverseLeft, fun _ => .stay)
  | .inl .reverseLeft =>
    match v (.inr (.inl F.input)) with
    | some b => .inr (.inl .reverseLeft, edit F G .stay (.push b) .pop .stay)
    | none => .inr (.inl .write, edit F G (.push false) .stay .stay .stay)
  | .inl .write =>
    match v (.inl true) with
    | some b => .inr (.inl .flag, edit F G (.push b) .pop .stay .stay)
    | none => .inl ()
  | .inl .flag => .inr (.inl .write, edit F G (.push true) .stay .stay .stay)

end Fan

abbrev fork : T where
  State := Fan.State F G
  Stack := Fan.Stack F G
  input := .inl false
  start := .inl .turn
  next := Fan.next F G

namespace Fan

variable {F G} {u : Stacks F.Stack} {v : Stacks G.Stack}

theorem edit_step (x y a b : W) (u : Stacks F.Stack) (v : Stacks G.Stack) (p q r s : Action) :
    advance (store F G x y a b u v) (edit F G p q r s) =
      store F G (p.apply x) (q.apply y) (r.apply a) (s.apply b) u v := by
  funext i
  rcases i with ((_ | _) | i | j)
  · rfl
  · rfl
  · by_cases hi : i = F.input <;> simp [advance, store, edit, hold, hi, changeIO, Action.apply]
  · by_cases hj : j = G.input <;> simp [advance, store, edit, hold, hj, changeIO, Action.apply]

theorem left_step (u : Stacks F.Stack) (v : Stacks G.Stack) (c : Commands F.Stack) :
    advance (hold F G [] [] u v) (left F G c) = hold F G [] [] (advance u c) v := by
  funext i
  rcases i with ((_ | _) | _ | _) <;> rfl

theorem right_step (u : Stacks F.Stack) (v : Stacks G.Stack) (c : Commands G.Stack) :
    advance (hold F G [] [] u v) (right F G c) = hold F G [] [] u (advance v c) := by
  funext i
  rcases i with ((_ | _) | _ | _) <;> rfl

def marks (x : W) := x.flatMap (fun b => [true,b])

theorem pair_marks (x y : W) : pair x y = marks x ++ false :: y := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true :: b :: pair x y = true :: b :: (marks x ++ false :: y)
    rw [ih]

theorem write_exec (x y : W) (u : Stacks F.Stack) (v : Stacks G.Stack) :
    Exec (fork F G) (.inl .write) (store F G x y [] [] u v)
      (2 * y.length + 1) (marks y.reverse ++ x) := by
  induction y generalizing x with
  | nil => exact .halt rfl
  | cons b y ih =>
    rw [List.length_cons, show 2 * (y.length + 1) + 1 = (2 * y.length + 1) + 1 + 1 by omega]
    apply Exec.step (M := fork F G) (q' := .inl .flag)
      (c := edit F G (.push b) .pop .stay .stay) rfl
    rw [edit_step]
    apply Exec.step (M := fork F G) (q' := .inl .write)
      (c := edit F G (.push true) .stay .stay .stay) rfl
    rw [edit_step]
    simpa [marks, Action.apply] using ih (true :: b :: x)

theorem reverseLeft_exec (x y a : W) (u : Stacks F.Stack) (v : Stacks G.Stack)
    (h : Exec (fork F G) (.inl .write) (store F G (false :: x) (a.reverse ++ y) [] [] u v) t z) :
    Exec (fork F G) (.inl .reverseLeft) (store F G x y a [] u v) (t + a.length + 1) z := by
  induction a generalizing y with
  | nil =>
    apply Exec.step (M := fork F G) (q' := .inl .write)
      (c := edit F G (.push false) .stay .stay .stay)
    · simp [fork, next, top, store, hold, changeIO]
    · rw [edit_step]; exact h
  | cons b a ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := fork F G) (q' := .inl .reverseLeft)
      (c := edit F G .stay (.push b) .pop .stay)
    · simp [fork, next, top, store, hold, changeIO]
    · rw [edit_step]
      apply ih (b :: y)
      simpa using h

theorem restore_exec (x y a : W) (u : Stacks F.Stack) (v : Stacks G.Stack)
    (h : Exec (fork F G) (.inl .reverseLeft) (store F G (y.reverse ++ x) [] a [] u v) t z) :
    Exec (fork F G) (.inl .restore) (store F G x y a [] u v) (t + y.length + 1) z := by
  induction y generalizing x with
  | nil => exact .step rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := fork F G) (q' := .inl .restore)
      (c := edit F G (.push b) .pop .stay .stay) rfl
    rw [edit_step]
    apply ih (b :: x)
    simpa using h

theorem reverseRight_exec (y a b : W) (u : Stacks F.Stack) (v : Stacks G.Stack)
    (h : Exec (fork F G) (.inl .restore) (store F G [] (b.reverse ++ y) a [] u v) t z) :
    Exec (fork F G) (.inl .reverseRight) (store F G [] y a b u v) (t + b.length + 1) z := by
  induction b generalizing y with
  | nil =>
    apply Exec.step (M := fork F G) (q' := .inl .restore) (c := fun _ => .stay) _ h
    simp [fork, next, top, changeIO]
  | cons b bs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := fork F G) (q' := .inl .reverseRight)
      (c := edit F G .stay (.push b) .stay .pop)
    · simp [fork, next, top, store, hold, changeIO]
    · rw [edit_step]
      apply ih (b :: y)
      simpa using h

theorem output_exec (u : Stacks F.Stack) (v : Stacks G.Stack) :
    Exec (fork F G) (.inl .reverseRight) (hold F G [] [] u v)
      (3 * (u F.input).length + 2 * (v G.input).length + 4) (pair (u F.input) (v G.input)) := by
  let a := u F.input
  let b := v G.input
  have hw := write_exec (false :: b) a.reverse u v
  rw [List.reverse_reverse, ← pair_marks, List.length_reverse] at hw
  have hl := reverseLeft_exec (t := 2 * a.length + 1) (z := pair a b) b [] a u v
    (by simpa using hw)
  have hr := restore_exec (t := 2 * a.length + 1 + a.length + 1) (z := pair a b)
    [] b.reverse a u v (by simpa using hl)
  rw [List.length_reverse] at hr
  have he := reverseRight_exec (t := 2 * a.length + 1 + a.length + 1 + b.length + 1)
    (z := pair a b) [] a b u v (by simpa using hr)
  unfold a b store at he
  rw [changeIO_self, changeIO_self] at he
  exact he.mono (by omega)

theorem right_exec {g : G.State} (h : Exec G g v t z) (u : Stacks F.Stack) :
    Exec (fork F G) (.inr (.inr g)) (hold F G [] [] u v)
      (t + (3 * (u F.input).length + 2 * z.length + 4)) (pair (u F.input) z) := by
  induction h with
  | @halt g v t h =>
    rw [Nat.succ_add]
    apply Exec.step (M := fork F G) (q' := .inl .reverseRight) (c := fun _ => .stay)
    · unfold fork
      unfold top at h
      simp only [next, top, hold]
      rw [h]
    · exact (output_exec u v).mono (by omega)
  | @step g v t z g' c h _ ih =>
    rw [Nat.succ_add]
    apply Exec.step (M := fork F G) (q' := .inr (.inr g')) (c := right F G c)
    · unfold fork
      unfold top at h
      simp only [next, top, hold]
      rw [h]
    · rw [right_step]; exact ih

theorem left_exec {f : F.State} (h : Exec F f u t y) (hg : Exec G G.start v s z) :
    Exec (fork F G) (.inr (.inl f)) (hold F G [] [] u v)
      (t + (s + (3 * y.length + 2 * z.length + 4))) (pair y z) := by
  induction h with
  | @halt f u t h =>
    rw [Nat.succ_add]
    apply Exec.step (M := fork F G) (q' := .inr (.inr G.start)) (c := fun _ => .stay)
    · unfold fork
      unfold top at h
      simp only [next, top, hold]
      rw [h]
    · exact (right_exec hg u).mono (by omega)
  | @step f u t y f' c h _ ih =>
    rw [Nat.succ_add]
    apply Exec.step (M := fork F G) (q' := .inr (.inl f')) (c := left F G c)
    · unfold fork
      unfold top at h
      simp only [next, top, hold]
      rw [h]
    · rw [left_step]; exact ih

theorem copy_exec (x y : W) (h : Exec (fork F G) (.inr (.inl F.start))
    (store F G [] [] (x.reverse ++ y) (x.reverse ++ y) (fun _ => []) (fun _ => [])) t z) :
    Exec (fork F G) (.inl .copy) (store F G [] x y y (fun _ => []) (fun _ => []))
      (t + x.length + 1) z := by
  induction x generalizing y with
  | nil => exact .step rfl h
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := fork F G) (q' := .inl .copy)
      (c := edit F G .stay .pop (.push b) (.push b)) rfl
    rw [edit_step]
    apply ih (b :: y)
    simpa using h

theorem turn_exec (x y : W) (h : Exec (fork F G) (.inl .copy)
    (store F G [] (x.reverse ++ y) [] [] (fun _ => []) (fun _ => [])) t z) :
    Exec (fork F G) (.inl .turn) (store F G x y [] [] (fun _ => []) (fun _ => []))
      (t + x.length + 1) z := by
  induction x generalizing y with
  | nil => exact .step rfl h
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply Exec.step (M := fork F G) (q' := .inl .turn)
      (c := edit F G .pop (.push b) .stay .stay) rfl
    rw [edit_step]
    apply ih (b :: y)
    simpa using h

theorem input_exec (h : Exec (fork F G) (.inr (.inl F.start))
    (hold F G [] [] (initial F x) (initial G x)) t z) :
    Runs (fork F G) x (t + x.length + 1 + x.length + 1) z := by
  have h₁ : initial (fork F G) x = store F G x [] [] [] (fun _ => []) (fun _ => []) := by
    funext i
    rcases i with ((_ | _) | _ | _) <;> simp [initial, fork, store, hold, changeIO]
  have h₂ : Exec (fork F G) (.inr (.inl F.start))
      (store F G [] [] x x (fun _ => []) (fun _ => [])) t z := h
  have hc := copy_exec (F := F) (G := G) (t := t) (z := z) x.reverse [] (by simpa using h₂)
  rw [List.length_reverse] at hc
  rw [Runs, h₁]
  apply turn_exec
  simpa using hc

end Fan

theorem fork_runs (hf : Runs F x t y) (hg : Runs G x s z) :
    Runs (fork F G) x (10 * (x.length + t + s + 1)) (pair y z) := by
  have ht := hf.length_le
  have hs := hg.length_le
  exact (Fan.input_exec (Fan.left_exec hf hg)).mono (by omega)

end FairPCA.Machine.Tape
