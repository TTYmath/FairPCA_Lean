-- Adapted from SmoothedSDPLean, SmoothedSDP/ReadUnary.lean.
import FairPCA.Machine.UniformParse

/-!
# Machines for addition and multiplication on unary words

Both first parse the framed left operand. Multiplication copies the
right count once for each left mark, restoring that count between copies.
-/

namespace FairPCA.Machine.Uniform.Words.Unary
open Tape Binary
open BitMachine (Action advance initial top Commands View)

inductive Phase
  | parse (mul : Bool) | bit (mul : Bool) | delim (mul : Bool)
  | nextMark | count | restore | output | clear
  deriving Fintype

abbrev Ix := Bool × Bool

def quad {α : Type} (a b c d : α) : Ix → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

abbrev Step := Unit ⊕ (Phase × Commands Ix)

def go (q : Phase) (a b c d : Action) : Step := .inr (q, quad a b c d)

def next (q : Phase) (v : View Ix) : Step :=
  match q with
  | .parse m => go (.bit m) .pop .stay .stay .stay
  | .bit m =>
    match v (false,false) with
    | some true => go (.parse m) .pop (if m then .push true else .stay) .stay
        (if m then .stay else .push true)
    | _ => go (.delim m) .pop .stay .stay .stay
  | .delim m => go (if m then .nextMark else .output) .pop .stay .stay .stay
  | .nextMark =>
    match v (false,true) with
    | none => go .clear .stay .stay .stay .stay
    | some _ => go .count .stay .pop .stay .stay
  | .count =>
    match v (false,false) with
    | some true => go .count .pop .stay (.push true) (.push true)
    | _ => go .restore .stay .stay .stay .stay
  | .restore =>
    match v (true,false) with
    | some _ => go .restore (.push true) .stay .pop .stay
    | none => go .nextMark .stay .stay .stay .stay
  | .clear =>
    match v (false,false) with
    | some true => go .clear .pop .stay .stay .stay
    | _ => go .output .stay .stay .stay .stay
  | .output =>
    match v (true,true) with
    | some _ => go .output (.push true) .stay .stay .pop
    | none => .inl ()

abbrev machine (m : Bool) : T where
  State := Phase
  Stack := Ix
  input := (false,false)
  start := .parse m
  next := next

abbrev E (m : Bool) (q : Phase) (x y z w : W) (t : ℕ) (u : W) :=
  Exec (machine m) q (quad x y z w) t u

variable {m : Bool} {q : Phase} {x y z w u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c d : Action)
    (h : next q (top (quad x y z w)) = go q' a b c d)
    (e : E m q' (a.apply x) (b.apply y) (c.apply z) (d.apply w) t u) :
    E m q x y z w (t + 1) u := by
  have hs : advance (quad x y z w) (quad a b c d) =
      quad (a.apply x) (b.apply y) (c.apply z) (d.apply w) := by
    funext i
    rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  apply Exec.step (M := machine m) (q' := q') (c := quad a b c d) h
  rw [hs]
  exact e

theorem start (h : E m (.parse m) x [] [] [] t u) : Runs (machine m) x t u := by
  have hs : initial (machine m) x = quad x [] [] [] := by
    funext i
    rcases i with ⟨_ | _, _ | _⟩ <;> rfl
  rw [Runs, hs]
  exact h

abbrev marks (n : ℕ) := List.replicate n true

theorem unary_succ (n : ℕ) : unary (n + 1) = true :: unary n := by
  simp only [unary, List.replicate_succ, List.cons_append]

theorem output (a b : ℕ) :
    E m .output (unary b) y z (marks a) (a + 1) (unary (a + b)) := by
  induction a generalizing b with
  | zero => rw [Nat.zero_add b]; exact .halt rfl
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega, marks, List.replicate_succ]
    apply tick .output (.push true) .stay .stay .pop rfl
    simpa only [unary_succ, Action.apply, List.tail_cons, marks] using ih (b + 1)

theorem clear (b : ℕ) (h : E m .output (unary 0) y z w t u) :
    E m .clear (unary b) y z w (t + b + 1) u := by
  induction b with
  | zero => exact tick .output .stay .stay .stay .stay rfl h
  | succ b ih =>
    rw [unary_succ, ← Nat.add_assoc]
    exact tick .clear .pop .stay .stay .stay rfl ih

theorem restore (a b : ℕ) (h : E m .nextMark (unary (a + b)) y [] w t u) :
    E m .restore (unary b) y (marks a) w (t + a + 1) u := by
  induction a generalizing b with
  | zero =>
    rw [zero_add] at h
    exact tick .nextMark .stay .stay .stay .stay rfl h
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega] at h
    rw [marks, List.replicate_succ, ← Nat.add_assoc]
    apply tick .restore (.push true) .stay .pop .stay rfl
    simpa only [unary_succ, Action.apply, List.tail_cons, marks] using ih (b + 1) h

theorem count (a b d : ℕ)
    (h : E m .restore (unary 0) y (marks (a + b)) (marks (a + d)) t u) :
    E m .count (unary a) y (marks b) (marks d) (t + a + 1) u := by
  induction a generalizing b d with
  | zero =>
    rw [zero_add, zero_add] at h
    exact tick .restore .stay .stay .stay .stay rfl h
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega, show a + 1 + d = a + (d + 1) by omega] at h
    rw [unary_succ, ← Nat.add_assoc]
    apply tick .count .pop .stay (.push true) (.push true) rfl
    exact ih (b + 1) (d + 1) h

theorem times (a b d : ℕ) :
    E true .nextMark (unary b) (marks a) [] (marks d)
      (a * (3 * b + 3) + d + b + 4) (unary (a * b + d)) := by
  induction a generalizing d with
  | zero =>
    rw [zero_mul, zero_mul, zero_add]
    apply tick .clear .stay .stay .stay .stay rfl
    have hh := clear (m := true) (y := []) (z := []) b (output d 0)
    rw [Nat.add_zero] at hh
    exact hh.mono (by omega)
  | succ a ih =>
    have hh := restore b 0 (ih (b + d))
    have hg := count b 0 d hh
    rw [marks, List.replicate_succ, Nat.succ_mul a, Nat.succ_mul a, Nat.add_assoc (a * b)]
    rw [show a * (3 * b + 3) + (3 * b + 3) + d + b + 4 =
      a * (3 * b + 3) + (b + d) + b + 4 + b + 1 + b + 1 + 1 by omega]
    exact tick .count .stay .pop .stay .stay rfl hg

theorem parse_add (a b : ℕ) (h : E false .output x [] [] (marks (a + b)) t u) :
    E false (.parse false) (pair (unary a) x) [] [] (marks b) (t + 2 * a + 3) u := by
  induction a generalizing b with
  | zero =>
    rw [zero_add] at h
    apply tick (.bit false) .pop .stay .stay .stay rfl
    apply tick (.delim false) .pop .stay .stay .stay rfl
    exact tick .output .pop .stay .stay .stay rfl h
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega] at h
    rw [unary_succ, show t + 2 * (a + 1) + 3 = t + 2 * a + 3 + 1 + 1 by omega]
    apply tick (.bit false) .pop .stay .stay .stay rfl
    exact tick (.parse false) .pop .stay .stay (.push true) rfl (ih (b + 1) h)

theorem parse_mul (a b : ℕ) (h : E true .nextMark x (marks (a + b)) [] [] t u) :
    E true (.parse true) (pair (unary a) x) (marks b) [] [] (t + 2 * a + 3) u := by
  induction a generalizing b with
  | zero =>
    rw [zero_add] at h
    apply tick (.bit true) .pop .stay .stay .stay rfl
    apply tick (.delim true) .pop .stay .stay .stay rfl
    exact tick .nextMark .pop .stay .stay .stay rfl h
  | succ a ih =>
    rw [show a + 1 + b = a + (b + 1) by omega] at h
    rw [unary_succ, show t + 2 * (a + 1) + 3 = t + 2 * a + 3 + 1 + 1 by omega]
    apply tick (.bit true) .pop .stay .stay .stay rfl
    exact tick (.parse true) .pop (.push true) .stay .stay rfl (ih (b + 1) h)

theorem add : binaryRel unary unary (fun a b => unary (a + b)) := by
  refine ⟨machine false, 2, ?_⟩
  rintro _ _ ⟨a,b,rfl,rfl⟩
  exact (start (parse_add a 0 (output a b))).mono (by simp [unary]; ring_nf; omega)

theorem mul : binaryRel unary unary (fun a b => unary (a * b)) := by
  refine ⟨machine true, 2, ?_⟩
  rintro _ _ ⟨a,b,rfl,rfl⟩
  exact (start (parse_mul a 0 (times a b 0))).mono (by simp [unary]; ring_nf; omega)

end FairPCA.Machine.Uniform.Words.Unary
