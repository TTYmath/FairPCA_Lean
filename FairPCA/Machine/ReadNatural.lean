-- Adapted from SmoothedSDPLean, SmoothedSDP/ReadNatural.lean.
import FairPCA.Machine.ReadUnary

/-!
# Parsing natural headers on the input stack

The machine counts the unary size and reverses the corresponding binary
digits into the third stack. To decode it clears the suffix and evaluates
the digits by doubling the current unary number and adding the saved bit.
Skipping a header terminates before this conversion.
-/

namespace FairPCA.Machine.Uniform.Words.Natural
open Tape Binary Unary
open BitMachine (Action advance initial top Commands View)

inductive Phase
  | measure | digits | clear | eval | spool (d : Bool) | pour (d : Bool) | extra (d : Bool)
  deriving Fintype

def triple {α : Type} (a b c : α) : Option Bool → α
  | none => a
  | some false => b
  | some true => c

abbrev Step := Unit ⊕ (Phase × Commands (Option Bool))

def go (q : Phase) (a b c : Action) : Step := .inr (q, triple a b c)

def next (skip : Bool) (q : Phase) (v : View (Option Bool)) : Step :=
  match q with
  | .measure =>
    match v none with
    | some true => go .measure .pop (.push true) .stay
    | _ => go .digits .pop .stay .stay
  | .digits =>
    match v (some false), v none with
    | some _, some d => go .digits .pop .pop (.push d)
    | _, _ => if skip then .inl () else go .clear .stay .stay .stay
  | .clear =>
    match v none with
    | some _ => go .clear .pop .stay .stay
    | none => go .eval (.push false) .stay .stay
  | .eval =>
    match v (some true) with
    | none => .inl ()
    | some d => go (.spool d) .stay .stay .pop
  | .spool d =>
    match v none with
    | some true => go (.spool d) .pop (.push true) .stay
    | _ => go (.pour d) .stay .stay .stay
  | .pour d =>
    match v (some false) with
    | some _ => go (.extra d) (.push true) .pop .stay
    | none => go .eval (if d then .push true else .stay) .stay .stay
  | .extra d => go (.pour d) (.push true) .stay .stay

abbrev machine (skip : Bool) : T where
  State := Phase
  Stack := Option Bool
  input := none
  start := .measure
  next := next skip

abbrev E (s : Bool) (q : Phase) (x y z : W) (t : ℕ) (u : W) :=
  Exec (machine s) q (triple x y z) t u

variable {s : Bool} {q : Phase} {x y z u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c : Action)
    (h : next s q (top (triple x y z)) = go q' a b c)
    (e : E s q' (a.apply x) (b.apply y) (c.apply z) t u) :
    E s q x y z (t + 1) u := by
  have hs : advance (triple x y z) (triple a b c) =
      triple (a.apply x) (b.apply y) (c.apply z) := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  apply Exec.step (M := machine s) (q' := q') (c := triple a b c) h
  rw [hs]
  exact e

theorem start (h : E s .measure x [] [] t u) : Runs (machine s) x t u := by
  have hs : initial (machine s) x = triple x [] [] := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  rw [Runs, hs]
  exact h

theorem measure (k l : ℕ) (h : E s .digits x (marks (k + l)) z t u) :
    E s .measure (unary k ++ x) (marks l) z (t + k + 1) u := by
  induction k generalizing l with
  | zero =>
    rw [zero_add] at h
    exact tick .digits .pop .stay .stay rfl h
  | succ k ih =>
    rw [show k + 1 + l = k + (l + 1) by omega] at h
    rw [unary_succ, ← Nat.add_assoc]
    exact tick .measure .pop (.push true) .stay rfl (ih (l+1) h)

theorem skipDigits (k n : ℕ) (x z : W) :
    E true .digits (digits k n ++ x) (marks k) z (k + 1) x := by
  induction k generalizing n z with
  | zero =>
    cases x <;> exact .halt rfl
  | succ k ih =>
    rw [marks, List.replicate_succ, digits, List.cons_append]
    exact tick .digits .pop .pop (.push _) rfl (ih _ _)

theorem clear (x : W) (h : E false .eval (unary 0) [] z t u) :
    E false .clear x [] z (t + x.length + 1) u := by
  induction x with
  | nil => exact tick .eval (.push false) .stay .stay rfl h
  | cons a x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact tick .clear .pop .stay .stay rfl ih

theorem pour (d : Bool) (k l : ℕ)
    (h : E false .eval (unary (2 * k + l + d.toNat)) [] z t u) :
    E false (.pour d) (unary l) (marks k) z (t + 2 * k + 1) u := by
  induction k generalizing l with
  | zero =>
    rw [mul_zero,zero_add] at h
    cases d with
    | false => exact tick .eval .stay .stay .stay rfl h
    | true => exact tick .eval (.push true) .stay .stay rfl h
  | succ k ih =>
    rw [show 2 * (k + 1) + l = 2 * k + (l + 1 + 1) by omega] at h
    rw [marks, List.replicate_succ, show t + 2 * (k + 1) + 1 = t + 2 * k + 1 + 1 + 1 by omega]
    apply tick (.extra d) (.push true) .pop .stay rfl
    exact tick (.pour d) (.push true) .stay .stay rfl (ih _ h)

theorem spool (d : Bool) (k l : ℕ) (h : E false (.pour d) (unary 0) (marks (k + l)) z t u) :
    E false (.spool d) (unary k) (marks l) z (t + k + 1) u := by
  induction k generalizing l with
  | zero =>
    rw [zero_add] at h
    exact tick (.pour d) .stay .stay .stay rfl h
  | succ k ih =>
    rw [show k + 1 + l = k + (l + 1) by omega] at h
    rw [unary_succ, ← Nat.add_assoc]
    exact tick (.spool d) .pop (.push true) .stay rfl (ih _ h)

theorem digit (n : ℕ) (h : E false .eval (unary n) [] z t u) :
    E false .eval (unary (n/2)) [] (decide (n % 2 = 1) :: z)
      (t + 2 * (n/2) + 1 + n/2 + 1 + 1) u := by
  have hd : 2 * (n/2) + 0 + (decide (n % 2 = 1)).toNat = n := by
    by_cases hh : n % 2 = 1 <;> simp [hh] <;> omega
  apply tick (.spool _) .stay .stay .pop rfl
  apply spool _ (n/2) 0
  apply pour _ (n/2) 0
  rwa [hd]

theorem decode (k n : ℕ) (x : W) (hn : n < 2 ^ k) (h : E false .eval (unary n) [] z t u) :
    E false .digits (digits k n ++ x) (marks k) z
      (t + x.length + 2 + k * (3 * n + 4)) u := by
  induction k generalizing z t n with
  | zero =>
    have hn' : n = 0 := by rw [pow_zero] at hn; omega
    subst n
    simp only [zero_mul, Nat.add_zero]
    cases x with
    | nil => exact tick .clear .stay .stay .stay rfl (clear [] h)
    | cons a x => exact tick .clear .stay .stay .stay rfl (clear (a :: x) h)
  | succ k ih =>
    have hh : n/2 < 2 ^ k := by rw [pow_succ] at hn; omega
    have hg := ih _ hh (digit n h)
    have hc := Nat.mul_le_mul_left k (show 3 * (n/2) + 4 ≤ 3 * n + 4 by omega)
    rw [marks, List.replicate_succ, digits, List.cons_append, Nat.succ_mul k]
    exact (tick .digits .pop .pop (.push _) rfl hg).mono (by omega)

theorem skip : PolyRel fun x y => ∃ n : ℕ, x = natural n ++ y := by
  refine ⟨machine true, 1, ?_⟩
  rintro _ y ⟨n,rfl⟩
  rw [natural, List.append_assoc]
  exact (start (measure n.size 0 (skipDigits _ n y []))).mono
    (by simp [unary]; omega)

theorem read : PolyRel fun x y => ∃ n : ℕ, ∃ t : W, x = natural n ++ t ∧
    n ≤ t.length ∧ y = unary n := by
  refine ⟨machine false, 4, ?_⟩
  rintro _ _ ⟨n,x,rfl,hx,rfl⟩
  rw [natural, List.append_assoc]
  have hh := decode (z := []) (t := 1) (u := unary n) n.size n x
    (Nat.lt_size_self _) (.halt rfl)
  refine (start (measure n.size 0 hh)).mono ?_
  simp only [List.length_append, digits_length, unary, List.length_replicate, List.length_cons,
    List.length_nil]
  have h := Nat.mul_le_mul_left n.size (show 3 * n + 4 ≤ 3 * x.length + 4 by omega)
  ring_nf at h ⊢
  omega

end FairPCA.Machine.Uniform.Words.Natural
