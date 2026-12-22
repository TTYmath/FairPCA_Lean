-- Adapted from SmoothedSDPLean, SmoothedSDP/NatBits.lean.
import FairPCA.Machine.WordLibrary
import FairPCA.Machine.NatOps
import FairPCA.Machine.UniformDualLoop

/-!
# Binary words, their values, and canonical length headers

Arithmetic can produce a nonminimal digit string, with zeroes at its
most significant end. The normalization machine removes them and counts
the surviving digits as it reverses them onto the input stack.
-/

namespace FairPCA.Machine.Uniform.Bits
open Tape Binary
open BitMachine (Action Stacks initial advance top View Commands)

def val : W → ℕ
  | [] => 0
  | b :: x => b.toNat + 2 * val x

def low (n : ℕ) : Bool := decide (n % 2 = 1)

theorem split (n : ℕ) : (low n).toNat + 2 * (n / 2) = n := by
  by_cases h : n % 2 = 1 <;> simp [low, h] <;> omega

abbrev raw (n : ℕ) : W := digits n.size n

theorem val_digits (k n : ℕ) (hn : n < 2 ^ k) : val (digits k n) = n := by
  induction k generalizing n with
  | zero => simp [val, digits]; rw [pow_zero] at hn; omega
  | succ k ih =>
    rw [pow_succ] at hn
    rw [digits, val, ih _ (by omega)]
    exact split n

@[simp] theorem val_raw (n : ℕ) : val (raw n) = n := val_digits _ _ (Nat.lt_size_self _)

@[simp] theorem raw_length (n : ℕ) : (raw n).length = n.size := digits_length _ _

theorem size_val (x : W) : (val x).size ≤ x.length := by
  apply Nat.size_le.mpr
  induction x with
  | nil => simp [val]
  | cons b x ih =>
    rw [val, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem digits_val (x : W) : digits x.length (val x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h : (b.toNat + 2 * val x) / 2 = val x := by cases b <;> simp; omega
    rw [List.length_cons, val, digits, h, ih]
    cases b <;> simp

theorem val_pad (x : W) (k : ℕ) : val (x ++ List.replicate k false) = val x := by
  induction x with
  | nil =>
    rw [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, val, val, ih]; rfl
  | cons b x ih => rw [List.cons_append, val, ih, val]

theorem pad (x : W) : raw (val x) ++ List.replicate (x.length - (val x).size) false = x := by
  have hl : (raw (val x) ++ List.replicate (x.length - (val x).size) false).length =
      x.length := by
    rw [List.length_append, List.length_replicate, raw_length, Nat.add_sub_of_le (size_val x)]
  have he := digits_val (raw (val x) ++ List.replicate (x.length - (val x).size) false)
  rw [hl, val_pad, val_raw, digits_val] at he
  exact he.symm

theorem leading (n : ℕ) : (raw n).reverse = [] ∨ ∃ l, (raw n).reverse = true :: l := by
  cases he : (raw n).reverse with
  | nil => exact .inl rfl
  | cons b l =>
    cases b with
    | true => exact .inr ⟨l,rfl⟩
    | false =>
      have ha : raw n = l.reverse ++ [false] := by
        simpa using congrArg List.reverse he
      have hv : val l.reverse = n := by
        rw [← val_pad l.reverse 1]
        change val (l.reverse ++ [false]) = n
        rw [← ha, val_raw]
      have hs := size_val l.reverse
      have hl := congrArg List.length he
      simp only [hv, List.length_reverse, raw_length, List.length_cons] at hs hl
      omega

namespace Header

open Words.Core (triple Ix)

inductive Phase
  | skip | count | clear | scan (rev : Bool) | drop | keep | transfer | delimiter | restore | done
  deriving Fintype

abbrev Step := Unit ⊕ (Phase × Commands Ix)

def go (q : Phase) (a b c : Action) : Step := .inr (q, triple a b c)

def next (q : Phase) (v : View Ix) : Step :=
  match q with
  | .skip =>
    match v none with
    | some true => go .skip .pop .stay .stay
    | _ => go .done .pop .stay .stay
  | .count =>
    match v none with
    | some true => go .count .pop .stay (.push true)
    | _ => go .clear .pop .stay .stay
  | .clear =>
    match v none with
    | some _ => go .clear .pop .stay .stay
    | none => go .delimiter .stay .stay .stay
  | .scan rev =>
    match v none with
    | some b => go (.scan rev) .pop (.push b) .stay
    | none => go (if rev then .transfer else .drop) .stay .stay .stay
  | .transfer =>
    match v (some false) with
    | some b => go .transfer .stay .pop (.push b)
    | none => go .restore .stay .stay .stay
  | .drop =>
    match v (some false) with
    | some false => go .drop .stay .pop .stay
    | _ => go .keep .stay .stay .stay
  | .keep =>
    match v (some false) with
    | some b => go .keep (.push b) .pop (.push true)
    | none => go .delimiter .stay .stay .stay
  | .delimiter => go .restore (.push false) .stay .stay
  | .restore =>
    match v (some true) with
    | some b => go .restore (.push b) .stay .pop
    | none => .inl ()
  | .done => .inl ()

abbrev machine (q : Phase) : T where
  State := Phase
  Stack := Ix
  input := none
  start := q
  next := next

abbrev E (p q : Phase) (x y z : W) (t : ℕ) (u : W) :=
  Exec (machine p) q (triple x y z) t u

variable {p q : Phase} {x y z u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c : Action)
    (h : next q (top (triple x y z)) = go q' a b c)
    (e : E p q' (a.apply x) (b.apply y) (c.apply z) t u) :
    E p q x y z (t + 1) u := by
  have hs : advance (triple x y z) (triple a b c) = triple (a.apply x) (b.apply y) (c.apply z) := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  apply Exec.step (M := machine p) (q' := q') (c := triple a b c) h
  rw [hs]
  exact e

theorem start (h : E p p x [] [] t u) : Runs (machine p) x t u := by
  have hs : initial (machine p) x = triple x [] [] := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  rw [Runs, hs]
  exact h

theorem restore (x z : W) : E p .restore x [] z (z.length + 1) (z.reverse ++ x) := by
  induction z generalizing x with
  | nil => exact .halt rfl
  | cons b z ih =>
    rw [List.length_cons]
    apply tick .restore (.push b) .stay .pop rfl
    simpa [Action.apply] using ih (b :: x)

abbrev marks (n : ℕ) := List.replicate n true

theorem delimiter (x : W) (n : ℕ) :
    E p .delimiter x [] (marks n) (n + 2) (unary n ++ x) := by
  apply tick .restore (.push false) .stay .stay rfl
  simpa [unary, marks, Action.apply] using restore (p := p) (false :: x) (marks n)

theorem clear (x : W) (n : ℕ) : E p .clear x [] (marks n) (n + 2 + x.length + 1) (unary n) := by
  induction x with
  | nil =>
    apply tick .delimiter .stay .stay .stay rfl
    simpa [Action.apply] using delimiter (p := p) [] n
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact tick .clear .pop .stay .stay rfl ih

theorem count (x : W) (n k : ℕ) :
    E p .count (unary n ++ x) [] (marks k)
      (n + k + 2 + x.length + 1 + n + 1) (unary (n + k)) := by
  induction n generalizing k with
  | zero =>
    rw [zero_add]
    exact tick .clear .pop .stay .stay rfl (clear x k)
  | succ n ih =>
    rw [Words.Repeat.unary_next, List.cons_append, show n + 1 + k = n + (k + 1) by omega,
      ← Nat.add_assoc _ n 1, ← Nat.add_assoc]
    exact tick .count .pop .stay (.push true) rfl (ih (k+1))

theorem skip (x : W) (n : ℕ) : E p .skip (unary n ++ x) [] [] (n + 2) x := by
  induction n with
  | zero => exact tick .done .pop .stay .stay rfl (.halt rfl)
  | succ n ih =>
    rw [Words.Repeat.unary_next, List.cons_append, Nat.succ_add]
    exact tick .skip .pop .stay .stay rfl ih

theorem scan (rev : Bool) (x y : W)
    (h : E p (if rev then .transfer else .drop) [] (x.reverse ++ y) [] t u) :
    E p (.scan rev) x y [] (t + x.length + 1) u := by
  induction x generalizing y with
  | nil => exact tick _ .stay .stay .stay rfl h
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick (.scan rev) .pop (.push b) .stay rfl
    apply ih (b :: y)
    simpa using h

theorem transfer (y z : W) (h : E p .restore [] [] (y.reverse ++ z) t u) :
    E p .transfer [] y z (t + y.length + 1) u := by
  induction y generalizing z with
  | nil => exact tick _ .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick .transfer .stay .pop (.push b) rfl
    apply ih (b :: z)
    simpa using h

theorem reverse (x : W) : E p (.scan true) x [] [] (3 * x.length + 3) x.reverse := by
  have ht := transfer (p := p) (t := x.length + 1) (u := x.reverse) x.reverse []
    (by simpa using restore (p := p) [] x)
  have hh := scan (p := p) (t := x.length + 1 + x.length + 1) (u := x.reverse) true x []
    (by simpa using ht)
  exact hh.mono (by omega)

theorem keep (x y : W) (k : ℕ)
    (h : E p .delimiter (y.reverse ++ x) [] (marks (y.length + k)) t u) :
    E p .keep x y (marks k) (t + y.length + 1) u := by
  induction y generalizing x k with
  | nil =>
    simp only [List.length_nil, zero_add] at h
    exact tick .delimiter .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick .keep (.push b) .pop (.push true) rfl
    apply ih (b :: x) (k + 1)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using h

theorem drop (n k : ℕ) (h : E p .keep [] (raw n).reverse [] t u) :
    E p .drop [] (List.replicate k false ++ (raw n).reverse) [] (t + k + 1) u := by
  induction k with
  | zero =>
    rcases leading n with he | ⟨l,he⟩ <;>
      exact tick .keep .stay .stay .stay (by simp [next, top, triple, he]) h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ← Nat.add_assoc]
    exact tick .drop .stay .pop .stay rfl ih

theorem normalize (x : W) :
    E p (.scan false) x [] [] (5 * x.length + 5) (natural (val x)) := by
  let n := val x
  have hs := size_val x
  have h₁ := keep (p := p) (t := n.size + 2) (u := natural n) [] (raw n).reverse 0
    (by simpa [natural, raw] using delimiter (p := p) (raw n) n.size)
  have h₂ := drop n (x.length - n.size) h₁
  have h₃ : x.reverse = List.replicate (x.length - n.size) false ++ (raw n).reverse := by
    simpa using (congrArg List.reverse (pad x)).symm
  rw [← h₃, List.length_reverse, raw_length] at h₂
  have h₄ := scan (p := p) (t := n.size + 2 + n.size + 1 + (x.length - n.size) + 1)
    (u := natural n) false x [] (by simpa using h₂)
  exact h₄.mono (by unfold n; omega)

end Header

theorem linear {I : Type} {a b : I → W} (q : Header.Phase)
    (h : ∀ i, Header.E q q (a i) [] [] (10 * ((a i).length + 1)) (b i)) : unaryRel a b := by
  refine ⟨Header.machine q,5,?_⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  refine (Header.start (h i)).mono ?_
  rw [pow_succ]
  exact Nat.mul_le_mul (le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) _))
    (by omega)

theorem extract : unaryRel natural raw := by
  apply linear .skip
  intro n
  exact (Header.skip (raw n) n.size).mono (by simp; omega)

theorem count : unaryRel natural (fun n => unary n.size) := by
  apply linear .count
  intro n
  exact (Header.count (raw n) n.size 0).mono (by simp; omega)

theorem reverse : unaryRel id List.reverse := by
  apply linear (.scan true)
  intro x
  exact (Header.reverse x).mono (by simp; omega)

theorem normalize : unaryRel id (fun x => natural (val x)) := by
  apply linear (.scan false)
  intro x
  exact (Header.normalize x).mono (by simp; omega)

end FairPCA.Machine.Uniform.Bits
