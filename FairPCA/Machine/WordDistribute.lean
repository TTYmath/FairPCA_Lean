-- Adapted from SmoothedSDPLean, SmoothedSDP/WordDistribute.lean.
import FairPCA.Machine.WordCore

/-!
# Prefix distribution and enumeration of unary indices

The machine keeps a word on a separate stack and emits its tagged bits
before each list item. Reversing the auxiliary stack restores the word
for the next item. The enumeration mode adds one true bit after each use.
-/

namespace FairPCA.Machine.Uniform.Words
open Tape
open BitMachine (Action advance initial top Commands View)
open Fan (marks pair_marks)

namespace Repeat

inductive Return
  | loop | relay | grow
  deriving Fintype

inductive Phase
  | load | bit | turn (r : Return)
  | loop | emit (r : Return) | write (r : Return) (b : Bool)
  | relay | payload | finish | init | range | grow
  deriving Fintype

abbrev Ix := Bool × Bool

def four {α : Type} (a b c d : α) : Ix → α
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

abbrev Step := Unit ⊕ (Phase × Commands Ix)
def go (q : Phase) (a b c d : Action) : Step := .inr (q, four a b c d)

def after : Return → Phase
  | .loop => .loop
  | .relay => .relay
  | .grow => .grow

def next (q : Phase) (v : View Ix) : Step :=
  match q with
  | .load =>
    match v (false,false) with
    | some true => go .bit .pop .stay (.push true) .stay
    | some false => go (.turn .loop) .pop .stay (.push false) .stay
    | none => .inl ()
  | .bit =>
    match v (false,false) with
    | some b => go .load .pop .stay (.push b) .stay
    | none => .inl ()
  | .turn r =>
    match v (true,false) with
    | some b => go (.turn r) .stay (.push b) .pop .stay
    | none => go (after r) .stay .stay .stay .stay
  | .loop =>
    match v (false,false) with
    | some _ => go (.emit .relay) .stay .stay .stay .stay
    | none => go .finish .stay .stay .stay .stay
  | .emit r =>
    match v (false,true) with
    | some b => go (.write r b) .stay .pop (.push b) (.push true)
    | none => go (.turn r) .stay .stay .stay .stay
  | .write r b => go (.emit r) .stay .stay .stay (.push b)
  | .relay =>
    match v (false,false) with
    | some true => go .payload .pop .stay .stay (.push true)
    | some false => go .loop .pop .stay .stay (.push false)
    | none => .inl ()
  | .payload =>
    match v (false,false) with
    | some b => go .relay .pop .stay .stay (.push b)
    | none => .inl ()
  | .finish =>
    match v (true,true) with
    | some b => go .finish (.push b) .stay .stay .pop
    | none => .inl ()
  | .init => go .range .stay (.push false) .stay .stay
  | .range =>
    match v (false,false) with
    | some true => go (.emit .grow) .pop .stay .stay .stay
    | some false => go .finish .pop .stay .stay .stay
    | none => .inl ()
  | .grow => go .range .stay (.push true) .stay (.push false)

abbrev machine (q : Phase) : T where
  State := Phase
  Stack := Ix
  input := (false,false)
  start := q
  next := next

abbrev E (p q : Phase) (x y z r : W) (t : ℕ) (u : W) :=
  Exec (machine p) q (four x y z r) t u

variable {p q : Phase} {x y z r u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c d : Action)
    (h : next q (top (four x y z r)) = go q' a b c d)
    (e : E p q' (a.apply x) (b.apply y) (c.apply z) (d.apply r) t u) :
    E p q x y z r (t + 1) u := by
  have hs : advance (four x y z r) (four a b c d) =
      four (a.apply x) (b.apply y) (c.apply z) (d.apply r) := by
    funext i
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  apply Exec.step (M := machine p) (q' := q') (c := four a b c d) h
  rw [hs]
  exact e

theorem start (h : E q q x [] [] [] t u) : Runs (machine q) x t u := by
  have hs : initial (machine q) x = four x [] [] [] := by
    funext i
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [Runs, hs]
  exact h

theorem finish (x r y : W) : E p .finish x y [] r (r.length + 1) (r.reverse ++ x) := by
  induction r generalizing x with
  | nil => exact .halt rfl
  | cons b r ih =>
    rw [List.length_cons]
    apply tick .finish (.push b) .stay .stay .pop rfl
    simpa [Action.apply] using ih (b :: x)

theorem turn (m : Return) (y z : W) (h : E p (after m) x (z.reverse ++ y) [] r t u) :
    E p (.turn m) x y z r (t + z.length + 1) u := by
  induction z generalizing y with
  | nil => exact tick _ .stay .stay .stay .stay rfl h
  | cons b z ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick (.turn m) .stay (.push b) .pop .stay rfl
    apply ih (b :: y)
    simpa using h

theorem emit (m : Return) (y z r : W)
    (h : E p (.turn m) x [] (y.reverse ++ z) ((marks y).reverse ++ r) t u) :
    E p (.emit m) x y z r (t + 2 * y.length + 1) u := by
  induction y generalizing z r with
  | nil => exact tick _ .stay .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, show t + 2 * (y.length + 1) + 1 = (t + 2 * y.length + 1) + 1 + 1 by omega]
    apply tick (.write m b) .stay .pop (.push b) (.push true) rfl
    apply tick (.emit m) .stay .stay .stay (.push b) rfl
    apply ih (b :: z) (b :: true :: r)
    simpa [marks] using h

theorem repeatWord (m : Return) (y r : W) (h : E p (after m) x y [] ((marks y).reverse ++ r) t u) :
    E p (.emit m) x y [] r (t + y.length + 1 + 2 * y.length + 1) u := by
  have ht := turn (p := p) (x := x) (r := (marks y).reverse ++ r) (t := t) (u := u)
    m [] y.reverse (by simpa using h)
  rw [List.length_reverse] at ht
  apply emit
  simpa using ht

theorem load (x w z : W)
    (h : E p (.turn .loop) x [] ((frame w).reverse ++ z) [] t u) :
    E p .load (pair w x) [] z [] (t + 2 * w.length + 1) u := by
  induction w generalizing z with
  | nil => exact tick _ .pop .stay (.push false) .stay rfl h
  | cons b w ih =>
    rw [List.length_cons, show t + 2 * (w.length + 1) + 1 = (t + 2 * w.length + 1) + 1 + 1 by omega]
    apply tick .bit .pop .stay (.push true) .stay rfl
    apply tick .load .pop .stay (.push b) .stay rfl
    apply ih (b :: true :: z)
    simpa [frame] using h

theorem relay (x a r : W) (h : E p .loop x y [] ((frame a).reverse ++ r) t u) :
    E p .relay (pair a x) y [] r (t + 2 * a.length + 1) u := by
  induction a generalizing r with
  | nil => exact tick _ .pop .stay .stay (.push false) rfl h
  | cons b a ih =>
    rw [List.length_cons, show t + 2 * (a.length + 1) + 1 = (t + 2 * a.length + 1) + 1 + 1 by omega]
    apply tick .payload .pop .stay .stay (.push true) rfl
    apply tick .relay .pop .stay .stay (.push b) rfl
    apply ih (b :: true :: r)
    simpa [frame] using h

theorem frame_append (a b : W) : frame (a ++ b) = marks a ++ frame b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    change true :: c :: frame (a ++ b) = true :: c :: (marks a ++ frame b)
    rw [ih]

theorem loop (y : W) (xs : List W) (r : W) :
    E p .loop (pack xs) y [] r (r.length + (pack xs).length * (10 * (y.length + 1)) + 2)
      (r.reverse ++ pack (xs.map (fun x => y ++ x))) := by
  induction xs generalizing r with
  | nil =>
    simp only [pack_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact tick .finish .stay .stay .stay .stay rfl (finish [] r y)
  | cons a xs ih =>
    have hn := ih ((frame (y ++ a)).reverse ++ r)
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc, List.length_append,
      List.length_reverse, frame_length, List.length_append, frame_append, List.reverse_append,
      List.append_assoc] at hn
    have hc := relay (pack xs) a ((marks y).reverse ++ r) hn
    have he := repeatWord .relay y r hc
    have hx : next .loop (top (four (pack (a :: xs)) y [] r)) =
        go (.emit .relay) .stay .stay .stay .stay := by cases a <;> rfl
    have hs := tick _ _ _ _ _ hx he
    rw [List.map_cons, pack_cons (y ++ a), pair, frame_append]
    refine hs.mono ?_
    rw [pack_cons, pair_length]
    nlinarith

def indices (n k : ℕ) :=
  (List.finRange n).map fun i => Binary.unary (k + i.val)

theorem indices_succ (n k : ℕ) :
    indices (n + 1) k = Binary.unary k :: indices n (k + 1) := by
  simp only [indices, List.finRange_succ, List.map_cons, List.map_map, Fin.val_zero, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc, Nat.add_comm 1]

theorem unary_next (n : ℕ) : Binary.unary (n + 1) = true :: Binary.unary n := by
  simp [Binary.unary, List.replicate_succ]

theorem rangeLoop (n k : ℕ) (r : W) :
    E p .range (Binary.unary n) (Binary.unary k) [] r
      (r.length + n * (10 * (n + k + 2)) + 2) (r.reverse ++ pack (indices n k)) := by
  induction n generalizing k r with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact tick .finish .pop .stay .stay .stay rfl (finish [] r (Binary.unary k))
  | succ n ih =>
    have hh := ih (k + 1) ((frame (Binary.unary k)).reverse ++ r)
    have hm : frame (Binary.unary k) = marks (Binary.unary k) ++ [false] := by
      simpa [frame] using frame_append (Binary.unary k) []
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc,
      List.length_append, List.length_reverse, frame_length, unary_next k] at hh
    let b := 2 * (Binary.unary k).length + 1 + r.length + n * (10 * (n + (k + 1) + 2)) + 2
    have hg : E p .grow (Binary.unary n) (Binary.unary k) [] ((marks (Binary.unary k)).reverse ++ r)
        (b + 1) (r.reverse ++ pair (Binary.unary k) (pack (indices n (k + 1)))) := by
      apply tick .range .stay (.push true) .stay (.push false) rfl
      simpa [pair, hm, Action.apply, b] using hh
    have he := repeatWord .grow (Binary.unary k) r hg
    rw [indices_succ, pack_cons, unary_next n]
    refine (tick (.emit .grow) .pop .stay .stay .stay (x := true :: Binary.unary n)
      (y := Binary.unary k) (z := []) (r := r) rfl he).mono ?_
    simp [b, Binary.unary]
    nlinarith

private theorem square_time (L : ℕ) : 32 * (L + 2) ^ 2 ≤ (L + 2) ^ 7 := by
  rw [show 7 = 5 + 2 by decide, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ L + 2) 5)

theorem runDistribute (w : W) (xs : List W) : Runs (machine .load) (pair w (pack xs))
    (((pair w (pack xs)).length + 2) ^ 7) (pack (xs.map (pair w))) := by
  let b := (pack xs).length * (10 * ((frame w).length + 1)) + 2
  have hh := loop (p := .load) (frame w) xs []
  simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] at hh
  have ht := turn (p := .load) (x := pack xs) (r := []) (t := b)
    (u := pack (xs.map (pair w))) .loop [] (frame w).reverse (by
      rw [List.append_nil, List.reverse_reverse]; exact hh)
  have hl := load (p := .load) (t := b + (frame w).reverse.length + 1)
    (u := pack (xs.map (pair w))) (pack xs) w [] (by simpa using ht)
  refine (start hl).mono (le_trans ?_ (square_time _))
  simp only [b, pair_length, frame_length, List.length_reverse]
  nlinarith

theorem runRange (n : ℕ) : Runs (machine .init) (Binary.unary n)
    (((Binary.unary n).length + 2) ^ 7) (pack ((elems (Fin n)).map word)) := by
  have he : indices n 0 = (elems (Fin n)).map word := by
    change indices n 0 = (List.finRange n).map (fun i => Binary.unary i.val)
    simp [indices]
  have hh := rangeLoop (p := .init) n 0 []
  rw [he, List.reverse_nil, List.nil_append] at hh
  have h : E .init .init (Binary.unary n) [] [] [] ([].length (α := Bool) +
      n * (10 * (n + 0 + 2)) + 2 + 1) (pack ((elems (Fin n)).map word)) :=
    tick .range .stay (.push false) .stay .stay rfl hh
  refine (start h).mono (le_trans ?_ (square_time _))
  simp [Binary.unary]
  nlinarith

end Repeat

theorem distribute : binaryRel id pack (fun u xs => pack (xs.map (pair u))) := by
  refine ⟨Repeat.machine .load, 7, ?_⟩
  rintro _ _ ⟨w,xs,rfl,rfl⟩
  exact Repeat.runDistribute w xs

theorem range : unaryRel Binary.unary (fun n => pack ((elems (Fin n)).map word)) := by
  refine ⟨Repeat.machine .init, 7, ?_⟩
  rintro _ _ ⟨n,rfl,rfl⟩
  exact Repeat.runRange n

end FairPCA.Machine.Uniform.Words
