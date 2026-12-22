-- Adapted from SmoothedSDPLean, SmoothedSDP/ReadEntry.lean.
import FairPCA.Machine.ReadNatural

/-!
# Indexed selection in the binary rational stream

The machine unwraps the pair and skips one rational per unary index mark.
It copies the next signed numerator and denominator exactly, including
their size headers. The following suffix is discarded without inspection.
-/

namespace FairPCA.Machine.Uniform
open Tape Binary
open BitMachine (Action advance initial top Commands View)

namespace Words.Entry
open Natural (triple)
open Unary (marks unary_succ)

inductive Phase
  | frame | bit | index | restore | test | sign (save : Bool)
  | size (save first : Bool) | body (save first : Bool) | discard | output
  deriving Fintype

abbrev Step := Unit ⊕ (Phase × Commands (Option Bool))

def go (q : Phase) (a b c : Action) : Step := .inr (q, triple a b c)

def keep (save b : Bool) : Action := if save then .push b else .stay

def finish (save first : Bool) : Phase :=
  if first then .size save false else if save then .discard else .test

def next (q : Phase) (v : View (Option Bool)) : Step :=
  match q with
  | .frame =>
    match v none with
    | some true => go .bit .pop .stay .stay
    | _ => go .index .pop .stay .stay
  | .bit =>
    match v none with
    | some b => go .frame .pop (.push b) .stay
    | _ => .inl ()
  | .index =>
    match v none with
    | some true => go .index .pop .stay (.push true)
    | _ => go .restore .pop .stay .stay
  | .restore =>
    match v (some false) with
    | some b => go .restore (.push b) .pop .stay
    | _ => go .test .stay .stay .stay
  | .test =>
    match v (some true) with
    | none => go (.sign true) .stay .stay .stay
    | _ => go (.sign false) .stay .stay .pop
  | .sign save =>
    match v none with
    | some b => go (.size save true) .pop .stay (keep save b)
    | _ => .inl ()
  | .size save first =>
    match v none with
    | some true => go (.size save first) .pop (.push true) (keep save true)
    | _ => go (.body save first) .pop .stay (keep save false)
  | .body save first =>
    match v (some false), v none with
    | some _, some b => go (.body save first) .pop .pop (keep save b)
    | _, _ => go (finish save first) .stay .stay .stay
  | .discard =>
    match v none with
    | some _ => go .discard .pop .stay .stay
    | none => go .output .stay .stay .stay
  | .output =>
    match v (some true) with
    | some b => go .output (.push b) .stay .pop
    | _ => .inl ()

abbrev machine : T where
  State := Phase
  Stack := Option Bool
  input := none
  start := .frame
  next := next

abbrev E (q : Phase) (x y z : W) (t : ℕ) (u : W) :=
  Exec machine q (triple x y z) t u

variable {q : Phase} {x y z u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c : Action)
    (h : next q (top (triple x y z)) = go q' a b c)
    (e : E q' (a.apply x) (b.apply y) (c.apply z) t u) :
    E q x y z (t + 1) u := by
  have hs : advance (triple x y z) (triple a b c) =
      triple (a.apply x) (b.apply y) (c.apply z) := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  apply Exec.step (M := machine) (q' := q') (c := triple a b c) h
  rw [hs]
  exact e

theorem start (h : E .frame x [] [] t u) : Runs machine x t u := by
  have hs : initial machine x = triple x [] [] := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  rw [Runs, hs]
  exact h

theorem framing (w y : W) (h : E .index x (w.reverse ++ y) z t u) :
    E .frame (pair w x) y z (t + 2 * w.length + 1) u := by
  induction w generalizing y with
  | nil => exact tick .index .pop .stay .stay rfl h
  | cons b w ih =>
    rw [List.length_cons, show t + 2 * (w.length + 1) + 1 =
      (t + 2 * w.length + 1) + 1 + 1 by omega]
    apply tick .bit .pop .stay .stay rfl
    apply tick .frame .pop (.push b) .stay rfl
    apply ih (b :: y)
    simpa using h

theorem index (k l : ℕ) (h : E .restore [] y (marks (k + l)) t u) :
    E .index (unary k) y (marks l) (t + k + 1) u := by
  induction k generalizing l with
  | zero =>
    rw [zero_add] at h
    exact tick .restore .pop .stay .stay rfl h
  | succ k ih =>
    rw [show k + 1 + l = k + (l + 1) by omega] at h
    rw [unary_succ, ← Nat.add_assoc]
    exact tick .index .pop .stay (.push true) rfl (ih (l+1) h)

theorem restore (y x : W) (h : E .test (y.reverse ++ x) [] z t u) :
    E .restore x y z (t + y.length + 1) u := by
  induction y generalizing x with
  | nil => exact tick .test .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick .restore (.push b) .pop .stay rfl
    apply ih (b :: x)
    simpa using h

theorem setup (k : ℕ) (h : E .test x [] (marks k) t u) :
    Runs machine (pair x (unary k)) (t + x.length + 1 + k + 1 + 2 * x.length + 1) u := by
  apply start
  apply framing
  apply index k 0
  rw [List.append_nil, ← List.length_reverse (as := x)]
  apply restore
  simpa using h

theorem output (x z : W) : E .output x [] z (z.length + 1) (z.reverse ++ x) := by
  induction z generalizing x with
  | nil => exact .halt rfl
  | cons b z ih =>
    rw [List.length_cons]
    apply tick .output (.push b) .stay .pop rfl
    simpa [Action.apply] using ih (b :: x)

theorem discard (x z : W) : E .discard x [] z (z.length + 1 + x.length + 1) z.reverse := by
  induction x with
  | nil =>
    apply tick .output .stay .stay .stay rfl
    simpa [Action.apply] using output [] z
  | cons b x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact tick .discard .pop .stay .stay rfl ih

def record (s : Bool) (v z : W) : W := if s then v.reverse ++ z else z

theorem record_cons (s b : Bool) (v z : W) :
    record s (b :: v) z = record s v ((keep s b).apply z) := by
  cases s <;> simp [record, keep, Action.apply]

theorem record_append (s : Bool) (v w z : W) :
    record s (v ++ w) z = record s w (record s v z) := by
  cases s <;> simp [record]

theorem body (s f : Bool) (v x z : W)
    (h : E (finish s f) x [] (record s v z) t u) :
    E (.body s f) (v ++ x) (marks v.length) z (t + v.length + 1) u := by
  induction v generalizing z with
  | nil =>
    simp only [record, List.reverse_nil, List.nil_append, ite_self] at h
    cases x <;> exact tick _ .stay .stay .stay rfl h
  | cons a v ih =>
    rw [record_cons] at h
    rw [List.length_cons, marks, List.replicate_succ, List.cons_append, ← Nat.add_assoc]
    exact tick _ .pop .pop (keep s a) rfl (ih _ h)

theorem size (s f : Bool) (k l : ℕ) (z : W)
    (h : E (.body s f) x (marks (k + l)) (record s (unary k) z) t u) :
    E (.size s f) (unary k ++ x) (marks l) z (t + k + 1) u := by
  induction k generalizing z l with
  | zero =>
    change E _ _ _ (record s (false :: []) z) _ _ at h
    rw [record_cons] at h
    simp only [record, List.reverse_nil, List.nil_append, ite_self, zero_add] at h
    exact tick _ .pop .stay (keep s false) rfl h
  | succ k ih =>
    rw [unary_succ, record_cons, show k + 1 + l = k + (l + 1) by omega] at h
    rw [unary_succ, List.cons_append, ← Nat.add_assoc]
    exact tick _ .pop (.push true) (keep s true) rfl (ih _ _ h)

theorem naturalPart (s f : Bool) (n : ℕ) (x z : W)
    (h : E (finish s f) x [] (record s (natural n) z) t u) :
    E (.size s f) (natural n ++ x) [] z (t + (natural n).length + 1) u := by
  rw [natural, record_append] at h
  have hd := body s f _ x _ h
  rw [digits_length] at hd
  rw [natural_length,natural,List.append_assoc,show t + (2*n.size+1)+1 =
    t + n.size + 1 + n.size + 1 by omega]
  exact size _ _ n.size 0 _ hd

theorem signed (s : Bool) (v : ℚ) (x z : W)
    (h : E (if s then .discard else .test) x [] (record s (rational v) z) t u) :
    E (.sign s) (rational v ++ x) [] z (t + (rational v).length + 2) u := by
  rw [rational, record_cons, record_append] at h
  have hd := naturalPart s false v.den x _ h
  have hn := naturalPart s true v.num.natAbs (natural v.den ++ x) _ hd
  rw [rational, List.length_cons, List.length_append, List.cons_append, List.append_assoc]
  rw [show t + ((natural v.num.natAbs).length + (natural v.den).length + 1) + 2 =
    t + (natural v.den).length + 1 + (natural v.num.natAbs).length + 1 + 1 by omega]
  exact tick _ .pop .stay (keep _ _) rfl hn

theorem take (v : ℚ) (x : W) :
    E .test (rational v ++ x) [] [] (2 * (rational v).length + x.length + 5) (rational v) := by
  have hd : E .discard x [] (record true (rational v) [])
      ((rational v).length + 1 + x.length + 1) (rational v) := by
    simpa [record] using discard x (rational v).reverse
  have hs := signed true v x [] hd
  rw [show 2 * (rational v).length + x.length + 5 =
    (rational v).length + 1 + x.length + 1 + (rational v).length + 2 + 1 by omega]
  exact tick _ .stay .stay .stay rfl hs

theorem skip (vs : List ℚ) (h : E .test x [] [] t u) :
    E .test (vs.flatMap rational ++ x) [] (marks vs.length)
      (t + (vs.flatMap rational).length + 3 * vs.length) u := by
  induction vs with
  | nil => simpa using h
  | cons v vs ih =>
    have hg := signed false v _ (marks vs.length) ih
    rw [List.length_cons, marks, List.replicate_succ, List.flatMap_cons, List.length_append,
      List.append_assoc]
    rw [show t + ((rational v).length + (vs.flatMap rational).length) + 3 * (vs.length+1) =
      t + (vs.flatMap rational).length + 3 * vs.length + (rational v).length + 2 + 1 by omega]
    exact tick _ .stay .stay .pop rfl hg

theorem entry : PolyRel fun x y => ∃ (s : W) (i : ℕ) (q : ℚ),
    x = pair s (unary i) ∧ Layout.At s i (rational q) ∧ y = rational q := by
  refine ⟨machine, 4, ?_⟩
  rintro _ _ ⟨s,i,q,rfl,⟨v,w,⟨vs,rfl,rfl⟩,rfl⟩,rfl⟩
  rw [List.append_assoc]
  refine (setup vs.length (skip vs (take q w))).mono ?_
  rw [pair_length]
  simp only [List.length_append, unary, List.length_replicate, List.length_cons, List.length_nil]
  rw [pow_succ]
  apply le_trans (b := 8 * (2 * ((vs.flatMap rational).length +
    ((rational q).length + w.length)) + 1 + (vs.length + (0 + 1)) + 2)) (by omega)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ _) 3)

end Words.Entry

theorem readOps : ReadOps where
  read := Words.Natural.read
  skip := Words.Natural.skip
  entry := Words.Entry.entry
  add := Words.Unary.add
  mul := Words.Unary.mul

end FairPCA.Machine.Uniform
