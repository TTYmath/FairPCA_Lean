-- Adapted from SmoothedSDPLean, SmoothedSDP/WordCore.lean.
import FairPCA.Machine.UniformBase
import FairPCA.Machine.TapeCompose

/-!
# Elementary binary operations

The parser reads framed bits into the second stack. The delimiter
determines whether to discard the remaining input, restore the saved
prefix, proceed to the next frame or compare two ordinary words.
-/
namespace FairPCA.Machine.Uniform.Words
open Tape
open BitMachine (Action advance initial top Stacks Commands View)

namespace Core

inductive Mode
  | left | right | cat | compare | flatten
  deriving Fintype

inductive Phase
  | parse (m : Mode)
  | bit (m : Mode)
  | copy | clear (b : Option Bool) | put (b : Bool)
  | head | tail | choose | tag | route (b : Bool)
  | flip | check | done
  deriving Fintype

abbrev Ix := Option Bool

def triple {α : Type} (x y z : α) : Ix → α
  | none => x
  | some false => y
  | some true => z

abbrev Step := Unit ⊕ (Phase × Commands Ix)

def go (q : Phase) (a b c : Action) : Step := .inr (q, triple a b c)

def delimiter : Mode → Phase
  | .left => .clear none
  | .right => .done
  | .cat => .copy
  | .compare => .flip
  | .flatten => .parse .flatten

def next (q : Phase) (v : View Ix) : Step :=
  match q with
  | .parse m =>
    match v none with
    | none => go .copy .stay .stay .stay
    | some false => go (delimiter m) .pop .stay .stay
    | some true => go (.bit m) .pop .stay .stay
  | .bit m =>
    match v none with
    | none => .inl ()
    | some a => go (.parse m) .pop (.push a) .stay
  | .copy =>
    match v (some false) with
    | none => .inl ()
    | some b => go .copy (.push b) .pop .stay
  | .clear b =>
    match v none with
    | some _ => go (.clear b) .pop .stay .stay
    | none => go (b.elim .copy .put) .stay .stay .stay
  | .put b => go .done (.push b) .stay .stay
  | .head =>
    match v none with
    | none => .inl ()
    | some b => go (.clear (some b)) .pop .stay .stay
  | .tail => go .done .pop .stay .stay
  | .choose => go .tag .pop .stay .stay
  | .tag =>
    match v none with
    | none => .inl ()
    | some b => go (.route b) .pop .stay .stay
  | .route b => go (.parse (if b then .left else .right)) .pop .stay .stay
  | .flip =>
    match v (some false) with
    | none => go .check .stay .stay .stay
    | some b => go .flip .stay .pop (.push b)
  | .check =>
    match v none, v (some true) with
    | none, none => go (.put true) .stay .stay .stay
    | some a, some b =>
      if a = b then go .check .pop .stay .pop else go (.clear (some false)) .stay .stay .stay
    | _, _ => go (.clear (some false)) .stay .stay .stay
  | .done => .inl ()

abbrev machine (q : Phase) : T where
  State := Phase
  Stack := Ix
  input := none
  start := q
  next := next

abbrev E (r q : Phase) (x y z : W) (t : ℕ) (u : W) :=
  Exec (machine r) q (triple x y z) t u

variable {r q : Phase} {x y z u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c : Action)
    (h : next q (top (triple x y z)) = go q' a b c)
    (e : E r q' (a.apply x) (b.apply y) (c.apply z) t u) :
    E r q x y z (t + 1) u := by
  have hs : advance (triple x y z) (triple a b c) = triple (a.apply x) (b.apply y) (c.apply z) := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  apply Exec.step (M := machine r) (q' := q') (c := triple a b c) h
  rw [hs]
  exact e

theorem start (h : E q q x [] [] t u) : Runs (machine q) x t u := by
  have hs : initial (machine q) x = triple x [] [] := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  rw [Runs, hs]
  exact h

theorem put (b : Bool) (x y z : W) : E r (.put b) x y z 2 (b :: x) :=
  tick .done (.push b) .stay .stay rfl (.halt rfl)

theorem clear (b : Option Bool) (x : W) (h : E r (b.elim .copy .put) [] y z t u) :
    E r (.clear b) x y z (t + x.length + 1) u := by
  induction x with
  | nil => exact tick _ .stay .stay .stay rfl h
  | cons a x ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    exact tick _ .pop .stay .stay rfl ih

theorem copy (x y z : W) : E r .copy x y z (y.length + 1) (y.reverse ++ x) := by
  induction y generalizing x with
  | nil => exact .halt rfl
  | cons b y ih =>
    rw [List.length_cons]
    apply tick .copy (.push b) .pop .stay rfl
    simpa [Action.apply] using ih (b :: x)

theorem parse (m : Mode) (a x y : W)
    (h : E r (delimiter m) x (a.reverse ++ y) z t u) :
    E r (.parse m) (pair a x) y z (t + 2 * a.length + 1) u := by
  induction a generalizing y with
  | nil => exact tick _ .pop .stay .stay rfl h
  | cons b a ih =>
    rw [List.length_cons, show t + 2 * (a.length + 1) + 1 = (t + 2 * a.length + 1) + 1 + 1 by omega]
    apply tick (.bit m) .pop .stay .stay rfl
    apply tick (.parse m) .pop (.push b) .stay rfl
    apply ih (b :: y)
    simpa using h

theorem flip (y z : W) (h : E r .check x [] (y.reverse ++ z) t u) :
    E r .flip x y z (t + y.length + 1) u := by
  induction y generalizing z with
  | nil => exact tick _ .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick .flip .stay .pop (.push b) rfl
    apply ih (b :: z)
    simpa using h

theorem check (x y : W) :
    E r .check x [] y (x.length + 5) [decide (y = x)] := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil =>
      apply tick (.put true) .stay .stay .stay rfl
      exact (put true [] [] []).mono (by decide)
    | cons a y =>
      apply tick (.clear (some false)) .stay .stay .stay rfl
      exact (clear _ [] (put false [] [] (a :: y))).mono (by decide)
  | cons a x ih =>
    cases y with
    | nil =>
      apply tick (.clear (some false)) .stay .stay .stay rfl
      exact (clear _ (a :: x) (put false [] [] [])).mono (by simp; omega)
    | cons b y =>
      by_cases he : a = b
      · subst b
        rw [List.length_cons, show x.length + 1 + 5 = x.length + 5 + 1 by omega]
        apply tick .check .pop .stay .pop (by simp [next, top, triple])
        simpa [Action.apply] using ih y
      · have hn : b :: y ≠ a :: x := fun h => he (List.cons.inj h).1.symm
        rw [decide_eq_false hn]
        apply tick (.clear (some false)) .stay .stay .stay (by simp [next, top, triple, he])
        exact (clear _ (a :: x) (put false [] [] (b :: y))).mono (by simp; omega)

theorem left (x y : W) : E r (.parse .left) (pair x y) [] []
    (x.length + 1 + y.length + 1 + 2 * x.length + 1) x := by
  apply parse .left
  apply clear none
  simpa using (copy (r := r) [] x.reverse [])

theorem right (x y : W) : E r (.parse .right) (pair x y) [] [] (1 + 2 * x.length + 1) y :=
  parse .right _ _ _ (.halt rfl)

theorem cat (x y : W) : E r (.parse .cat) (pair x y) [] []
    (x.length + 1 + 2 * x.length + 1) (x ++ y) := by
  apply parse .cat
  simpa [delimiter] using (copy (r := r) y x.reverse [])

theorem equal (x y : W) : E r (.parse .compare) (pair x y) [] []
    (y.length + 5 + x.length + 1 + 2 * x.length + 1) [decide (x = y)] := by
  apply parse .compare
  have h := flip (r := r) (x := y) (u := [decide (x = y)]) (t := y.length + 5) x.reverse []
    (by simpa using check (r := r) y x)
  simpa [delimiter] using h

theorem choose (b : Bool) (x y : W) :
    E r .choose (pair [b] (pair x y)) [] [] (3 * x.length + y.length + 6) (if b then x else y) := by
  apply tick .tag .pop .stay .stay rfl
  apply tick (.route b) .pop .stay .stay rfl
  apply tick (.parse (if b then .left else .right)) .pop .stay .stay rfl
  cases b
  · exact (right x y).mono (by omega)
  · exact (left x y).mono (by omega)

theorem flatten (xs : List W) (y : W) :
    E r (.parse .flatten) (pack xs) y [] (2 * (pack xs).length + y.length + 2)
      (y.reverse ++ xs.flatten) := by
  induction xs generalizing y with
  | nil =>
    apply tick .copy .stay .stay .stay rfl
    simpa [Action.apply] using (copy (r := r) [] y [])
  | cons x xs ih =>
    rw [pack_cons]
    have hh := parse (r := r) .flatten x (pack xs) y (ih (x.reverse ++ y))
    rw [List.reverse_append, List.reverse_reverse, List.append_assoc, List.length_append,
      List.length_reverse] at hh
    rw [List.flatten_cons, pair_length]
    exact hh.mono (by omega)

end Core

private theorem linear {R : W → W → Prop} (q : Core.Phase)
    (h : ∀ x y, R x y → Core.E q q x [] [] (10 * (x.length + 1)) y) : PolyRel R := by
  refine ⟨Core.machine q, 5, fun x y hx => (Core.start (h x y hx)).mono ?_⟩
  rw [pow_succ]
  exact Nat.mul_le_mul (le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) _))
    (by omega)

theorem append : binaryRel id id List.append := by
  apply linear (.parse .cat)
  rintro _ _ ⟨x,y,rfl,rfl⟩
  exact (Core.cat x y).mono (by simp; omega)

theorem first : binaryRel id id (fun a _ => a) := by
  apply linear (.parse .left)
  rintro _ w ⟨x,y,rfl,rfl⟩
  exact (Core.left w y).mono (by simp; omega)

theorem second : binaryRel id id (fun _ b => b) := by
  apply linear (.parse .right)
  rintro _ w ⟨x,y,rfl,rfl⟩
  exact (Core.right x w).mono (by simp; omega)

theorem cons : binaryRel (fun b => [b]) id List.cons := by
  apply linear (.parse .cat)
  rintro _ _ ⟨x,y,rfl,rfl⟩
  exact (Core.cat [x] y).mono (by simp; omega)

theorem head : PolyRel fun x y => ∃ b xs, x = b :: xs ∧ y = [b] := by
  apply linear .head
  rintro _ _ ⟨b,xs,rfl,rfl⟩
  have h : Core.E .head .head (b :: xs) [] [] (2 + xs.length + 1 + 1) [b] :=
    Core.tick _ .pop .stay .stay rfl (Core.clear (some b) xs (Core.put b [] [] []))
  exact h.mono (by simp; omega)

theorem tail : PolyRel fun x y => ∃ b xs, x = b :: xs ∧ y = xs := by
  apply linear .tail
  rintro _ w ⟨b,xs,rfl,rfl⟩
  have h : Core.E .tail .tail (b :: w) [] [] 2 w :=
    Core.tick .done .pop .stay .stay rfl (.halt rfl)
  exact h.mono (by omega)

theorem eq : binaryRel id id (fun a b => [decide (a = b)]) := by
  apply linear (.parse .compare)
  rintro _ _ ⟨x,y,rfl,rfl⟩
  exact (Core.equal x y).mono (by simp; omega)

theorem choose : PolyRel fun x y => ∃ (b : Bool) (u v : W),
    x = pair [b] (pair u v) ∧ y = if b then u else v := by
  apply linear .choose
  rintro _ _ ⟨b,u,v,rfl,rfl⟩
  exact (Core.choose b u v).mono (by simp; omega)

theorem single : unaryRel (fun x => pack [x]) id := by
  apply linear (.parse .left)
  rintro _ w ⟨x,rfl,rfl⟩
  exact (Core.left w []).mono (by simp [pack_cons]; omega)

theorem flatten : unaryRel pack List.flatten := by
  apply linear (.parse .flatten)
  rintro _ _ ⟨xs,rfl,rfl⟩
  exact (Core.flatten xs []).mono (by simp; omega)

theorem prepend (b : Bool) : unaryRel id (List.cons b) := by
  apply linear (.put b)
  rintro w _ ⟨x,rfl,rfl⟩
  exact (Core.put b w [] []).mono (by omega)

theorem succ : unaryRel Binary.unary (fun n => Binary.unary (n + 1)) := by
  apply linear (.put true)
  rintro _ _ ⟨n,rfl,rfl⟩
  exact (Core.put true (Binary.unary n) [] []).mono (by omega)

theorem empty : PolyRel fun _ z => z = [] := by
  apply linear (.clear none)
  rintro x _ rfl
  exact (Core.clear (r := .clear none) none x (Core.copy [] [] [])).mono (by simp; omega)

end FairPCA.Machine.Uniform.Words
