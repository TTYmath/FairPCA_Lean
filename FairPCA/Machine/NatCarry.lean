-- Adapted from SmoothedSDPLean, SmoothedSDP/NatCarry.lean.
import FairPCA.Machine.NatBits

/-!
# Carry and borrow on least-significant-first words

The same data path performs addition and truncated subtraction. Missing
input digits are zero. An unresolved borrow on the final step discards
the entire tentative result.
-/

namespace FairPCA.Machine.Uniform.Bits
open Tape Binary
open BitMachine (Action initial top advance View Commands)

namespace Carry
open Words.Repeat (four Ix)

def bit (a b c : Bool) := xor (xor a b) c

def nextBit (sub a b c : Bool) :=
  if sub then decide (a.toNat < b.toNat + c.toNat)
  else decide (2 ≤ a.toNat + b.toNat + c.toNat)

def Valid (sub c : Bool) (x y : ℕ) : Option W → Prop
  | none => sub = true ∧ x < y + c.toNat
  | some z =>
    if sub then val z + y + c.toNat = x
    else val z = x + y + c.toNat

theorem valid_step (s c a b : Bool) {x y : ℕ} {o : Option W}
    (h : Valid s (nextBit s a b c) x y o) :
    Valid s c (a.toNat + 2 * x) (b.toNat + 2 * y) (o.map (bit a b c :: ·)) := by
  cases o <;> cases s <;> cases c <;> cases a <;> cases b <;>
    simp [Valid, nextBit, bit, val] at * <;> omega

def result (z : W) : Option W → W
  | none => []
  | some w => z.reverse ++ w

theorem result_step (a : Bool) (z : W) (o : Option W) :
    result (a :: z) o = result z (o.map (a :: ·)) := by
  cases o <;> simp [result]

theorem result_val {s : Bool} {x y : ℕ} {o : Option W} (h : Valid s false x y o) :
    val (result [] o) = if s then x - y else x + y := by
  cases o <;> cases s <;> simp [Valid, result, val] at * <;> omega

inductive Phase
  | parse | take | flip | run (c : Bool) | finish
  deriving Fintype

abbrev Step := Unit ⊕ (Phase × Commands Ix)

def go (q : Phase) (a b c d : Action) : Step := .inr (q, four a b c d)

def next (s : Bool) (q : Phase) (v : View Ix) : Step :=
  match q with
  | .parse =>
    match v (false,false) with
    | some true => go .take .pop .stay .stay .stay
    | _ => go .flip .pop .stay .stay .stay
  | .take =>
    match v (false,false) with
    | some b => go .parse .pop (.push b) .stay .stay
    | _ => .inl ()
  | .flip =>
    match v (false,true) with
    | some b => go .flip .stay .pop (.push b) .stay
    | none => go (.run false) .stay .stay .stay .stay
  | .run c =>
    let u := v (true,false)
    let w := v (false,false)
    if u = none ∧ w = none then
      if s && c then .inl ()
      else go .finish .stay .stay .stay (if c then .push true else .stay)
    else
      let a := u.getD false
      let b := w.getD false
      go (.run (nextBit s a b c)) .pop .stay .pop (.push (bit a b c))
  | .finish =>
    match v (true,true) with
    | none => .inl ()
    | some b => go .finish (.push b) .stay .stay .pop

abbrev machine (s : Bool) : T where
  State := Phase
  Stack := Ix
  input := (false,false)
  start := .parse
  next := next s

abbrev E (s : Bool) (q : Phase) (x y z r : W) (t : ℕ) (u : W) :=
  Exec (machine s) q (four x y z r) t u

variable {s : Bool} {q : Phase} {x y z r u : W} {t : ℕ}

theorem tick (q' : Phase) (a b c d : Action)
    (h : next s q (top (four x y z r)) = go q' a b c d)
    (e : E s q' (a.apply x) (b.apply y) (c.apply z) (d.apply r) t u) :
    E s q x y z r (t + 1) u := by
  have hs : advance (four x y z r) (four a b c d) =
      four (a.apply x) (b.apply y) (c.apply z) (d.apply r) := by
    funext i
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  apply Exec.step (M := machine s) (q' := q') (c := four a b c d) h
  rw [hs]
  exact e

theorem start (h : E s .parse x [] [] [] t u) : Runs (machine s) x t u := by
  have hs : initial (machine s) x = four x [] [] [] := by
    funext i
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [Runs, hs]
  exact h

theorem finish (x r : W) : E s .finish x [] [] r (r.length + 1) (r.reverse ++ x) := by
  induction r generalizing x with
  | nil => exact .halt rfl
  | cons b r ih =>
    rw [List.length_cons]
    apply tick .finish (.push b) .stay .stay .pop rfl
    simpa [Action.apply] using ih (b :: x)

theorem flip (y z : W) (h : E s (.run false) x [] (y.reverse ++ z) [] t u) :
    E s .flip x y z [] (t + y.length + 1) u := by
  induction y generalizing z with
  | nil => exact tick _ .stay .stay .stay .stay rfl h
  | cons b y ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    apply tick .flip .stay .pop (.push b) .stay rfl
    apply ih (b :: z)
    simpa using h

theorem parse (a x y : W) (h : E s .flip x (a.reverse ++ y) [] [] t u) :
    E s .parse (pair a x) y [] [] (t + 2 * a.length + 1) u := by
  induction a generalizing y with
  | nil => exact tick _ .pop .stay .stay .stay rfl h
  | cons b a ih =>
    rw [List.length_cons, show t + 2 * (a.length + 1) + 1 = (t + 2 * a.length + 1) + 1 + 1 by omega]
    apply tick .take .pop .stay .stay .stay rfl
    apply tick .parse .pop (.push b) .stay .stay rfl
    apply ih (b :: y)
    simpa using h

def Scans (s : Bool) (x y : W) : Prop :=
  ∀ (c : Bool) (z : W), ∃ o, Valid s c (val x) (val y) o ∧
    E s (.run c) y [] x z (2 * (x.length + y.length) + z.length + 3) (result z o)

theorem scans_empty (s : Bool) : Scans s [] [] := by
  intro c z
  cases c with
  | false =>
    refine ⟨some [],by cases s <;> simp [Valid, val],?_⟩
    have hh : E s (.run false) [] [] [] z (z.length + 1 + 1) (z.reverse ++ []) :=
      tick .finish .stay .stay .stay .stay (by cases s <;> rfl) (finish [] z)
    exact hh.mono (by simp)
  | true =>
    cases s with
    | true => exact ⟨none,by simp [Valid, val],.halt rfl⟩
    | false =>
      refine ⟨some [true],by simp [Valid, val],?_⟩
      have hh := finish (s := false) [] (true :: z)
      rw [List.reverse_cons, List.append_nil, List.length_cons] at hh
      simp only [List.length_nil, Nat.zero_add, Nat.mul_zero]
      exact tick .finish .stay .stay .stay (.push true) rfl hh

def front (x : W) := x.head?.getD false

theorem val_front (x : W) : val x = (front x).toNat + 2 * val x.tail := by cases x <;> rfl

theorem scans_step (h : x ≠ [] ∨ y ≠ []) (ih : Scans s x.tail y.tail) : Scans s x y := by
  intro c z
  let a := front x
  let b := front y
  obtain ⟨o,ho,he⟩ := ih (nextBit s a b c) (bit a b c :: z)
  refine ⟨o.map (bit a b c :: ·), ?_, ?_⟩
  · rw [val_front x, val_front y]
    exact valid_step _ _ _ _ ho
  · have hs : next s (.run c) (top (four y [] x z)) =
        go (.run (nextBit s a b c)) .pop .stay .pop (.push (bit a b c)) := by
      cases x <;> cases y <;> first | rfl | simp at h
    rw [← result_step]
    refine (tick _ _ _ _ _ hs he).mono ?_
    simp only [List.length_cons, List.length_tail]
    have hl : 0 < x.length ∨ 0 < y.length := by cases x <;> cases y <;> simp_all
    omega

theorem scans (s : Bool) (x y : W) : Scans s x y := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => exact scans_empty s
    | cons b y ih => exact scans_step (Or.inr (by simp)) ih
  | cons a x ih => exact scans_step (Or.inl (by simp)) (ih y.tail)

def operation (s : Bool) (x y : ℕ) := if s then x - y else x + y

theorem run (s : Bool) (x y : W) :
    ∃ w, Runs (machine s) (pair x y) (10 * ((pair x y).length + 1)) w ∧
      val w = operation s (val x) (val y) := by
  obtain ⟨o,ho,he⟩ := scans s x y false []
  refine ⟨_,?_,result_val ho⟩
  have hf := flip (s := s) (x := y) (t := 2 * (x.length + y.length) + [].length (α := Bool) + 3)
    (u := result [] o) x.reverse [] (by simpa using he)
  rw [List.length_reverse] at hf
  rw [← List.append_nil x.reverse] at hf
  exact (start (parse x y [] hf)).mono (by simp; omega)

end Carry

variable [Closure] {α : Type} {c : Ctx α}

abbrev Bin (c : Ctx α) (a : α → ℕ) := Fast c (fun i => natural (a i))

theorem constant (c : Ctx α) (w : W) : Fast c (fun _ => w) :=
  Fast.apply (Words.const w) (Fast.input _) fun _ => rfl

theorem literal (c : Ctx α) (n : ℕ) : Bin c (fun _ => n) := constant c (natural n)

theorem left {x y : α → W} (h : Fast c (fun i => pair (x i) (y i))) : Fast c x :=
  Fast.apply Words.first h fun i => ⟨x i,y i,rfl,rfl⟩

theorem right {x y : α → W} (h : Fast c (fun i => pair (x i) (y i))) : Fast c y :=
  Fast.apply Words.second h fun i => ⟨x i,y i,rfl,rfl⟩

theorem choose {x y : α → W} {b : α → Bool} (hb : Fast c (fun i => [b i]))
    (hx : Fast c x) (hy : Fast c y) : Fast c (fun i => if b i then x i else y i) :=
  Fast.apply Words.choose (hb.pair (hx.pair hy)) fun i => ⟨b i,x i,y i,rfl,rfl⟩

theorem arithmetic (s : Bool) {a b : α → ℕ} (ha : Bin c a) (hb : Bin c b) :
    Bin c (fun i => Carry.operation s (a i) (b i)) := by
  have hi := (Fast.unary (v := a) extract ha).pair (Fast.unary (v := b) extract hb)
  choose w hw he using (fun i => Carry.run s (raw (a i)) (raw (b i)))
  have hf : Fast c w :=
    hi.thenRun ((Poly.const c 10).mul (hi.length.add (Poly.const c 1))) hw
  apply Fast.apply normalize hf
  intro i
  exact ⟨w i,rfl,by simp [he]⟩

theorem leTest {a b : α → ℕ} (ha : Bin c a) (hb : Bin c b) :
    Fast c (fun i => [decide (a i ≤ b i)]) := by
  have hs : Bin c (fun i => a i - b i) := arithmetic true ha hb
  apply Fast.apply Words.eq (hs.pair (literal _ 0))
  intro i
  have hn (x y : ℕ) : natural x = natural y ↔ x = y :=
    ⟨fun h => (natural_unique (congrArg (· ++ []) h)).1,fun h => congrArg natural h⟩
  exact ⟨natural (a i - b i),natural 0,rfl,by simp [hn,Nat.sub_eq_zero_iff_le]⟩

def input (p : ℕ × ℕ) := pair (natural p.1) (natural p.2)

abbrev ctx := Words.context input

theorem first : Bin ctx Prod.fst :=
  Fast.apply Words.first (Fast.input ctx) fun p => ⟨natural p.1,natural p.2,rfl,rfl⟩

theorem second : Bin ctx Prod.snd :=
  Fast.apply Words.second (Fast.input ctx) fun p => ⟨natural p.1,natural p.2,rfl,rfl⟩

omit [Closure] in
theorem binary {f : ℕ → ℕ → W} (h : Fast ctx (fun p => f p.1 p.2)) :
    binaryRel natural natural f := by
  apply Words.reduce (Words.certify _ _ h)
  rintro _ _ ⟨a,b,rfl,rfl⟩
  exact ⟨(a,b),rfl,rfl⟩

theorem add : binaryRel natural natural (fun x y => natural (x + y)) :=
  binary (arithmetic false first second)

theorem sub : binaryRel natural natural (fun x y => natural (x - y)) :=
  binary (arithmetic true first second)

theorem le : binaryRel natural natural (fun x y => [decide (x ≤ y)]) :=
  binary (leTest first second)

end FairPCA.Machine.Uniform.Bits
