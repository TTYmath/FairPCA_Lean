import FairPCA.Machine.Tape
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Deterministic multitape Turing machines

The alphabet consists of a blank and two bits. Each tape extends in both
directions. One transition sees the scanned symbols, writes one symbol
per tape, and moves each head by at most one cell. Halting costs one step.

A stack occupies the segment starting at its head and extending to the
right. A push moves left before writing, while a pop erases and moves
right. Two simultaneous tape transitions suffice for a stack transition.
-/

namespace FairPCA.Machine.Multitape

abbrev Symbol := Option Bool

inductive Move
  | left
  | right
  | stay

/-- Left starts one cell before the head, right starts at the head. -/
structure Cells where
  left : ℕ → Symbol
  right : ℕ → Symbol

private def prepend (b : Symbol) (v : ℕ → Symbol) : ℕ → Symbol
  | 0 => b
  | i + 1 => v i

private def tail (v : ℕ → Symbol) (i : ℕ) := v (i + 1)

def change (s : Cells) (cmd : Symbol × Move) : Cells :=
  match cmd.2 with
  | .left => ⟨tail s.left, prepend (s.left 0) (prepend cmd.1 (tail s.right))⟩
  | .right => ⟨prepend cmd.1 s.left, tail s.right⟩
  | .stay => ⟨s.left, prepend cmd.1 (tail s.right)⟩

abbrev Tapes (ι : Type) := ι → Cells
abbrev View (ι : Type) := ι → Symbol
abbrev Commands (ι : Type) := ι → Symbol × Move

def read {ι : Type} (v : Tapes ι) : View ι := fun i => (v i).right 0

def advance {ι : Type} (v : Tapes ι) (c : Commands ι) : Tapes ι :=
  fun i => change (v i) (c i)

structure Machine (α : Type) where
  State : Type
  Tape : Type
  [finiteState : Fintype State]
  [finiteTape : Fintype Tape]
  [decTape : DecidableEq Tape]
  start : State
  input : Tape
  next : State → View Tape → α ⊕ (State × Commands Tape)

attribute [instance] Machine.finiteState Machine.finiteTape Machine.decTape

/-- A finite word beginning at the head, with blank cells everywhere else. -/
def cells (x : List Bool) : Cells := ⟨fun _ => none, fun i => x[i]?⟩

variable {α : Type} {M : Machine α} {x y z : List Bool} {t u : ℕ} {a b : α}

def initial (M : Machine α) (x : List Bool) : Tapes M.Tape :=
  fun i => cells (if i = M.input then x else [])

/-- An execution with an upper bound on time and with all final tapes recorded. -/
inductive Exec (M : Machine α) : M.State → Tapes M.Tape → ℕ → α → Tapes M.Tape → Prop
  | halt {q v t a} (h : M.next q (read v) = .inl a) : Exec M q v (t + 1) a v
  | step {q v t a w q' c} (h : M.next q (read v) = .inr (q', c))
      (e : Exec M q' (advance v c) t a w) : Exec M q v (t + 1) a w

theorem Exec.mono {q v w} (h : Exec M q v t a w) (htu : t ≤ u) : Exec M q v u a w := by
  induction h generalizing u with
  | halt h =>
    cases u with
    | zero => omega
    | succ _ => exact .halt h
  | step h _ ih =>
    cases u with
    | zero => omega
    | succ _ => exact .step h (ih (by omega))

theorem Exec.unique {q v w w'} (h : Exec M q v t a w) (g : Exec M q v u b w') :
    a = b ∧ w = w' := by
  induction h generalizing u with
  | halt h =>
    cases g with
    | halt g => exact ⟨Sum.inl.inj (h.symm.trans g), rfl⟩
    | step g _ => cases h.symm.trans g
  | step h _ ih =>
    cases g with
    | halt g => cases h.symm.trans g
    | step g e =>
      cases Sum.inr.inj (h.symm.trans g)
      exact ih e

def Runs (M : Machine α) (x : List Bool) (t : ℕ) (a : α) : Prop :=
  ∃ w, Exec M M.start (initial M x) t a w

/-- The output is on the designated input tape, starting at its final head. -/
def Writes (M : Machine Unit) (x : List Bool) (t : ℕ) (y : List Bool) : Prop :=
  ∃ w, Exec M M.start (initial M x) t () w ∧ w M.input = cells y

theorem Runs.mono (h : Runs M x t a) (htu : t ≤ u) : Runs M x u a := by
  obtain ⟨w,h⟩ := h
  exact ⟨w,h.mono htu⟩

theorem Runs.unique (h : Runs M x t a) (g : Runs M x u b) : a = b := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact (h.unique g).1

theorem Writes.mono {M : Machine Unit} (h : Writes M x t y) (htu : t ≤ u) : Writes M x u y := by
  obtain ⟨w,h,hw⟩ := h
  exact ⟨w,h.mono htu,hw⟩

theorem Writes.unique {M : Machine Unit} (h : Writes M x t y) (g : Writes M x u z) : y = z := by
  obtain ⟨w,h,hw⟩ := h
  obtain ⟨w',g,hw'⟩ := g
  have eq := hw.symm.trans ((congrFun (h.unique g).2 M.input).trans hw')
  exact List.ext_getElem? (fun i => congrFun (congrArg Cells.right eq) i)

section Compiler

private def first (a : BitMachine.Action) (b : Symbol) : Symbol × Move :=
  match a with
  | .stay => (b, .stay)
  | .pop => (none, if b.isSome then .right else .stay)
  | .push _ => (b, .left)

private def pending : BitMachine.Action → Symbol
  | .push b => some b
  | _ => none

private def second (p b : Symbol) : Symbol × Move :=
  (p.or b, .stay)

/-- Each intermediate state stores only the next control state and a
possible pending bit for each tape. -/
def compile (S : BitMachine.Machine α) : Machine α where
  State := S.State ⊕ (S.State × View S.Stack)
  Tape := S.Stack
  input := S.input
  start := .inl S.start
  next := fun q v =>
    match q with
    | .inl r =>
      match S.next r v with
      | .inl a => .inl a
      | .inr (r', c) =>
        .inr (.inr (r', fun i => pending (c i)), fun i => first (c i) (v i))
    | .inr (r', p) => .inr (.inl r', fun i => second (p i) (v i))

private def render {ι : Type} (v : BitMachine.Stacks ι) : Tapes ι := fun i => cells (v i)

private theorem read_render {ι : Type} (v : BitMachine.Stacks ι) :
    read (render v) = BitMachine.top v := by
  funext i
  change (v i)[0]? = (v i).head?
  cases v i <;> rfl

private theorem prepend_tail (f : ℕ → Symbol) : prepend (f 0) (tail f) = f := by
  funext i
  cases i <;> rfl

private theorem restore (s : Cells) : change s (s.right 0, .stay) = s := by
  simp only [change, prepend_tail]

private theorem restore_word (s : List Bool) :
    prepend s.head? (tail (cells s).right) = (cells s).right := by
  have he : s.head? = (cells s).right 0 := by cases s <;> rfl
  rw [he, prepend_tail]

private theorem two_moves (s : List Bool) (a : BitMachine.Action) :
    let v := change (cells s) (first a s.head?)
    change v (second (pending a) (v.right 0)) = cells (a.apply s) := by
  cases a with
  | stay =>
    dsimp only [pending, second, Option.or]
    rw [restore]
    simp only [first, change, restore_word, BitMachine.Action.apply]
  | pop =>
    dsimp only [pending, second, Option.or]
    rw [restore]
    cases s with
    | nil => exact restore (cells [])
    | cons b s =>
      change Cells.mk (prepend none fun _ => none) (tail (cells (b :: s)).right) = cells s
      have h : prepend none (fun _ => none) = fun _ => none := prepend_tail (fun _ => none)
      rw [h]
      rfl
  | push b =>
    dsimp only [pending, second, Option.or, first, change, BitMachine.Action.apply]
    have h : tail (prepend ((cells s).left 0) (prepend s.head? (tail (cells s).right))) =
        (cells s).right :=
      restore_word s
    rw [h]
    congr 1
    funext i
    cases i <;> rfl

variable {S : BitMachine.Machine α} {q q' : S.State} {v : BitMachine.Stacks S.Stack}
  {w : Tapes S.Stack} {c : BitMachine.Commands S.Stack}

private theorem sim_halt (h : S.next q (BitMachine.top v) = .inl a) (t : ℕ) :
    Exec (compile S) (.inl q) (render v) (2 * (t + 1)) a (render v) := by
  rw [Nat.mul_succ]
  apply Exec.halt
  simp only [compile, read_render, h]

private theorem sim_step (h : S.next q (BitMachine.top v) = .inr (q', c))
    (e : Exec (compile S) (.inl q') (render (BitMachine.advance v c)) t a w) :
    Exec (compile S) (.inl q) (render v) (t + 1 + 1) a w := by
  let p : View S.Stack := fun i => pending (c i)
  let f : Commands S.Stack := fun i => first (c i) ((v i).head?)
  let mid := advance (render v) f
  let g : Commands S.Stack := fun i => second (p i) (read mid i)
  have he : advance mid g = render (BitMachine.advance v c) := by
    funext i
    exact two_moves (v i) (c i)
  refine Exec.step (q' := .inr (q',p)) (c := f) ?_ ?_
  · simp only [compile, read_render, h]
    rfl
  refine Exec.step (q' := .inl q') (c := g) rfl ?_
  exact Eq.mp (congrArg (fun vv : Tapes S.Stack => Exec (compile S) (.inl q') vv t a w)
    he.symm) e

private theorem simulate_exec (h : BitMachine.Exec S q v t a) :
    ∃ w, Exec (compile S) (.inl q) (render v) (2 * t) a w := by
  induction h with
  | halt h => exact ⟨_, sim_halt h _⟩
  | step h _ ih =>
    obtain ⟨w,e⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨w, sim_step h e⟩

private theorem simulate_word_exec {S : Tape.T} {q : S.State} {v : BitMachine.Stacks S.Stack}
    (h : Tape.Exec S q v t y) :
    ∃ w, Exec (compile S) (.inl q) (render v) (2 * t) () w ∧ w S.input = cells y := by
  induction h with
  | halt h => exact ⟨_, sim_halt h _, rfl⟩
  | step h _ ih =>
    obtain ⟨w,e,hw⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨w, sim_step h e, hw⟩

/-- The simulator computes the same answer with at most two transitions
per transition of the binary stack machine. -/
theorem simulate {M : BitMachine.Machine α} (h : BitMachine.Runs M x t a) :
    Runs (compile M) x (2 * t) a :=
  simulate_exec h

/-- The same compilation preserves the entire designated output word. -/
theorem simulate_word {M : Tape.T} (h : Tape.Runs M x t y) :
    Writes (compile M) x (2 * t) y :=
  simulate_word_exec h

end Compiler
end FairPCA.Machine.Multitape
