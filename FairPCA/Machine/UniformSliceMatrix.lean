-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformSliceMatrix.lean.
import FairPCA.Machine.UniformTab
import FairPCA.Machine.UniformSum

/-!
# Uniform assembly of rational matrices

Nested tables encode matrices on the varying finite index sets. The
entrywise criterion permits a common parameter and two chosen indices
in each computation.
-/

namespace FairPCA.Machine.Uniform
open Tape Matrix

variable {α : Type} {c : Ctx α}
  {I J : α → Type} [∀ a, Code (I a)] [∀ a, Code (J a)]

abbrev ReadyMatrix (c : Ctx α) (M : ∀ a, Matrix (J a) (J a) ℚ) :=
  Fast c (fun a => mat (M a))

abbrev ReadyVector (c : Ctx α) (v : ∀ a, I a → ℚ) :=
  Fast c (fun a => table fun i => Binary.rational (v a i))

variable [Basic] [Closure]

omit [Basic] in
theorem ReadyMatrix.pull {M : ∀ a, Matrix (J a) (J a) ℚ} (h : ReadyMatrix c M)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyMatrix d (fun b => M (r b)) := Fast.pull (r := r) h hr

omit [Basic] in
theorem ReadyVector.pull {v : ∀ a, I a → ℚ} (h : ReadyVector c v)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyVector d (fun b => v (r b)) := Fast.pull (r := r) h hr

theorem ReadyVector.get {v : ∀ a, I a → ℚ} (h : ReadyVector c v)
    {i : ∀ a, I a} (hi : Key c i) : Q c (fun a => v a (i a)) :=
  Fast.lookup (f := fun a j => Binary.rational (v a j)) (i := i) h hi

theorem ReadyMatrix.get {M : ∀ a, Matrix (J a) (J a) ℚ} (h : ReadyMatrix c M)
    {i j : ∀ a, J a} (hi : Key c i) (hj : Key c j) : Q c (fun a => M a (i a) (j a)) := by
  change Fast c (fun a => table fun i => table fun j => Binary.rational (M a i j)) at h
  have hrow := Fast.lookup (f := fun a k => table fun l => Binary.rational (M a k l))
    (i := i) h hi
  exact Fast.lookup (f := fun a l => Binary.rational (M a (i a) l)) (i := j) hrow hj

section
variable {n m : α → ℕ} {X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ}

abbrev ReadyFamily (c : Ctx α)
    (X : ∀ a, Fin (m a) → Matrix (Fin (n a)) (Fin (n a)) ℚ) :=
  Fast c (fun a => table fun i => mat (X a i))


omit [Basic] in
theorem ReadyFamily.pull (h : ReadyFamily c X)
    {β : Type} {d : Ctx β} {r : β → α} (hr : Pull d c r) :
    ReadyFamily d (fun z => X (r z)) := Fast.pull (r := r) h hr

theorem ReadyFamily.get (h : ReadyFamily c X) {i : ∀ a, Fin (m a)} (hi : Key c i) :
    ReadyMatrix c (fun a => X a (i a)) :=
  Fast.lookup (f := fun a l => mat (X a l)) (i := i) h hi

end

theorem assembleVector (hi : Enum c I) (v : ∀ a, I a → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r → ∀ i : ∀ b, I (r b),
      Key d i → Q d (fun b => v (r b) (i b))) :
    ReadyVector c v := by
  exact Fast.tabulate hi (fun a i => Binary.rational (v a i)) body

theorem assembleMatrix (hj : Enum c J) (M : ∀ a, Matrix (J a) (J a) ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i j : ∀ b, J (r b), Key d i → Key d j → Q d (fun b => M (r b) (i b) (j b))) :
    ReadyMatrix c M := by
  refine Fast.tabulate hj (fun a i => table fun j => Binary.rational (M a i j)) ?_
  intro β d r hr i hi
  refine assembleVector (hj.pull hr) (fun b j => M (r b) (i b) j) ?_
  intro γ e s hs j hj'
  exact body _ (hr.trans hs) _ _ (hi.pull hs) hj'


theorem Q.select {b : α → Bool} {x y : α → ℚ} (hb : Key c b) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if b a then x a else y a) := by
  apply (Fast.cond (b := b) hb hx hy).congr
  intro a
  dsimp only
  split <;> rfl

theorem Q.chooseEq [∀ a, DecidableEq (I a)] {i j : ∀ a, I a} {x y : α → ℚ}
    (hi : Key c i) (hj : Key c j) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if i a = j a then x a else y a) := by
  apply (Fast.cond (Key.eq hi hj) hx hy).congr
  intro a
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem Q.eye [∀ a, DecidableEq (I a)] {i j : ∀ a, I a} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (1 : Matrix (I a) (I a) ℚ) (i a) (j a)) := by
  simp only [Matrix.one_apply]
  exact chooseEq hi hj (Q.const c 1) (Q.const c 0)

end FairPCA.Machine.Uniform
