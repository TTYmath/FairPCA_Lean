-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformPoly.lean.
import FairPCA.Machine.UniformCode

/-! Polynomial time over variable instances and a supplied size bound.
The size is a parameter for the proof, never an input to the machine. -/
namespace FairPCA.Machine.Uniform
open Tape

structure Ctx (α : Type) where
  input : α → W
  size : α → ℕ
  two : ∀ a, 2 ≤ size a
  bound : ∃ k : ℕ, ∀ a, (input a).length ≤ size a ^ k

def PolyRel (R : W → W → Prop) : Prop :=
  ∃ (T : T) (k : ℕ), ∀ x y, R x y → Runs T x ((x.length + 2)^k) y

variable {α β γ : Type} {c : Ctx α} {d : Ctx β} {e : Ctx γ}

def Poly (c : Ctx α) (f : α → ℕ) : Prop := ∃ k : ℕ, ∀ a, f a ≤ c.size a ^ k

def Fast (c : Ctx α) (f : α → W) : Prop :=
  ∃ (M : T) (k : ℕ), ∀ a, Runs M (c.input a) (c.size a ^ k) (f a)

def Pull (d : Ctx β) (c : Ctx α) (r : β → α) : Prop :=
  Fast d (fun b => c.input (r b)) ∧ ∀ b, c.size (r b) = d.size b

def Ctx.restrict (c : Ctx α) (p : α → Prop) : Ctx (Subtype p) where
  input z := c.input z.val
  size z := c.size z.val
  two z := c.two _
  bound := by obtain ⟨k,hk⟩ := c.bound; exact ⟨k,fun z => hk z.val⟩

abbrev Q (c : Ctx α) (f : α → ℚ) := Fast c fun a => Binary.rational (f a)
abbrev N (c : Ctx α) (n : α → ℕ) := Fast c fun a => Binary.unary (n a)
abbrev Key (c : Ctx α) {ι : α → Type} [∀ a, Code (ι a)] (i : ∀ a, ι a) :=
  Fast c (fun a => word (i a))
abbrev Enum (c : Ctx α) (ι : α → Type) [∀ a, Code (ι a)] :=
  Fast c (fun a => pack ((elems (ι a)).map word))

variable {f g : α → ℕ} {x y : α → W}

theorem Poly.size (c : Ctx α) : Poly c c.size :=
  ⟨1,fun _ => (pow_one _).symm.le⟩

theorem Poly.const (c : Ctx α) (k : ℕ) : Poly c (fun _ => k) :=
  ⟨k,fun a => (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (c.two a) _)⟩

theorem Poly.mono (h : Poly c f) (hl : ∀ a, g a ≤ f a) : Poly c g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun a => (hl a).trans (hk a)⟩

theorem Poly.add (hf : Poly c f) (hg : Poly c g) : Poly c (fun a => f a + g a) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j+1,fun a => ?_⟩
  have h := c.two a
  have h₁ := (hi a).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right i j))
  have h₂ := (hj a).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j i))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ h))

theorem Poly.mul (hf : Poly c f) (hg : Poly c g) : Poly c (fun a => f a * g a) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun a => by rw [pow_add]; exact Nat.mul_le_mul (hi a) (hj a)⟩

theorem Poly.pow (hf : Poly c f) (k : ℕ) : Poly c (fun a => (f a)^k) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i*k,fun a => by rw [pow_mul]; exact Nat.pow_le_pow_left (hi a) _⟩

theorem Fast.of_runs {M : T} (ht : Poly c f) (h : ∀ a, Runs M (c.input a) (f a) (x a)) :
    Fast c x := by
  obtain ⟨k,hk⟩ := ht
  exact ⟨M,k,fun a => (h a).mono (hk a)⟩

theorem Fast.length (hx : Fast c x) : Poly c (fun a => (x a).length) := by
  obtain ⟨M,k,hk⟩ := hx
  exact ((show Poly c _ from c.bound).add ((Poly.size c).pow k)).mono fun a => (hk a).length_le

theorem Fast.congr (h : Fast c x) (he : ∀ a, x a = y a) : Fast c y := (funext he : x = y) ▸ h

/-- The three closure properties are proved by actual machine constructions
in UniformClosure. This class separates their compilation from their use. -/
class Closure : Prop where
  seq : ∀ F G : T, ∃ H : T, ∀ {x y z t u},
    Runs F x t y → Runs G y u z → Runs H x (t+u) z
  fork : ∀ F G : T, ∃ H : T, ∀ {x y z t u},
    Runs F x t y → Runs G x u z → Runs H x (10 * (x.length+t+u+1)) (pair y z)
  batch : ∀ A : T, ∃ H : T, ∀ {xs ys t},
    List.Forall₂ (fun i j => Runs A i t j) xs ys →
      Runs H (pack xs) (20 * ((pack xs).length + (xs.length+1)*(t+1))) (pack ys)

theorem Fast.input (c : Ctx α) : Fast c c.input := by
  let M : T := {
    State := Unit, Stack := Unit, input := (), start := (), next := fun _ _ => .inl () }
  refine ⟨M,0,fun a => ?_⟩
  rw [pow_zero]
  have h : BitMachine.initial M (c.input a) M.input = c.input a := by simp [BitMachine.initial]
  exact h ▸ (Exec.halt (M := M) (v := BitMachine.initial M (c.input a)) (q := M.start)
    (t := 0) rfl)

theorem Pull.restrict (c : Ctx α) (p : α → Prop) :
    Pull (c.restrict p) c Subtype.val := ⟨Fast.input _,fun _ => rfl⟩

variable [Closure]

theorem Fast.thenRun {M : T} (hx : Fast c x) (ht : Poly c f)
    (hr : ∀ a, Runs M (x a) (f a) (y a)) : Fast c y := by
  obtain ⟨F,k,hk⟩ := hx
  obtain ⟨H,hH⟩ := Closure.seq F M
  exact of_runs (((Poly.size c).pow k).add ht) (fun a => hH (hk a) (hr a))

theorem Fast.apply {R : W → W → Prop} (hp : PolyRel R) (hx : Fast c x)
    (hy : ∀ a, R (x a) (y a)) : Fast c y := by
  obtain ⟨M,k,hM⟩ := hp
  exact hx.thenRun ((hx.length.add (Poly.const c 2)).pow k) (fun a => hM _ _ (hy a))

theorem Fast.pair (hx : Fast c x) (hy : Fast c y) : Fast c (fun a => Tape.pair (x a) (y a)) := by
  obtain ⟨M,i,hi⟩ := hx
  obtain ⟨N,j,hj⟩ := hy
  obtain ⟨H,hH⟩ := Closure.fork M N
  have h : Poly c (fun a => (c.input a).length) := c.bound
  exact of_runs ((Poly.const c 10).mul (((h.add ((Poly.size c).pow i)).add
    ((Poly.size c).pow j)).add (Poly.const c 1))) (fun a => hH (hi a) (hj a))

variable {r : β → α} {s : γ → β}
theorem Fast.pull (hx : Fast c x) (hr : Pull d c r) : Fast d (fun b => x (r b)) := by
  obtain ⟨M,k,hM⟩ := hx
  exact hr.1.thenRun ((Poly.size d).pow k) (fun b => by rw [← hr.2 b]; exact hM (r b))

theorem Pull.trans (hr : Pull d c r) (hs : Pull e d s) : Pull e c (fun x => r (s x)) :=
  ⟨hr.1.pull hs,fun x => (hr.2 _).trans (hs.2 x)⟩

theorem Q.pull {u : α → ℚ} (h : Q c u) (hr : Pull d c r) : Q d (fun b => u (r b)) :=
  Fast.pull (r := r) h hr
theorem N.pull {u : α → ℕ} (h : N c u) (hr : Pull d c r) : N d (fun b => u (r b)) :=
  Fast.pull (r := r) h hr
theorem Enum.pull {ι : α → Type} [∀ a, Code (ι a)] (h : Enum c ι) (hr : Pull d c r) :
    Enum d (fun b => ι (r b)) := Fast.pull (r := r) h hr
theorem Key.pull {ι : α → Type} [∀ a, Code (ι a)] {i : ∀ a, ι a} (h : Key c i)
    (hr : Pull d c r) : Key d (fun b => i (r b)) := Fast.pull (r := r) h hr

end FairPCA.Machine.Uniform
