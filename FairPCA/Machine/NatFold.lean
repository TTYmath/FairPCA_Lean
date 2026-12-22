-- Adapted from SmoothedSDPLean, SmoothedSDP/NatFold.lean.
import FairPCA.Machine.NatCarry

/-!
# Iteration over the bits of a natural number

The loop count is the binary length of the first operand. At each step
the accumulator represents the high bits already consumed. A linear bound
on the length of this representation suffices for polynomial running time.
-/
namespace FairPCA.Machine.Uniform.Bits
open Tape Binary

theorem digits_last (x k : ℕ) :
    digits (k + 1) x = digits k x ++ [low (x / 2 ^ k)] := by
  induction k generalizing x with
  | zero => simp [digits, low]
  | succ k ih =>
    rw [digits, ih, digits, Nat.div_div_eq_div_mul, pow_succ']
    rfl

def high (x i : ℕ) := x / 2 ^ (x.size - i)
def pending (x i : ℕ) := (digits (x.size - i) x).reverse

@[simp] theorem high_start (x : ℕ) : high x 0 = 0 :=
  Nat.div_eq_of_lt (Nat.lt_size_self x)

@[simp] theorem high_end (x : ℕ) : high x x.size = x := by simp [high]

theorem pending_start (x : ℕ) : pending x 0 = (raw x).reverse := rfl

theorem pending_end (x : ℕ) : pending x x.size = [] := by simp [pending, digits]

theorem advance_bits {x i : ℕ} (hi : i < x.size) :
    pending x i = low (high x (i+1)) :: pending x (i+1) ∧
    high x (i+1) = (low (high x (i+1))).toNat + 2 * high x i := by
  have he : x.size - i = x.size - (i+1) + 1 := by omega
  constructor
  · unfold pending high
    rw [he, digits_last, List.reverse_append]
    rfl
  · have hh : high x (i+1) / 2 = high x i := by
      unfold high
      rw [Nat.div_div_eq_div_mul, he, pow_succ]
    rw [← hh]
    exact (split _).symm

structure Cursor where
  b : Bool
  w : W
  x : ℕ
  y : ℕ

abbrev Acc := ℕ → ℕ → W

def bundle (w : W) (y : ℕ) (v : W) := pair w (pair (natural y) v)

def source (f : Acc) (p : Cursor) := bundle (p.b :: p.w) p.y (f p.x p.y)
def target (f : Acc) (p : Cursor) := bundle p.w p.y (f (p.b.toNat + 2 * p.x) p.y)

def state (f : Acc) (x y i : ℕ) := bundle (pending x i) y (f (high x i) y)

theorem state_length {f : Acc} (hb : ∀ x y, (f x y).length ≤ 10 * (x.size + y.size + 1))
    (x y i : ℕ) : (state f x y i).length + 2 ≤ 20 * ctx.size (x,y) := by
  have hh := Nat.size_le_size (Nat.div_le_self x (2 ^ (x.size - i)))
  change (high x i).size ≤ x.size at hh
  have ht := hb (high x i) y
  have hp : (pending x i).length = x.size - i := by simp [pending]
  change (state f x y i).length + 2 ≤ 20 * ((input (x,y)).length + 2)
  simp only [input,state,bundle,pair_length,natural_length,hp]
  omega

variable [Closure]

theorem cursor_input (f : Acc) :
    Fast (Words.context (source f)) (fun p => [p.b]) ∧
    Fast (Words.context (source f)) (fun p => p.w) ∧
    Bin (Words.context (source f)) Cursor.y ∧
    Fast (Words.context (source f)) (fun p => f p.x p.y) := by
  have h : Fast (Words.context (source f)) (fun p => pair (p.b :: p.w)
      (pair (natural p.y) (f p.x p.y))) := Fast.input _
  exact ⟨Fast.apply Words.head (left h) (fun p => ⟨p.b,p.w,rfl,rfl⟩),
    Fast.apply Words.tail (left h) (fun p => ⟨p.b,p.w,rfl,rfl⟩),left (right h),right (right h)⟩

theorem iterate (f : Acc) (z : W) (hz : ∀ y, f 0 y = z)
    (hb : ∀ x y, (f x y).length ≤ 10 * (x.size + y.size + 1))
    (hs : Fast (Words.context (source f)) (target f)) :
    Fast ctx (fun p => f p.1 p.2) := by
  obtain ⟨M,k,hM⟩ := hs
  let cost (p : ℕ × ℕ) := (20 * ctx.size p) ^ k
  have hcost : Poly ctx cost := ((Poly.const ctx 20).mul (Poly.size ctx)).pow k
  have ht (p : ℕ × ℕ) (i : ℕ) (hi : i < p.1.size) :
      Runs M (state f p.1 p.2 i) (cost p) (state f p.1 p.2 (i+1)) := by
    let a := Cursor.mk (low (high p.1 (i+1))) (pending p.1 (i+1)) (high p.1 i) p.2
    obtain ⟨he,ha⟩ := advance_bits hi
    have hin : source f a = state f p.1 p.2 i := by rw [state, he]; rfl
    have hout : target f a = state f p.1 p.2 (i+1) := by
      rw [state, ha]; rfl
    have hm : Runs M (source f a) (((source f a).length + 2) ^ k) (target f a) := hM a
    rw [hin,hout] at hm
    exact hm.mono (Nat.pow_le_pow_left (state_length hb _ _ _) _)
  have hn : Fast ctx (fun p => unary p.1.size) := Fast.unary (v := Prod.fst) count first
  have hraw := Fast.unary (v := Prod.fst) extract first
  have hr := Fast.unary (v := fun p : ℕ × ℕ => raw p.1) reverse hraw
  have hi : Fast ctx (fun p => state f p.1 p.2 0) := by
    simp only [state, pending_start, high_start, hz]
    exact hr.pair (second.pair (constant ctx z))
  have hp : Poly ctx (fun p => p.1.size) := hn.length.mono fun p => by simp [unary]
  have htime := ((((hp.mul (((Poly.const ctx 2).mul hcost).add (Poly.const ctx 2))).add
    (Poly.const ctx 1)).add ((Poly.const ctx 2).mul hp)).add (Poly.const ctx 3))
  have hfinal : Fast ctx (fun p => state f p.1 p.2 p.1.size) :=
    (hn.pair hi).thenRun htime (fun p => loop_runs (state f p.1 p.2) p.1.size (cost p) (ht p))
  simp only [state,bundle,pending_end,high_end] at hfinal
  exact right (right hfinal)

variable {α : Type} {c : Ctx α} {a b : α → ℕ}

theorem plus (ha : Bin c a) (hb : Bin c b) : Bin c (fun i => a i + b i) := arithmetic false ha hb

theorem minus (ha : Bin c a) (hb : Bin c b) : Bin c (fun i => a i - b i) := arithmetic true ha hb

theorem select {d : α → Bool} (hd : Fast c (fun i => [d i])) (ha : Bin c a) (hb : Bin c b) :
    Bin c (fun i => if d i then a i else b i) := by
  exact (choose hd ha hb).congr (fun i => by simp only; cases d i <;> rfl)

theorem twice (ha : Bin c a) : Bin c (fun i => 2 * a i) :=
  (plus ha ha).congr (fun i => by simp only [two_mul])

theorem digit {d : α → Bool} (hd : Fast c (fun i => [d i])) : Bin c (fun i => (d i).toNat) :=
  (select hd (literal _ 1) (literal _ 0)).congr (fun i => by simp only; cases d i <;> rfl)

omit [Closure] in
theorem mul_size (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem mul : binaryRel natural natural (fun x y => natural (x * y)) := by
  apply binary
  let f : Acc := fun x y => natural (x * y)
  apply iterate f (natural 0) (by simp [f])
  · intro x y
    have := mul_size x y
    simp [f]
    omega
  obtain ⟨hd,hw,hy,hx⟩ := cursor_input f
  have hp : Bin (Words.context (source f)) (fun i => i.x * i.y) := hx
  have hs := plus (select hd hy (literal _ 0)) (twice hp)
  have hf : Bin (Words.context (source f)) (fun i => (i.b.toNat + 2 * i.x) * i.y) := by
    refine hs.congr fun i => ?_
    cases hi : i.b <;> simp [hi, add_mul, mul_assoc]
  exact hw.pair (hy.pair hf)

end FairPCA.Machine.Uniform.Bits
