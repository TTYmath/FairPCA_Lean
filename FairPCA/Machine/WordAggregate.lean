-- Adapted from SmoothedSDPLean, SmoothedSDP/WordAggregate.lean.
import FairPCA.Machine.WordLibrary
import FairPCA.Machine.UniformDualLoop
import FairPCA.Machine.SlackCostField

/-!
# Aggregation by repeated scalar arithmetic

Replace each framed word by one unary mark to count the number of iterations.
Each iteration combines the first unprocessed rational with the accumulator.
The combined binary length of all operands bounds the numerator and
denominator sizes of the accumulator at every step.
-/

namespace FairPCA.Machine.Uniform.Words
open Tape

variable [Closure]

namespace Fold

private theorem literal {α : Type} (c : Ctx α) (w : W) : Fast c (fun _ => w) :=
  Fast.apply (Words.const w) (Fast.input c) fun _ => rfl

private theorem left {α : Type} {c : Ctx α} {x y : α → W}
    (h : Fast c (fun a => pair (x a) (y a))) : Fast c x :=
  Fast.apply first h fun a => ⟨x a, y a, rfl, rfl⟩

private theorem right {α : Type} {c : Ctx α} {x y : α → W}
    (h : Fast c (fun a => pair (x a) (y a))) : Fast c y :=
  Fast.apply second h fun a => ⟨x a, y a, rfl, rfl⟩

omit [Closure] in
private theorem marks (xs : List W) :
    (xs.map (fun _ => [true])).flatten = List.replicate xs.length true := by
  simp

theorem count : unaryRel pack (fun xs => Binary.unary xs.length) := by
  apply certify
  have mark : unaryRel (id : W → W) (fun _ => [true]) :=
    certify _ _ (literal _ _)
  have hm := mapWords mark (c := context pack) id (by
    simp only [id_eq, List.map_id]
    exact Fast.input _)
  have hr : Fast (context pack) (fun xs => List.replicate xs.length true) := by
    apply Fast.apply flatten hm
    intro xs
    exact ⟨_, rfl, (marks xs).symm⟩
  exact Fast.binary (u := fun xs : List W => List.replicate xs.length true) (v := fun _ => [false])
    Words.append hr (literal _ _)

def packed (xs : List ℚ) := pack (xs.map Binary.rational)

def state (f : List ℚ → ℚ) (xs : List ℚ) (i : ℕ) :=
  pair (Binary.rational (f (xs.take i))) (packed (xs.drop i))

def triple (p : ℚ × ℚ × W) :=
  pair (Binary.rational p.1) (pair (Binary.rational p.2.1) p.2.2)

def step (op : ℚ → ℚ → ℚ) (p : ℚ × ℚ × W) :=
  pair (Binary.rational (op p.1 p.2.1)) p.2.2

theorem step_fast {op : ℚ → ℚ → ℚ} (h : calcRel op) : Fast (context triple) (step op) := by
  have ht : Fast (context triple) (fun p =>
      pair (Binary.rational p.1) (pair (Binary.rational p.2.1) p.2.2)) := Fast.input _
  have ho := Fast.binary (u := Prod.fst) (v := fun p => p.2.1) h (left ht) (left (right ht))
  exact ho.pair (right (right ht))

omit [Closure] in
theorem packed_append (xs ys : List ℚ) : packed (xs ++ ys) = packed xs ++ packed ys := by
  simp [packed, pack]

omit [Closure] in
theorem initial_size {f : List ℚ → ℚ} {op : ℚ → ℚ → ℚ}
    (hz : BoundedRational 0 (f [] : ℝ))
    (hs : ∀ xs x, f (xs ++ [x]) = op (f xs) x)
    (hb : ∀ {x y : ℚ} {b d : ℕ}, BoundedRational b (x : ℝ) → BoundedRational d (y : ℝ) →
      BoundedRational (b + d + 1) (op x y : ℝ))
    (xs : List ℚ) {i : ℕ} (hi : i ≤ xs.length) :
    BoundedRational (packed (xs.take i)).length (f (xs.take i) : ℝ) := by
  induction i with
  | zero => exact hz
  | succ i ih =>
    have hi' : i < xs.length := hi
    rw [List.take_succ_eq_append_getElem hi', hs, packed_append, List.length_append]
    apply (hb (ih hi'.le) (BoundedRational.of_size (q := xs[i]) le_rfl)).mono
    simp only [packed, List.map_cons, List.map_nil, pack_cons, pair_length, pack_nil,
      List.length_nil, Binary.rational_length]
    omega

omit [Closure] in
theorem state_size {f : List ℚ → ℚ} (xs : List ℚ) (i : ℕ)
    (h : BoundedRational (packed (xs.take i)).length (f (xs.take i) : ℝ)) :
    (state f xs i).length + 2 ≤ 16 * (context packed).size xs := by
  have he : (packed (xs.take i)).length + (packed (xs.drop i)).length = (packed xs).length := by
    rw [← List.length_append, ← packed_append, List.take_append_drop]
  have hb := h.bits
  change (state f xs i).length + 2 ≤ 16 * ((packed xs).length + 2)
  rw [state, pair_length, Binary.rational_length]
  omega

theorem run {f : List ℚ → ℚ} {op : ℚ → ℚ → ℚ} (h : calcRel op)
    (hz : BoundedRational 0 (f [] : ℝ))
    (hs : ∀ xs x, f (xs ++ [x]) = op (f xs) x)
    (hb : ∀ {x y : ℚ} {b d : ℕ}, BoundedRational b (x : ℝ) → BoundedRational d (y : ℝ) →
      BoundedRational (b + d + 1) (op x y : ℝ)) : aggregate f := by
  obtain ⟨A, k, hA⟩ := step_fast h
  let c := context packed
  have hn : N c List.length := by
    apply Fast.apply count (Fast.input c)
    exact fun xs => ⟨xs.map Binary.rational, rfl, by simp⟩
  have hi : Fast c (fun xs => pair (Binary.unary xs.length) (state f xs 0)) :=
    hn.pair ((literal c (Binary.rational (f []))).pair (Fast.input c))
  have h₂ := Poly.const c 2
  have ht := ((Poly.const c 16).mul (Poly.size c)).pow k
  have hl := hn.poly
  have htime := (((hl.mul ((h₂.mul ht).add h₂)).add
    (Poly.const c 1)).add (h₂.mul hl)).add (Poly.const c 3)
  have hf : Fast c (fun xs => state f xs xs.length) := by
    apply hi.thenRun (M := loopMachine A) htime
    intro xs
    apply loop_runs (A := A) (state f xs) xs.length ((16 * c.size xs) ^ k)
    intro i hi
    have hsize := state_size xs i (initial_size hz hs hb xs hi.le)
    have ha := hA (f (xs.take i), xs[i], packed (xs.drop (i + 1)))
    have he : state f xs i =
        triple (f (xs.take i), xs[i], packed (xs.drop (i + 1))) := by
      rw [state, List.drop_eq_getElem_cons hi]
      rfl
    rw [he] at hsize ⊢
    rw [state, List.take_succ_eq_append_getElem hi, hs]
    exact ha.mono (Nat.pow_le_pow_left hsize _)
  apply certify packed
  exact left (x := fun xs => Binary.rational (f xs)) (y := fun _ => [])
    (hf.congr fun xs => by simp [state, packed])

end Fold

theorem sum (h : calcRel (· + ·)) : aggregate List.sum := by
  apply Fold.run h
  · simpa using BoundedRational.zero 0
  · intro xs x
    simp
  · intro x y b d hx hy
    rw [Rat.cast_add]
    exact hx.add hy

theorem prod (h : calcRel (· * ·)) : aggregate List.prod := by
  apply Fold.run h
  · simpa using BoundedRational.one 0
  · intro xs x
    simp
  · intro x y b d hx hy
    rw [Rat.cast_mul]
    exact (hx.mul hy).mono (Nat.le_succ _)

end FairPCA.Machine.Uniform.Words
