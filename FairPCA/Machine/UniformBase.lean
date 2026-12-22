-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformBase.lean.
import FairPCA.Machine.UniformPoly

/-! Fixed polynomial-time word and arithmetic library. All interfaces in
Basic are independent of the dimension, input family and sampling model. -/
namespace FairPCA.Machine.Uniform
open Tape

def unaryRel {ι : Type} (a b : ι → W) := PolyRel fun x y => ∃ i, x = a i ∧ y = b i

def binaryRel {ι κ : Type} (a : ι → W) (b : κ → W) (f : ι → κ → W) :=
  PolyRel fun x y => ∃ i j, x = pair (a i) (b j) ∧ y = f i j

def calcRel (f : ℚ → ℚ → ℚ) := binaryRel Binary.rational Binary.rational
  fun q t => Binary.rational (f q t)

def aggregate (f : List ℚ → ℚ) :=
  unaryRel (fun xs => pack (xs.map Binary.rational)) (fun xs => Binary.rational (f xs))

class Basic : Prop where
  const : ∀ y : W, PolyRel fun _ z => z = y
  first : binaryRel id id (fun a _ => a)
  second : binaryRel id id (fun _ b => b)
  cons : binaryRel (fun b => [b]) id List.cons
  head : PolyRel fun x y => ∃ b xs, x = b :: xs ∧ y = [b]
  tail : PolyRel fun x y => ∃ b xs, x = b :: xs ∧ y = xs
  eq : binaryRel id id (fun a b => [decide (a = b)])
  choose : PolyRel fun x y => ∃ (b : Bool) (u v : W),
    x = pair [b] (pair u v) ∧ y = if b then u else v
  gate : ∀ b : Bool, binaryRel (fun i => [i]) id
    (fun i x => pack (if i = b then [x] else []))
  single : unaryRel (fun x => pack [x]) id
  distribute : binaryRel id pack (fun u xs => pack (xs.map (pair u)))
  lookup : PolyRel fun x y => ∃ (ι : Type) (cc : Code ι) (f : ι → W) (i : ι),
    x = pair (@table ι cc f) (@word ι cc i) ∧ y = f i
  values : unaryRel (fun xs : List (W × W) => pack (xs.map (fun p => pair p.1 p.2)))
    (fun xs => pack (xs.map Prod.snd))
  range : unaryRel Binary.unary (fun n => pack ((elems (Fin n)).map word))
  succ : unaryRel Binary.unary (fun n => Binary.unary (n+1))
  rat : unaryRel Binary.unary (fun n => Binary.rational n)
  add : calcRel (· + ·)
  sub : calcRel (· - ·)
  mul : calcRel (· * ·)
  div : calcRel (· / ·)
  sum : aggregate List.sum
  prod : aggregate List.prod

variable {α : Type} {c : Ctx α} {x y : α → W} {b : α → Bool} {n : α → ℕ}
  {ι : α → Type} [∀ a, Code (ι a)] {i j : ∀ a, ι a}
  [Closure] [Basic]

omit [Basic] in
theorem Fast.unary {I : Type} {a z : I → W} {v : α → I}
    (p : unaryRel a z) (u : Fast c (fun t => a (v t))) : Fast c (fun t => z (v t)) :=
  Fast.apply p u fun t => ⟨v t,rfl,rfl⟩

omit [Basic] in
theorem Fast.binary {I J : Type} {a : I → W} {b : J → W} {z : I → J → W}
    {u : α → I} {v : α → J} (p : binaryRel a b z)
    (h : Fast c (fun t => a (u t))) (g : Fast c (fun t => b (v t))) :
    Fast c (fun t => z (u t) (v t)) := Fast.apply p (h.pair g) fun t => ⟨u t,v t,rfl,rfl⟩

theorem Fast.const (c : Ctx α) (w : W) : Fast c (fun _ => w) :=
  Fast.apply (Basic.const w) (Fast.input c) fun _ => rfl
theorem Fast.first (h : Fast c (fun a => Tape.pair (x a) (y a))) : Fast c x :=
  Fast.apply Basic.first h fun a => ⟨x a,y a,rfl,rfl⟩
theorem Fast.second (h : Fast c (fun a => Tape.pair (x a) (y a))) : Fast c y :=
  Fast.apply Basic.second h fun a => ⟨x a,y a,rfl,rfl⟩
theorem Fast.head (h : Fast c (fun a => b a :: x a)) : Fast c (fun a => [b a]) :=
  Fast.apply Basic.head h fun a => ⟨b a,x a,rfl,rfl⟩
theorem Fast.tail (h : Fast c (fun a => b a :: x a)) : Fast c x :=
  Fast.apply Basic.tail h fun a => ⟨b a,x a,rfl,rfl⟩
theorem Fast.cons (hb : Fast c (fun a => [b a])) (h : Fast c x) :
    Fast c (fun a => b a :: x a) :=
  Fast.apply Basic.cons (hb.pair h) fun a => ⟨b a,x a,rfl,rfl⟩
theorem Fast.cond (hb : Fast c (fun a => [b a])) (hx : Fast c x) (hy : Fast c y) :
    Fast c (fun a => if b a then x a else y a) :=
  Fast.apply Basic.choose (hb.pair (hx.pair hy)) fun a => ⟨b a,x a,y a,rfl,rfl⟩

theorem Key.eq [∀ a, DecidableEq (ι a)] (hi : Key c i) (hj : Key c j) :
    Fast c (fun a => [decide (i a = j a)]) := by
  apply Fast.apply Basic.eq (hi.pair hj)
  intro a
  exact ⟨word (i a),word (j a),rfl,by simp [Code.inj.eq_iff]⟩

theorem Fast.lookup {f : ∀ a, ι a → W} (h : Fast c (fun a => table (f a))) (hi : Key c i) :
    Fast c (fun a => f a (i a)) :=
  Fast.apply Basic.lookup (h.pair hi) fun a => ⟨ι a, inferInstance, f a,i a,rfl,rfl⟩

theorem N.fin (h : N c n) : Enum c (fun a => Fin (n a)) := Fast.unary (v := n) Basic.range h
theorem N.succ (h : N c n) : N c (fun a => n a+1) := Fast.unary (v := n) Basic.succ h
theorem N.rat (h : N c n) : Q c (fun a => n a) := Fast.unary (v := n) Basic.rat h
theorem Enum.bool (c : Ctx α) : Enum c (fun _ => Bool) := Fast.const _ _
omit [Closure] [Basic] in
theorem N.poly (h : N c n) : Poly c n :=
  h.length.mono fun a => by simp [Binary.unary]

theorem Q.const (c : Ctx α) (q : ℚ) : Q c (fun _ => q) := Fast.const _ _
variable {q u : α → ℚ}
theorem Q.add (h : Q c q) (g : Q c u) : Q c (fun a => q a + u a) :=
  Fast.binary (u := q) (v := u) Basic.add h g
theorem Q.sub (h : Q c q) (g : Q c u) : Q c (fun a => q a - u a) :=
  Fast.binary (u := q) (v := u) Basic.sub h g
theorem Q.mul (h : Q c q) (g : Q c u) : Q c (fun a => q a * u a) :=
  Fast.binary (u := q) (v := u) Basic.mul h g
theorem Q.div (h : Q c q) (g : Q c u) : Q c (fun a => q a / u a) :=
  Fast.binary (u := q) (v := u) Basic.div h g
theorem Q.neg (h : Q c q) : Q c (fun a => -q a) := by simpa using (Q.const c 0).sub h

omit [Closure] [Basic] in
theorem pack_length_le (xs : List W) : xs.length ≤ (pack xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => rw [pack_cons,pair_length,List.length_cons]; omega

omit [Closure] [Basic] in
theorem member_length {xs : List W} {x : W} (h : x ∈ xs) : x.length ≤ (pack xs).length := by
  induction xs with
  | nil => simp at h
  | cons u xs ih =>
    rw [pack_cons,pair_length]
    rcases List.mem_cons.mp h with rfl|hh
    · omega
    · have := ih hh
      omega

omit [Basic] in
theorem Fast.batch {xs ys : α → List W} (hx : Fast c (fun a => pack (xs a)))
    {M : T} {k : ℕ} (hs : ∀ a, List.Forall₂ (fun i j => Runs M i (c.size a ^ k) j)
      (xs a) (ys a)) : Fast c (fun a => pack (ys a)) := by
  obtain ⟨H,hH⟩ := Closure.batch M
  have hl : Poly c (fun a => (xs a).length) := hx.length.mono fun a => pack_length_le _
  exact hx.thenRun ((Poly.const c 20).mul (hx.length.add
    ((hl.add (Poly.const c 1)).mul (((Poly.size c).pow k).add (Poly.const c 1)))))
    (fun a => hH (hs a))

theorem Fast.gated (hb : Fast c (fun a => [b a])) (k : Bool)
    (h : Fast (c.restrict (fun a => b a = k)) (fun z => x z.val)) :
    Fast c (fun a => pack (if b a = k then [x a] else [])) := by
  have hi : Fast c (fun a => pack (if b a = k then [c.input a] else [])) :=
    Fast.apply (Basic.gate k) (hb.pair (Fast.input c)) fun a => ⟨b a,c.input a,rfl,rfl⟩
  obtain ⟨M,l,hM⟩ := h
  apply hi.batch (M := M) (k := l)
  intro a
  split
  · next he => exact .cons (hM ⟨a,he⟩) .nil
  · exact .nil

theorem Fast.cases (hb : Fast c (fun a => [b a]))
    (hx : Fast (c.restrict (fun a => b a = true)) (fun z => x z.val))
    (hy : Fast (c.restrict (fun a => b a = false)) (fun z => y z.val)) :
    Fast c (fun a => if b a then x a else y a) := by
  have h := hb.cond (hb.gated (x := x) true hx) (hb.gated (x := y) false hy)
  apply Fast.apply Basic.single h
  intro a
  exact ⟨if b a then x a else y a,by cases b a <;> rfl,rfl⟩

end FairPCA.Machine.Uniform
