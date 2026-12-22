-- Adapted from SmoothedSDPLean, SmoothedSDP/RationalGCD.lean.
import FairPCA.Machine.NatOps
import FairPCA.Machine.ReadRational
import FairPCA.Machine.UniformLength
import FairPCA.Machine.UniformDualLoop

/-!
# Euclidean reduction in binary

After every two Euclidean steps, the first argument has decreased by a
factor of at least two. A zero first argument freezes the state. Counting
the bits of the input therefore gives a sufficient loop budget, while
each intermediate pair is at most four times the input size.
-/

namespace FairPCA.Machine.Uniform
open Tape Binary

abbrev BN {α : Type} (c : Ctx α) (x : α → ℕ) := Fast c (fun a => natural (x a))

namespace BN

variable {α : Type} {c : Ctx α} {x y : α → ℕ} [Closure]

theorem literal (c : Ctx α) (n : ℕ) : BN c (fun _ => n) :=
  Fast.apply (Words.const (natural n)) (Fast.input c) fun _ => rfl

theorem branch {b : α → Bool} {u v : α → W}
    (hb : Fast c (fun a => [b a])) (hu : Fast c u) (hv : Fast c v) :
    Fast c (fun a => if b a then u a else v a) :=
  Fast.apply Words.choose (hb.pair (hu.pair hv)) fun a => ⟨b a,u a,v a,rfl,rfl⟩

variable [NatOps]

theorem add (hx : BN c x) (hy : BN c y) : BN c (fun a => x a + y a) :=
  Fast.binary (u := x) (v := y) NatOps.add hx hy

theorem sub (hx : BN c x) (hy : BN c y) : BN c (fun a => x a - y a) :=
  Fast.binary (u := x) (v := y) NatOps.sub hx hy

theorem mul (hx : BN c x) (hy : BN c y) : BN c (fun a => x a * y a) :=
  Fast.binary (u := x) (v := y) NatOps.mul hx hy

theorem div (hx : BN c x) (hy : BN c y) : BN c (fun a => x a / y a) :=
  Fast.binary (u := x) (v := y) NatOps.div hx hy

theorem mod (hx : BN c x) (hy : BN c y) : BN c (fun a => x a % y a) :=
  Fast.binary (u := x) (v := y) NatOps.mod hx hy

theorem le (hx : BN c x) (hy : BN c y) :
    Fast c (fun a => [decide (x a ≤ y a)]) :=
  Fast.binary (u := x) (v := y) NatOps.le hx hy

end BN

namespace Euclid

def enc (p : ℕ × ℕ) := pair (natural p.1) (natural p.2)

def step (p : ℕ × ℕ) : ℕ × ℕ := if p.1 = 0 then p else (p.2 % p.1, p.1)

def run (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | i+1 => step (run p i)

theorem shrink (p : ℕ × ℕ) : 2 * (step (step p)).1 ≤ p.1 := by
  by_cases h : p.1 = 0
  · simp [step, h]
  simp only [step, if_neg h]
  split
  · omega
  · rename_i hr
    have hx := Nat.mod_lt p.2 (Nat.pos_of_ne_zero h)
    have hn := Nat.mod_lt p.1 (Nat.pos_of_ne_zero hr)
    have hd : p.1 % (p.2 % p.1) ≤ p.1 - (p.2 % p.1) := by
      rw [Nat.mod_eq_sub_mod hx.le]
      exact Nat.mod_le _ _
    omega

theorem decreases (p : ℕ × ℕ) (k : ℕ) : 2^k * (run p (2*k)).1 ≤ p.1 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [pow_succ, mul_assoc, show 2*k.succ = 2*k+1+1 by omega, run, run]
    exact (Nat.mul_le_mul_left _ (shrink _)).trans ih

theorem finished (p : ℕ × ℕ) : (run p (enc p).length).1 = 0 := by
  have h : 2 * p.1.size ≤ (enc p).length := by
    simp only [enc, pair_length, natural_length]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd]
  clear hd
  induction d with
  | zero =>
    by_contra hn
    have ht := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)).trans
      (decreases p p.1.size)
    exact (Nat.lt_size_self _).not_ge ht
  | succ d ih =>
    rw [Nat.add_succ, run, step, if_pos ih]
    exact ih

theorem result (p : ℕ × ℕ) : (run p (enc p).length).2 = p.1.gcd p.2 := by
  have inv (i : ℕ) : (run p i).1.gcd (run p i).2 = p.1.gcd p.2 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run, step]
      split
      · exact ih
      · exact (Nat.gcd_rec _ _).symm.trans ih
  simpa only [finished, Nat.gcd_zero_left] using inv (enc p).length

theorem size_bound (p : ℕ × ℕ) (i : ℕ) :
    (enc (run p i)).length + 2 ≤ 4 * (Words.context enc).size p := by
  have hh : (run p i).1 ≤ max p.1 p.2 ∧ (run p i).2 ≤ max p.1 p.2 := by
    induction i with
    | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
    | succ i ih =>
      rw [run, step]
      split
      · exact ih
      · exact ⟨(Nat.mod_le _ _).trans ih.2, ih.1⟩
  have hw : (max p.1 p.2).size ≤ p.1.size + p.2.size := by
    rcases le_total p.1 p.2 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h₁ := (Nat.size_le_size hh.1).trans hw
  have h₂ := (Nat.size_le_size hh.2).trans hw
  change (enc (run p i)).length + 2 ≤ 4 * ((enc p).length + 2)
  simp only [enc, pair_length, natural_length]
  omega

variable [Closure] [NatOps]

theorem step_fast : Fast (Words.context enc) (fun p => enc (step p)) := by
  have hx : BN (Words.context enc) Prod.fst :=
    Fast.apply Words.first (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩
  have hy : BN (Words.context enc) Prod.snd :=
    Fast.apply Words.second (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩
  apply (BN.branch (hx.le (BN.literal _ 0)) (Fast.input _) ((hy.mod hx).pair hx)).congr
  intro p
  change (if decide (p.1 ≤ 0) then enc p else enc (p.2 % p.1, p.1)) = enc (step p)
  simp only [decide_eq_true_eq, Nat.le_zero, step]
  split <;> rfl

theorem gcd : binaryRel natural natural (fun x y => natural (x.gcd y)) := by
  obtain ⟨A,k,hA⟩ := step_fast
  let c := Words.context enc
  have hn : N c (fun p => (enc p).length) := (Fast.input c).count
  have hi := hn.pair (Fast.input c)
  have h₂ := Poly.const c 2
  have ht := ((Poly.const c 4).mul (Poly.size c)).pow k
  have hl := hn.poly
  have htime := (((hl.mul ((h₂.mul ht).add h₂)).add
    (Poly.const c 1)).add (h₂.mul hl)).add (Poly.const c 3)
  have hf : Fast c (fun p => enc (run p (enc p).length)) := by
    apply hi.thenRun (M := loopMachine A) htime
    intro p
    apply loop_runs (A := A) (fun i => enc (run p i)) (enc p).length ((4*c.size p)^k)
    intro i _
    exact (hA (run p i)).mono (Nat.pow_le_pow_left (size_bound p i) _)
  have hg : BN c (fun p => p.1.gcd p.2) := by
    apply Fast.apply Words.second hf
    intro p
    exact ⟨_,_,rfl,congrArg natural (result p).symm⟩
  apply Words.reduce (Words.certify enc _ hg)
  rintro _ _ ⟨x,y,rfl,rfl⟩
  exact ⟨(x,y),rfl,rfl⟩

end Euclid

theorem BN.gcd {α : Type} {c : Ctx α} {x y : α → ℕ} [Closure] [NatOps]
    (hx : BN c x) (hy : BN c y) : BN c (fun a => (x a).gcd (y a)) :=
  Fast.binary (u := x) (v := y) Euclid.gcd hx hy

end FairPCA.Machine.Uniform
