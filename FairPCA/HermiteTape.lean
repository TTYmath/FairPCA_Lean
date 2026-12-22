import FairPCA.HermiteSolve
import FairPCA.TapeNat

/-! # Uniform polynomial tape time for rational Hermite matrices

The inputs are families of rational polynomials of varying degree.
Coefficient queries remain uniform when the tape program receives
an extra index. The convolution, triangular division and determinant
calls all use the same transducer model.
-/

namespace FairPCA.Machine.Uniform
open Polynomial Hermite

variable {α β : Type} {c : Ctx α} {d : Ctx β} {r : β → α}
  {f q : α → ℚ[X]} {n l : α → ℕ}

/-- A uniform polynomial-time coefficient oracle under extension by indices. -/
structure CoeffAccess (c : Ctx α) (f : α → ℚ[X]) : Prop where
  read : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ i : β → ℕ, N d i → Q d (fun b => (f (r b)).coeff (i b))

theorem CoeffAccess.pull (hf : CoeffAccess c f) (hr : Pull d c r) :
    CoeffAccess d (fun b => f (r b)) :=
  ⟨fun _ hs i hi => hf.read _ (hr.trans hs) i hi⟩

theorem CoeffAccess.get (hf : CoeffAccess c f) (hn : N c n) :
    Q c (fun a => (f a).coeff (n a)) :=
  hf.read id ⟨Fast.input _,fun _ => rfl⟩ n hn

private theorem chooseQ {p : α → Prop} [DecidablePred p] {x y : α → ℚ}
    (hp : Fast c (fun a => [decide (p a)])) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if p a then x a else y a) := by
  refine (hp.cond hx hy).congr fun a => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem CoeffAccess.shift (hf : CoeffAccess c f) (hn : N c n) :
    CoeffAccess c (fun a => f a * X^(n a)) := by
  constructor
  intro β d r hr i hi
  simp only [coeff_mul_X_pow']
  exact chooseQ ((hn.pull hr).le hi) (hf.read _ hr _ (hi.sub (hn.pull hr))) (Q.const _ 0)

theorem CoeffAccess.deriv (hf : CoeffAccess c f) :
    CoeffAccess c (fun a => derivative (f a)) := by
  constructor
  intro β d r hr i hi
  simp only [coeff_derivative]
  exact (hf.read _ hr _ hi.succ).mul (hi.rat.add (Q.const _ 1))

theorem CoeffAccess.mul (hf : CoeffAccess c f) (hq : CoeffAccess c q) :
    CoeffAccess c (fun a => f a * q a) := by
  constructor
  intro β d r hr i hi
  have h := Q.sum hi.succ.fin (fun b t =>
      (f (r b)).coeff t.val * (q (r b)).coeff (i b - t.val))
    (fun _ hs _ ht => (hf.read _ (hr.trans hs) _ ht.val).mul
      (hq.read _ (hr.trans hs) _ ((hi.pull hs).sub ht.val)))
  refine h.congr fun b => ?_
  dsimp only
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y => (f (r b)).coeff x * (q (r b)).coeff y),
    ← Fin.sum_univ_eq_sum_range]

theorem divisionMatrix_fast (hn : N c (fun a => (f a).natDegree))
    (hf : CoeffAccess c f) (hl : N c l) :
    ReadyMatrix c (fun a => divisionMatrix (f a) (l a)) := by
  refine assembleMatrix (hn.add hl).fin _ ?_
  intro β d r hr i j hi hj
  simp only [divisionMatrix, Matrix.of_apply, coeff_X_pow]
  exact chooseQ (hj.val.lt (hn.pull hr))
    (chooseQ (hi.val.eq hj.val) (Q.const _ 1) (Q.const _ 0))
    (((hf.pull hr).shift (hj.val.sub (hn.pull hr))).get hi.val)

theorem hermite_entry_fast (hn : N c (fun a => (f a).natDegree))
    (hm : N c (fun a => (q a).natDegree))
    (hf : CoeffAccess c f) (hq : CoeffAccess c q)
    {i j : ∀ a, Fin (f a).natDegree} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => Hermite.matrix (f a) (q a) (i a) (j a)) := by
  have hl : N c (fun a => Hermite.bound (f a) (q a)) :=
    (hm.add ((N.fixed c 3).mul hn)).succ
  have hA := divisionMatrix_fast hn hf hl
  have hb : CoeffAccess c (fun a => rhs (f a) (q a) (i a) (j a)) :=
    (hq.shift (hi.val.add hj.val)).mul hf.deriv
  have ht : Key c (fun a => lastIndex (f a) (q a) (i a)) := hn.sub (N.fixed c 1)
  have hU : ReadyMatrix c (fun a =>
      (divisionMatrix (f a) (Hermite.bound (f a) (q a))).updateCol
        (lastIndex (f a) (q a) (i a))
        (fun t => (rhs (f a) (q a) (i a) (j a)).coeff t.val)) := by
    refine assembleMatrix (hn.add hl).fin _ ?_
    intro β d r hr u v hu hv
    simp only [Matrix.updateCol_apply]
    exact Q.chooseEq hv (ht.pull hr) (hb.read _ hr _ hu.val) ((hA.pull hr).get hu hv)
  simp only [matrix_cramer]
  exact ((Det.compute hU).div (Det.compute hA)).div (hf.get hn)

/-- One program tabulates all entries, uniformly in degrees and coefficients. -/
theorem hermite_matrix_fast (hn : N c (fun a => (f a).natDegree))
    (hm : N c (fun a => (q a).natDegree))
    (hf : CoeffAccess c f) (hq : CoeffAccess c q) :
    ReadyMatrix c (fun a => Hermite.matrix (f a) (q a)) := by
  refine assembleMatrix hn.fin _ ?_
  intro β d r hr i j hi hj
  exact hermite_entry_fast (hn.pull hr) (hm.pull hr) (hf.pull hr) (hq.pull hr) hi hj

end FairPCA.Machine.Uniform
