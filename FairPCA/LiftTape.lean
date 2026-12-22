import FairPCA.LiftAlgebra

/-! # Polynomial tape time for evaluating each cleared test

Cramer's rule is used only through determinants and multiplication.
No division occurs in the evaluation program, so its domain includes
all rational parameter tuples, irrespective of degree drops. -/
noncomputable section
namespace FairPCA.Lift
open Polynomial Machine.Uniform
variable {α : Type} {c : Ctx α} {f q : α → ℚ[X]} {n l i j : α → ℕ}

private theorem choose {p : α → Prop} [DecidablePred p] {x y : α → ℚ}
    (hp : Fast c (fun a => [decide (p a)])) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if p a then x a else y a) := by
  refine (hp.cond hx hy).congr fun a => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem table_fast (hf : CoeffAccess c f) (hn : N c n) (hl : N c l) :
    ReadyMatrix c (fun a => table (f a) (n a) (l a)) := by
  refine assembleMatrix (hn.add hl).fin _ ?_
  intro β d r hr i j hi hj
  simp only [table,Matrix.of_apply,coeff_X_pow]
  exact choose (hj.val.lt (hn.pull hr))
    (choose (hi.val.eq hj.val) (Q.const _ 1) (Q.const _ 0))
    (((hf.pull hr).shift (hj.val.sub (hn.pull hr))).get hi.val)

theorem num_fast (hf : CoeffAccess c f) (hq : CoeffAccess c q)
    (hn : N c n) (hl : N c l) (hi : N c i) (hj : N c j) :
    ReadyMatrix c (fun a => num (f a) (q a) (n a) (l a) (i a) (j a)) := by
  have hT := table_fast hf hn hl
  have hB := (hq.shift (hi.add hj)).mul hf.deriv
  refine assembleMatrix (hn.add hl).fin _ ?_
  intro β d r hr a b ha hb
  simp only [num,Matrix.of_apply]
  exact choose (hb.val.eq ((hn.pull hr).sub (N.fixed _ 1)))
    (hB.read _ hr _ ha.val) ((hT.pull hr).get ha hb)

theorem mat_fast (hf : CoeffAccess c f) (hq : CoeffAccess c q)
    (hn : N c n) (hl : N c l) :
    ReadyMatrix c (fun a => mat (f a) (q a) (n a) (l a)) := by
  have hd := (Det.compute (table_fast hf hn hl)).mul (hf.get hn)
  refine assembleMatrix hn.fin _ ?_
  intro β d r hr i j hi hj
  have h := num_fast (hf.pull hr) (hq.pull hr) (hn.pull hr) (hl.pull hr) hi.val hj.val
  exact (Det.compute h).mul (hd.pull hr)

theorem tests_fast {r : ℕ} {f q : α → Polynomial (Projection.Poly r)}
    (φ : α → Projection.Poly r →+* ℚ)
    (hf : CoeffAccess c (fun a => (f a).map (φ a)))
    (hq : CoeffAccess c (fun a => (q a).map (φ a)))
    (hn : N c n) (hl : N c l) (hi : N c i) :
    Q c (fun a => φ a (tests (f a) (q a) (n a) (l a) (i a))) := by
  simp only [map_tests]
  exact (mat_fast hf hq hn hl).charAccess.get hi

end FairPCA.Lift
