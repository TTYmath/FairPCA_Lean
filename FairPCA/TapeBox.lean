import FairPCA.TapeBlock
import FairPCA.TapeExponent
import FairPCA.SampleFilter

/-! Rational evaluation of the perturbed pencil, the cutoff tests
and both spectral bounds at any supplied tuple. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems

open Complexity (Problem)
open Matrix Small
variable {σ : α → Type} {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ}
  {n : α → ℕ} {k : ℕ} {p : α → Problem k}
  {w : ∀ a, Fin k → MvPolynomial (σ a) ℚ} {θ : ∀ a, MvPolynomial (σ a) ℚ}

theorem evalLit {τ : Type} (ψ : MvPolynomial τ ℚ →+* ℚ) (z : ℚ) : ψ (lit z) = z := by
  exact DFunLike.congr_fun (show ψ.comp MvPolynomial.C = RingHom.id ℚ from Subsingleton.elim _ _) z

structure HeadValues (c : Ctx α) (φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ)
    (w : ∀ a, Fin k → MvPolynomial (σ a) ℚ) (θ : ∀ a, MvPolynomial (σ a) ℚ) : Prop where
  head : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
    ∀ i : β → Fin k, Key u i → Q u (fun b => φ (r b) (w (r b) (i b)))
  last : Q c (fun a => φ a (θ a))

theorem nodal_entry {i j : ∀ a, Fin (n a)} (hi : Key c i) (hj : Key c j)
    (φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ) :
    Q c (fun a => φ a (nodal (σ a) (n a) (i a) (j a))) := by
  simp only [nodal,diagonal_apply]
  refine (Q.chooseEq hi hj hi.val.succ.rat (Q.const _ 0)).congr ?_
  intro a
  simp only [apply_ite (φ a), map_natCast, map_add, map_one, map_zero,Nat.cast_add,Nat.cast_one]

theorem ReadHeader.pencil (h : ReadHeader c p) (hw : HeadValues c φ w θ) :
    ReadyMatrix c (fun a => (pencilPoly (p a).C (p a).B (p a).exponent (w a) (θ a)).map (φ a)) := by
  have hn : ReadyMatrix c (fun a => (nodal (σ a) (p a).size.n).map (φ a)) := by
    refine assembleMatrix h.n.fin _ ?_
    intro β u r hr i j hi hj
    exact nodal_entry hi hj (fun b => φ (r b))
  have hu := (Q.const c (1/2)).powN h.exponent
  refine assembleMatrix h.n.fin _ ?_
  intro β u r hr i j hi hj
  simp only [pencilPoly,Matrix.map_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.sum_apply,rationalMatrix,_root_.map_sub,_root_.map_add,
    _root_.map_mul,map_sum,evalLit]
  refine Q.sub (Q.add (Q.add ((h.pull hr).centry hi hj)
    ((hu.pull hr).mul ((hn.pull hr).get hi hj))) ?_) ?_
  · refine Q.sum (N.fixed u k).fin _ ?_
    intro γ v s hs t ht
    have hp := hr.trans hs
    refine (hw.head _ hp _ ht).mul (((h.pull hp).bentry ht (hi.pull hs) (hj.pull hs)).add
      ((hu.pull hp).mul ?_))
    have he := ((hn.pull hp).power ht.val.succ.succ).get (hi.pull hs) (hj.pull hs)
    simpa only [← Matrix.map_pow,Matrix.map_apply] using he
  · refine (hw.last.pull hr).mul ?_
    simp only [Matrix.one_apply,apply_ite (φ _),map_zero,map_one]
    exact Q.eye hi hj

variable {A : ∀ a, Sq (MvPolynomial (σ a) ℚ) (n a)} {R δ W : α → ℚ}

theorem Grid.box (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hw : HeadValues c φ w θ)
    (hW : Q c W) (hR : Q c R) (hδ : Q c δ) :
    Grid.Ready c φ (fun a => boxTests (w a) (θ a) (W a) (R a) (δ a) (A a)) := by
  have hn := hA.dim
  have hs := hA.product hA
  have hw' := hR.div (Q.const c 2)
  unfold boxTests
  refine Grid.join (Grid.each (N.fixed c k) _ ?_) (Grid.join (Grid.weak ?_ hw.last)
    (Grid.join (Grid.weak hw.last ?_) (Grid.join (Grid.each hn _ ?_)
      (Grid.join (Grid.each hn.succ _ ?_) (Grid.each hn.succ _ ?_)))))
  · intro β u r hr i hi
    have hx := hw.head r hr i hi
    refine Grid.join (Grid.weak ?_ hx) (Grid.weak hx ?_)
    · simpa only [map_neg,evalLit] using (hW.pull hr).neg
    · simpa only [evalLit] using hW.pull hr
  · simpa only [map_neg,evalLit] using hw'.neg
  · simpa only [evalLit] using hw'
  · intro β u r hr i hi
    refine Grid.each (hn.pull hr) _ ?_
    intro γ v s h' j hj
    have hb := hA.pull (hr.trans h')
    exact Grid.eqn (hb.get hj (hi.pull h')) (hb.get (hi.pull h') hj)
  · intro β u r hr j hj
    refine Grid.strict ?_ (Grid.signCoeff ?_ hj.val)
    · simp only [map_zero]; exact Q.const _ _
    · refine assembleMatrix (hn.pull hr).fin _ ?_
      intro γ v s h' i l hi hl
      have hb := hr.trans h'
      simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        _root_.map_sub,_root_.map_mul,evalLit,Matrix.one_apply,apply_ite (φ _),map_zero,map_one,
        pow_two,Matrix.mul_apply,map_sum]
      exact ((hs.pull hb).get hi hl).sub (((hδ.mul hδ).pull hb).mul (Q.eye hi hl))
  · intro β u r hr j hj
    refine Grid.weak ?_ (Grid.signCoeff ?_ hj.val)
    · simp only [map_zero]; exact Q.const _ _
    · refine assembleMatrix (hn.pull hr).fin _ ?_
      intro γ v s h' i l hi hl
      have hb := hr.trans h'
      simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        _root_.map_sub,_root_.map_mul,evalLit,Matrix.one_apply,apply_ite (φ _),map_zero,map_one,
        pow_two,Matrix.mul_apply,map_sum]
      exact (((hR.mul hR).pull hb).mul (Q.eye hi hl)).sub ((hs.pull hb).get hi hl)

end FairPCA.Machine.Uniform

