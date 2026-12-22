import FairPCA.TapeChartValues
import FairPCA.TapeColumnsFrame
import FairPCA.TapeColumnsClear
import FairPCA.TapeObjective

/-! The full sign system in one chart, evaluated with exact rational
arithmetic. The denominator is never divided out at a sampling point. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems

open Small Bisection
open Complexity (Problem)
variable {k : ℕ} {p : α → Problem k} {q : ∀ a, Thresholds (p a).size.n}

structure QueryData (c : Ctx α) (p : α → Problem k)
    (q : ∀ a, Thresholds (p a).size.n) : Prop where
  header : Fast c (fun a => (p a).header)
  value : Q c (fun a => q a none)
  matrix : ReadyMatrix c (fun a => readMatrix (q a))

namespace QueryData
theorem pull {β : Type} {u : Ctx β} {s : β → α} (h : QueryData c p q)
    (hs : Pull u c s) : QueryData u (fun b => p (s b)) (fun b => q (s b)) :=
  ⟨h.header.pull hs,h.value.pull hs,h.matrix.pull hs⟩

theorem post (h : QueryData c p q) {σ : α → Type}
    {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ} {D : ∀ a, MvPolynomial (σ a) ℚ}
    {Y : ∀ a, Sq (MvPolynomial (σ a) ℚ) (p a).size.n}
    (hD : Q c (fun a => φ a (D a))) (hY : ReadyMatrix c (fun a => (Y a).map (φ a))) :
    Grid.Ready c φ (fun a => postTests (p a).C (p a).B (fun i => sparsePoly ((p a).g i))
      (p a).size.d (q a) (D a) (Y a)) := by
  have hp := readHeader (p := p) h.header
  have ht : Q c (fun a => φ a ((Y a).trace - D a*((p a).size.d : MvPolynomial (σ a) ℚ))) := by
    simp only [map_sub,map_mul,map_natCast,AddMonoidHom.map_trace]
    exact hY.trace.sub (hD.mul hp.d.rat)
  unfold postTests
  refine Grid.join (Grid.strict ?_ ht) (Grid.join (Grid.strict ht ?_)
    (Grid.join (Grid.each hp.s.succ _ ?_) (Grid.each hp.n _ ?_)))
  · simp only [map_mul,map_neg,evalLit]
    exact hD.mul (Q.const c _)
  · simp only [map_mul,evalLit]
    exact hD.mul (Q.const c _)
  · intro β u r hr j hj
    refine Grid.strict ?_ ((hp.pull hr).objective _ hj (hD.pull hr) (hY.pull hr) (h.value.pull hr))
    simp only [map_zero]
    exact Q.const _ _
  · intro β u r hr i hi
    refine Grid.each (hp.n.pull hr) _ ?_
    intro γ v s hs j hj
    have he := hr.trans hs
    refine Grid.strict ?_ ((hY.pull he).get (hi.pull hs) hj)
    simp only [map_mul,evalLit]
    exact (hD.pull he).mul ((h.matrix.pull he).get (hi.pull hs) hj)

variable {I : ∀ a, SystemIndex (p a).size.n k}

set_option maxHeartbeats 800000 in
theorem evaluate (h : QueryData c p q) (hI : ChartAccess c I)
    {φ : ∀ a, MvPolynomial (Fin (chartVars (I a))) ℚ →+* ℚ} (hv : Grid.Values c φ) :
    Grid.Ready c φ (fun a => (p a).restrictions (q a) (I a)) := by
  have hp := readHeader (p := p) h.header
  have hw := ChartAccess.headValues (I := I) hv
  have hA := hp.pencil hw
  have hX := hI.left hp.n hv
  have hY := hI.right hp.n hv
  have hd := hX.clearedDen hY hA hp.range hp.scaleIndex hp.accuracyIndex
  have hn := hX.clearedNum hY hA hp.range hp.scaleIndex hp.accuracyIndex
  unfold Complexity.Problem.restrictions Systems.build
  refine Grid.join (Grid.box hA hw hp.scale hp.range hp.cutoff)
    (Grid.join (hX.frame hA) (Grid.join (hY.frame hA)
      (Grid.join (Grid.each hI.a _ ?_) (Grid.join (Grid.each hI.b _ ?_) (h.post hd hn)))))
  · intro β u r hr i hi
    refine Grid.strict ?_ (hX.mu r hr i hi)
    simp only [map_zero]; exact Q.const _ _
  · intro β u r hr i hi
    refine Grid.strict (hY.mu r hr i hi) ?_
    simp only [map_zero]; exact Q.const _ _

theorem tests (h : QueryData c p q) (hI : ChartAccess c I) :
    N c (fun a => ((p a).restrictions (q a) (I a)).atoms.length) := by
  have hp := readHeader (p := p) h.header
  simp only [Complexity.Problem.restrictions_count,scalarCount]
  repeat' first | exact hp.n | exact hp.s | exact hI.a | exact hI.b |
    apply N.fixed | apply N.add | apply N.mul

theorem assemble (h : QueryData c p q) (hI : ChartAccess c I)
    {d : α → ℕ} (hd : N c d) :
    Fast c (fun a => Grid.input (chartVars_le (I a)) (d a) ((p a).restrictions (q a) (I a))) := by
  have hp := readHeader (p := p) h.header
  have ht := h.tests hI
  simp only [Block.count] at ht
  refine Grid.input_fast (hI.vars hp.n) ht hd _ _ ?_
  intro β u r hr φ hφ
  exact (h.pull hr).evaluate (hI.pull hr) hφ

end QueryData

end FairPCA.Machine.Uniform

