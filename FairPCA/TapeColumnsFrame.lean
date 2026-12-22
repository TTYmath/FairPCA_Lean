import FairPCA.TapeColumns
import FairPCA.TapeBlock

/-! Polynomial tape evaluation of the three groups of frame tests. -/
namespace FairPCA.Machine.Uniform.ColumnAccess
open Matrix Small Systems
variable {α : Type} {c : Ctx α} {σ : α → Type} {n k l : α → ℕ}
  {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ}
  {X : ∀ a, PolyColumns (σ a) (n a) (k a) (l a)}
  {A : ∀ a, Sq (MvPolynomial (σ a) ℚ) (n a)}

theorem frame (hX : ColumnAccess c φ X)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) :
    Grid.Ready c φ (fun a => Systems.frame (X a) (A a)) := by
  unfold Systems.frame
  refine Grid.join ?_ (Grid.join ?_ ?_)
  · refine Grid.each hX.count _ ?_
    intro β d r hr i hi
    have hg := (hX.pull hr).gram (hA.pull hr) hi
    refine Grid.each (hA.dim.succ.pull hr) _ ?_
    intro γ u s hs j hj
    refine Grid.strict ?_ (Grid.signCoeff (hg.pull hs) hj.val)
    simp only [map_zero]
    exact Q.const _ 0
  · refine Grid.each hX.count _ ?_
    intro β d r hr i hi
    refine Grid.each (hX.count.pull hr) _ ?_
    intro γ u s hs j hj
    refine Grid.eqn ?_ ?_
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, _root_.map_mul]
      refine Q.sum (hA.keys.pull (hr.trans hs)) _ ?_
      intro δ t v hv z hz
      have h := hX.pull ((hr.trans hs).trans hv)
      have ht := hA.pull ((hr.trans hs).trans hv)
      exact (h.num ht hz (hi.pull (hs.trans hv))).mul (h.num ht hz (hj.pull hv))
    · simp only [_root_.map_mul,_root_.map_pow]
      refine (((hX.den hA).pull (hr.trans hs)).powN (N.fixed _ 2)).mul ?_
      refine (Q.eye (hi.pull hs) hj).congr fun a => ?_
      simp only [Matrix.one_apply, apply_ite (φ (r (s a))), map_one, map_zero]
  · refine Grid.each hA.dim _ ?_
    intro β d r hr i hi
    refine Grid.each (hX.count.pull hr) _ ?_
    intro γ u s hs j hj
    refine Grid.eqn ?_ ?_
    · simp only [Matrix.mul_apply, map_sum, _root_.map_mul]
      refine Q.sum (hA.keys.pull (hr.trans hs)) _ ?_
      intro δ t v hv z hz
      have h := hX.pull ((hr.trans hs).trans hv)
      have ht := hA.pull ((hr.trans hs).trans hv)
      exact (ht.get (hi.pull (hs.trans hv)) hz).mul (h.num ht hz (hj.pull hv))
    · simp only [Matrix.mul_diagonal, _root_.map_mul]
      exact ((hX.pull (hr.trans hs)).num (hA.pull (hr.trans hs)) (hi.pull hs) hj).mul
        (hX.mu _ (hr.trans hs) _ hj)

end FairPCA.Machine.Uniform.ColumnAccess
