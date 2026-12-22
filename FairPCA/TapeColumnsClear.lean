import FairPCA.TapeColumns

/-!
# Rational grid values of the cleared projector formula

Both parts of the formula are evaluated as polynomials. No nonvanishing
assumption on a denominator is needed to assemble the grid.
-/
namespace FairPCA.Machine.Uniform.ColumnAccess
open Matrix Small Systems

private theorem map_filter {σ : Type} {n : ℕ}
    (φ : MvPolynomial σ ℚ →+* ℚ) (A : Sq (MvPolynomial σ ℚ) n)
    (R : ℚ) (m h : ℕ) :
    (Polynomial.aeval A (filterPoly R m h)).map φ =
      Polynomial.aeval (A.map φ) (filterPoly R m h) := by
  have he := Polynomial.map_aeval_eq_aeval_map (ψ := φ.mapMatrix) (φ := RingHom.id ℚ)
    (Subsingleton.elim _ _) (filterPoly R m h) A
  rw [Polynomial.map_id] at he
  exact he

variable {α : Type} {c : Ctx α} {σ : α → Type} {n k l b m h : α → ℕ}
  {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ}
  {X : ∀ a, PolyColumns (σ a) (n a) (k a) (l a)}
  {Y : ∀ a, PolyColumns (σ a) (n a) (k a) (b a)}
  {A : ∀ a, Sq (MvPolynomial (σ a) ℚ) (n a)}
  {R : α → ℚ}

theorem filterDen (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hR : Q c R)
    (hm : N c m) (hh : N c h) :
    ReadyMatrix c (fun a => (filterDenPoly (R a) (m a) (h a) (A a)).map (φ a)) := by
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  have hp := ((hA.filter hR hm hh).pull hr).get hi hj
  have hn := ((hA.negate.filter hR hm hh).pull hr).get hi hj
  refine (hp.add hn).congr fun z => ?_
  dsimp only
  rw [filterDenPoly, Matrix.map_add _ (map_add _), map_filter, map_filter,
    Matrix.map_neg _ (map_neg _),Matrix.add_apply]

theorem filterNum (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hR : Q c R)
    (hm : N c m) (hh : N c h) :
    ReadyMatrix c (fun a => (filterNumPoly (R a) (m a) (h a) (A a)).map (φ a)) := by
  have hd := (filterDen hA hR hm hh).adjugate
  refine ((hA.filter hR hm hh).product hd).congr fun z => ?_
  dsimp only
  rw [filterNumPoly, Matrix.map_mul, map_filter,
    ← RingHom.mapMatrix_apply (φ z) (filterDenPoly (R z) (m z) (h z) (A z)).adjugate,
    RingHom.map_adjugate, RingHom.mapMatrix_apply]

theorem inner (hX : ColumnAccess c φ X)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a)))
    {i j : ∀ a, Fin (n a)} (hi : Key c i) (hj : Key c j) :
    Q c (fun a => φ a (((X a).num (A a) * ((X a).num (A a))ᵀ) (i a) (j a))) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, _root_.map_mul]
  refine Q.sum hX.count.fin _ ?_
  intro β d r hr t ht
  have hv := hX.pull hr
  have hu := hA.pull hr
  exact (hv.num hu (hi.pull hr) ht).mul (hv.num hu (hj.pull hr) ht)

theorem clearedDen (hX : ColumnAccess c φ X) (hY : ColumnAccess c φ Y)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hR : Q c R)
    (hm : N c m) (hh : N c h) :
    Q c (fun a => φ a (Systems.clearedDen (X a) (Y a) (A a) (R a) (m a) (h a))) := by
  simp only [Systems.clearedDen,_root_.map_mul,_root_.map_pow,RingHom.map_det,
    RingHom.mapMatrix_apply]
  exact (Det.compute (filterDen hA hR hm hh)).mul
    (((hX.den hA).powN (N.fixed _ 2)).mul ((hY.den hA).powN (N.fixed _ 2)))

theorem clearedNum (hX : ColumnAccess c φ X) (hY : ColumnAccess c φ Y)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hR : Q c R)
    (hm : N c m) (hh : N c h) :
    ReadyMatrix c (fun a =>
      (Systems.clearedNum (X a) (Y a) (A a) (R a) (m a) (h a)).map (φ a)) := by
  have hd := Det.compute (filterDen hA hR hm hh)
  have hv := filterNum hA hR hm hh
  have hx := (hX.den hA).powN (N.fixed _ 2)
  have hy := (hY.den hA).powN (N.fixed _ 2)
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  have hxn := (hX.pull hr).inner (hA.pull hr) hi hj
  have hyn := (hY.pull hr).inner (hA.pull hr) hi hj
  have hz := ((hx.mul hy).pull hr).mul ((hv.pull hr).get hi hj)
  have hc := ((hy.pull hr).mul hxn).neg.add ((hx.pull hr).mul hyn)
  refine (hz.add ((hd.pull hr).mul hc)).congr fun z => ?_
  simp only [Systems.clearedNum,Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.neg_apply,smul_eq_mul, _root_.map_mul, _root_.map_pow,_root_.map_add,
    _root_.map_neg,RingHom.map_det,RingHom.mapMatrix_apply]

end FairPCA.Machine.Uniform.ColumnAccess
