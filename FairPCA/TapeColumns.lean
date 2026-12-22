import FairPCA.SampleFilter
import FairPCA.PolyTests

/-!
# Uniform evaluation of a chart's correction columns

These computations use the adjugate and a product over the other columns.
They remain valid at singular Gram matrices and for empty frames.
-/
noncomputable section
namespace FairPCA.Machine.Uniform
open Matrix Small

variable {α : Type} {c : Ctx α}

structure ColumnAccess (c : Ctx α) {σ : α → Type} {n k l : α → ℕ}
    (φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ)
    (X : ∀ a, PolyColumns (σ a) (n a) (k a) (l a)) : Prop where
  count : N c l
  width : N c (fun a => min (n a) (k a + 1))
  mu : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ i : ∀ b, Fin (l (r b)), Key d i → Q d (fun b => φ (r b) ((X (r b)).μ (i b)))
  chart : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ i : ∀ b, Fin (l (r b)), Key d i →
    ∀ j : ∀ b, Fin (min (n (r b)) (k (r b)+1)), Key d j →
      Key d (fun b => (X (r b)).chart (i b) (j b))
  z : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
    ∀ i : ∀ b, Fin (l (r b)), Key d i →
    ∀ j : ∀ b, Fin (min (n (r b)) (k (r b)+1)), Key d j →
      Q d (fun b => φ (r b) ((X (r b)).z (i b) (j b)))

namespace ColumnAccess

variable {σ : α → Type} {n k l : α → ℕ}
  {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ}
  {X : ∀ a, PolyColumns (σ a) (n a) (k a) (l a)}
  {A : ∀ a, Sq (MvPolynomial (σ a) ℚ) (n a)}
  {i : ∀ a, Fin (n a)} {j : ∀ a, Fin (l a)}
  {t : ∀ a, Fin (min (n a) (k a + 1))}

theorem pull {β : Type} {d : Ctx β} {r : β → α} (hX : ColumnAccess c φ X)
    (hr : Pull d c r) : ColumnAccess d (fun b => φ (r b)) (fun b => X (r b)) :=
  ⟨hX.count.pull hr, hX.width.pull hr, fun _ hs => hX.mu _ (hr.trans hs),
    fun _ hs => hX.chart _ (hr.trans hs), fun _ hs => hX.z _ (hr.trans hs)⟩

theorem coordinates (hX : ColumnAccess c φ X) (hj : Key c j) (hi : Key c i) (ht : Key c t) :
    Q c (fun a => φ a ((X a).coordinates (j a) (i a) (t a))) := by
  have hc := hX.chart id ⟨Fast.input _,fun _ => rfl⟩ _ hj _ ht
  refine (Q.eye hi hc).congr fun a => ?_
  simp only [PolyColumns.coordinates, Matrix.submatrix_apply,id_eq,Matrix.one_apply,
    apply_ite (φ a),map_one,map_zero]
  rfl

theorem gram (hX : ColumnAccess c φ X)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hj : Key c j) :
    ReadyMatrix c (fun a => ((X a).gram (A a) (j a)).map (φ a)) := by
  have hM : ReadyMatrix c (fun a =>
      (A a - (X a).μ (j a) • (1 : Sq (MvPolynomial (σ a) ℚ) (n a))).map (φ a)) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr u v hu hv
    have hx := hX.mu r hr _ (hj.pull hr)
    refine (((hA.pull hr).get hu hv).sub (hx.mul (Q.eye hu hv))).congr fun b => ?_
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      _root_.map_sub,_root_.map_mul,apply_ite (φ (r b)), map_one,map_zero]
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr u v hu hv
  simp only [PolyColumns.gram,pow_two,Matrix.map_add _ (map_add _),
    Matrix.map_mul, Matrix.add_apply]
  refine (((hM.product hM).pull hr).get hu hv).add ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
  refine Q.sum (hX.width.pull hr).fin _ ?_
  intro γ e s hs t ht
  have h := hX.pull (hr.trans hs)
  exact (h.coordinates (hj.pull (hr.trans hs)) (hu.pull hs) ht).mul
    (h.coordinates (hj.pull (hr.trans hs)) (hv.pull hs) ht)

theorem den (hX : ColumnAccess c φ X)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) :
    Q c (fun a => φ a ((X a).den (A a))) := by
  simp only [PolyColumns.den, map_prod,RingHom.map_det,RingHom.mapMatrix_apply]
  exact Q.prod hX.count.fin _ (fun _ hr _ hj => Det.compute
    ((hX.pull hr).gram (hA.pull hr) hj))

private theorem skip_formula {l : ℕ} (f : Fin l → ℚ) (j : Fin l) :
    ∏ i ∈ Finset.univ.erase j, f i = ∏ i, if i = j then 1 else f i := by
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),if_pos rfl,one_mul]
  exact Finset.prod_congr rfl fun i hi => (if_neg (Finset.mem_erase.mp hi).1).symm

theorem num (hX : ColumnAccess c φ X)
    (hA : ReadyMatrix c (fun a => (A a).map (φ a))) (hi : Key c i) (hj : Key c j) :
    Q c (fun a => φ a ((X a).num (A a) (i a) (j a))) := by
  have hp : Q c (fun a => ∏ t ∈ Finset.univ.erase (j a),
      (((X a).gram (A a) t).map (φ a)).det) := by
    simp only [skip_formula]
    refine Q.prod hX.count.fin _ ?_
    intro β d r hr u hu
    exact Q.chooseEq hu (hj.pull hr) (Q.const _ 1)
      (Det.compute ((hX.pull hr).gram (hA.pull hr) hu))
  have hg := (hX.gram hA hj).adjugate
  simp only [PolyColumns.num, Matrix.of_apply, _root_.map_mul,map_prod,RingHom.map_det,
    RingHom.mapMatrix_apply]
  refine hp.mul ?_
  simp only [Matrix.mulVec,dotProduct,map_sum,_root_.map_mul]
  refine Q.sum hA.keys _ ?_
  intro β d r hr u hu
  have hv : Q d (fun b => φ (r b) (((X (r b)).gram (A (r b)) (j (r b))).adjugate
      (i (r b)) (u b))) := by
    refine ((hg.pull hr).get (hi.pull hr) hu).congr fun b => ?_
    dsimp only
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  refine hv.mul ?_
  refine Q.sum (hX.width.pull hr).fin _ ?_
  intro γ e s hs v hv
  exact ((hX.pull (hr.trans hs)).coordinates (hj.pull (hr.trans hs)) (hu.pull hs) hv).mul
    (hX.z _ (hr.trans hs) _ (hj.pull (hr.trans hs)) _ hv)

end ColumnAccess
end FairPCA.Machine.Uniform
