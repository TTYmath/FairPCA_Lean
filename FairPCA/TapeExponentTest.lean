import FairPCA.TapeExponentTuple
import FairPCA.TapeRadius

/-! # Uniform tape computation of the perturbation certificate -/

namespace FairPCA.Machine.Uniform
open Perturb
open Complexity (Problem)

variable {α β : Type} {c : Ctx α} {d : Ctx β} {r : β → α}
  {k q : ℕ} {p : α → Problem k} {e : α → ℕ}

theorem ReadHeader.pull (h : ReadHeader c p) (hr : Pull d c r) :
    ReadHeader d (fun b => p (r b)) :=
  ⟨h.n.pull hr,h.s.pull hr,h.d.pull hr,h.degree.pull hr,h.t.pull hr,h.L.pull hr,
    h.C.pull hr,h.B.pull hr,h.g.pull hr⟩

variable {i j : ∀ a, Fin (p a).size.n}

theorem ReadHeader.centry (h : ReadHeader c p) (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (p a).C (i a) (j a)) :=
  h.C.entry ((hi.val.mul h.n).add hj.val) fun _ =>
    (Layout.matrix_at _ _ _).after _

theorem ReadHeader.bentry (h : ReadHeader c p) {t : α → Fin k}
    (ht : Key c t) (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (p a).B (t a) (i a) (j a)) :=
  h.B.entry ((ht.val.mul (h.n.mul h.n)).add ((hi.val.mul h.n).add hj.val)) fun a =>
    ((Layout.vector_at (fun u => Binary.mat ((p a).B u))
      (fun _ => Layout.matrix_count _) (t a)).trans (Layout.matrix_at _ _ _)).after _

theorem ReadHeader.rationalFamily (h : ReadHeader c p) (t : Fin (k+2))
    (hi : Key c i) (hj : Key c j) :
    Q c (fun a => Perturb.rationalFamily (p a).C (p a).B t (i a) (j a)) := by
  cases t using Fin.cases with
  | zero => exact Q.eye hi hj
  | succ t =>
    cases t using Fin.cases with
    | zero => exact h.centry hi hj
    | succ t => exact h.bentry (t := fun _ => t) (Fast.const _ _) hi hj

theorem BN.toRat (he : BN c e) : Q c (fun a => (e a : ℚ)) := by
  have h := SignedParts.normalize (SignedParts.ofNat he) (BN.literal c 1) (fun _ => by decide)
  refine h.congr fun a => ?_
  dsimp only
  rw [Rat.normalize_eq_mk' _ _ _ (by simp)]
  rfl

namespace TupleAccess

theorem fixedSum {f : α → Fin q → ℚ} (hf : ∀ i, Q c (fun a => f a i)) :
    Q c (fun a => ∑ i, f a i) := by
  induction q with
  | zero => simpa using Q.const c 0
  | succ q ih =>
    simp only [Fin.sum_univ_succ]
    exact (hf 0).add (ih (f := fun a i => f a i.succ) (fun i => hf i.succ))

theorem fixedProd {f : α → Fin q → ℚ} (hf : ∀ i, Q c (fun a => f a i)) :
    Q c (fun a => ∏ i, f a i) := by
  induction q with
  | zero => simpa using Q.const c 1
  | succ q ih =>
    simp only [Fin.prod_univ_succ]
    exact (hf 0).mul (ih (f := fun a i => f a i.succ) (fun i => hf i.succ))

theorem rational_cleared {m n : ℕ} (H : Fin m → Sq ℚ n) (t : Fin m) (i j : Fin n) :
    (clearedEntry H t i j : ℚ) = commonDen H * H t i j := by
  apply Rat.cast_injective (α := ℝ)
  simp [clearedEntry_real, realFamily, toReal]

end TupleAccess
open TupleAccess

theorem ReadHeader.denominator (h : ReadHeader c p) :
    Q c (fun a => (commonDen (Perturb.rationalFamily (p a).C (p a).B) : ℚ)) := by
  simp only [commonDen, InputIndex, Nat.cast_prod, Fintype.prod_prod_type, entryDen]
  refine fixedProd (fun t => ?_)
  refine Q.prod h.n.fin _ ?_
  intro β d r hr i hi
  refine Q.prod (h.n.pull hr).fin _ ?_
  intro γ f s hs j hj
  exact (SignedParts.denominator ((h.pull (hr.trans hs)).rationalFamily t (hi.pull hs) hj)).toRat

theorem ReadHeader.integer (h : ReadHeader c p) (he : N c e) (t : Fin (k+2))
    (hi : Key c i) (hj : Key c j) :
    Q c (fun a => (integerFamily (Perturb.rationalFamily (p a).C (p a).B)
      (e a) t (i a) (j a) : ℚ)) := by
  simp only [integerFamily, Matrix.of_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_ite, Int.cast_pow, Int.cast_one, Int.cast_zero, Int.cast_ofNat, rational_cleared]
  exact (h.denominator.mul (Q.chooseEq hi hj
    ((hi.val.rat.add (Q.const c 1)).powN (N.fixed c t.val)) (Q.const c 0))).add
      (((Q.const c 2).powN he).mul (h.denominator.mul (h.rationalFamily t hi hj)))

theorem ReadHeader.testEntry (h : ReadHeader c p) (he : N c e)
    {u v : ∀ a, Tuple (p a).size.n q} (hu : Read c u) (hv : Read c v) :
    Q c (fun a => (pad (kept (v a))
      (tuplePencil (Perturb.rationalFamily (p a).C (p a).B) (e a) (u a))).det) := by
  apply Det.compute
  refine assembleMatrix h.n.fin _ ?_
  intro β d r hr i j hi hj
  simp only [pad, Matrix.of_apply, tuplePencil]
  refine choose ((hv.pull hr).kept hi) ?_ (Q.eye hi hj)
  exact fixedSum fun t => ((h.pull hr).integer (he.pull hr) t hi hj).mul
    ((hu.pull hr).node t.val)

theorem ReadHeader.certificate (h : ReadHeader c p) (he : N c e) (q : ℕ) :
    Q c (fun a => (certificateDet (Perturb.rationalFamily (p a).C (p a).B) q (e a) : ℚ)) := by
  simp only [tupleTest_det]
  refine determinant h.n _ ?_
  intro β d r hr u v hu hv hδ
  simp only [tupleTest, pad, Matrix.of_apply]
  exact choose hu.valid ((h.pull hr).testEntry (he.pull hr) hu hv) hδ

theorem ReadHeader.good (h : ReadHeader c p) (he : N c e) :
    Fast c (fun a => [goodExponent (p a).C (p a).B (e a)]) := by
  refine ((Q.const c 0).lt (h.certificate he (k+1)).abs).congr fun a => ?_
  simp [goodExponent, abs_pos]

end FairPCA.Machine.Uniform
