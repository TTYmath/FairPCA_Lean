import FairPCA.TapeExponentPad
import FairPCA.TapeNat

/-! # Tape evaluation of fixed-length tuple determinants -/

namespace FairPCA.Machine.Uniform
open Perturb

variable {α β : Type} {c : Ctx α} {d : Ctx β} {r : β → α} {n : α → ℕ} {q : ℕ}

namespace TupleAccess

/-- Coordinate access is sufficient for all tests on fixed-length tuples. -/
def Read (c : Ctx α) (x : ∀ a, Tuple (n a) q) : Prop :=
  ∀ i, Key c (fun a => x a i)

theorem Read.pull {x : ∀ a, Tuple (n a) q} (hx : Read c x) (hr : Pull d c r) :
    Read d (fun b => x (r b)) :=
  fun i => (hx i).pull hr

/-- Variable Cartesian powers of fixed exponent, coded by nested products.
The type carrying the tape code need only be equivalent to the index set. -/
theorem codes (hn : N c n) (q : ℕ) :
    ∃ (I : α → Type) (_ : ∀ a, Code (I a)) (_ : ∀ a, Fintype (I a))
      (_ : ∀ a, DecidableEq (I a)) (e : ∀ a, I a ≃ Tuple (n a) q),
      Enum c I ∧ ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
        ∀ i : ∀ b, I (r b), Key d i → Read d (fun b => e (r b) (i b)) := by
  induction q with
  | zero =>
    refine ⟨fun _ => Fin 1, inferInstance, inferInstance, inferInstance,
      fun a => Equiv.ofUnique _ _, (N.fixed c 1).fin, ?_⟩
    intro β d r hr i hi j
    exact Fin.elim0 j
  | succ q ih =>
    obtain ⟨I,hc,hf,hd,e,he,hread⟩ := ih
    let E := fun a => ((Equiv.refl (Fin (n a))).prodCongr (e a)).trans
      (Fin.consEquiv (n := q) (fun _ => Fin (n a)))
    letI : ListOps := listOps
    refine ⟨fun a => Fin (n a) × I a, inferInstance, inferInstance, inferInstance,
      E, hn.fin.prod he, ?_⟩
    intro β d r hr i hi j
    cases j using Fin.cases with
    | zero => exact hi.fst
    | succ j => exact hread r hr _ hi.snd j

theorem determinant (hn : N c n)
    (M : ∀ a, Matrix (Tuple (n a) q) (Tuple (n a) q) ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ u v : ∀ b, Tuple (n (r b)) q, Read d u → Read d v →
        Q d (fun b => (1 : Matrix (Tuple (n (r b)) q) _ ℚ) (u b) (v b)) →
        Q d (fun b => M (r b) (u b) (v b))) :
    Q c (fun a => (M a).det) := by
  obtain ⟨I,hc,hf,hd,e,he,hread⟩ := codes hn q
  have hM : ReadyMatrix c (fun a => (M a).submatrix (e a) (e a)) := by
    refine assembleMatrix he _ ?_
    intro β d r hr i j hi hj
    refine body r hr _ _ (hread r hr i hi) (hread r hr j hj) ?_
    refine (Q.eye hi hj).congr fun b => ?_
    simp [Matrix.one_apply]
  simpa only [Matrix.det_submatrix_equiv_self] using Det.compute hM

theorem fixedAll (P : α → Fin q → Prop) [∀ a, DecidablePred (P a)]
    (h : ∀ i, Fast c (fun a => [decide (P a i)])) :
    Fast c (fun a => [decide (∀ i, P a i)]) := by
  induction q with
  | zero => simpa using Fast.const c [true]
  | succ q ih =>
    have ht := ih (fun a j => P a j.succ) (fun j => h j.succ)
    refine ((h 0).cond ht (Fast.const _ [false])).congr fun a => ?_
    by_cases h0 : P a 0 <;> simp [Fin.forall_fin_succ, h0]

theorem choose {p : α → Prop} [DecidablePred p] {x y : α → ℚ}
    (hp : Fast c (fun a => [decide (p a)])) (hx : Q c x) (hy : Q c y) :
    Q c (fun a => if p a then x a else y a) := by
  refine (hp.cond hx hy).congr fun a => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

variable {x : ∀ a, Tuple (n a) q}

theorem Read.valid (hx : Read c x) : Fast c (fun a => [decide (Perturb.valid (x a))]) := by
  unfold Perturb.valid
  refine fixedAll _ fun i => fixedAll _ fun j => ?_
  by_cases h : i < j
  · simp only [h, true_implies]
    exact (hx i).val.lt (hx j).val
  · simpa [h] using Fast.const c [true]

theorem Read.kept (hx : Read c x) {i : ∀ a, Fin (n a)} (hi : Key c i) :
    Fast c (fun a => [decide (Perturb.kept (x a) (i a))]) := by
  unfold Perturb.kept
  refine fixedAll (fun a t => x a t ≠ i a) fun t => ?_
  refine ((Key.eq (hx t) hi).cond (Fast.const c [false]) (Fast.const c [true])).congr fun a => ?_
  by_cases h : x a t = i a <;> simp [h]

theorem Read.node (hx : Read c x) (j : ℕ) :
    Q c (fun a => (nodeCoeff (List.ofFn (x a)) j : ℚ)) := by
  induction q generalizing j with
  | zero =>
    simp only [List.ofFn_zero, nodeCoeff]
    exact Q.const c _
  | succ q ih =>
    have ht : Read c (fun a i => x a i.succ) := fun i => hx i.succ
    have hw := (hx 0).val.rat.add (Q.const c 1)
    cases j with
    | zero =>
      simp only [List.ofFn_succ, nodeCoeff, Int.cast_sub, Int.cast_mul, Int.cast_zero,
        Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact (Q.const c 0).sub ((ih ht 0).mul hw)
    | succ j =>
      simp only [List.ofFn_succ, nodeCoeff, Int.cast_sub, Int.cast_mul,
        Int.cast_add, Int.cast_natCast, Int.cast_one]
      exact (ih ht j).sub ((ih ht (j+1)).mul hw)

end TupleAccess

end FairPCA.Machine.Uniform
