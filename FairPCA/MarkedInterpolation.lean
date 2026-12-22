import FairPCA.MarkedPick
import FairPCA.RapidFamily

/-! # Two interpolations for the marked product

The first interpolation extracts one coefficient in U from the marked
product. The second extracts a coefficient of the eliminated variable.
Both are uniform over all rational arguments of the remaining variables.
-/
noncomputable section
namespace FairPCA.Machine.Uniform.Marked
open Projection Projection.Marked Polynomial Sample SignQueries
variable {α : Type} {c : Ctx α} {r : ℕ} {m d : α → ℕ}

theorem split_fast {p : α → Projection.Poly (r+1)} (hp : Rapid c p)
    (hd : N c d) (hb : ∀ a, (p a).totalDegree ≤ d a) :
    DenseRapid c (fun a => MvPolynomial.finSuccEquiv ℚ r (p a)) := by
  constructor
  intro β u s hs j hj
  constructor
  · refine (hd.pull hs).poly.mono (fun b => ?_)
    by_cases h : (MvPolynomial.finSuccEquiv ℚ r (p (s b))).coeff (j b) = 0
    · simp [h]
    exact (Nat.le_add_right _ _).trans
      ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ h).trans (hb _))
  intro γ w t ht x hx
  have hg : CoeffAccess w (fun a => slice (RingHom.id ℚ) (x a) (p (s (t a)))) := by
    refine CoeffAccess.interpolate (hd.pull (hs.trans ht))
      (fun a => (slice_degree _ _ _).trans (hb _)) ?_
    intro δ v l hl y hy
    simp only [slice_eval]
    refine hp.eval _ (hs.trans (ht.trans hl)) (fun a => Fin.cons (y a) (x (l a))) ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa using hy
    | succ i => simpa using (hx i).pull hl
  have hf := hg.get (hj.pull ht)
  simp only [slice,coeff_map] at hf
  exact hf

private theorem atomList {k l : ℕ} (B : Family l k) : List.ofFn (atomAt B) = B.atoms := by
  apply List.ext_get
  · simp [B.count]
  · intro i hi hi'
    simp [atomAt]

private theorem marked_eval {k l : ℕ} (B : Family l k) (x : Fin l → ℚ) (t : ℚ) :
    ((Projection.marked B.atoms).map (MvPolynomial.eval x)).eval t =
      ∏ i, (t + MvPolynomial.eval x (atomAt B i).2) := by
  rw [Projection.marked, ← atomList B, List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply,Polynomial.map_prod,Polynomial.map_add,map_X,map_C,eval_prod,
    eval_add,eval_X,eval_C]

private theorem marked_bound {k l : ℕ} (B : Family l k) :
    (Projection.marked B.atoms).natDegree ≤ k := by
  rw [Projection.marked, ← atomList B, List.map_ofFn,List.prod_ofFn]
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 1 (fun i _ => ?_)) (by simp)
  exact (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))

variable {B : ∀ a, Family (r+1) (m a)} {z : ∀ a, Branch (m a) (d a)}
    {e : ∀ a, Pattern (m a)}

theorem marked_fast (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : RecSigns.Access c B) : DenseRapid c (fun a => Projection.marked (B a).atoms) := by
  constructor
  intro β u s hs i hi
  constructor
  · refine ((hm.mul hd).pull hs).poly.mono (fun b => ?_)
    simpa only [(B (s b)).count] using marked_degree (s := (B (s b)).atoms) (hb (s b)) (i b)
  intro γ w t ht x hx
  have hg : CoeffAccess w (fun a => (Projection.marked (B (s (t a))).atoms).map (MvPolynomial.eval (x a))) := by
    refine CoeffAccess.interpolate (hm.pull (hs.trans ht))
      (fun _ => natDegree_map_le.trans (marked_bound _)) ?_
    intro δ v l hl y hy
    simp only [marked_eval]
    refine Q.prod (hm.pull (hs.trans (ht.trans hl))).fin
      (fun b j => y b + MvPolynomial.eval (x (l b)) (atomAt (B (s (t (l b)))) j).2) ?_
    intro ε e w hw j hj
    refine (hy.pull hw).add ?_
    exact (ha.get _ (hs.trans (ht.trans (hl.trans hw))) j hj).atPoint
      (x := fun a => x (l (w a))) (fun i => (hx i).pull (hl.trans hw))
  simpa only [coeff_map] using hg.get (hi.pull ht)

theorem candidate_fast (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : RecSigns.Access c B) {i : α → ℕ} (hi : N c i) :
    DenseRapid c (fun a => Projection.Marked.candidate (B a) (i a)) := by
  refine split_fast ((marked_fast hm hd hb ha).get id ⟨Fast.input _,fun _ => rfl⟩ i hi)
    (hm.mul hd) ?_
  intro a
  simpa only [(B a).count] using marked_degree (s := (B a).atoms) (hb a) (i a)

theorem test_fast (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : RecSigns.Access c B) (hz : Key c z) : Rapid c (fun a => test (B a) (z a)) :=
  (candidate_fast hm hd hb ha hz.fst.val).get id ⟨Fast.input _,fun _ => rfl⟩ _ hz.snd.val

private def productQ {n k : ℕ} (B : Family n k) (e : Pattern k) :=
  ∏ i, (atomAt B i).2 ^ (e i).val

private theorem productQ_bound {n k l : ℕ} {A : Family n k} (h : A.Bounded l) (p : Pattern k) :
    (productQ A p).totalDegree ≤ 2*(k*l) := by
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ (2*l) (fun i _ => ?_)) (by simp; ring_nf; exact le_rfl)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (Nat.mul_le_mul (Nat.le_of_lt_succ (p i).isLt) (h _ (List.get_mem _ _)))

theorem qry_fast (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : RecSigns.Access c B) (he : Signs.Vec c e) :
    DenseRapid c (fun a => qry (B a) (e a)) := by
  have h : Rapid c (fun a => productQ (B a) (e a)) := by
    refine Rapid.prod hm (fun a i => (atomAt (B a) i).2 ^ (e a i).val) ?_
    intro β u s hs i hi
    exact (ha.get s hs i hi).powN ((he.pull hs).get hi).val
  have hq := split_fast h ((N.fixed c 2).mul (hm.mul hd)) (fun a => productQ_bound (hb a) _)
  simpa only [productQ,qry,queryPoly,_root_.map_prod,_root_.map_pow] using hq

end FairPCA.Machine.Uniform.Marked
