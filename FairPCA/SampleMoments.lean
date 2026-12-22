import FairPCA.SampleInterpolation

/-!
# Computing a single adaptive moment from the univariate tests

A family may have a variable number of tests and a variable degree bound.
The sampling polynomial and the product for a Tarski query are both made
available by interpolating their evaluations. All loops run on unary bounds.
-/
noncomputable section

namespace FairPCA.Sample
open Systems Polynomial

private theorem product_list (s : Tests ℚ) :
    product s = (s.map (fun a => if a.2 = 0 then 1 else a.2)).prod := by
  induction s with
  | nil => simp [product]
  | cons a s ih => simp [product,ih]

theorem product_family {m r : ℕ} (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) :
    product (fiber (RingHom.id ℚ) x B) =
      ∏ i, if familyQ B x i = 0 then 1 else familyQ B x i := by
  have he : List.ofFn (atomAt B) = B.atoms := by
    apply List.ext_get
    · simp [B.count]
    · intro i hi hi'
      simp [atomAt]
  rw [product_list, fiber, ← he, List.map_ofFn, List.map_ofFn, List.prod_ofFn]
  rfl

theorem eval_skip (f : ℚ[X]) (x : ℚ) :
    (if f = 0 then 1 else f).eval x =
      (1 - f.leadingCoeff / f.leadingCoeff) + f.eval x := by
  by_cases h : f = 0
  · simp [h]
  · simp [h]

end FairPCA.Sample

namespace FairPCA.Machine.Uniform
open Polynomial Sample Systems SignQueries Tape

variable {α : Type} {c : Ctx α} {n m r : α → ℕ} {f : α → ℚ[X]}

theorem CoeffAccess.radius (hf : CoeffAccess c f) (hn : N c n)
    (hd : ∀ a, (f a).natDegree ≤ n a) : Q c (fun a => Sample.radius (f a)) := by
  have hdeg := hf.natDegree hn hd
  have hl := hf.get hdeg
  have hs := Q.sum hdeg.fin (fun a i => 1 + ((f a).coeff i.val / (f a).leadingCoeff)^2)
    (fun _ hr _ hi => (Q.const _ 1).add
      (((hf.read _ hr _ hi.val).div (hl.pull hr)).powN (N.fixed _ 2)))
  refine (hs.add (Q.const _ 1)).congr fun a => ?_
  dsimp only
  rw [Sample.radius, ← Fin.sum_univ_eq_sum_range]

theorem CoeffAccess.sample {s : α → Tests ℚ}
    (hf : CoeffAccess c (fun a => product (s a))) (hn : N c n)
    (hd : ∀ a, (product (s a)).natDegree ≤ n a) :
    CoeffAccess c (fun a => Sample.sample (s a)) := by
  have hR := hf.radius hn hd
  have hb : CoeffAccess c (fun a => boundary (s a) (Sample.radius (product (s a)))) := by
    refine CoeffAccess.interpolate (hn.add (N.fixed _ 2)) (fun a => ?_) ?_
    · rw [boundary_degree]
      exact Nat.add_le_add_right (hd a) _
    intro β d t ht x hx
    simp only [boundary, eval_mul, eval_sub, eval_X, eval_C]
    exact (((hf.pull ht).eval (hn.pull ht) (fun _ => hd _) hx).mul
      (hx.sub (hR.pull ht))).mul (hx.sub (hR.pull ht).neg)
  exact hb.mul hb.deriv

/-- Uniform access to each coefficient of each polynomial, with both
indices supplied at run time. -/
structure FamilyAccess (c : Ctx α) {m : α → ℕ} (F : ∀ a, Fin (m a) → ℚ[X]) : Prop where
  read : ∀ {β : Type} {d : Ctx β} (t : β → α), Pull d c t →
    ∀ i : ∀ b, Fin (m (t b)), Key d i → CoeffAccess d (fun b => F (t b) (i b))

variable {F : ∀ a, Fin (m a) → ℚ[X]} {e : ∀ a, Pattern (m a)}

theorem FamilyAccess.pull {β : Type} {d : Ctx β} {t : β → α}
    (hf : FamilyAccess c F) (ht : Pull d c t) :
    FamilyAccess d (fun b => F (t b)) :=
  ⟨fun _ hv i hi => hf.read _ (ht.trans hv) i hi⟩

theorem FamilyAccess.prod (hf : FamilyAccess c F) (hm : N c m) (hn : N c n)
    (hd : ∀ a i, (F a i).natDegree ≤ n a) :
    CoeffAccess c (fun a => ∏ i, F a i) := by
  refine CoeffAccess.interpolate (hm.mul hn) (fun a => ?_) ?_
  · apply (natDegree_prod_le _ _).trans
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (F a i).natDegree)
      (n a) (fun i _ => hd a i)
  intro β d t ht x hx
  simp only [eval_prod]
  refine Q.prod (hm.pull ht).fin (fun b i => (F (t b) i).eval (x b)) ?_
  intro γ u v hv i hi
  exact (hf.read _ (ht.trans hv) _ hi).eval (hn.pull (ht.trans hv))
    (fun _ => hd _ _) (hx.pull hv)

theorem FamilyAccess.query (hf : FamilyAccess c F) (hm : N c m) (hn : N c n)
    (hd : ∀ a i, (F a i).natDegree ≤ n a)
    (he : Fast c (fun a => table (fun i => word (e a i)))) :
    CoeffAccess c (fun a => queryPoly (F a) (e a)) := by
  refine CoeffAccess.interpolate ((N.fixed c 2).mul (hm.mul hn))
    (fun a => queryPoly_degree (hd a) _) ?_
  intro β d t ht x hx
  simp only [queryPoly, eval_prod, eval_pow]
  refine Q.prod (hm.pull ht).fin (fun b i => (F (t b) i).eval (x b) ^ (e (t b) i).val) ?_
  intro γ u v hv i hi
  have hc := hf.read _ (ht.trans hv) _ hi
  have hg := hc.eval (hn.pull (ht.trans hv)) (fun _ => hd _ _) (hx.pull hv)
  exact hg.powN ((he.pull (ht.trans hv)).lookup hi)

variable {B : ∀ a, Block (Fin (r a + 1)) (m a)} {x : ∀ a, Fin (r a) → ℚ}

theorem product_access (hd : ∀ a, (B a).Bounded (n a))
    (hm : N c m) (hn : N c n) (hf : FamilyAccess c (fun a => familyQ (B a) (x a))) :
    CoeffAccess c (fun a => product (fiber (RingHom.id ℚ) (x a) (B a))) := by
  refine CoeffAccess.interpolate (hm.mul hn) (fun a => ?_) ?_
  · simpa using product_degree _ (fiber_degree (RingHom.id ℚ) (x a) (hd a))
  intro β d t ht y hy
  simp only [product_family, eval_prod, eval_skip]
  refine Q.prod (hm.pull ht).fin (fun b i =>
    let p := familyQ (B (t b)) (x (t b)) i
    1 - p.leadingCoeff / p.leadingCoeff + p.eval (y b)) ?_
  intro γ u v hv i hi
  have hc := hf.read _ (ht.trans hv) _ hi
  have hbound (z : γ) : (familyQ (B (t (v z))) (x (t (v z))) (i z)).natDegree ≤
      n (t (v z)) := (slice_degree _ _ _).trans (hd _ _ (List.get_mem _ _))
  have hdeg := hc.natDegree (hn.pull (ht.trans hv)) hbound
  have hl := hc.get hdeg
  have hg := hc.eval (hn.pull (ht.trans hv)) hbound (hy.pull hv)
  exact ((Q.const _ 1).sub (hl.div hl)).add hg

theorem sampler_access (hd : ∀ a, (B a).Bounded (n a))
    (hm : N c m) (hn : N c n) (hf : FamilyAccess c (fun a => familyQ (B a) (x a))) :
    CoeffAccess c (fun a => samplerQ (B a) (x a)) := by
  exact (product_access hd hm hn hf).sample (hm.mul hn) fun a => by
    simpa using product_degree _ (fiber_degree (RingHom.id ℚ) (x a) (hd a))

theorem replies_fast (hd : ∀ a, (B a).Bounded (n a)) (hm : N c m) (hn : N c n)
    (hf : FamilyAccess c (fun a => familyQ (B a) (x a)))
    (he : Fast c (fun a => table (fun i => word (e a i)))) :
    Q c (fun a => repliesQ (B a) (x a) (e a)) := by
  have hs := sampler_access hd hm hn hf
  have hq := hf.query hm hn (fun _ _ =>
    (slice_degree _ _ _).trans (hd _ _ (List.get_mem _ _))) he
  have hb := (N.fixed c 2).mul (hm.mul hn)
  have hs' := hs.natDegree (hb.add (N.fixed c 3)) (fun a =>
    (query_boundsQ (hd a) (x a) (e a)).1)
  have hq' := hq.natDegree hb (fun a => (query_boundsQ (hd a) (x a) (e a)).2)
  exact (hermite_matrix_fast hs' hq' hs hq).signatureQ

theorem moments_fast (hd : ∀ a, (B a).Bounded (n a)) (hm : N c m) (hn : N c n)
    (hf : FamilyAccess c (fun a => familyQ (B a) (x a)))
    (he : Fast c (fun a => table (fun i => word (e a i)))) :
    Q c (fun a => moments (B a) (castPoint (x a)) (e a)) :=
  (replies_fast hd hm hn hf he).congr (fun _ => by simp only [repliesQ_eq,signatures_eq])

end FairPCA.Machine.Uniform
