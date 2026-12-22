import FairPCA.RecReads

/-! # Evaluating arbitrary rational points from a fixed-dimensional grid

Interpolate in the first coordinate at each of the requested trailing
coordinates. Each required value is evaluated by the induction hypothesis
after specializing the first coordinate to a grid integer. The induction
is on the fixed dimension, independently of the degree and bit sizes. -/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Sample
variable {r R : ℕ} {α : Type} {c : Ctx α} {m d : α → ℕ}

private def fixHead (p : Projection.Poly (r+1)) (t : ℚ) : Projection.Poly r :=
  Polynomial.eval (MvPolynomial.C t) (MvPolynomial.finSuccEquiv ℚ r p)

private theorem fixHead_degree (p : Projection.Poly (r+1)) (t : ℚ) :
    (fixHead p t).totalDegree ≤ p.totalDegree := by
  rw [fixHead, Polynomial.eval_eq_sum_range' (Nat.lt_succ_self _)]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hd : ((MvPolynomial.C t : Projection.Poly r)^i).totalDegree = 0 := by
    rw [← map_pow,MvPolynomial.totalDegree_C]
  rw [hd,add_zero]
  by_cases h : (MvPolynomial.finSuccEquiv ℚ r p).coeff i = 0
  · simp [h]
  exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ h)

private theorem fixHead_eval (p : Projection.Poly (r+1)) (t : ℚ) (x : Fin r → ℚ) :
    MvPolynomial.eval x (fixHead p t) = (slice (RingHom.id ℚ) x p).eval t := by
  rw [fixHead,← Polynomial.eval₂_at_apply,MvPolynomial.eval_C,slice,Polynomial.eval_map]
  rfl

private theorem slice_at (p : Projection.Poly (r+1)) (t : ℚ) (x : Fin r → ℚ) :
    (slice (RingHom.id ℚ) x p).eval t = MvPolynomial.eval (Fin.cons t x) p :=
  slice_eval (RingHom.id ℚ) x t p

theorem interpolate {p : α → Projection.Poly r} (hd : N c d)
    (hp : ∀ a, (p a).totalDegree ≤ d a)
    (body : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ t : ∀ b, Fin r → Fin (d (s b) + 1), (∀ i, Key u (fun b => t b i)) →
        Q u (fun b => MvPolynomial.eval (fun i => ((t b i).val : ℚ)) (p (s b))))
    (x : α → Fin r → ℚ) (hx : ∀ i, Q c (fun a => x a i)) :
    Q c (fun a => MvPolynomial.eval (x a) (p a)) := by
  induction r generalizing α with
  | zero =>
    refine (body id ⟨Fast.input c,fun _ => rfl⟩ (fun _ _ => 0) (fun _ => N.fixed _ 0)).congr ?_
    intro a
    apply congrArg (fun y : Fin 0 → ℚ => Binary.rational (MvPolynomial.eval y (p a)))
    exact Subsingleton.elim _ _
  | succ r ih =>
    let f := fun a => slice (RingHom.id ℚ) (Fin.tail (x a)) (p a)
    have hf (a) : (f a).natDegree ≤ d a := (slice_degree _ _ _).trans (hp a)
    have h : CoeffAccess c f := by
      refine CoeffAccess.interpolateGrid hd hf ?_
      intro β u s hs i hi
      let g := fun b => fixHead (p (s b)) (i b).val
      have hg (b) : (g b).totalDegree ≤ d (s b) := (fixHead_degree _ _).trans (hp _)
      have hgrid : ∀ {γ : Type} {v : Ctx γ} (z : γ → β), Pull v u z →
          ∀ t : ∀ w, Fin r → Fin (d (s (z w)) + 1), (∀ j, Key v (fun w => t w j)) →
            Q v (fun w => MvPolynomial.eval (fun j => ((t w j).val : ℚ)) (g (z w))) := by
        intro γ v z hz t ht
        let y : ∀ w, Fin (r+1) → Fin (d (s (z w)) + 1) := fun w => Fin.cons (i (z w)) (t w)
        have hy (j : Fin (r+1)) : Key v (fun w => y w j) := by
          cases j using Fin.cases with
          | zero => simpa only [y,Fin.cons_zero] using hi.pull hz
          | succ j => simpa only [y,Fin.cons_succ] using ht j
        refine (body _ (hs.trans hz) y hy).congr fun w => ?_
        simp only [g,fixHead_eval,slice_at]
        apply congrArg (fun a => Binary.rational (MvPolynomial.eval a (p (s (z w)))))
        funext j
        cases j using Fin.cases <;> simp [y]
      have hq := ih (hd.pull hs) hg hgrid (fun b => Fin.tail (x (s b)))
        (fun j => (hx j.succ).pull hs)
      exact hq.congr (fun b => by simp only [g,fixHead_eval,f])
    exact (h.eval hd hf (hx 0)).congr (fun a => by simp only [f,slice_at,Fin.cons_self_tail])

theorem grid_access {B : ∀ a, Projection.Family r (m a)}
    (hr : r ≤ R) (_hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => Grid.input hr (d a) (B a))) : Access c B := by
  constructor
  intro β u s hs i hi
  have hp (b) : (atomAt (B (s b)) (i b)).2.totalDegree ≤ d (s b) :=
    hb _ _ (List.get_mem _ _)
  refine ⟨(hd.pull hs).poly.mono hp,?_⟩
  intro γ v t ht x hx
  refine interpolate (hd.pull (hs.trans ht)) (fun w => hp (t w)) ?_ x hx
  intro δ e z hz y hy
  exact (Grid.readPoint (readRow (h.pull (hs.trans (ht.trans hz))) hy)
    (hi.pull (ht.trans hz))).second

theorem reads (R : ℕ) : Reads R := fun hr hm hd hb h => grid_access hr hm hd hb h

end FairPCA.Machine.Uniform.RecSigns
