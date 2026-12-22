import FairPCA.TapeObjectiveFormula
import FairPCA.TapeExponentTest
import FairPCA.TapeNat

/-!
# Polynomial-time evaluation of the cleared objective test

All operations use rational tape arithmetic. Exponents computed from binary
rational sums are converted back to unary with the checked header bound.
-/

namespace FairPCA.Machine.Uniform
open Tape Finset
open Complexity (Problem)
open Complexity.Problem

variable {α β : Type} {c : Ctx α} {b : Ctx β} {r : β → α}
  {k : ℕ} {p : α → Problem k}

namespace SparseFormula

private theorem bounded_nat {n l : α → ℕ} (hn : Q c (fun a => (n a : ℚ)))
    (hl : N c l) (h : ∀ a, n a ≤ l a) : N c n := by
  have hb : BN c n := by simpa using (SignedParts.numerator hn).abs
  exact hb.unary_of_le hl h

/-- Include a zero sentinel so this also computes the degree of an empty list. -/
private theorem max_eq {m : ℕ} (f : Fin m → ℕ) :
    univ.sup' univ_nonempty (fun i : Fin (m+1) =>
      ∑ j, if j.succ = i then (f j : ℚ) else 0) = ((univ.sup f : ℕ) : ℚ) := by
  let v := fun i : Fin (m+1) => ∑ j, if j.succ = i then (f j : ℚ) else 0
  have hv (i : Fin m) : v i.succ = f i := by simp [v]
  have h0 : v 0 = 0 := by simp [v]
  change univ.sup' univ_nonempty v = _
  apply le_antisymm
  · apply (sup'_le_iff _ _).mpr
    intro i _
    cases i using Fin.cases with
    | zero => rw [h0]; positivity
    | succ i =>
      rw [hv]
      exact_mod_cast (le_sup (f := f) (mem_univ i))
  · rcases eq_or_ne m 0 with rfl|hm
    · simp [h0]
    · haveI := NeZero.mk hm
      obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ univ_nonempty f
      rw [he,← hv]
      exact le_sup' v (mem_univ _)

private theorem max_nat {m : α → ℕ} (hm : N c m) (f : ∀ a, Fin (m a) → ℕ)
    (hf : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ a, Fin (m (r a)), Key d i → Q d (fun a => (f (r a) (i a) : ℚ))) :
    Q c (fun a => ((univ.sup (f a) : ℕ) : ℚ)) := by
  simp_rw [← max_eq]
  refine Q.maxFin hm _ ?_
  intro β d r hr i hi
  refine Q.sum (hm.pull hr).fin _ ?_
  intro γ e s hs j hj
  have hsj : Key e (fun z => (j z).succ) := hj.val.succ
  exact Q.chooseEq hsj (hi.pull hs) (hf _ (hr.trans hs) j hj) (Q.const _ 0)

variable {q : α → Term k} {g : α → Sparse k} {t : α → W} {d : α → ℕ}

theorem power (h : Fast c (fun a => Header.monomial (q a) ++ t a))
    {i : α → Fin k} (hi : Key c i) : N c (fun a => (q a).powers (i a)) := by
  simp only [Header.monomial,List.append_assoc] at h
  obtain ⟨_, he⟩ := getArray skipUnary (skipRat h) hi
  exact (splitUnary (n := fun a => (q a).powers (i a)) he).1

theorem coeff_fast (h : Fast c (fun a => Header.monomial (q a) ++ t a)) :
    Q c (fun a => (q a).coeff) := by
  simp only [Header.monomial,List.append_assoc] at h
  exact getRat h

theorem deg_rat (h : Fast c (fun a => Header.monomial (q a) ++ t a)) :
    Q c (fun a => (deg (q a) : ℚ)) := by
  simp only [deg,Nat.cast_sum]
  refine Q.sum (N.fixed c k).fin _ ?_
  exact fun r hr _ hi => (power (h.pull hr) hi).rat

theorem active_rat (h : Fast c (fun a => Header.monomial (q a) ++ t a)) :
    Q c (fun a => (active (q a) : ℚ)) := by
  have hn := (Q.const c 0).lt (coeff_fast h).abs
  refine (hn.cond (deg_rat h) (Q.const _ 0)).congr ?_
  intro a
  by_cases he : (q a).coeff = 0 <;> simp [active,he,abs_pos]

theorem degree_fast (h : Fast c (fun a => Header.sparse (g a) ++ t a))
    (hd : N c d) (hb : ∀ a, ∀ q ∈ g a, ∀ i, q.powers i ≤ d a) :
    N c (fun a => degree (g a)) := by
  have hs := h
  rw [sparse_marked] at hs
  have hl := (splitMarked (skipTerm _) hs).1
  refine bounded_nat ?_ ((N.fixed c k).mul hd) (fun a => degree_le (hb a))
  refine max_nat hl (fun a i => active ((g a).get i)) ?_
  intro β b r hr i hi
  obtain ⟨_, he⟩ := getTerm (h.pull hr) hi
  exact active_rat he

theorem scaled_fast (h : Fast c (fun a => Header.sparse (g a) ++ t a))
    (hd : N c d) (hb : ∀ a, ∀ q ∈ g a, ∀ i, q.powers i ≤ d a)
    {D : α → ℚ} (hD : Q c D) {v : α → Fin k → ℚ} (hv : ReadyVector c v) :
    Q c (fun a => scaled (g a) (D a) (v a)) := by
  have hs := h
  rw [sparse_marked] at hs
  have hl := (splitMarked (skipTerm _) hs).1
  have hdeg := degree_fast h hd hb
  refine Q.sum hl.fin
    (fun a i => scaledTerm ((g a).get i) (degree (g a)) (D a) (v a)) ?_
  intro β b r hr i hi
  obtain ⟨_, he⟩ := getTerm (h.pull hr) hi
  have hw := bounded_nat (deg_rat he) ((N.fixed b k).mul (hd.pull hr))
    (fun z => deg_le (hb (r z) _ (List.get_mem _ (i z))))
  refine ((coeff_fast he).mul ((hD.pull hr).powN ((hdeg.pull hr).sub hw))).mul ?_
  refine Q.prod (N.fixed b k).fin _ ?_
  intro γ e s hs j hj
  exact ((hv.pull (hr.trans hs)).get hj).powN (power (he.pull hs) hj)

end SparseFormula

open SparseFormula

theorem ReadHeader.objective (h : ReadHeader c p) {σ : α → Type}
    (φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ)
    {j : ∀ a, Fin ((p a).size.s+1)} (hj : Key c j)
    {D : ∀ a, MvPolynomial (σ a) ℚ} (hD : Q c (fun a => φ a (D a)))
    {Y : ∀ a, Sq (MvPolynomial (σ a) ℚ) (p a).size.n}
    (hY : ReadyMatrix c (fun a => (Y a).map (φ a))) {q : α → ℚ} (hq : Q c q) :
    Q c (fun a => φ a (Small.objectivePoly (p a).C (p a).B
      (sparsePoly ((p a).g (j a))) (D a) (Y a) (q a))) := by
  have hg : Fast c (fun a => Header.array Header.sparse (p a).g ++ []) := by
    simpa using h.g
  obtain ⟨_, he⟩ := getArray (skipSparse k) hg hj
  have hd := degree_fast he h.degree (fun a => (p a).hb.powers (j a))
  have hc : ReadyMatrix c (fun a => (p a).C) :=
    assembleMatrix h.n.fin _ (fun _ hr _ _ hi hj => (h.pull hr).centry hi hj)
  have hv : ReadyVector c (fun a i => ((p a).B i * (Y a).map (φ a)).trace) := by
    refine assembleVector (N.fixed c k).fin _ ?_
    intro β b r hr i hi
    have hB : ReadyMatrix b (fun z => (p (r z)).B (i z)) := by
      refine assembleMatrix (h.n.pull hr).fin _ ?_
      intro γ e s hs j l hj hl
      exact (h.pull (hr.trans hs)).bentry (hi.pull hs) hj hl
    exact (hB.product (hY.pull hr)).trace
  have hs := scaled_fast he h.degree (fun a => (p a).hb.powers (j a)) hD hv
  refine ((((hD.powN hd).mul (hc.product hY).trace).add
    (hD.mul hs)).sub ((hD.powN hd.succ).mul hq)).congr ?_
  intro a
  exact congrArg Binary.rational (objective_eq (φ a) (p a).C (p a).B
    ((p a).hb.distinct (j a)) (D a) (Y a) (q a)).symm

end FairPCA.Machine.Uniform
