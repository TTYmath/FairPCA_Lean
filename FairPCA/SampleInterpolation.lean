import FairPCA.SampleTime
import FairPCA.HermiteMachine

/-!
# Coefficient access from evaluations on a bounded grid

A degree upper bound suffices throughout. The actual degree is read from
the highest nonzero coefficient with the zero polynomial assigned degree
zero. Interpolation uses Cramer's rule at consecutive integer points.
-/

namespace FairPCA.Machine.Uniform
open Polynomial Matrix Tape Finset
variable {α : Type} {c : Ctx α} {n : α → ℕ} {f : α → ℚ[X]}

private theorem max_degree {f : ℚ[X]} {n : ℕ} (h : f.natDegree ≤ n) :
    univ.sup' univ_nonempty (fun i : Fin (n+1) =>
      (i.val : ℚ) * (f.coeff i.val / f.coeff i.val)) = f.natDegree := by
  apply le_antisymm
  · refine sup'_le _ _ fun i _ => ?_
    by_cases hz : f.coeff i.val = 0
    · simp [hz]
    · rw [div_self hz,mul_one]
      exact_mod_cast (le_natDegree_of_ne_zero hz)
  · let j : Fin (n+1) := ⟨f.natDegree, Nat.lt_succ_of_le h⟩
    refine le_trans ?_ (le_sup' _ (mem_univ j))
    by_cases hz : f = 0
    · simp [hz]
    · simp [j,div_self (leadingCoeff_ne_zero.mpr hz)]

theorem CoeffAccess.natDegree (hf : CoeffAccess c f) (hn : N c n)
    (hd : ∀ a, (f a).natDegree ≤ n a) : N c (fun a => (f a).natDegree) := by
  have hq : Q c (fun a => ((f a).natDegree : ℚ)) := by
    have h := Q.maxFin hn (fun a i => (i.val : ℚ) *
      ((f a).coeff i.val / (f a).coeff i.val)) (by
        intro β d r hr i hi
        have hx := hf.read r hr _ hi.val
        exact hi.val.rat.mul (hx.div hx))
    exact h.congr fun a => by dsimp only; rw [max_degree (hd a)]
  have hb : BN c (fun a => (f a).natDegree) := by
    simpa using (SignedParts.numerator hq).abs
  exact hb.unary_of_le hn hd

theorem CoeffAccess.eval (hf : CoeffAccess c f) (hn : N c n)
    (hd : ∀ a, (f a).natDegree ≤ n a) {x : α → ℚ} (hx : Q c x) :
    Q c (fun a => (f a).eval (x a)) := by
  have h := Q.sum hn.succ.fin (fun a i => (f a).coeff i.val * x a ^ i.val)
    (fun _ hr _ hi => (hf.read _ hr _ hi.val).mul ((hx.pull hr).powN hi.val))
  refine h.congr fun a => ?_
  dsimp only
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd a)), ← Fin.sum_univ_eq_sum_range]

noncomputable def grid (n : ℕ) := vandermonde (fun i : Fin (n+1) => (i.val : ℚ))

noncomputable def gridReplace (n : ℕ) (f : ℚ[X]) (j : ℕ) : Sq ℚ (n+1) :=
  Matrix.of fun i k => if k.val = j then f.eval (i.val : ℚ) else grid n i k

theorem grid_formula {n : ℕ} {f : ℚ[X]} (hd : f.natDegree ≤ n) (j : ℕ) :
    f.coeff j = if j ≤ n then (gridReplace n f j).det / (grid n).det else 0 := by
  have hn : (grid n).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (fun _ _ e => Fin.ext (by exact_mod_cast e))
  have he : grid n *ᵥ (fun i => f.coeff i.val) =
      fun i => f.eval (i.val : ℚ) := by
    funext i
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), ← Fin.sum_univ_eq_sum_range]
    change (∑ j : Fin (n+1), (i.val : ℚ)^j.val * f.coeff j.val) = _
    exact sum_congr rfl fun j _ => mul_comm _ _
  split
  · next hj =>
    let t : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have hu : gridReplace n f j = (grid n).updateCol t (fun i => f.eval (i.val : ℚ)) := by
      ext i k
      simp only [gridReplace, Matrix.of_apply, Matrix.updateCol_apply, Fin.ext_iff, t]
    rw [hu, ← cramer_apply, ← he, cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ hn]
  · next hj => exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem CoeffAccess.interpolate (hn : N c n) (hd : ∀ a, (f a).natDegree ≤ n a)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ x : β → ℚ, Q d x → Q d (fun b => (f (r b)).eval (x b))) :
    CoeffAccess c f := by
  have hg : ReadyMatrix c (fun a => grid (n a)) := by
    refine assembleMatrix hn.succ.fin _ ?_
    intro β d r hr i j hi hj
    exact hi.val.rat.powN hj.val
  constructor
  intro β d r hr j hj
  have hu : ReadyMatrix d (fun b => gridReplace (n (r b)) (f (r b)) (j b)) := by
    refine assembleMatrix (hn.succ.pull hr).fin _ ?_
    intro γ e s hs i k hi hk
    have ht := body _ (hr.trans hs) _ hi.val.rat
    have h := (hk.val.eq (hj.pull hs)).cond ht ((hg.pull (hr.trans hs)).get hi hk)
    refine h.congr fun z => ?_
    simp only [gridReplace, Matrix.of_apply, decide_eq_true_eq]
    split <;> rfl
  have hc := (Det.compute hu).div ((Det.compute hg).pull hr)
  refine ((hj.le (hn.pull hr)).cond hc (Q.const _ 0)).congr fun z => ?_
  dsimp only
  rw [grid_formula (hd _)]
  simp only [decide_eq_true_eq]
  split <;> rfl

/-- One unconditional tape program for a Tarski query on dense rational inputs. -/
theorem tarski_machine :
    ∃ (M : T) (e : ℕ), ∀ f q : ℚ[X],
      Runs M (Hermite.input f q) (((Hermite.input f q).length + 2)^e)
        (Binary.rational (SignQueries.tarski (f.map (Rat.castHom ℝ)).roots.toFinset
          (q.map (Rat.castHom ℝ)))) := by
  let ctx := Words.context (fun p : ℚ[X] × ℚ[X] => Hermite.input p.1 p.2)
  obtain ⟨M,k,h⟩ := (hermite_dense_fast (f := Prod.fst) (q := Prod.snd)
    (c := ctx) (Fast.input ctx)).signatureQ
  refine ⟨M,k,fun f q => ?_⟩
  have he := h (f,q)
  dsimp only at he
  rw [Sample.rational_hermite, Hermite.signature_matrix] at he
  exact he

end FairPCA.Machine.Uniform
