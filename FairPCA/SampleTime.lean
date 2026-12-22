import FairPCA.SampleJumps
import FairPCA.SampleRational
import FairPCA.HermiteTape

/-!
# Polynomial tape time for rational matrix signatures

The Faddeev–LeVerrier program is stopped after a specified number of steps.
This gives uniform access to the characteristic coefficients. Bounded sums
and products compute the two sign-variation counts, including gaps of zeros.
-/

namespace FairPCA.Machine.Uniform
open Polynomial Tape

variable {α : Type} {c : Ctx α} {n k : α → ℕ} {A : ∀ a, Sq ℚ (n a)}

theorem ReadyMatrix.dim (hA : ReadyMatrix c A) : N c n := by
  simpa only [Fintype.card_fin] using hA.keys.count

theorem ReadyMatrix.negate (hA : ReadyMatrix c A) : ReadyMatrix c (fun a => -A a) := by
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  exact ((hA.pull hr).get hi hj).neg

theorem ReadyMatrix.flCoef (hA : ReadyMatrix c A) (hk : N c k) (hle : ∀ a, k a ≤ n a) :
    Q c (fun a => FL.coef (A a) (k a)) := by
  have hl := hA.length.add (Poly.const c 2)
  have h := Fast.iterate (fun a => Det.state (A a)) hk (Det.start hA) (Det.step A)
    (Det.budget_poly hl) (fun a i hi => Det.state_bound _
      (by rw [Fintype.card_fin]; exact hi.trans (hle a)) (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  unfold Det.state at h
  exact h.second.second.second

private theorem charCoeff_formula {n : ℕ} (A : Sq ℚ n) (i : ℕ) :
    A.charpoly.coeff i = if i ≤ n then FL.coef (-A) (n-i) else 0 := by
  have hd : A.charpoly.natDegree = n := by rw [A.charpoly_natDegree_eq_dim,Fintype.card_fin]
  split
  · next hi =>
    have hrev : A.charpoly.reverse.coeff (n-i) = A.charpoly.coeff i := by
      simp [Polynomial.coeff_reverse, hd, Nat.sub_sub_self hi]
    have hr : A.charpolyRev = (FL.pencil (-A)).det := by
      simp only [Matrix.charpolyRev, FL.pencil, sub_eq_add_neg]
      congr 2
      rw [Matrix.map_neg C (map_neg C) A, smul_neg]
    rw [← hrev, A.reverse_charpoly, hr]
    rfl
  · next hi => exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem ReadyMatrix.charAccess (hA : ReadyMatrix c A) :
    CoeffAccess c (fun a => (A a).charpoly) := by
  constructor
  intro β d r hr i hi
  have hn := hA.dim.pull hr
  have hf := (hA.negate.pull hr).flCoef (hn.sub hi) (fun _ => Nat.sub_le ..)
  refine ((hi.le hn).cond hf (Q.const d 0)).congr fun b => ?_
  simp only [charCoeff_formula, decide_eq_true_eq]
  split <;> rfl

variable {f : α → ℚ[X]}

theorem CoeffAccess.alt (hf : CoeffAccess c f) :
    CoeffAccess c (fun a => (f a).comp (-X)) := by
  constructor
  intro β d r hr i hi
  simp only [Sample.coeff_alt]
  exact ((Q.const d (-1)).powN hi).mul (hf.read _ hr _ hi)

theorem CoeffAccess.variations (hf : CoeffAccess c f) (hn : N c n)
    (hd : ∀ a, (f a).natDegree ≤ n a) :
    Q c (fun a => ((f a).signVariations : ℚ)) := by
  suffices h : Q c (fun a => ∑ j : Fin (n a+1), Sample.jump (f a).coeff j.val) from
    h.congr (fun a => by dsimp only; rw [Sample.jumps_eq_variations _ _ (hd a)])
  refine Q.sum hn.succ.fin (fun a j => Sample.jump (f a).coeff j.val) ?_
  intro β d r hr j hj
  have hg := hf.pull hr
  have hjq := hg.get hj.val
  refine Q.sum hj.val.fin (fun b i =>
    if (f (r b)).coeff i.val * (f (r b)).coeff (j b).val < 0
    then ∏ t : Fin (j b).val, if i.val < t.val
      then 1 - (f (r b)).coeff t.val / (f (r b)).coeff t.val else 1
    else 0) ?_
  intro γ e s hs i hi
  have hiq := hg.read _ hs _ hi.val
  have hb := (hiq.mul (hjq.pull hs)).negative
  have hprod := Q.prod (hj.val.pull hs).fin (fun a t =>
      if (i a).val < t.val then
        1 - (f (r (s a))).coeff t.val / (f (r (s a))).coeff t.val else 1) (by
    intro δ d' u hu t ht
    have htq := hg.read _ (hs.trans hu) _ ht.val
    have hc := (hi.val.pull hu).lt ht.val
    refine (hc.cond ((Q.const d' 1).sub (htq.div htq)) (Q.const d' 1)).congr fun a => ?_
    simp only [decide_eq_true_eq]
    split <;> rfl)
  refine (hb.cond hprod (Q.const e 0)).congr fun a => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem ReadyMatrix.signatureQ (hA : ReadyMatrix c A) :
    Q c (fun a => (Sample.signatureQ (A a) : ℚ)) := by
  have hd (a : α) : (A a).charpoly.natDegree = n a := by
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have halt (a : α) : ((A a).charpoly.comp (-X)).natDegree ≤ n a := by
    simp [natDegree_comp,hd]
  simp only [Sample.signatureQ, Int.cast_sub, Int.cast_natCast]
  exact (hA.charAccess.variations hA.dim (fun a => (hd a).le)).sub
    (hA.charAccess.alt.variations hA.dim halt)

theorem ReadyMatrix.signatureReal (hA : ReadyMatrix c A) (hs : ∀ a, (A a).IsSymm) :
    Q c (fun a => (Hermite.signature (toReal (A a)) : ℚ)) :=
  hA.signatureQ.congr (fun a => by dsimp only; rw [Sample.signatureQ_correct (hs a)])

/-- One tape program for every order, including singular symmetric matrices. -/
theorem signature_machine :
    ∃ (M : T) (e : ℕ), ∀ (n : ℕ) (A : Sq ℚ n), A.IsSymm →
      Runs M (mat A) (((mat A).length + 2)^e)
        (Binary.rational (Hermite.signature (toReal A))) := by
  let J := Σ n, Sq ℚ n
  let B : ∀ p : J, Sq ℚ p.1 := fun p => p.2
  have hB : ReadyMatrix (Words.context (fun p : J => mat (B p))) B := Fast.input _
  obtain ⟨M,e,he⟩ := hB.signatureQ
  refine ⟨M,e,fun n A ha => ?_⟩
  rw [← Sample.signatureQ_correct ha]
  exact he ⟨n,A⟩

theorem hermite_signature_fast {q : α → ℚ[X]}
    (hn : N c (fun a => (f a).natDegree)) (hm : N c (fun a => (q a).natDegree))
    (hf : CoeffAccess c f) (hq : CoeffAccess c q) :
    Q c (fun a => (Hermite.signature (Hermite.matrix
      ((f a).map (Rat.castHom ℝ)) ((q a).map (Rat.castHom ℝ))) : ℚ)) :=
  (hermite_matrix_fast hn hm hf hq).signatureQ.congr (fun a => by dsimp only; rw [Sample.rational_hermite])

end FairPCA.Machine.Uniform
