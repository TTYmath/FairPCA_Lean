import FairPCA.SampleMachine
import FairPCA.TapeGrid

/-!
# A univariate moment from the assembled grid representation

The tape reads exactly the evaluations in the d+1 rows of the supplied
grid. Cramer's rule reconstructs each requested coefficient using those
rows. The input can contain repeated tests, zero polynomials and constants.
-/
noncomputable section

namespace FairPCA.Machine.Uniform
open Tape Polynomial Systems Sample SignQueries
open FairPCA.Complexity.Problem

variable {α : Type} {c : Ctx α}

/-- Indexed retrieval in a packed sequence of self-delimiting words. -/
theorem Fast.packedAt {f : α → List W} {n : α → ℕ}
    (hf : Fast c (fun a => pack (f a))) (hn : N c n) (hl : ∀ a, n a < (f a).length) :
    Fast c (fun a => (f a)[n a]'(hl a)) := by
  have h : Fast c (fun a => pack ((f a).drop (n a))) := by
    refine Fast.bounded (fun a i => pack ((f a).drop i)) hn ?_ ?_ hf.length ?_
    · simpa using hf
    · let J := {p : α × ℕ // p.2 < n p.1}
      let head (p : J) := (f p.val.1)[p.val.2]'(p.property.trans (hl _))
      let rest (p : J) := pack ((f p.val.1).drop (p.val.2+1))
      let ctx := Words.context (fun p : J => pack ((f p.val.1).drop p.val.2))
      have hs : Fast ctx (fun p => Tape.pair (head p) (rest p)) := by
        refine (Fast.input ctx).congr fun p => ?_
        change pack ((f p.val.1).drop p.val.2) = _
        rw [List.drop_eq_getElem_cons (p.property.trans (hl _)),pack_cons]
      exact hs.second
    · intro a i _
      have e : pack ((f a).take i) ++ pack ((f a).drop i) = pack (f a) := by
        rw [pack,pack,← List.flatMap_append,List.take_append_drop]
        rfl
      rw [← e,List.length_append]
      exact Nat.le_add_left _ _
  have hp : Fast c (fun a => Tape.pair ((f a)[n a]'(hl a)) (pack ((f a).drop (n a+1)))) :=
    h.congr fun a => by rw [List.drop_eq_getElem_cons (hl a),pack_cons]
  exact hp.first

/-- Interpolation needs evaluations only at the integer grid points. -/
theorem CoeffAccess.interpolateGrid {n : α → ℕ} {f : α → ℚ[X]} (hn : N c n)
    (hd : ∀ a, (f a).natDegree ≤ n a)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, Fin (n (r b)+1), Key d i →
        Q d (fun b => (f (r b)).eval ((i b).val : ℚ))) : CoeffAccess c f := by
  have hg : ReadyMatrix c (fun a => grid (n a)) := by
    refine assembleMatrix hn.succ.fin _ ?_
    intro β d r hr i j hi hj
    exact hi.val.rat.powN hj.val
  constructor
  intro β d r hr j hj
  have hu : ReadyMatrix d (fun b => gridReplace (n (r b)) (f (r b)) (j b)) := by
    refine assembleMatrix (hn.succ.pull hr).fin _ ?_
    intro γ e s hs i k hi hk
    have ht := body _ (hr.trans hs) _ hi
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

namespace Grid
variable {m d : α → ℕ}

theorem readPoint {σ : α → Type} {B : ∀ a, Block (σ a) (m a)}
    {φ : ∀ a, MvPolynomial (σ a) ℚ →+* ℚ} {i : ∀ a, Fin (m a)}
    (h : Fast c (fun a => point (φ a) (B a))) (hi : Key c i) :
    Fast c (fun a => pair (Block.tag (atomAt (B a) (i a)).1)
      (Binary.rational (φ a (atomAt (B a) (i a)).2))) := by
  unfold point at h
  refine (h.packedAt hi.val (fun a => by simp [(B a).count])).congr fun a => ?_
  simp [List.getElem_map,atomAt,rational_eq]

theorem inputParts {r R : ℕ} {B : ∀ a, Block (Fin r) (m a)} {hr : r ≤ R}
    (h : Fast c (fun a => input hr (d a) (B a))) :
    N c m ∧ N c d ∧ Fast c (fun a => samples hr (d a) (B a)) := by
  unfold input at h
  have hs := splitUnary (splitUnary h).2
  exact ⟨hs.1,splitUnary hs.2⟩

variable {B : ∀ a, Block (Fin 1) (m a)} {i : ∀ a, Fin (m a)}
    {t : ∀ a, Fin (d a + 1)} {e : ∀ a, Pattern (m a)}

private theorem eval_one {m : ℕ} (B : Block (Fin 1) m) (i : Fin m) (x : ℚ) :
    (familyQ B 0 i).eval x = MvPolynomial.eval (fun _ => x) (atomAt B i).2 := by
  rw [familyQ,slice_eval]
  have he : Fin.cons x (0 : Fin 0 → ℚ) = (fun _ : Fin 1 => x) := by
    funext j
    have hj : j = 0 := by omega
    simp [hj]
  rw [he]
  rfl

theorem readRow (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a)))
    (ht : Key c t) :
    Fast c (fun a => point (MvPolynomial.eval (fun _ => ((t a).val : ℚ))) (B a)) := by
  have hs := (inputParts h).2.2
  simp only [samples,cube] at hs
  refine (hs.lookup ht).congr fun a => ?_
  have he (j : Fin 1) : j = 0 := Subsingleton.elim _ _
  have hf : (fun j : Fin 1 => (((Fin.cons (t a) Fin.elim0 : Fin 1 → Fin (d a + 1)) (j.castLE le_rfl)).val : ℚ)) =
      (fun _ : Fin 1 => ((t a).val : ℚ)) := by
    funext j
    rw [he j]
    rfl
  rw [hf]

theorem tag (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a))) (hi : Key c i) :
    Fast c (fun a => Block.tag (atomAt (B a) (i a)).1) :=
  (readPoint (readRow h (t := fun _ => 0) (N.fixed _ 0)) hi).first

theorem readValue (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a)))
    (hi : Key c i) (ht : Key c t) :
    Q c (fun a => (familyQ (B a) 0 (i a)).eval ((t a).val : ℚ)) := by
  simp only [eval_one]
  exact (readPoint (readRow h ht) hi).second

theorem family (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a))) :
    FamilyAccess c (fun a => familyQ (B a) 0) := by
  constructor
  intro β u r hr i hi
  refine CoeffAccess.interpolateGrid ((inputParts h).2.1.pull hr)
    (fun _ => (slice_degree _ _ _).trans (hd _ _ (List.get_mem _ _))) ?_
  intro γ v s hs t ht
  exact readValue (h.pull (hr.trans hs)) (hi.pull hs) ht

theorem moments_fast (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a)))
    (he : Fast c (fun a => table (fun i => word (e a i)))) :
    Q c (fun a => moments (B a) 0 (e a)) := by
  obtain ⟨hm,hn,_⟩ := inputParts h
  have hz : castPoint (0 : Fin 0 → ℚ) = 0 := Subsingleton.elim _ _
  rw [← hz]
  exact Uniform.moments_fast hd hm hn (family hd h) he

def momentWord {m : ℕ} (d : ℕ) (B : Block (Fin 1) m) (e : Pattern m) :=
  pair (input (R := 1) le_rfl d B) (table fun i => word (e i))

theorem moments_machine :
    ∃ (M : T) (k : ℕ), ∀ (m d : ℕ) (B : Block (Fin 1) m) (e : Pattern m),
      B.Bounded d → Runs M (momentWord d B e) (((momentWord d B e).length + 2)^k)
        (Binary.rational (moments B 0 e)) := by
  let J := Σ m : ℕ, Σ d : ℕ, {B : Block (Fin 1) m // B.Bounded d} × Pattern m
  let B : ∀ a : J, Block (Fin 1) a.1 := fun a => a.2.2.1.val
  let e : ∀ a : J, Pattern a.1 := fun a => a.2.2.2
  let c := Words.context (fun a : J => momentWord a.2.1 (B a) (e a))
  have h : Fast c (fun a => momentWord a.2.1 (B a) (e a)) := Fast.input _
  unfold momentWord at h
  obtain ⟨M,k,hk⟩ := moments_fast (B := B) (e := e)
    (fun a => a.2.2.1.property) h.first h.second
  exact ⟨M,k,fun _ _ B e hd => hk ⟨_,_,⟨B,hd⟩,e⟩⟩

end Grid
end FairPCA.Machine.Uniform
