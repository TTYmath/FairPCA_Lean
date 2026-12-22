import FairPCA.TapeRadius
import FairPCA.TapeNat
import FairPCA.ReplyFormula

/-! Access to the latest query and to completed searches from the actual
three-bit stack frames used by the driver. No consistency condition is
imposed on the Boolean replies. -/
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

open Complexity (Problem)
open Bisection

def replyCode (b : Bool) : W := [b,false]

theorem skipReply : Skips replyCode := by
  intro β d x t h
  exact Fast.tail (b := fun _ => false) (Fast.tail (b := x) (x := fun a => false :: t a) h)

theorem record_eq (t bs : W) :
    Plan.record (false::t) bs = marked replyCode bs.reverse ++ t := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [Plan.record_snoc,List.reverse_append,List.reverse_singleton,ih]
    rfl

variable {bs t : α → W} {i : α → ℕ}

theorem recordParts (h : Fast c (fun a => Plan.record (false :: t a) (bs a))) :
    N c (fun a => (bs a).length) ∧ Fast c (fun a => false :: t a) := by
  simp only [record_eq] at h
  obtain ⟨hl,ht⟩ := splitMarked skipReply h
  exact ⟨by simpa using hl, Fast.cons (b := fun _ => false) (Fast.const _ _) ht⟩

theorem readReply (h : Fast c (fun a => Plan.record (false :: t a) (bs a)))
    (hi : N c i) (hl : ∀ a, i a < (bs a).length) :
    Fast c (fun a => [(bs a)[i a]'(hl a)]) := by
  have hn := (recordParts h).1.sub hi.succ
  simp only [record_eq] at h
  let j a := (bs a).length - (i a+1)
  have hy : Fast c (fun a => true :: (bs a)[i a]'(hl a) :: false ::
      (marked replyCode ((bs a).reverse.drop (j a + 1)) ++ t a)) := by
    refine (readMarked skipReply h hn).second.congr fun a => ?_
    have hh := hl a
    have hj : j a < (bs a).reverse.length := by simp only [j,List.length_reverse]; omega
    change marked replyCode ((bs a).reverse.drop (j a)) ++ _ = _
    rw [List.drop_eq_getElem_cons hj,List.getElem_reverse]
    simp only [show (bs a).length - 1 - j a = i a by unfold j; omega]
    rfl
  exact hy.tail.head

theorem readBit (h : Fast c (fun a => Plan.record (false :: t a) (bs a)))
    (hi : N c i) :
    Fast c (fun a => [Reply.bit (bs a ++ [true]) (i a)]) := by
  have hn := (recordParts h).1
  have he : Fast c (fun a => if decide (i a < (bs a).length) then
      [Reply.bit (bs a ++ [true]) (i a)] else [decide (i a = (bs a).length)]) := by
    apply (hi.lt hn).cases
    · have hp := Pull.restrict c (fun a => decide (i a < (bs a).length) = true)
      refine (readReply (h.pull hp) (hi.pull hp)
        (fun a => of_decide_eq_true a.property)).congr fun a => ?_
      have ha : i a.val < (bs a.val).length := of_decide_eq_true a.property
      simp [Reply.bit,List.getElem?_append_left ha,ha]
    · exact (hi.eq hn).pull (Pull.restrict _ _)
  refine he.congr fun a => ?_
  by_cases ha : i a < (bs a).length
  · simp [ha]
  · rcases (le_of_not_gt ha).eq_or_lt with h₁ | h₁
    · simp [Reply.bit,← h₁]
    · have hn : (bs a ++ [true]).length ≤ i a := by simp; omega
      simp [Reply.bit,ha,h₁.ne',List.getElem?_eq_none hn]

theorem readFraction (h : Fast c (fun a => Plan.record (false :: t a) (bs a)))
    {o l : α → ℕ} (ho : N c o) (hl : N c l) :
    Q c (fun a => Reply.fraction ((bs a ++ [true]).drop (o a)) (l a)) := by
  simp only [Reply.fraction,Reply.bit,List.getElem?_drop]
  refine Q.sum hl.fin (fun a j => if Reply.bit (bs a ++ [true]) (o a + j.val)
    then 1 / (2 : ℚ)^(j.val+1) else 0) ?_
  intro β d r hr j hj
  have hv := (Q.const d 1).div ((Q.const d 2).powN hj.val.succ)
  have hb := readBit (h.pull hr) ((ho.pull hr).add hj.val)
  exact (hb.cond hv (Q.const d 0)).congr fun a => by dsimp only; split <;> rfl

variable {k : ℕ} {p : α → Problem k} {q : ∀ a, Thresholds (p a).size.n}

theorem header_of_record (h : Fast c (fun a => Plan.record (p a).header (bs a))) :
    Fast c (fun a => (p a).header) := by
  unfold Complexity.Problem.header at h
  exact (recordParts h).2

theorem readThresholds (h : Fast c (fun a => Plan.record (p a).header (bs a)))
    (hv : ∀ a, Reply.View (p a).tree (bs a) (q a)) :
    Q c (fun a => q a none) ∧ ReadyMatrix c (fun a => readMatrix (q a)) := by
  have hh := readHeader (p := p) (header_of_record h)
  have he (a : α) := Reply.view_search (n := (p a).size.n) (R := (p a).code.radius)
    (m := valueSteps (p a).code.radius (p a).size.t)
    (l := FairPCA.Fast.entryBits (p a).size.n (p a).size.d (p a).code.radius (p a).size.t)
    (bs := bs a) (q := q a) (hv a)
  unfold Complexity.Problem.header at h
  constructor
  · have ht := readFraction h (N.fixed c 0) hh.valueSteps
    simp only [List.drop_zero] at ht
    simp only [he,Reply.thresholds]
    exact hh.radius.neg.add (((Q.const c 2).mul hh.radius).mul ht)
  · refine assembleMatrix hh.n.fin _ ?_
    intro β d r hr i j hi hj
    have ho := (hh.valueSteps.pull hr).add
      (((hi.val.mul (hh.n.pull hr)).add hj.val).mul (hh.entryBits.pull hr))
    have ht := readFraction (h.pull hr) ho (hh.entryBits.pull hr)
    simp only [readMatrix,Matrix.of_apply,he,Reply.thresholds]
    exact (Q.const d (-2)).add ((Q.const d 4).mul ht)

end FairPCA.Machine.Uniform

