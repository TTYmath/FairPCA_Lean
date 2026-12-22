import FairPCA.TapeProjectLoop

/-! # Writing the exact result of local volume recovery

The entire selection, including unsuccessful searches and empty minors,
uses binary transducers. The last stage projects onto the selected columns.
The only supplied data are the dimensions, the bisection precision, and
the matrix of dyadic numerators as exact integers embedded in the rationals.
-/

namespace FairPCA.Machine.Uniform
open Tape FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α} {n d l : α → ℕ}

theorem zeroProjector (hn : N c n) :
    Fast c (fun a => Header.matrix (0 : Sq ℚ (n a))) := by
  have hz : ReadyMatrix c (fun a => (0 : Sq ℚ (n a))) :=
    assembleMatrix hn.fin _ (fun _ _ _ _ _ _ => Q.const _ 0)
  exact hz.header hn

theorem recoverProjector (hn : N c n) (hd : N c d) (hl : N c l)
    (T : ∀ a, Sq ℤ (n a)) (hT : Pivots.Input c T) :
    Fast c (fun a => Header.matrix
      (match (VolumeSearch.run VolumeSearch.FL.evaluator (T a) (d a) (l a+1)).key with
      | none => (0 : Sq ℚ (n a))
      | some p => VolumeSearch.finish ((T a).submatrix id p.2))) := by
  have hr := Pivots.run_fast VolumeSearch.FL.evaluator hT hn hd hl.succ
  refine Pivots.foundElim hr (fun a x => Header.matrix
    (match x with
    | none => (0 : Sq ℚ (n a))
    | some p => VolumeSearch.finish ((T a).submatrix id p.2))) (zeroProjector hn) ?_
  intro β u r hpull p hp
  refine finishProjector (hn.pull hpull) (hd.pull hpull)
    (fun b => (T (r b)).submatrix id (p b).2) ?_
  intro γ v s hs i j hi hj
  exact (hT.pull (hpull.trans hs)).get hi ((hp.pull hs).col hj)

theorem recoverDyadic (hn : N c n) (hd : N c d) (hl : N c l)
    (Y : ∀ a, Sq ℚ (n a))
    (hT : Pivots.Input c (fun a => VolumeSearch.clearDyadic (l a) (Y a))) :
    Fast c (fun a => Header.matrix (VolumeSearch.recover (d a) (l a) (Y a))) := by
  simp only [VolumeSearch.recover, VolumeSearch.FL.materialize_eq]
  refine (recoverProjector hn hd hl _ hT).congr ?_
  intro a
  cases (VolumeSearch.run VolumeSearch.FL.evaluator
    (VolumeSearch.clearDyadic (l a) (Y a)) (d a) (l a+1)).key <;> rfl

theorem recoverReady (hn : N c n) (hd : N c d) (hl : N c l)
    {Y : ∀ a, Sq ℚ (n a)} (hY : ReadyMatrix c Y)
    (hy : ∀ a, VolumeSearch.Dyadic (l a) (Y a)) :
    Fast c (fun a => Header.matrix (VolumeSearch.recover (d a) (l a) (Y a))) := by
  refine recoverDyadic hn hd hl Y ?_
  refine assembleMatrix hn.fin _ ?_
  intro β u r hr i j hi hj
  have hpow := (Q.const c 2).powN hl
  refine ((hpow.pull hr).mul ((hY.pull hr).get hi hj)).congr ?_
  intro b
  exact congrArg Binary.rational ((VolumeSearch.clear_spec (hy (r b))).2.2 (i b) (j b)).symm

end FairPCA.Machine.Uniform
