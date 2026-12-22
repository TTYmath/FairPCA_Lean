import FairPCA.RecBase

/-! # Access to rows of padded input tables

The table has a fixed number of axes. Read one row by successive lookups
and set the unused coordinates to zero. In particular reading the origin
recovers all the comparison tags, even for a zero-dimensional instance.
-/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Tape Projection Systems Sample

def Reads (R : ℕ) : Prop :=
  ∀ {α : Type} {c : Ctx α} {r : ℕ} {m d : α → ℕ} {B : ∀ a, Family r (m a)} (hr : r ≤ R),
    N c m → N c d → (∀ a, (B a).Bounded (d a)) →
    Fast c (fun a => Grid.input hr (d a) (B a)) → Access c B

variable {α : Type} {c : Ctx α} {r R : ℕ} {m d : α → ℕ}

theorem readCube {n : α → ℕ} {f : ∀ a, (Fin R → Fin (n a)) → W}
    {t : ∀ a, Fin R → Fin (n a)} (h : Fast c (fun a => Grid.cube R (f a)))
    (ht : ∀ i, Key c (fun a => t a i)) : Fast c (fun a => f a (t a)) := by
  induction R with
  | zero =>
    refine h.congr fun a => ?_
    rw [Grid.cube,show Fin.elim0 = t a from Subsingleton.elim _ _]
  | succ R ih =>
    simp only [Grid.cube] at h
    let g (a : α) (s : Fin R → Fin (n a)) := f a (Fin.cons (t a 0) s)
    have hg : Fast c (fun a => Grid.cube R (g a)) := h.lookup (ht 0)
    refine (ih (t := fun a => Fin.tail (t a)) hg (fun i => ht i.succ)).congr ?_
    intro a
    simp only [g,Fin.cons_self_tail]

variable {B : ∀ a, Family r (m a)} {hr : r ≤ R}

theorem readRow (h : Fast c (fun a => Grid.input hr (d a) (B a)))
    {t : ∀ a, Fin r → Fin (d a + 1)} (ht : ∀ i, Key c (fun a => t a i)) :
    Fast c (fun a => Grid.point (MvPolynomial.eval (fun i => ((t a i).val : ℚ))) (B a)) := by
  let z := fun a (j : Fin R) => if hj : j.val < r then t a ⟨j.val,hj⟩ else 0
  have hz (i : Fin R) : Key c (fun a => z a i) := by
    by_cases hi : i.val < r
    · simpa only [z,dif_pos hi] using ht ⟨_,hi⟩
    · simpa only [z,dif_neg hi] using
        (show Key c (fun a => (0 : Fin (d a + 1))) from N.fixed c 0)
  have hs := (Grid.inputParts h).2.2
  unfold Grid.samples at hs
  exact (readCube hs hz).congr (fun a => by simp [z])

theorem readTag (h : Fast c (fun a => Grid.input hr (d a) (B a)))
    {i : ∀ a, Fin (m a)} (hi : Key c i) :
    Fast c (fun a => Block.tag (atomAt (B a) (i a)).1) :=
  (Grid.readPoint (readRow h (t := fun _ _ => 0) (fun _ => N.fixed _ 0)) hi).first

end FairPCA.Machine.Uniform.RecSigns
