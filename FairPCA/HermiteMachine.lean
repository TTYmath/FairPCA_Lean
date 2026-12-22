import FairPCA.HermiteTape

/-! # One machine for all dense rational polynomial inputs

Each polynomial is a pair consisting of its unary degree and its rational
coefficient list in ascending order. The degree-zero code contains one
rational coefficient, including for the zero polynomial. The matrix is
returned as a table with explicit unary row and column indices.
-/

noncomputable section

namespace FairPCA.Hermite
open Polynomial Machine

def dense (p : ℚ[X]) : Tape.W :=
  Tape.pair (Binary.unary p.natDegree) (Binary.vector fun i : Fin (p.natDegree+1) =>
    Binary.rational (p.coeff i.val))

def input (f q : ℚ[X]) := Tape.pair (dense f) (dense q)

end FairPCA.Hermite

namespace FairPCA.Machine.Uniform
open Polynomial Tape

variable {α : Type} {c : Ctx α} {f q : α → ℚ[X]}

theorem dense_access (hf : Fast c (fun a => Hermite.dense (f a))) :
    N c (fun a => (f a).natDegree) ∧ CoeffAccess c f := by
  unfold Hermite.dense at hf
  have hd : N c (fun a => (f a).natDegree) := hf.first
  refine ⟨hd, ⟨?_⟩⟩
  intro β d r hr i hi
  let b := fun z => decide (i z ≤ (f (r z)).natDegree)
  have hb : Fast d (fun z => [b z]) := hi.le (hd.pull hr)
  let value := fun z => Binary.rational ((f (r z)).coeff (i z))
  have h : Fast d (fun z => if b z then value z else Binary.rational 0) := by
    apply hb.cases
    · have hp := Pull.restrict d (fun z => b z = true)
      apply ((hf.second.pull hr).pull hp).entry (hi.pull hp)
      intro z
      have hz : i z.val ≤ (f (r z.val)).natDegree := of_decide_eq_true z.property
      exact Layout.row_at (fun j => (f (r z.val)).coeff j.val)
        (⟨i z.val,Nat.lt_succ_of_le hz⟩ : Fin ((f (r z.val)).natDegree+1))
    · exact Fast.const _ _
  refine h.congr fun z => ?_
  unfold value b
  simp only [decide_eq_true_eq]
  split
  · rfl
  · rename_i h
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]

theorem hermite_dense_fast (h : Fast c (fun a => Hermite.input (f a) (q a))) :
    ReadyMatrix c (fun a => Hermite.matrix (f a) (q a)) := by
  unfold Hermite.input at h
  obtain ⟨hn, hf⟩ := dense_access h.first
  obtain ⟨hm, hq⟩ := dense_access h.second
  exact hermite_matrix_fast hn hm hf hq

/-- One finite transducer and one exponent independent of degree, coefficients,
multiplicities, and the number of real roots. -/
theorem hermite_machine :
    ∃ (M : Tape.T) (k : ℕ), ∀ f q : ℚ[X],
      Tape.Runs M (Hermite.input f q) (((Hermite.input f q).length + 2)^k)
        (mat (Hermite.matrix f q)) := by
  let ctx := Words.context (fun p : ℚ[X] × ℚ[X] => Hermite.input p.1 p.2)
  obtain ⟨M,k,h⟩ := hermite_dense_fast (f := Prod.fst) (q := Prod.snd)
    (c := ctx) (Fast.input ctx)
  exact ⟨M,k,fun f q => h (f,q)⟩

end FairPCA.Machine.Uniform
