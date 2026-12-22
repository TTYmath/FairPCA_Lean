import FairPCA.Witness
import FairPCA.Coordinates

/-!
# From a common eigenbasis to correction frames and their coordinates

The witness may use any orthogonal diagonalization. Removing the skipped
columns above the cutoff and adding the selected columns below the cutoff
produces two rectangular matrices. The final result recovers each eigenframe
from small coordinate vectors even if some eigenvalues are repeated.
-/

noncomputable section
namespace FairPCA
open Matrix Finset
variable {n k a : ℕ} {M : (Fin k → ℝ) → Sq ℝ n} {W R δ : ℝ}

namespace Witness

private def idx (T : Finset (Fin n)) (i : Fin T.card) : Fin n :=
  (T.equivFin.symm i).val

private theorem idx_mem (T : Finset (Fin n)) (i : Fin T.card) : idx T i ∈ T :=
  (T.equivFin.symm i).property

private def cols (U : Sq ℝ n) (T : Finset (Fin n)) : Matrix (Fin n) (Fin T.card) ℝ :=
  U.submatrix id (idx T)

private theorem cols_orthogonal {U : Sq ℝ n} (ho : U * U.transpose = 1)
    (T : Finset (Fin n)) : (cols U T).transpose * cols U T = 1 := by
  have hi : Function.Injective (idx T) := fun _ _ h =>
    T.equivFin.symm.injective (Subtype.ext h)
  ext i j
  change U.col (idx T i) ⬝ᵥ U.col (idx T j) = _
  simp only [orthogonal_col_dotProduct ho, hi.eq_iff, Matrix.one_apply]

private theorem cols_projector (U : Sq ℝ n) (T : Finset (Fin n)) :
    cols U T * (cols U T).transpose = ∑ i ∈ T, vecMulVec (U.col i) (U.col i) := by
  ext l j
  rw [Matrix.mul_apply, Matrix.sum_apply, ← T.sum_attach, Finset.attach_eq_univ]
  exact T.equivFin.symm.sum_comp (fun i : T => U l i.val * U j i.val)

private theorem cols_eigen (x : Witness M W R δ) (T : Finset (Fin n)) :
    x.shift * cols x.U T = cols x.U T * diagonal (fun i => x.β (idx T i) - x.θ) := by
  have h : x.shift * x.U = x.U * diagonal (fun i => x.β i - x.θ) := by
    rw [shift, Matrix.sub_mul, x.diagonalizes, Matrix.mul_assoc _ x.U.transpose x.U,
      mul_eq_one_comm.mp x.orth, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
    ring
  ext i j
  have hij := congrArg (fun A : Sq ℝ n => A i (idx T j)) h
  rw [Matrix.mul_diagonal] at hij ⊢
  exact hij

/-- The two correction frames suffice to represent the entire correction.
Both empty-frame cases are included. -/
theorem frames (x : Witness M W R δ) (hδ : 0 < δ) :
    ∃ a b : ℕ, a+b ≤ k+1 ∧
      ∃ (X : Matrix (Fin n) (Fin a) ℝ) (Y : Matrix (Fin n) (Fin b) ℝ)
        (μ : Fin a → ℝ) (ν : Fin b → ℝ),
        X.transpose * X = 1 ∧ Y.transpose * Y = 1 ∧
        (∀ i, 0 < μ i) ∧ (∀ i, ν i < 0) ∧
        x.shift * X = X * diagonal μ ∧ x.shift * Y = Y * diagonal ν ∧
        x.correction = -(X * X.transpose) + Y * Y.transpose := by
  let H := above x.β x.θ
  let A := H \ x.T
  let B := x.T \ H
  refine ⟨A.card, B.card, x.few, cols x.U A, cols x.U B,
    fun i => x.β (idx A i) - x.θ, fun i => x.β (idx B i) - x.θ,
    cols_orthogonal x.orth A, cols_orthogonal x.orth B, ?_, ?_,
    cols_eigen x A, cols_eigen x B, ?_⟩
  · intro i
    exact sub_pos.mpr (mem_above.mp (mem_sdiff.mp (idx_mem A i)).1)
  · intro i
    have hle := le_of_not_gt (mt mem_above.mpr (mem_sdiff.mp (idx_mem B i)).2)
    exact lt_of_le_of_ne (sub_nonpos.mpr hle) (abs_pos.mp (hδ.trans (x.gap _)))
  · rw [cols_projector, cols_projector, correction, Matrix.mul_sub, Matrix.sub_mul,
      rotated_coordProj_corrections x.U x.T H]
    unfold A B H
    abel

end Witness

/-- A matrix eigenframe equation implies the corresponding shifted null
equation for every column. -/
theorem frame_col_kernel {A : Sq ℝ n} {X : Matrix (Fin n) (Fin a) ℝ}
    {μ : Fin a → ℝ} (hx : A * X = X * diagonal μ) (i : Fin a) :
    (A - μ i • (1 : Sq ℝ n)) *ᵥ X.col i = 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  funext j
  change (A * X) j i = μ i * X j i
  rw [hx, Matrix.mul_diagonal, mul_comm]

/-- Each column of a frame needs min(n,k+1) real coordinates.
The discrete coordinate choices are independent across columns. -/
theorem frame_coordinates_of_rank {A : Sq ℝ n} (hsym : A.transpose = A)
    (hrank : ∀ μ : ℝ, n-k-1 ≤ (A - μ • (1 : Sq ℝ n)).rank)
    (X : Matrix (Fin n) (Fin a) ℝ) (μ : Fin a → ℝ) (hx : A * X = X * diagonal μ) :
    ∃ e : Fin a → (Fin (min n (k+1)) ↪o Fin n),
      ∃ z : Fin a → Fin (min n (k+1)) → ℝ, ∀ i,
        let E := coordinateColumns (e i)
        let S := correctionMatrix (A - μ i • (1 : Sq ℝ n)) E
        S.PosDef ∧ X.col i = S⁻¹ *ᵥ (E *ᵥ z i) := by
  have hs (i : Fin a) : (A - μ i • (1 : Sq ℝ n)).transpose = A - μ i • (1 : Sq ℝ n) := by
    rw [transpose_sub, hsym, transpose_smul, transpose_one]
  choose e he using fun i => correction_coordinates_of_rank (hs i) (hrank (μ i))
  refine ⟨e, fun i => (coordinateColumns (e i)).transpose *ᵥ X.col i, ?_⟩
  intro i
  exact ⟨(he i).1, (he i).2 _ (frame_col_kernel hx i)⟩

end FairPCA
