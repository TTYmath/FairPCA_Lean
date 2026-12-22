import FairPCA.Basic

/-! # Total degree of polynomial matrices

Degree bounds hold entrywise. A sum uses the largest degree among
its terms, while a product of matrices adds the two degree bounds.
-/

namespace FairPCA.Degree
open Matrix MvPolynomial
variable {σ : Type} {m n p d e : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

def Mat (A : Matrix (Fin n) (Fin m) P(σ)) (d : ℕ) : Prop :=
  ∀ i j, (A i j).totalDegree ≤ d

theorem prod {α : Type} {s : Finset α} {f : α → P(σ)}
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card * d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa only [smul_eq_mul] using
    Finset.sum_le_card_nsmul s (fun i => (f i).totalDegree) d hf

/-- Allow arbitrary finite index sets, including principal minors. -/
theorem det {α : Type} [DecidableEq α] [Fintype α] {A : Matrix α α P(σ)}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ Fintype.card α * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  have h : (∏ i, A (π i) i).totalDegree ≤ Fintype.card α * d := by
    rw [← Finset.card_univ]
    exact prod (fun i _ => hA _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;>
    simpa [hs, totalDegree_neg] using h

namespace Mat

variable {A B : Matrix (Fin n) (Fin m) P(σ)}

theorem mono (hA : Mat A d) (h : d ≤ e) : Mat A e :=
  fun i j => (hA i j).trans h

theorem add (hA : Mat A d) (hB : Mat B d) : Mat (A+B) d :=
  fun i j => (totalDegree_add _ _).trans (max_le (hA i j) (hB i j))

theorem sub (hA : Mat A d) (hB : Mat B d) : Mat (A-B) d :=
  fun i j => (totalDegree_sub _ _).trans (max_le (hA i j) (hB i j))

theorem neg (hA : Mat A d) : Mat (-A) d := by
  intro i j
  rw [Matrix.neg_apply, totalDegree_neg]
  exact hA i j

theorem one : Mat (1 : Sq P(σ) n) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem transpose (hA : Mat A d) : Mat Aᵀ d :=
  fun i j => hA j i

theorem mul {D : Matrix (Fin m) (Fin p) P(σ)} (hA : Mat A d) (hD : Mat D e) :
    Mat (A*D) (d+e) := by
  intro i j
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun t _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hA i t) (hD t j))

theorem scale {c : P(σ)} (hA : Mat A d) (hc : c.totalDegree ≤ e) :
    Mat (c • A) (d+e) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Nat.add_comm d e]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hc (hA i j))

theorem mulVec {x : Fin m → P(σ)} (hA : Mat A d)
    (hx : ∀ t, (x t).totalDegree ≤ e) (i : Fin n) :
    ((A *ᵥ x) i).totalDegree ≤ d + e :=
  totalDegree_finsetSum_le fun t _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hA i t) (hx t))

variable {M : Sq P(σ) n}

theorem pow (hM : Mat M d) (e : ℕ) : Mat (M^e) (e*d) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact one
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hM

theorem det (hM : Mat M d) : M.det.totalDegree ≤ n*d := by
  simpa only [Fintype.card_fin] using Degree.det (A := M) hM

theorem adjugate (hM : Mat M d) : Mat M.adjugate (n*d) := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply Mat.det
  intro r c
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split <;> simp
  · exact hM _ _

theorem trace (hM : Mat M d) : M.trace.totalDegree ≤ d :=
  totalDegree_finsetSum_le fun i _ => hM i i

end Mat
end FairPCA.Degree
