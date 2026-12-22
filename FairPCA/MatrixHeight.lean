import FairPCA.Height

/-! # Coefficient bounds for polynomial matrices

The scalar weight controls both the sum of absolute coefficients and
the power of a common denominator. A dot product adds the weights and
pays once for the number of summands. A determinant pays for at most
n! signed products, including the empty product in dimension zero.
-/

namespace FairPCA.Height
open Matrix
variable {σ : Type} {m n p D w v b : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

def Mat (D : ℕ) (A : Matrix (Fin n) (Fin m) P(σ)) (w : ℕ) : Prop :=
  ∀ i j, Good D (A i j) w

theorem permutation_count (α : Type) [Fintype α] [DecidableEq α] :
    Fintype.card (Equiv.Perm α) ≤ 2 ^ (Fintype.card α * Fintype.card α) := by
  rw [Fintype.card_perm, pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

/-- The index type may be a subtype, as in the principal minors of a matrix. -/
theorem det {α : Type} [DecidableEq α] [Fintype α] {A : Matrix α α P(σ)}
    (hA : ∀ i j, Good D (A i j) w) :
    Good D A.det (Fintype.card α * w + Fintype.card α * Fintype.card α) := by
  rw [Matrix.det_apply']
  apply Good.sum
  · intro π _
    have h := Good.prod Finset.univ (fun i => A (π i) i) (fun i _ => hA _ _)
    rw [Finset.card_univ] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · simpa [hs] using h
    · simpa [hs] using h.neg
  · rw [Finset.card_univ]
    exact permutation_count _

private theorem card_fin (m : ℕ) : (Finset.univ : Finset (Fin m)).card ≤ 2 ^ m := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact Nat.lt_two_pow_self.le

namespace Mat

variable {A B : Matrix (Fin n) (Fin m) P(σ)}

theorem mono (hA : Mat D A w) (h : w ≤ v) : Mat D A v :=
  fun i j => (hA i j).mono h

theorem add (hA : Mat D A w) (hB : Mat D B w) : Mat D (A+B) (w+1) :=
  fun i j => (hA i j).add (hB i j)

theorem sub (hA : Mat D A w) (hB : Mat D B w) : Mat D (A-B) (w+1) :=
  fun i j => (hA i j).sub (hB i j)

theorem neg (hA : Mat D A w) : Mat D (-A) w :=
  fun i j => (hA i j).neg

theorem zero : Mat D (0 : Matrix (Fin n) (Fin m) P(σ)) 0 :=
  fun _ _ => Good.zero D

theorem one : Mat D (1 : Sq P(σ) n) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact Good.one D
  · exact Good.zero D

theorem diagonal {x : Fin n → P(σ)} (hx : ∀ i, Good D (x i) w) :
    Mat D (Matrix.diagonal x) w := by
  intro i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq] using hx i
  · rw [Matrix.diagonal_apply_ne _ h]
    exact (Good.zero D).mono (Nat.zero_le _)

theorem transpose (hA : Mat D A w) : Mat D Aᵀ w :=
  fun i j => hA j i

theorem mul {B : Matrix (Fin m) (Fin p) P(σ)} (hA : Mat D A w) (hB : Mat D B v) :
    Mat D (A*B) (w+v+m) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Good.sum _ _ (fun t _ => (hA i t).mul (hB t j)) (card_fin m)

theorem scale {c : P(σ)} (hA : Mat D A w) (hc : Good D c v) :
    Mat D (c • A) (w+v) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Nat.add_comm w v]
  exact hc.mul (hA i j)

theorem mulVec {x : Fin m → P(σ)} (hA : Mat D A w)
    (hx : ∀ t, Good D (x t) v) (i : Fin n) :
    Good D ((A *ᵥ x) i) (w+v+m) :=
  Good.sum Finset.univ (fun t => A i t * x t)
    (fun t _ => (hA i t).mul (hx t)) (card_fin m)

theorem sum {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin m) P(σ))
    (hf : ∀ t ∈ s, Mat D (f t) w) (hs : s.card ≤ 2^b) :
    Mat D (∑ t ∈ s, f t) (w+b) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Good.sum _ _ (fun t ht => hf t ht i j) hs

variable {M : Sq P(σ) n}

theorem pow (hM : Mat D M w) (e : ℕ) : Mat D (M^e) (e*(w+n)) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact one
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact ih.mul hM

theorem det (hM : Mat D M w) : Good D M.det (n*w+n*n) := by
  simpa only [Fintype.card_fin] using Height.det (A := M) hM

theorem adjugate (hM : Mat D M w) : Mat D M.adjugate (n*w+n*n) := by
  intro i j
  rw [Matrix.adjugate_apply]
  apply Mat.det
  intro r c
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · exact (Good.one D).mono (Nat.zero_le _)
    · exact (Good.zero D).mono (Nat.zero_le _)
  · exact hM _ _

theorem trace (hM : Mat D M w) : Good D M.trace (w+n) :=
  Good.sum Finset.univ (fun i => M i i) (fun i _ => hM i i) (card_fin n)

end Mat
end FairPCA.Height
