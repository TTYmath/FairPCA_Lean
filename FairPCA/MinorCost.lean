import FairPCA.MinorSearch
import FairPCA.VolumeSizes

/-!
Arithmetic accounting for the perturbation search. The sublist recursion is the
one in List.sublistsLenAux underlying Finset.powersetCard. The arithmetic count
charges scalar operations for each entry of each materialized matrix, including
repeated evaluation of a common denominator. Indexing and data movement are
separate from this arithmetic count.
-/

namespace FairPCA.Perturb
open Matrix
variable {n k m q L a A : ℕ}

/-- Recursive visits in fixed-length sublist enumeration. -/
def sublistVisits : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | q + 1, n + 1 => 1 + sublistVisits (q + 1) n + sublistVisits q n

theorem sublistVisits_bound (n q : ℕ) :
    sublistVisits q n + 1 ≤ 2 * (n + 1) ^ q := by
  induction n generalizing q with
  | zero => cases q <;> simp [sublistVisits]
  | succ n ih =>
    cases q with
    | zero => simp [sublistVisits]
    | succ q =>
      rw [sublistVisits]
      have he : 2 * (n + 1) ^ (q + 1) + 2 * (n + 1) ^ q ≤ 2 * (n + 1 + 1) ^ (q + 1) := by
        rw [pow_succ, pow_succ (n + 1 + 1)]
        calc
          _ = 2 * (n + 1) ^ q * (n + 1 + 1) := by ring
          _ ≤ _ := by rw [← mul_assoc]; gcongr; omega
      have := ih q
      have := ih (q + 1)
      omega

/-- Node-coefficient recursion. Two arithmetic operations per internal node
are sufficient for multiplication by i+1 and subtraction. -/
def coeffOps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l+1, 0 => 3 + coeffOps l 0
  | l+1, j+1 => 3 + coeffOps l j + coeffOps l (j+1)

theorem coeffOps_bound (l j : ℕ) : coeffOps l j + 3 ≤ 3 * 2 ^ l := by
  induction l generalizing j with
  | zero => simp [coeffOps]
  | succ l ih =>
    rw [pow_succ]
    cases j with
    | zero => rw [coeffOps]; have := ih 0; omega
    | succ j => rw [coeffOps]; have := ih j; have := ih (j+1); omega

/-- One n-square product, one trace, one division and one scaled subtraction
for each of n rounds of FL.compute. -/
def detOps (n : ℕ) := n * (2 * n ^ 3 + n + 1 + 2 * n ^ 2)

/-- The cost charged per pencil entry. Powers are charged by the exponent.
Each denominator product is charged once per summand, even if shared. -/
def entryOps (n m q a : ℕ) :=
  m * (2 * (m * (n * n)) + m + a + 3 * 2 ^ q + 12)

/-- All inner minors followed by a single outer determinant and zero test. -/
def candidateOps (n m q a N r : ℕ) :=
  N ^ 2 * (r ^ 2 * entryOps n m q a + detOps r) + detOps N + 1

/-- The tests actually visited by find?, including the first successful one. -/
def testsVisited (p : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: l => if p a then 1 else 1 + testsVisited p l

theorem testsVisited_le (p : ℕ → Bool) (l : List ℕ) :
    testsVisited p l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [testsVisited, List.length_cons]
    split <;> omega

def searchOps (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) :=
  if k + 1 < n then
    testsVisited (goodExponent C B) (exponentList n k a₀) *
      candidateOps n (k+2) (k+1) (a₀ + (n-k-1) * n.choose (k+1))
        (Fintype.card (Samples n (k+1))) (n-k-1)
  else 0

def searchBudget (n k a₀ : ℕ) :=
  (n * n^(k+1) + 1) * candidateOps n (k+2) (k+1) (a₀ + n * n^(k+1)) (n^(k+1)) n

theorem searchOps_le (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) :
    searchOps C B a₀ ≤ searchBudget n k a₀ := by
  unfold searchOps searchBudget
  split
  · apply Nat.mul_le_mul ((testsVisited_le _ _).trans (exponentList_length n k a₀))
    rw [samples_card]
    have hc := Nat.choose_le_pow n (k + 1)
    have hr : n - k - 1 ≤ n := by omega
    unfold candidateOps entryOps detOps
    gcongr
  · exact Nat.zero_le _

/-- All denominator products, including arbitrary partial products. -/
theorem entryDen_product (H : Fin m → Sq ℚ n)
    (hd : ∀ t i j, (H t i j).den ≤ 2 ^ L) (s : Finset (InputIndex n m)) :
    (∏ p ∈ s, entryDen H p) ≤ 2 ^ (L * (m * (n * n))) := by
  have hs : s.card ≤ m * (n * n) := by
    simpa [InputIndex] using s.card_le_univ
  refine (Finset.prod_le_prod (fun p _ => Nat.zero_le _) (fun p _ =>
    hd p.1 p.2.1 p.2.2)).trans ?_
  rw [Finset.prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs)

theorem family_den_bound (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (hC : ∀ i j, RatBits L (C i j)) (hB : ∀ t i j, RatBits L (B t i j))
    (t : Fin (k+2)) (i j : Fin n) : (rationalFamily C B t i j).den ≤ 2 ^ L := by
  cases t using Fin.cases with
  | zero =>
    simp only [rationalFamily, Fin.cons_zero, Matrix.one_apply]
    split <;> simp [Nat.one_le_pow]
  | succ t =>
    have h : RatBits L (rationalFamily C B t.succ i j) := by
      cases t using Fin.cases with
      | zero => exact hC i j
      | succ t => exact hB t i j
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) h.2)

def integerFamilyBits (n m L A : ℕ) := L * (m * (n*n)) + (n*m + (A+L) + 1)
def integerPencilBits (n m L A : ℕ) := m + (integerFamilyBits n m L A + (n+1)*n)

theorem integerFamily_bound (H : Fin m → Sq ℚ n)
    (hd : ∀ t i j, (H t i j).den ≤ 2 ^ L)
    (hf : ∀ t i j, SmallEntry L (realFamily H t i j)) (ha : a ≤ A)
    (t : Fin m) (i j : Fin n) :
    |integerFamily H a t i j| ≤ (2 : ℤ) ^ integerFamilyBits n m L A := by
  have hden : |(commonDen H : ℝ)| ≤ 2 ^ (L * (m*(n*n))) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast entryDen_product H hd Finset.univ
  have he : |(2 : ℝ) ^ a| ≤ 2 ^ A := by rw [abs_of_pos (by positivity)]; exact exp_mono ha
  have h : |(integerFamily H a t i j : ℝ)| ≤ 2 ^ integerFamilyBits n m L A := by
    rw [integerFamily_real]
    exact abs_mul_exp hden (abs_add_exp (diagPowers_height t i j).2
      (abs_mul_exp he (hf t i j).1))
  exact_mod_cast h

theorem pencil_partial_bound (H : Fin m → Sq ℚ n)
    (hd : ∀ t i j, (H t i j).den ≤ 2 ^ L)
    (hf : ∀ t i j, SmallEntry L (realFamily H t i j)) (ha : a ≤ A)
    (T : Samples n q) (i j : Fin n) (s : Finset (Fin m)) :
    |∑ t ∈ s, integerFamily H a t i j * probeZ T t.val| ≤
      (2 : ℤ) ^ integerPencilBits n m L A := by
  apply VolumeSearch.partial_sum_bound
  intro t
  rw [abs_mul, pow_add]
  refine mul_le_mul (integerFamily_bound H hd hf ha t i j) ?_ (abs_nonneg _) (by positivity)
  have hq : q ≤ n := by simpa only [sample_size, Fintype.card_fin] using T.val.card_le_univ
  have hp := (probe_height (complementEquiv (r := n - q) (by omega) T) t).2
  rw [← probeZ_real] at hp
  exact_mod_cast hp

/-- Bound on the integer determinant evaluator, independent of index ordering. -/
theorem finiteDet_bound {ι : Type} [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℤ}
    {d b : ℕ} (h : ∀ i j, |M i j| ≤ (2 : ℤ) ^ b) (hc : Fintype.card ι ≤ d) :
    |finiteDet M| ≤ (2 : ℤ) ^ ((d+b)*d) := by
  let e := (Fintype.equivFin ι).symm
  rw [finiteDet_correct, ← Matrix.det_submatrix_equiv_self e M]
  refine (VolumeSearch.height_det (A := M.submatrix e e)
    (show VolumeSearch.Height _ b from fun i j => h (e i) (e j))).trans ?_
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (Nat.add_le_add_right hc _) hc)

/-- The bound covers every materialized submatrix and every partial dot product
and trace in the integer recurrence, for any ordering of its rows and columns. -/
theorem finiteDet_round {ι : Type} [DecidableEq ι] [Fintype ι] {M : Matrix ι ι ℤ}
    {d b : ℕ} (h : ∀ i j, |M i j| ≤ (2 : ℤ) ^ b) (e : Fin d ≃ ι) {l : ℕ} (hl : l < d) :
    let X := M.submatrix e e
    let prev := (VolumeSearch.FL.compute X l).1
    let prod := X * prev
    let U := (2 : ℤ) ^ VolumeSearch.FL.stateBits d b d
    (∀ i j S, |∑ r ∈ S, X i r * prev r j| ≤ U) ∧
    (∀ S, |∑ r ∈ S, prod r r| ≤ U) ∧
    (VolumeSearch.FL.compute X (l+1)).2 * ((l:ℤ)+1) = prod.trace ∧
    |(VolumeSearch.FL.compute X (l+1)).2| ≤ U ∧
    VolumeSearch.Height (VolumeSearch.FL.compute X (l+1)).1 (VolumeSearch.FL.stateBits d b d) :=
  VolumeSearch.FL.round_height
    (show VolumeSearch.Height (M.submatrix e e) b from fun i j => h (e i) (e j)) hl

def integerTestBits (n m L A : ℕ) := (n + integerPencilBits n m L A) * n

theorem integerTest_bound (H : Fin m → Sq ℚ n)
    (hd : ∀ t i j, (H t i j).den ≤ 2 ^ L)
    (hf : ∀ t i j, SmallEntry L (realFamily H t i j)) (ha : a ≤ A)
    (T S : Samples n q) :
    |integerTest H a q T S| ≤ (2 : ℤ) ^ integerTestBits n m L A := by
  have hc : Fintype.card ↥(S.valᶜ) ≤ n := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    omega
  exact finiteDet_bound (fun i j => pencil_partial_bound H hd hf ha T i.val j.val Finset.univ) hc

def certificateBits (n k L a₀ : ℕ) :=
  let N := n ^ (k+1)
  let A := a₀ + n * N
  (N + integerTestBits n (k+2) L A) * N

theorem certificateDet_bound (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (hC : ∀ i j, RatBits L (C i j)) (hB : ∀ t i j, RatBits L (B t i j))
    {a₀ : ℕ} (ha : a ∈ exponentList n k a₀) :
    |certificateDet (rationalFamily C B) (k+1) a| ≤ (2 : ℤ) ^ certificateBits n k L a₀ := by
  have he : a ≤ a₀ + n * n ^ (k+1) := (mem_exponentList.mp ha).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _)) _)
  have hf : ∀ t i j, SmallEntry L (realFamily (rationalFamily C B) t i j) := by
    rw [realFamily_eq]
    exact family_small C B hC hB
  exact finiteDet_bound (integerTest_bound _ (family_den_bound C B hC hB) hf he)
    ((samples_card n (k+1)).le.trans (Nat.choose_le_pow _ _))

end FairPCA.Perturb
