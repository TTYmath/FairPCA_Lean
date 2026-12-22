import FairPCA.MinorCompute

/-! A bounded executable search over dyadic perturbations. -/

namespace FairPCA.Perturb
open Matrix
variable {n k L : ℕ}

/-- At most 1 + (n−k−1)·choose(n,k+1) candidate exponents are tested. -/
def exponentList (n k a₀ : ℕ) :=
  List.range' a₀ ((n - k - 1) * n.choose (k + 1) + 1)

theorem exponentList_length (n k a₀ : ℕ) :
    (exponentList n k a₀).length ≤ n * n ^ (k + 1) + 1 := by
  rw [exponentList, List.length_range']
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _)) _

theorem mem_exponentList {a a₀ : ℕ} :
    a ∈ exponentList n k a₀ ↔ a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) := by
  simp only [exponentList, List.mem_range', one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨a - a₀, by omega, by omega⟩

def goodExponent (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a : ℕ) : Bool :=
  decide (certificateDet (rationalFamily C B) (k + 1) a ≠ 0)

theorem goodExponent_iff (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a : ℕ) (hn : k + 1 < n) :
    goodExponent C B a = true ↔
      (testPoly (diagPowers n (k+2)) (family (toReal C) (fun i => toReal (B i)))
        (probe (k+2) (r := n - k - 1))).eval ((2 : ℝ) ^ a) ≠ 0 := by
  rw [goodExponent, decide_eq_true_eq,
    certificateDet_ne_zero_iff _ _ (r := n - k - 1) (by omega), realFamily_eq]

/-- Return the first successful perturbation exponent. Small dimensions have a
vacuous rank requirement and need no determinant evaluations. -/
def chooseExponent (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) : ℕ :=
  if k + 1 < n then
    ((exponentList n k a₀).find? (goodExponent C B)).getD a₀
  else a₀

theorem chooseExponent_spec (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) :
    let a := chooseExponent C B a₀
    a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) ∧
      (k + 1 < n → goodExponent C B a = true) := by
  unfold chooseExponent
  split
  next hn =>
    cases hf : (exponentList n k a₀).find? (goodExponent C B) with
    | some a =>
      obtain ⟨hl, hu⟩ := mem_exponentList.mp (List.mem_of_find?_eq_some hf)
      exact ⟨hl, hu, fun _ => List.find?_some hf⟩
    | none =>
      obtain ⟨a, hl, hu, ht, _⟩ := bounded_dyadic_rank (r := n - k - 1)
        (family (toReal C) (fun i => toReal (B i))) (by omega) a₀
      have hc : n.choose (n - k - 1) = n.choose (k + 1) := by
        rw [Nat.sub_sub, Nat.choose_symm hn.le]
      rw [hc] at hu
      exact False.elim ((List.find?_eq_none.mp hf) a (mem_exponentList.mpr ⟨hl, hu⟩)
        ((goodExponent_iff C B a hn).mpr ht))
  next => exact ⟨le_rfl, by omega, fun h => by contradiction⟩

theorem chooseExponent_rank (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ)
    (w : Fin k → ℝ) (μ : ℝ) :
    n - k - 1 ≤ (perturbed (toReal C) (fun i => toReal (B i))
      ((1 / 2 : ℝ) ^ chooseExponent C B a₀) w - μ • (1 : Sq ℝ n)).rank := by
  by_cases hn : k + 1 < n
  · have ht := (goodExponent_iff C B _ hn).mp ((chooseExponent_spec C B a₀).2.2 hn)
    have hr := dyadic_rank_of_test _ (by omega) _ ht
      (weights ((1 / 2 : ℝ) ^ chooseExponent C B a₀) μ w) (weights_ne_zero _ _ _)
    rwa [pencil_shift _ _ (by positivity)] at hr
  · omega

theorem chooseExponent_minor (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ)
    (hC : ∀ i j, RatBits L (C i j)) (hB : ∀ t i j, RatBits L (B t i j))
    (hn : k + 1 < n) (w : Fin k → ℝ) (μ : ℝ) :
    ∃ S : Samples n (n - k - 1), (1 / 2 : ℝ) ^ minorBits n k L a₀ ≤
      |principalMinor (perturbed (toReal C) (fun i => toReal (B i))
        ((1 / 2 : ℝ) ^ chooseExponent C B a₀) w - μ • (1 : Sq ℝ n)) S| := by
  obtain ⟨_, hu, ht⟩ := chooseExponent_spec C B a₀
  exact dyadic_minor_at C B a₀ _ (by omega) hC hB hu ((goodExponent_iff C B _ hn).mp (ht hn)) w μ

end FairPCA.Perturb
