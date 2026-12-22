import FairPCA.Filter

/-!
# Size of the fixed-dimensional search and charge for the bisections

The indices below describe the whole enumeration, including systems that may be
infeasible. We count one test per system per bisection step. The cost of that
test, including construction of the current instance and its restrictions,
is a parameter. These bounds do not implement or price quantifier elimination.
-/

namespace FairPCA
open Finset

/-- The allowed counts of removals and additions. -/
def correctionPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k + 2) ×ˢ range (k + 2)).filter fun p => p.1 + p.2 ≤ k + 1

@[simp] theorem mem_correctionPairs {a b k : ℕ} :
    (a, b) ∈ correctionPairs k ↔ a + b ≤ k + 1 := by
  simp only [correctionPairs, mem_filter, mem_product, mem_range]
  omega

theorem correctionPairs_card_le (k : ℕ) : (correctionPairs k).card ≤ (k + 2)^2 := by
  unfold correctionPairs
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_product, card_range, pow_two]

/-- For each ordered correction vector choose a set of `q = min n (k + 1)`
coordinate indices. Within each set the columns are taken in increasing order. -/
abbrev CoordinateChoices (n k a b : ℕ) :=
  Fin (a + b) → ↥((univ : Finset (Fin n)).powersetCard (min n (k + 1)))

/-- An index for a single system of polynomial inequalities. -/
abbrev SystemIndex (n k : ℕ) :=
  Σ p : ↥(correctionPairs k), CoordinateChoices n k p.val.1 p.val.2

theorem coordinateChoices_card (n k a b : ℕ) :
    Fintype.card (CoordinateChoices n k a b) = (n.choose (min n (k + 1))) ^ (a + b) := by
  rw [Fintype.card_fun, Fintype.card_coe, card_powersetCard,
    card_univ, Fintype.card_fin, Fintype.card_fin]

theorem systemIndex_card (n k : ℕ) :
    Fintype.card (SystemIndex n k) =
      ∑ p ∈ correctionPairs k, (n.choose (min n (k + 1))) ^ (p.1 + p.2) := by
  rw [Fintype.card_sigma, univ_eq_attach]
  simp only [coordinateChoices_card]
  exact sum_attach (correctionPairs k) (fun p => n.choose (min n (k + 1)) ^ (p.1 + p.2))

theorem systemIndex_card_le {n N : ℕ} (k : ℕ) (hn : n + 1 ≤ N) :
    Fintype.card (SystemIndex n k) ≤ (k + 2)^2 * N^((k + 1)^2) := by
  rw [systemIndex_card]
  have h : 0 < N := by omega
  have hpair (p : ℕ × ℕ) (hp : p ∈ correctionPairs k) :
      (n.choose (min n (k + 1))) ^ (p.1 + p.2) ≤ N^((k + 1)^2) := by
    have hp' : p.1 + p.2 ≤ k + 1 := mem_correctionPairs.mp hp
    have hb : n.choose (min n (k + 1)) ≤ N ^ (k + 1) := by
      refine (Nat.choose_le_pow _ _).trans ?_
      exact (Nat.pow_le_pow_left (by omega : n ≤ N) _).trans
        (Nat.pow_le_pow_right h (min_le_right _ _))
    rw [pow_two (k + 1), pow_mul]
    exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) hp')
  refine (sum_le_card_nsmul _ _ _ hpair).trans ?_
  rw [Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (correctionPairs_card_le k)

/-- The variables are the multipliers, the cutoff, and the eigenvalue and
selected coordinates of each correction. -/
theorem variable_count_le (n : ℕ) {k a b : ℕ} (hab : a + b ≤ k + 1) :
    k + 1 + (a + b) * (min n (k + 1) + 1) ≤ (k + 1) * (k + 3) := by
  calc
    _ ≤ k + 1 + (k + 1) * (k + 1 + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul hab (Nat.add_le_add_right (min_le_right _ _) _)) _
    _ = _ := by ring

/-- A polynomial bound on both logarithmic filter parameters yields a polynomial
degree bound. The exact degree is `filterPoly_degree`. -/
theorem filter_degree_le {K : Type*} [Field K] (R : K) {m h C N e : ℕ}
    (hh : h ≤ C * N^e) (hm : m + 1 ≤ C * N^e) :
    (filterPoly R m h).natDegree ≤ 2 * C^2 * N^(2 * e) := by
  rw [filterPoly_degree]
  calc
    _ ≤ 2 * (C * N^e) * (C * N^e) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hm
    _ = _ := by rw [mul_comm 2 e, pow_mul]; ring

noncomputable section

/-- Starting width `2R`, target width `2⁻ᵗ/4`. -/
def objectiveRounds (R : ℝ) (t : ℕ) : ℕ := t + filterLog R + 3

/-- Starting width `4`, target width `η/n` for one recovered entry. -/
def entryRounds (n : ℕ) (η : ℝ) : ℕ := filterLog (n / η) + 2

theorem objective_width {R : ℝ} (hR : 0 < R) (t : ℕ) :
    2 * R / 2 ^ objectiveRounds R t ≤ (1 / (2 : ℝ)^t) / 4 := by
  have h := filterLog_scale hR one_pos
  rw [div_one, div_le_iff₀ (by positivity), one_mul] at h
  rw [objectiveRounds, pow_add, pow_add]
  calc
    _ ≤ (2 : ℝ) * 2 ^ filterLog R / (2 ^ t * 2 ^ filterLog R * 2 ^ 3) := by
      gcongr
    _ = _ := by field_simp; ring

theorem entry_width {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η) :
    4 / (2 : ℝ) ^ entryRounds n η ≤ η / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := filterLog_scale hn' hη
  rw [entryRounds, pow_add, div_le_div_iff₀ (by positivity) hn']
  rw [div_le_iff₀ (by positivity)] at h
  linarith

/-- One objective search followed by one search for each of the `n²` entries. -/
def bisectionRounds (n t : ℕ) (R η : ℝ) : ℕ :=
  objectiveRounds R t + n^2 * entryRounds n η

/-- A full pass through all systems at each step, at the given uniform test charge. -/
def bisectionCharge (n k t : ℕ) (R η : ℝ) (testCost : ℕ) : ℕ :=
  bisectionRounds n t R η * Fintype.card (SystemIndex n k) * testCost

/-- If the logarithmic lengths are bounded by `C N^e`, then the objective
and all entries together need at most `7 C N^(e+2)` bisection steps. -/
theorem bisectionRounds_le {n t N C e : ℕ} {R η : ℝ}
    (hn : n + 1 ≤ N) (hC : 0 < C)
    (hobj : t + filterLog R ≤ C * N^e) (hentry : filterLog (n / η) ≤ C * N^e) :
    bisectionRounds n t R η ≤ 7 * C * N^(e + 2) := by
  have hN : 0 < N := by omega
  have hpos : 0 < C * N^e := by positivity
  have ho : objectiveRounds R t ≤ 4 * (C * N^e) := by unfold objectiveRounds; omega
  have he : entryRounds n η ≤ 3 * (C * N^e) := by unfold entryRounds; omega
  have ho' : objectiveRounds R t ≤ N^2 * (4 * (C * N^e)) := by
    exact ho.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hn' : n^2 ≤ N^2 := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ N^2 * (4 * (C * N^e)) + N^2 * (3 * (C * N^e)) :=
      Nat.add_le_add ho' (Nat.mul_le_mul hn' he)
    _ = _ := by rw [pow_add]; ring

/-- For fixed `k,C,e,D,f`, the right-hand side is a single polynomial in the
size parameter `N`. The per-system polynomial test bound is a hypothesis. -/
theorem bisectionCharge_le {n t N C e D f testCost : ℕ} (k : ℕ) {R η : ℝ}
    (hn : n + 1 ≤ N) (hC : 0 < C)
    (hobj : t + filterLog R ≤ C * N^e) (hentry : filterLog (n / η) ≤ C * N^e)
    (htest : testCost ≤ D * N^f) :
    bisectionCharge n k t R η testCost ≤
      7 * C * (k + 2)^2 * D * N^(e + 2 + (k + 1)^2 + f) := by
  calc
    _ ≤ 7 * C * N^(e + 2) * ((k + 2)^2 * N^((k + 1)^2)) * (D * N^f) :=
      Nat.mul_le_mul (Nat.mul_le_mul (bisectionRounds_le hn hC hobj hentry)
        (systemIndex_card_le k hn)) htest
    _ = _ := by rw [pow_add, pow_add]; ring

end
end FairPCA
