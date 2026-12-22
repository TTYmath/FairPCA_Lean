import FairPCA.MinorHeight
import FairPCA.MinorBound
import FairPCA.Basic

/-! Clear all input denominators once. The interpolating probes have integer
coefficients and their height depends solely on the ambient dimension. -/

noncomputable section
namespace FairPCA.Perturb
open Matrix Polynomial
variable {n k m r L : ℕ}

/-- The two parts of each reduced rational entry have at most L binary digits. -/
def RatBits (L : ℕ) (z : ℚ) : Prop :=
  z.num.natAbs.size ≤ L ∧ z.den.size ≤ L

theorem RatBits.abs_cast_le {z : ℚ} (h : RatBits L z) : |(z : ℝ)| ≤ 2 ^ L := by
  have hn : (z.num.natAbs : ℝ) ≤ 2 ^ z.num.natAbs.size := by
    exact_mod_cast (Nat.lt_size_self z.num.natAbs).le
  have hd : (1 : ℝ) ≤ z.den := by exact_mod_cast z.den_pos
  rw [Rat.cast_def, abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
    abs_of_pos (by positivity : (0 : ℝ) < z.den), div_le_iff₀ (by positivity)]
  exact (hn.trans (exp_mono h.1)).trans (le_mul_of_one_le_right (by positivity) hd)

def SmallEntry (L : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 2 ^ L ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ L ∧ Whole ((d : ℝ) * x)

theorem RatBits.small {z : ℚ} (h : RatBits L z) : SmallEntry L (z : ℝ) := by
  refine ⟨h.abs_cast_le, z.den, z.den_pos, ?_, z.num, ?_⟩
  · exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) h.2)
  · have hd : (z.den : ℝ) ≠ 0 := by positivity
    rw [Rat.cast_def, mul_div_cancel₀ _ hd]

theorem family_small (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (hC : ∀ i j, RatBits L (C i j)) (hB : ∀ t i j, RatBits L (B t i j)) :
    ∀ t i j, SmallEntry L (family (toReal C) (fun i => toReal (B i)) t i j) := by
  intro t
  cases t using Fin.cases with
  | zero =>
    intro i j
    have hone : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    simp only [family, Fin.cons_zero, Matrix.one_apply]
    refine ⟨?_, 1, Nat.one_pos, Nat.one_le_pow _ _ (by decide), ?_⟩
    · split <;> simp [hone]
    · rw [Nat.cast_one, one_mul]
      split
      · exact Whole.one
      · exact Whole.zero
  | succ t =>
    cases t using Fin.cases with
    | zero => exact fun i j => (hC i j).small
    | succ l => exact fun i j => (hB l i j).small

/-- A common denominator with an explicit height bound for a whole family. -/
theorem family_denominator {H : Fin m → Sq ℝ n} (h : ∀ t i j, SmallEntry L (H t i j)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ 2 ^ (L * (m * (n * n))) ∧
      ∀ t i j, Whole ((d : ℝ) * H t i j) := by
  choose den hp hu hz using fun t i j => (h t i j).2
  let f : Fin m × Fin n × Fin n → ℕ := fun p => den p.1 p.2.1 p.2.2
  let d := ∏ p, f p
  refine ⟨d, Finset.prod_pos fun p _ => hp _ _ _, ?_, ?_⟩
  · have hl : d ≤ 2 ^ (L * (m * (n * n))) := by
      refine (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ =>
        hu p.1 p.2.1 p.2.2)).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_mul]
      exact le_rfl
    exact_mod_cast hl
  · intro t i j
    have hdiv : den t i j ∣ d := Finset.dvd_prod_of_mem f (Finset.mem_univ (t, i, j))
    obtain ⟨q, he⟩ := hdiv
    rw [he, Nat.cast_mul, mul_comm _ (q : ℝ), mul_assoc]
    exact (Whole.nat q).mul (hz t i j)

theorem node_integer (i : Fin n) : Whole (node i) := (Whole.nat i.val).add Whole.one

theorem node_bound (i : Fin n) : |node i| ≤ 2 ^ n := by
  unfold node
  rw [abs_of_nonneg (by positivity)]
  refine le_trans ?_ (card_le_exp n)
  exact_mod_cast i.isLt

/-- Each additional factor X − i adds at most n + 1 to the binary height. -/
private theorem probe_induction (T : Finset (Fin n)) (j : ℕ) :
    let x := (∏ i ∈ T, (X - C (node i))).coeff j
    Whole x ∧ |x| ≤ 2 ^ ((n + 1) * T.card) := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.prod_empty, coeff_one, Finset.card_empty, Nat.mul_zero, pow_zero]
    split
    · exact ⟨Whole.one, by norm_num⟩
    · exact ⟨Whole.zero, by norm_num⟩
  | @insert i S hi ih =>
    let p := ∏ l ∈ S, (X - C (node l))
    have he : Whole ((p * X).coeff j) ∧ |(p * X).coeff j| ≤ 2 ^ ((n + 1) * S.card) := by
      cases j with
      | zero =>
        rw [coeff_mul_X_zero]
        exact ⟨Whole.zero, by rw [abs_zero]; positivity⟩
      | succ j =>
        rw [coeff_mul_X]
        exact ih j
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (X - C (node i))]
    change Whole ((p * (X - C (node i))).coeff j) ∧
      |(p * (X - C (node i))).coeff j| ≤ _
    rw [mul_sub, coeff_sub, coeff_mul_C]
    refine ⟨he.1.sub ((ih j).1.mul (node_integer i)), ?_⟩
    let a := (n + 1) * S.card
    have hm : |p.coeff j * node i| ≤ (2 : ℝ) ^ (a + n) :=
      abs_mul_exp (ih j).2 (node_bound i)
    rw [show (n + 1) * (S.card + 1) = a + n + 1 by unfold a; ring, pow_succ, mul_two]
    exact (abs_sub _ _).trans (add_le_add (he.2.trans (exp_mono (Nat.le_add_right _ _))) hm)

theorem probe_height (T : Samples n r) (j : Fin m) :
    Whole (probe m T j) ∧ |probe m T j| ≤ 2 ^ ((n + 1) * n) := by
  have hp := probe_induction T.valᶜ j.val
  exact ⟨hp.1, hp.2.trans (exp_mono (Nat.mul_le_mul_left _ (by simp [Finset.card_compl])))⟩

theorem diagPowers_height (t : Fin m) (i j : Fin n) :
    Whole (diagPowers n m t i j) ∧ |diagPowers n m t i j| ≤ 2 ^ (n * m) := by
  unfold diagPowers D
  rw [Matrix.diagonal_pow, Matrix.diagonal_apply]
  split
  · rw [Pi.pow_apply, abs_pow]
    refine ⟨(node_integer i).pow _, ?_⟩
    refine (pow_le_pow_left₀ (abs_nonneg _) (node_bound i) _).trans ?_
    rw [← pow_mul]
    exact exp_mono (Nat.mul_le_mul_left _ t.isLt.le)
  · exact ⟨Whole.zero, by rw [abs_zero]; positivity⟩

end FairPCA.Perturb
