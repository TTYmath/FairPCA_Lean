import FairPCA.MinorInput

/-!
# Rational polynomial coefficient heights

The weight bounds the sum of the absolute values of the coefficients and
the exponent of one common denominator. The first quantity is submultiplicative.
The common denominator avoids charging a new product of denominators at each sum.
-/
noncomputable section
namespace FairPCA.Height
open MvPolynomial
variable {σ : Type} {ι : Type*} {D L w v b : ℕ} {p q : MvPolynomial σ ℚ}

def mass (p : MvPolynomial σ ℚ) : ℚ := ∑ m ∈ p.support, |coeff m p|

structure Good (D : ℕ) (p : MvPolynomial σ ℚ) (w : ℕ) : Prop where
  mass_le : mass p ≤ 2^w
  den_dvd : ∀ m, (coeff m p).den ∣ D^w

theorem mass_nonneg (p : MvPolynomial σ ℚ) : 0 ≤ mass p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_mass (p : MvPolynomial σ ℚ) (m : σ →₀ ℕ) : |coeff m p| ≤ mass p := by
  by_cases h : m ∈ p.support
  · exact Finset.single_le_sum (f := fun i => |coeff i p|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact mass_nonneg p

theorem mass_add (p q : MvPolynomial σ ℚ) : mass (p+q) ≤ mass p + mass q := by
  classical
  have he {r : MvPolynomial σ ℚ} {U : Finset (σ →₀ ℕ)} (h : r.support ⊆ U) :
      mass r = ∑ m ∈ U, |coeff m r| :=
    Finset.sum_subset h fun _ _ hm => by rw [notMem_support_iff.mp hm, abs_zero]
  rw [he (support_add (p := p) (q := q)),
    he (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)),
    he (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m _
  rw [coeff_add]
  exact abs_add_le _ _

theorem mass_sum (s : Finset ι) (f : ι → MvPolynomial σ ℚ) :
    mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add _ _).trans (add_le_add le_rfl ih)

theorem mass_monomial (m : σ →₀ ℕ) (c : ℚ) : mass (monomial m c) = |c| := by
  classical
  by_cases h : c = 0 <;> simp [mass, support_monomial, h]

theorem mass_mul (p q : MvPolynomial σ ℚ) : mass (p*q) ≤ mass p * mass q := by
  have h : p*q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      monomial i (coeff i p) * monomial j (coeff j q) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    exact Finset.sum_mul_sum _ _ _ _
  rw [h]
  refine (mass_sum _ _).trans ?_
  unfold mass at *
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => (mass_sum _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [monomial_mul, mass_monomial, abs_mul]

private theorem sum_den_dvd {N : ℕ} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (f i).den ∣ N) : (∑ i ∈ s, f i).den ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hf i (Finset.mem_insert_self ..))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

private theorem abs_mul_den (r : ℚ) : |r| * r.den = (r.num.natAbs : ℚ) := by
  rw [← Int.cast_natCast r.num.natAbs, ← Int.abs_eq_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num,
    abs_mul]
  simp

namespace Good

theorem mono (hp : Good D p w) (h : w ≤ v) : Good D p v :=
  ⟨hp.mass_le.trans (pow_le_pow_right₀ (by norm_num) h),
    fun m => (hp.den_dvd m).trans (pow_dvd_pow D h)⟩

theorem zero (D : ℕ) : Good D (0 : MvPolynomial σ ℚ) 0 := by
  constructor <;> simp [mass]

theorem one (D : ℕ) : Good D (1 : MvPolynomial σ ℚ) 0 := by
  classical
  constructor
  · simp [mass, support_one]
  · intro m
    rw [coeff_one]
    split <;> simp

theorem var (D : ℕ) (i : σ) : Good D (X i) 0 := by
  classical
  constructor
  · simp [mass, support_X]
  · intro m
    rw [coeff_X]
    split <;> simp

theorem const {r : ℚ} (hw : 1 ≤ w) (hd : r.den ∣ D) (hn : r.num.natAbs ≤ 2^w) :
    Good D (C r : MvPolynomial σ ℚ) w := by
  classical
  constructor
  · change mass (monomial (0 : σ →₀ ℕ) r) ≤ _
    rw [mass_monomial]
    have h : (1 : ℚ) ≤ r.den := by exact_mod_cast r.den_pos
    refine (le_mul_of_one_le_right (abs_nonneg _) h).trans ?_
    rw [abs_mul_den]
    exact_mod_cast hn
  · intro m
    rw [coeff_C]
    split
    · exact hd.trans (dvd_pow_self _ (by omega))
    · simp

theorem add (hp : Good D p w) (hq : Good D q w) : Good D (p+q) (w+1) := by
  constructor
  · rw [pow_succ, mul_two]
    exact (mass_add p q).trans (add_le_add hp.mass_le hq.mass_le)
  · intro m
    rw [coeff_add]
    exact ((Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (hp.den_dvd m) (hq.den_dvd m))).trans (pow_dvd_pow D (by omega))

theorem neg (hp : Good D p w) : Good D (-p) w := by
  constructor
  · simpa only [mass, support_neg, coeff_neg, abs_neg] using hp.mass_le
  · intro m
    rw [coeff_neg, Rat.neg_den]
    exact hp.den_dvd m

theorem sub (hp : Good D p w) (hq : Good D q w) : Good D (p-q) (w+1) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Good D p w) (hq : Good D q v) : Good D (p*q) (w+v) := by
  classical
  constructor
  · rw [pow_add]
    exact (mass_mul p q).trans
      (mul_le_mul hp.mass_le hq.mass_le (mass_nonneg _) (by positivity))
  · intro m
    rw [coeff_mul, pow_add]
    exact sum_den_dvd _ _ (fun i _ => (Rat.mul_den_dvd _ _).trans
      (Nat.mul_dvd_mul (hp.den_dvd i.1) (hq.den_dvd i.2)))

theorem pow (hp : Good D p w) (e : ℕ) : Good D (p^e) (e*w) := by
  induction e with
  | zero => simpa using (one (σ := σ) D)
  | succ e ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

theorem sum (s : Finset ι) (f : ι → MvPolynomial σ ℚ)
    (hf : ∀ i ∈ s, Good D (f i) w) (hs : s.card ≤ 2^b) :
    Good D (∑ i ∈ s, f i) (w+b) := by
  constructor
  · refine (mass_sum s f).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (hf i hi).mass_le)).trans ?_
    rw [nsmul_eq_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by positivity)
  · intro m
    rw [coeff_sum]
    exact (sum_den_dvd _ _ (fun i hi => (hf i hi).den_dvd m)).trans
      (pow_dvd_pow D (Nat.le_add_right w b))

theorem prod_weights (s : Finset ι) (f : ι → MvPolynomial σ ℚ) (weight : ι → ℕ)
    (hf : ∀ i ∈ s, Good D (f i) (weight i)) :
    Good D (∏ i ∈ s, f i) (∑ i ∈ s, weight i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (σ := σ) D)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).mul
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem prod (s : Finset ι) (f : ι → MvPolynomial σ ℚ)
    (hf : ∀ i ∈ s, Good D (f i) w) :
    Good D (∏ i ∈ s, f i) (s.card*w) := by
  simpa using prod_weights s f (fun _ => w) hf

theorem abs_coeff_le (hp : Good D p w) (m : σ →₀ ℕ) :
    |coeff m p| ≤ 2^w := (coeff_le_mass _ _).trans hp.mass_le

/-- Every reduced denominator is at most D^w. Multiplying the coefficient
estimate by that denominator also bounds the reduced numerator. -/
theorem bits (hp : Good D p w) (hD : 0 < D) (hL : D ≤ 2^L) (m : σ →₀ ℕ) :
    Perturb.RatBits ((L+1)*w + 1) (coeff m p) := by
  have hd : (coeff m p).den ≤ 2^(L*w) := by
    rw [pow_mul]
    exact (Nat.le_of_dvd (pow_pos hD _) (hp.den_dvd m)).trans (Nat.pow_le_pow_left hL _)
  have hn : (coeff m p).num.natAbs ≤ 2^((L+1)*w) := by
    have hd' : ((coeff m p).den : ℚ) ≤ 2^(L*w) := by exact_mod_cast hd
    have h := mul_le_mul (hp.abs_coeff_le m) hd' (Nat.cast_nonneg _) (by positivity)
    rw [abs_mul_den, ← pow_add, ← one_add_mul, add_comm 1] at h
    exact_mod_cast h
  have ht : (2 : ℕ)^((L+1)*w) < 2^((L+1)*w + 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨Nat.size_le.mpr (hn.trans_lt ht),
    Nat.size_le.mpr ((hd.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_succ L)))).trans_lt ht)⟩

/-- Use an individual coefficient as a constant in a new variable space
without spending an additional unit of denominator weight. -/
theorem coeff {τ : Type} (hp : Good D p w) (i : σ →₀ ℕ) :
    Good D (C (p.coeff i) : MvPolynomial τ ℚ) w := by
  classical
  constructor
  · change mass (monomial (0 : τ →₀ ℕ) (p.coeff i)) ≤ _
    rw [mass_monomial]
    exact hp.abs_coeff_le i
  · intro m
    rw [coeff_C]
    split
    · exact hp.den_dvd i
    · simp

end Good
end FairPCA.Height
