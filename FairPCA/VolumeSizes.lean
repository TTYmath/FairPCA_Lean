import FairPCA.VolumeRecover
import FairPCA.MinorInput

/-! # Integer sizes during local volume recovery

Each call of the trace recurrence works on the original integer data or
on the final Gram matrix with at most one replaced row. This avoids any
denominator growth across improving exchanges. Bounds include partial
dot products and partial traces for arbitrary summation orders.
-/

namespace FairPCA.VolumeSearch

open Matrix
variable {m n d k b c l : ℕ}

/-- Uniform binary magnitude bound for rectangular integer matrices. -/
def Height (A : Matrix (Fin m) (Fin n) ℤ) (b : ℕ) :=
  ∀ i j, |A i j| ≤ (2:ℤ)^b

private theorem power_mono {b c : ℕ} (h : b ≤ c) : (2:ℤ)^b ≤ 2^c :=
  pow_le_pow_right₀ (by norm_num) h

theorem partial_sum_bound {f : Fin n → ℤ} (h : ∀ i, |f i| ≤ (2:ℤ)^b)
    (S : Finset (Fin n)) : |∑ i ∈ S, f i| ≤ (2:ℤ)^(n+b) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul S _ _ (fun i _ => h i)).trans ?_
  rw [nsmul_eq_mul, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : S.card ≤ n := by simpa using S.card_le_univ
  exact_mod_cast hs.trans (Nat.lt_two_pow_self.le)

theorem partial_product_bound {A : Matrix (Fin m) (Fin n) ℤ}
    {B : Matrix (Fin n) (Fin d) ℤ} (ha : Height A b) (hb : Height B c)
    (i : Fin m) (j : Fin d) (S : Finset (Fin n)) :
    |∑ r ∈ S, A i r * B r j| ≤ (2:ℤ)^(n+(b+c)) := by
  apply partial_sum_bound
  intro r
  rw [abs_mul, pow_add]
  exact mul_le_mul (ha i r) (hb r j) (abs_nonneg _) (by positivity)

theorem height_mul {A : Matrix (Fin m) (Fin n) ℤ} {B : Matrix (Fin n) (Fin d) ℤ}
    (ha : Height A b) (hb : Height B c) : Height (A * B) (n+(b+c)) :=
  fun i j => partial_product_bound ha hb i j Finset.univ

theorem height_det {A : Sq ℤ d} (ha : Height A b) :
    |A.det| ≤ (2:ℤ)^minorBits d b := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Perturb.int_det_exp ha

namespace FL

/-- After k rounds, every stored coefficient and matrix entry is bounded
in magnitude by two to this power. -/
def stateBits (n b k : ℕ) := k * (2*n + b + 1)

private theorem trace_bound {A : Sq ℤ n} (ha : Height A b) :
    |A.trace| ≤ (2:ℤ)^(n+b) :=
  partial_sum_bound (f := fun i => A i i) (fun i => ha i i) Finset.univ

private theorem next_coef_bound {A : Sq ℤ n} (ha : Height A b)
    (hB : Height (B A k) c) : |coef A (k+1)| ≤ (2:ℤ)^(n+(n+(b+c))) := by
  have h := trace_bound (height_mul ha hB)
  rw [← coef_exact, abs_mul] at h
  exact (le_mul_of_one_le_right (abs_nonneg _)
    (Int.one_le_abs (by omega : (k:ℤ)+1 ≠ 0))).trans h

theorem state_height {A : Sq ℤ n} (ha : Height A b) (k : ℕ) :
    Height (B A k) (stateBits n b k) ∧ |coef A k| ≤ (2:ℤ)^stateBits n b k := by
  induction k with
  | zero =>
    rw [B_zero, coef_zero]
    simp [Height, stateBits, Matrix.one_apply]
    intro i j
    split <;> norm_num
  | succ k ih =>
    have hc := next_coef_bound ha ih.1
    have hprod := height_mul ha ih.1
    have hs : stateBits n b (k+1) = n+(n+(b+stateBits n b k)) + 1 := by
      unfold stateBits
      ring
    rw [hs, B_succ]
    refine ⟨?_, hc.trans (power_mono (Nat.le_succ _))⟩
    intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pow_succ, mul_two]
    apply (abs_sub _ _).trans
    apply add_le_add _ ((hprod i j).trans (power_mono (by omega)))
    rw [Matrix.one_apply]
    split
    · simpa using hc
    · simp only [mul_zero, abs_zero]
      positivity

/-- Covers the inputs, intermediate products and sums, the exact trace
division, and the new state of any round executed by the evaluator. -/
theorem round_height {A : Sq ℤ n} (ha : Height A b) (hk : k < n) :
    let prev := (compute A k).1
    let prod := A * prev
    let U := (2:ℤ)^stateBits n b n
    (∀ i j S, |∑ r ∈ S, A i r * prev r j| ≤ U) ∧
    (∀ S, |∑ r ∈ S, prod r r| ≤ U) ∧
    (compute A (k+1)).2 * ((k:ℤ)+1) = prod.trace ∧
    |(compute A (k+1)).2| ≤ U ∧ Height (compute A (k+1)).1 (stateBits n b n) := by
  simp only [compute_spec]
  have hprev := (state_height ha k).1
  obtain ⟨hn, hc⟩ := state_height ha (k+1)
  have hm : stateBits n b (k+1) ≤ stateBits n b n :=
    Nat.mul_le_mul_right _ hk
  have hsize : n+(n+(b+stateBits n b k)) ≤ stateBits n b n := by
    apply le_trans _ hm
    unfold stateBits
    rw [Nat.add_mul k 1, one_mul]
    omega
  refine ⟨fun i j S => (partial_product_bound ha hprev i j S).trans
      (power_mono (by omega)), ?_, coef_exact _ _, hc.trans (power_mono hm),
    fun i j => (hn i j).trans (power_mono hm)⟩
  exact fun S => (partial_sum_bound (fun i => height_mul ha hprev i i) S).trans
    (power_mono hsize)

end FL

def gramBits (n b : ℕ) := n + (b+b)
def cofactorBits (n d b : ℕ) := minorBits d (gramBits n b)
def numeratorBits (n d b : ℕ) := d + ((d + (b + cofactorBits n d b)) + b)
def outputBits (n d b : ℕ) := numeratorBits n d b + 1

theorem gram_height {V : Matrix (Fin n) (Fin d) ℤ} (hV : Height V b) :
    Height (Vᵀ * V) (gramBits n b) :=
  height_mul (fun i j => hV j i) hV

theorem cofactor_input {G : Sq ℤ d} (hg : Height G b) (i j : Fin d) :
    Height (G.updateRow j (Pi.single i 1)) b := by
  intro a c
  rw [Matrix.updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · rw [abs_one]
      exact one_le_pow₀ (by norm_num)
    · rw [abs_zero]
      positivity
  · exact hg _ _

theorem cofactor_height {V : Matrix (Fin n) (Fin d) ℤ} (hV : Height V b) :
    Height (cofactors (Vᵀ * V)) (cofactorBits n d b) := by
  intro i j
  rw [cofactors_eq, Matrix.adjugate_apply]
  exact height_det (cofactor_input (gram_height hV) i j)

theorem numerator_height {V : Matrix (Fin n) (Fin d) ℤ} (hV : Height V b) :
    Height (V * cofactors (Vᵀ * V) * Vᵀ) (numeratorBits n d b) :=
  height_mul (height_mul hV (cofactor_height hV)) (fun i j => hV j i)

private theorem size_of_abs {a : ℤ} (ha : |a| ≤ (2:ℤ)^b) : a.natAbs.size ≤ b+1 := by
  rw [Int.abs_eq_natAbs] at ha
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt (by exact_mod_cast ha : a.natAbs ≤ 2^b)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

private theorem quotient_bits {x y : ℤ} (hx : |x| ≤ (2:ℤ)^b) (hy : |y| ≤ (2:ℤ)^b) :
    Perturb.RatBits (b+1) ((x:ℚ) / y) := by
  rw [← Rat.divInt_eq_div]
  by_cases hy' : y = 0
  · simp [hy', Perturb.RatBits]
  have hden : (Rat.divInt x y).den ≤ y.natAbs := by
    have hd := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd x y)
    simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hy') hd
  have hnum : (Rat.divInt x y).num.natAbs ≤ x.natAbs := by
    by_cases hx' : x = 0
    · simp [hx']
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hx')
      (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd x hy'))
  exact ⟨Nat.size_le.mpr (lt_of_le_of_lt hnum (Nat.size_le.mp (size_of_abs hx))),
    Nat.size_le.mpr (lt_of_le_of_lt hden (Nat.size_le.mp (size_of_abs hy)))⟩

theorem finish_bits {V : Matrix (Fin n) (Fin d) ℤ} (hV : Height V b) (i j : Fin n) :
    Perturb.RatBits (outputBits n d b) (finish V i j) := by
  simp only [finish, FL.materialize_eq, FL.det_correct, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Int.coe_castRingHom, ← div_eq_inv_mul]
  refine quotient_bits (numerator_height hV i j) ((height_det (gram_height hV)).trans ?_)
  apply power_mono
  unfold numeratorBits cofactorBits
  omega

/-- Bound the numerator and denominator of every reduced output entry. -/
theorem recover_bits {Y : Sq ℚ n} (hc : Dyadic l Y) (d : ℕ) (i j : Fin n) :
    Perturb.RatBits (outputBits n d (l+1)) (recover d l Y i j) := by
  have hb := (clear_spec hc).2.1
  cases h : (run FL.evaluator (clearDyadic l Y) d (l+1)).key with
  | none => simp [recover, FL.materialize_eq, h, Perturb.RatBits, outputBits]
  | some q =>
    simp only [recover, FL.materialize_eq, h]
    apply finish_bits
    exact fun i j => hb i (q.2 j)

end FairPCA.VolumeSearch
