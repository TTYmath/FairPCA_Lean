import FairPCA.MinorInput

/-!
A uniform dyadic lower bound for the principal minors used in the perturbation
argument. All exponents below are explicit polynomial expressions for fixed k.
The bound is simultaneous over all real shifts and all real multipliers.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix
variable {n k m r L A : ℕ}

/-- Bit exponents for entries of the pencil at probes, and for its test matrix. -/
def pencilBits (n m L A : ℕ) := m + ((n * m + (A + L) + 1) + (n + 1) * n)

def testBits (n m L A : ℕ) := n * n + pencilBits n m L A * n

/-- N bounds the number of principal minors, A bounds the perturbation exponent. -/
def massBits (n m L A N : ℕ) :=
  N + ((L * (m * (n * n)) * n) * N + (N * N + testBits n m L A * N))

def minorBits (n k L a₀ : ℕ) :=
  let N := n ^ (k + 1)
  let A := a₀ + n * N
  A * n + massBits n (k + 2) L A N

private theorem pencil_height (H : Fin m → Sq ℝ n)
    (hf : ∀ t i j, SmallEntry L (H t i j)) {d : ℕ}
    (hint : ∀ t i j, Whole ((d : ℝ) * H t i j)) {a : ℕ} (ha : a ≤ A)
    (T : Samples n r) (i j : Fin n) :
    let v := pencil (affine (diagPowers n m) H ((2 : ℝ) ^ a)) (probe m T) i j
    Whole ((d : ℝ) * v) ∧ |v| ≤ 2 ^ pencilBits n m L A := by
  simp only [pencil, of_apply, affine, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  constructor
  · rw [Finset.mul_sum]
    apply Whole.sum
    intro t
    rw [← mul_assoc, mul_add, mul_left_comm (d : ℝ) _ (H t i j)]
    exact (((Whole.nat d).mul (diagPowers_height t i j).1).add
      ((Whole.two.pow a).mul (hint t i j))).mul (probe_height T t).1
  · unfold pencilBits
    apply abs_sum_exp _ (by rw [Fintype.card_fin]; exact card_le_exp _)
    intro t
    have hh : |(2 : ℝ) ^ a| ≤ 2 ^ A := by rw [abs_of_pos (by positivity)]; exact exp_mono ha
    exact abs_mul_exp (abs_add_exp (diagPowers_height t i j).2
      (abs_mul_exp hh (hf t i j).1)) (probe_height T t).2

private theorem test_height (H : Fin m → Sq ℝ n)
    (hf : ∀ t i j, SmallEntry L (H t i j)) {d : ℕ}
    (hint : ∀ t i j, Whole ((d : ℝ) * H t i j)) {a : ℕ} (ha : a ≤ A)
    (T S : Samples n r) :
    let e := testMatrix (affine (diagPowers n m) H ((2 : ℝ) ^ a)) (probe m) T S
    Whole ((d : ℝ) ^ r * e) ∧ |e| ≤ 2 ^ testBits n m L A := by
  let M := pencil (affine (diagPowers n m) H ((2 : ℝ) ^ a)) (probe m T)
  let X := M.submatrix (fun i : S.val => i.val) (fun i : S.val => i.val)
  have hc : Fintype.card S.val = r := by rw [Fintype.card_coe, sample_size]
  have hr : r ≤ n := by
    simpa only [sample_size, Fintype.card_fin] using S.val.card_le_univ
  change Whole ((d : ℝ) ^ r * X.det) ∧ |X.det| ≤ 2 ^ testBits n m L A
  have hp (i j : S.val) : Whole ((d : ℝ) * X i j) ∧ |X i j| ≤ 2 ^ pencilBits n m L A :=
    pencil_height H hf hint ha T i.val j.val
  refine ⟨?_, abs_det_exp (fun i j => (hp i j).2) (hc.le.trans hr)⟩
  have hh := whole_scaled_det (A := X) (d := (d : ℝ)) fun i j => (hp i j).1
  rwa [hc] at hh

/-- Polynomial bit bound for the interpolation coefficients in the one fixed
coordinate. Only the test matrix uses the common denominator. -/
theorem coeffMass_le_exp (H : Fin m → Sq ℝ n)
    (hf : ∀ t i j, SmallEntry L (H t i j)) {a N : ℕ} (ha : a ≤ A)
    (hr : r ≤ n) (hN : n.choose r ≤ N)
    (hdet : (testMatrix (affine (diagPowers n m) H ((2 : ℝ) ^ a))
      (probe m (r := r))).det ≠ 0) (j : Fin m) :
    coeffMass (affine (diagPowers n m) H ((2 : ℝ) ^ a))
      (probe m (r := r)) j ≤ 2 ^ massBits n m L A N := by
  obtain ⟨d, hd, hcap, hint⟩ := family_denominator hf
  have hdc : (d : ℝ) ^ r ≤ 2 ^ (L * (m * (n * n)) * n) := by
    refine (pow_le_pow_left₀ (by positivity) hcap r).trans ?_
    rw [← pow_mul]
    exact exp_mono (Nat.mul_le_mul_left _ hr)
  have hT (T : Samples n r) : |probe m T j ^ r| ≤ 2 ^ testBits n m L A := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (probe_height T j).2 _).trans ?_
    rw [← pow_mul]
    apply exp_mono
    refine (Nat.mul_le_mul (show (n + 1) * n ≤ pencilBits n m L A from ?_) hr).trans
      (Nat.le_add_left _ _)
    unfold pencilBits
    omega
  have hc : Fintype.card (Samples n r) ≤ N := by rwa [samples_card]
  unfold coeffMass massBits
  rw [pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun S _ =>
    inverse_solution_exp hdet (pow_pos (by positivity) _) hdc
      (fun T S => (test_height H hf hint ha T S).1)
      (fun T S => (test_height H hf hint ha T S).2) hT hc S)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((card_le_exp _).trans (exp_mono hc)) (by positivity)

/-- A certificate at a specified exponent gives a uniform bound for that exponent. -/
theorem dyadic_minor_at (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ a : ℕ)
    (hsize : k + 2 + r = n + 1) (hC : ∀ i j, RatBits L (C i j))
    (hB : ∀ t i j, RatBits L (B t i j))
    (hu : a ≤ a₀ + r * n.choose (k + 1))
    (ht : (testPoly (diagPowers n (k+2)) (family (toReal C) (fun i => toReal (B i)))
      (probe (k+2) (r := r))).eval ((2 : ℝ) ^ a) ≠ 0) :
      ∀ (w : Fin k → ℝ) (μ : ℝ), ∃ S : Samples n r,
        (1 / 2 : ℝ) ^ minorBits n k L a₀ ≤
          |principalMinor (perturbed (toReal C) (fun i => toReal (B i))
            ((1 / 2 : ℝ) ^ a) w - μ • (1 : Sq ℝ n)) S| := by
  let H := family (toReal C) (fun i => toReal (B i))
  have hc : n.choose r = n.choose (k + 1) := by
    rw [show r = n - (k + 1) by omega, Nat.choose_symm (by omega)]
  let N := n ^ (k + 1)
  let A := a₀ + n * N
  have hN : n.choose r ≤ N := hc.le.trans (Nat.choose_le_pow _ _)
  have hr : r ≤ n := by omega
  have ha : a ≤ A := hu.trans (Nat.add_le_add_left (Nat.mul_le_mul hr (Nat.choose_le_pow _ _)) _)
  let u := (1 / 2 : ℝ) ^ a
  have hu' : 0 < u := by unfold u; positivity
  let G := affine (diagPowers n (k + 2)) H ((2 : ℝ) ^ a)
  have hdet : (testMatrix G (probe (k + 2) (r := r))).det ≠ 0 := by
    rwa [← testPoly_eval]
  let j : Fin (k + 2) := Fin.succ 0
  let M := coeffMass G (probe (k + 2) (r := r)) j
  let E := massBits n (k + 2) L A N
  have hm : M ≤ 2 ^ E :=
    coeffMass_le_exp H (family_small C B hC hB) ha hr hN hdet j
  intro w μ
  have hentry : (u • weights u μ w) j = u := by simp [j, weights]
  obtain ⟨hpos, S, hS⟩ := minor_bound G (probe (k + 2) (r := r)) hsize hdet j
    (u • weights u μ w) (by rw [hentry]; exact hu'.ne')
  have huinv : (2 : ℝ) ^ a = u⁻¹ := by unfold u; rw [one_div, inv_pow, inv_inv]
  change |(u • weights u μ w) j| ^ r / M ≤ |principalMinor
    (pencil (affine _ H ((2 : ℝ) ^ a)) (u • weights u μ w)) S| at hS
  rw [hentry, abs_of_pos hu', huinv, reciprocal_pencil _ _ hu'.ne'] at hS
  unfold H at hS
  rw [pencil_shift _ _ hu'] at hS
  refine ⟨S, le_trans ?_ hS⟩
  change (1 / 2 : ℝ) ^ (A * n + E) ≤ u ^ r / M
  refine le_trans ?_ (div_le_div_of_nonneg_left (pow_pos hu' r).le hpos hm)
  unfold u
  rw [pow_add, one_div, inv_pow, inv_pow, inv_pow, inv_pow, ← pow_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
    (exp_mono (Nat.mul_le_mul ha hr))) (by positivity)

/-- A dyadic lower bound on the maximum minor, with no dependence on w or μ. -/
theorem dyadic_minor_bits (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ)
    (hsize : k + 2 + r = n + 1) (hC : ∀ i j, RatBits L (C i j))
    (hB : ∀ t i j, RatBits L (B t i j)) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + r * n.choose (k + 1) ∧
      ∀ (w : Fin k → ℝ) (μ : ℝ), ∃ S : Samples n r,
        (1 / 2 : ℝ) ^ minorBits n k L a₀ ≤
          |principalMinor (perturbed (toReal C) (fun i => toReal (B i))
            ((1 / 2 : ℝ) ^ a) w - μ • (1 : Sq ℝ n)) S| := by
  let H := family (toReal C) (fun i => toReal (B i))
  obtain ⟨a, hl, hu, ht, _⟩ := bounded_dyadic_rank H hsize a₀
  have hc : n.choose r = n.choose (k + 1) := by
    rw [show r = n - (k + 1) by omega, Nat.choose_symm (by omega)]
  rw [hc] at hu
  exact ⟨a, hl, hu, dyadic_minor_at C B a₀ a hsize hC hB hu ht⟩

end FairPCA.Perturb
