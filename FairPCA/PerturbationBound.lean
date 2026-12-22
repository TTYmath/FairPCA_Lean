import FairPCA.Perturbation

/-!
An explicit dyadic search bound. The reciprocal certificate has degree at most
r · choose(n,r). More than that many consecutive powers of two cannot all be
roots. With r = n - (k + 1), the additional exponent is polynomial for fixed k.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix Polynomial
variable {n m r k : ℕ}

theorem det_degree_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ[X])
    {d : ℕ} (h : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ d * Fintype.card ι := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simpa only [Finset.card_univ, smul_eq_mul, Nat.mul_comm] using
    Finset.sum_le_card_nsmul Finset.univ _ d (fun i _ => h (σ i) i)

theorem minorPoly_degree (G H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (y : Fin m → ℝ) (S : Samples n r) : (minorPoly G H y S).natDegree ≤ r := by
  unfold minorPoly
  refine (det_degree_le _ (d := 1) ?_).trans (by simp [sample_size S])
  intro i l
  simp only [of_apply]
  apply natDegree_sum_le_of_forall_le
  intro j _
  compute_degree

theorem testPoly_degree (G H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : Samples n r → Fin m → ℝ) :
    (testPoly G H x).natDegree ≤ r * n.choose r := by
  rw [← samples_card]
  exact det_degree_le _ fun T S => minorPoly_degree G H (x T) S

theorem testPoly_ne_zero (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsize : m + r = n + 1) :
    testPoly (diagPowers n m) H (probe m (r := r)) ≠ 0 := by
  intro hp
  have he := testPoly_eval (diagPowers n m) H (probe m (r := r)) 0
  have hz : affine (diagPowers n m) H 0 = diagPowers n m := by
    funext j
    simp [affine]
  rw [hz, hp, eval_zero] at he
  exact probe_det_ne_zero hsize he.symm

theorem exists_nonroot_pow_two (p : ℝ[X]) (hp : p ≠ 0) (a₀ : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + p.natDegree ∧ p.eval (2 ^ a : ℝ) ≠ 0 := by
  let s := Finset.Icc a₀ (a₀ + p.natDegree)
  have hcard : p.roots.toFinset.card < (s.image fun a => (2 : ℝ) ^ a).card := by
    rw [Finset.card_image_of_injective s (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective]
    refine (Multiset.toFinset_card_le _).trans_lt ((card_roots' p).trans_lt ?_)
    rw [show s = _ from rfl, Nat.card_Icc]
    omega
  obtain ⟨z, hz, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
  exact ⟨a, hl, hu, fun h => hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))⟩

/-- A nonzero determinant at one reciprocal dyadic point certifies the rank
bound simultaneously in all coefficient directions. -/
theorem dyadic_rank_of_test (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsize : m + r = n + 1) (a : ℕ)
    (ht : (testPoly (diagPowers n m) H (probe m (r := r))).eval (2 ^ a : ℝ) ≠ 0)
    (y : Fin m → ℝ) (hy : y ≠ 0) :
    r ≤ (pencil (affine H (diagPowers n m) ((1 / 2 : ℝ) ^ a)) y).rank := by
  have ha : (1 / 2 : ℝ) ^ a ≠ 0 := by positivity
  rw [← reciprocal_pencil _ _ ha]
  apply rank_of_testMatrix_det _ (probe m (r := r)) (by omega) _ _ (smul_ne_zero ha hy)
  rwa [← testPoly_eval, one_div, inv_pow, inv_inv]

/-- Finite dyadic search for the general pencil. -/
theorem bounded_dyadic_rank (H : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (hsize : m + r = n + 1) (a₀ : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + r * n.choose r ∧
      (testPoly (diagPowers n m) H (probe m (r := r))).eval (2 ^ a : ℝ) ≠ 0 ∧
      ∀ y : Fin m → ℝ, y ≠ 0 →
        r ≤ (pencil (affine H (diagPowers n m) ((1 / 2 : ℝ) ^ a)) y).rank := by
  obtain ⟨a, hl, hu, ht⟩ := exists_nonroot_pow_two _ (testPoly_ne_zero H hsize) a₀
  exact ⟨a, hl, hu.trans (Nat.add_le_add_left (testPoly_degree _ _ _) _), ht,
    dyadic_rank_of_test H hsize a ht⟩

/-- The exponent may start at any a₀. At most (n−k−1)·choose(n,k+1) additional
bits are needed to realize the simultaneous shifted rank bound of Section 2. -/
theorem bounded_dyadic_perturbation (C : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin k → Matrix (Fin n) (Fin n) ℝ) (a₀ : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ a ≤ a₀ + (n - k - 1) * n.choose (k + 1) ∧
      ∀ (w : Fin k → ℝ) (μ : ℝ), n - k - 1 ≤
        (perturbed C B ((1 / 2 : ℝ) ^ a) w - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := by
  by_cases h : k + 1 ≤ n
  · obtain ⟨a, hl, hu, _, hr⟩ := bounded_dyadic_rank (r := n - k - 1)
      (family C B) (by omega) a₀
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.choose_symm h] at hu
    refine ⟨a, hl, by simpa only [Nat.sub_sub] using hu, ?_⟩
    intro w μ
    have hb := hr (weights ((1 / 2 : ℝ) ^ a) μ w) (weights_ne_zero _ _ _)
    rwa [pencil_shift C B (by positivity)] at hb
  · exact ⟨a₀, le_rfl, by omega, fun w μ => by omega⟩

end FairPCA.Perturb
