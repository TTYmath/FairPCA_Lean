import Mathlib

/-!
Elementary bit estimates for determinants and Cramer's rule. The bounds are
in base two. A single common positive denominator permits an integer lower
bound even when the determinant is very small.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix

/-- A real number lying in the image of the integer embedding. -/
def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

namespace Whole
variable {x y : ℝ}

theorem nat (d : ℕ) : Whole d := ⟨d, by simp⟩
theorem zero : Whole 0 := ⟨0, by simp⟩
theorem one : Whole 1 := ⟨1, by simp⟩
theorem two : Whole 2 := ⟨2, by simp⟩

theorem add (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp⟩

theorem sub (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by simp⟩

theorem mul (hx : Whole x) (hy : Whole y) : Whole (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by simp⟩

theorem pow (hx : Whole x) (a : ℕ) : Whole (x ^ a) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z ^ a, by simp⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ} (h : ∀ i, Whole (f i)) :
    Whole (∑ i, f i) := by
  unfold Whole at h
  choose z hz using h
  exact ⟨∑ i, z i, by simp [hz]⟩

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : ∀ i j, Whole (A i j)) : Whole A.det := by
  unfold Whole at h
  choose z hz using h
  have he : (Int.castRingHom ℝ).mapMatrix (Matrix.of z) = A := by
    ext i j
    exact hz i j
  exact ⟨(Matrix.of z).det, by
    change (Int.castRingHom ℝ) _ = _
    rw [RingHom.map_det, he]⟩

theorem one_le_abs (hx : Whole x) (h : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z, rfl⟩ := hx
  have hn : z ≠ 0 := by exact_mod_cast h
  exact_mod_cast Int.one_le_abs hn
end Whole

theorem card_le_exp (d : ℕ) : (d : ℝ) ≤ 2 ^ d := by
  exact_mod_cast (Nat.lt_two_pow_self (n := d)).le

theorem exp_mono {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  pow_le_pow_right₀ (by norm_num) h

theorem abs_mul_exp {x y : ℝ} {a b : ℕ} (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) :
    |x * y| ≤ 2 ^ (a + b) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem abs_add_exp {x y : ℝ} {a b : ℕ} (hx : |x| ≤ 2 ^ a) (hy : |y| ≤ 2 ^ b) :
    |x + y| ≤ 2 ^ (a + b + 1) := by
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add (hx.trans (exp_mono (by omega)))
    (hy.trans (exp_mono (by omega))))

theorem abs_sum_exp {ι : Type*} [Fintype ι] {f : ι → ℝ} {a b : ℕ}
    (h : ∀ i, |f i| ≤ 2 ^ a) (hcard : (Fintype.card ι : ℝ) ≤ 2 ^ b) :
    |∑ i, f i| ≤ 2 ^ (b + a) := by
  rw [pow_add]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i)).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem abs_det_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {L N : ℕ} (h : ∀ i j, |A i j| ≤ 2 ^ L) (hcard : Fintype.card ι ≤ N) :
    |A.det| ≤ 2 ^ (N * N + L * N) := by
  rw [det_apply']
  apply abs_sum_exp
  · intro σ
    rw [abs_mul, Finset.abs_prod]
    have hsg : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> simp [he]
    rw [hsg, one_mul]
    refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    exact exp_mono (Nat.mul_le_mul_left _ hcard)
  · rw [Fintype.card_perm]
    have hc : (Fintype.card ι : ℝ) ≤ 2 ^ Fintype.card ι := card_le_exp _
    calc
      _ ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by exact_mod_cast Nat.factorial_le_pow _
      _ ≤ ((2 : ℝ) ^ Fintype.card ι) ^ Fintype.card ι :=
        pow_le_pow_left₀ (by positivity) hc _
      _ ≤ _ := by rw [← pow_mul]; exact exp_mono (Nat.mul_le_mul hcard hcard)

/-- If d clears all the entries, then d^N clears the determinant of an N-square matrix. -/
theorem whole_scaled_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {d : ℝ} (h : ∀ i j, Whole (d * A i j)) :
    Whole (d ^ Fintype.card ι * A.det) := by
  rw [← Matrix.det_smul]
  exact Whole.det h

/-- A height estimate for the solution of a nonsingular system via Cramer's rule.
The right hand side only needs an upper bound. -/
theorem inverse_solution_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    {v : ι → ℝ} {d : ℝ} {D L N : ℕ} (hdet : A.det ≠ 0) (hpos : 0 < d) (hd : d ≤ 2 ^ D)
    (hint : ∀ i j, Whole (d * A i j)) (ha : ∀ i j, |A i j| ≤ 2 ^ L)
    (hv : ∀ i, |v i| ≤ 2 ^ L) (hn : Fintype.card ι ≤ N) (j : ι) :
    |(A⁻¹ *ᵥ v) j| ≤ 2 ^ (D * N + (N * N + L * N)) := by
  have hdet' : 1 ≤ 2 ^ (D * N) * |A.det| := by
    have hb := (whole_scaled_det hint).one_le_abs
      (mul_ne_zero (pow_ne_zero _ hpos.ne') hdet)
    rw [abs_mul, abs_of_pos (pow_pos hpos _)] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    refine (pow_le_pow_left₀ hpos.le hd _).trans ?_
    rw [← pow_mul]
    exact exp_mono (Nat.mul_le_mul_left _ hn)
  have hcr : A.det * ((A⁻¹ *ᵥ v) j) = (A.updateCol j v).det := by
    rw [← Matrix.cramer_apply, ← Matrix.det_smul_inv_mulVec_eq_cramer A v
      (isUnit_iff_ne_zero.mpr hdet)]
    rfl
  have hc : ∀ i l, |A.updateCol j v i l| ≤ 2 ^ L := by
    intro i l
    rw [Matrix.updateCol_apply]
    split
    · exact hv i
    · exact ha i l
  refine (le_mul_of_one_le_left (abs_nonneg _) hdet').trans ?_
  rw [mul_assoc, ← abs_mul, hcr, pow_add]
  exact mul_le_mul_of_nonneg_left (abs_det_exp hc hn) (by positivity)

theorem int_det_exp {d b : ℕ} {M : Matrix (Fin d) (Fin d) ℤ}
    (h : ∀ i j, |M i j| ≤ (2 : ℤ) ^ b) : M.det.natAbs ≤ 2 ^ ((d + b) * d) := by
  have he : ∀ i j, |(Int.castRingHom ℝ).mapMatrix M i j| ≤ 2 ^ b := by
    intro i j
    change |((M i j : ℤ) : ℝ)| ≤ 2 ^ b
    exact_mod_cast h i j
  have hd := abs_det_exp he (Fintype.card_fin d).le
  rw [← RingHom.map_det, Int.coe_castRingHom, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast, ← Nat.add_mul] at hd
  exact_mod_cast hd

end FairPCA.Perturb
