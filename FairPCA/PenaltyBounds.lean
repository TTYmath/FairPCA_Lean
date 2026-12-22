import FairPCA.Quantitative

/-! # A quantitative quadratic penalty in measurement space

Compare a smooth penalized maximum with the nonsmooth target. The center
is used to prove existence and never needs to be computed by the algorithm.
-/
noncomputable section
namespace FairPCA.Complexity
open Perturb Matrix Finset
variable {k n s : ℕ}

def lower (g : Fin (s+1) → PolyCode k) (y : Fin k → ℝ) :=
  univ.inf' univ_nonempty
    (fun j => MvPolynomial.eval₂ (Rat.castHom ℝ) y (g j).poly)

def scaledVar (r : ℕ) (i : Fin k) : Expr k :=
  .mul (.const ((2:ℚ)^r)) (.entry i i)

def scaledCode (g : Fin (s+1) → PolyCode k) (r : ℕ) : Expr k :=
  least fun j => (g j).compile (scaledVar r)

def embed (r : ℕ) (y : Fin k → ℝ) : Sq ℝ k :=
  Matrix.of fun i _ => y i / 2^r

theorem scaledCode_eval (g : Fin (s+1) → PolyCode k) (r : ℕ) (y : Fin k → ℝ) :
    (scaledCode g r).evalR (embed r y) = lower g y := by
  have hs : (fun i => (scaledVar r i).evalR (embed r y)) = y := by
    funext i
    simp [scaledVar,Expr.evalR,embed]
    field_simp
  simp only [scaledCode,least_correct,PolyCode.compile_correct,hs,lower]

theorem scaledVar_weight (r : ℕ) (i : Fin k) : (scaledVar r i).weight ≤ r+4 := by
  have h : RatBits (r+1) ((2:ℚ)^r) := by
    rw [show (2:ℚ)^r = ((2^r:ℕ) : ℚ) by push_cast; rfl]
    unfold RatBits
    rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    exact ⟨Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega)),by simp⟩
  exact Nat.add_le_add_right (Prices.const_le h) 2

def distanceSq (x y : Fin k → ℝ) := ∑ i, (x i - y i)^2

theorem distanceSq_nonneg (x y : Fin k → ℝ) : 0 ≤ distanceSq x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem coordinate_le_distance (x y : Fin k → ℝ) (i : Fin k) :
    |x i - y i| ≤ Real.sqrt (distanceSq x y) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs, Real.sq_sqrt (distanceSq_nonneg _ _)]
  exact Finset.single_le_sum (f := fun j => (x j - y j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

theorem penalty_ineq (b t : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    2^b * Real.sqrt D ≤ 2^(2*b+t+4) * D + (1/(2:ℝ)^t)/16 := by
  let T := (2:ℝ)^(2*b+t+4)
  let L := (2:ℝ)^b
  have he : T * ((1/(2:ℝ)^t)/16) = L^2 := by
    unfold T L
    rw [pow_add,pow_add,mul_comm 2 b,pow_mul]
    field_simp
    ring
  change L * _ ≤ T * D + _
  apply le_of_mul_le_mul_left _ (show 0 < T by unfold T; positivity)
  rw [mul_add T,he]
  nlinarith [sq_nonneg (T * Real.sqrt D - L),
    mul_nonneg (show 0 ≤ T*L by unfold T L; positivity) (Real.sqrt_nonneg D),
    congrArg (fun z => T^2*z) (Real.sq_sqrt hD)]

namespace Problem
variable (p : Problem k)
def polys := fun j => encodeSparse (p.g j)

theorem scaled_bound : (scaledCode p.polys (measurement k p.size)).weight ≤ modulus k p.size := by
  apply Prices.least_le
  intro j
  exact (Prices.sparse_le (scaledVar_weight (k := k) (measurement k p.size))
    _ (p.hb.coeff j) (p.hb.powers j)).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (sparse_length _ (p.hb.powers j) (p.hb.distinct j))) _)

theorem lower_gap (x y : Fin k → ℝ)
    (hx : ∀ i, |x i| ≤ 2^measurement k p.size)
    (hy : ∀ i, |y i| ≤ 2^measurement k p.size) :
    lower p.polys y - lower p.polys x ≤ (2:ℝ)^penalty k p.size * distanceSq x y +
      (1/(2:ℝ)^p.size.t)/16 := by
  let r := measurement k p.size
  let e := scaledCode p.polys r
  have he : (e.lip : ℝ) ≤ 2^modulus k p.size := by
    have h : e.lip ≤ (2:ℚ)^e.weight := by linarith [e.magnitude,e.bound_nonneg]
    exact (show (e.lip : ℝ) ≤ 2^e.weight by exact_mod_cast h).trans (exp_mono p.scaled_bound)
  have hmem {y : Fin k → ℝ} (h : ∀ i, |y i| ≤ 2^r) : ∀ i j, |embed r y i j| ≤ 1 := by
    intro i j
    rw [embed,of_apply,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using h i)
  have hdiff (i j : Fin k) : |embed r x i j - embed r y i j| ≤ Real.sqrt (distanceSq x y) := by
    simp only [embed,of_apply,← sub_div, abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^r)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (coordinate_le_distance _ _ _)
  have hh := e.lip_bound (hmem hx) (hmem hy) (Real.sqrt_nonneg _) hdiff
  unfold e at hh
  rw [scaledCode_eval, scaledCode_eval, abs_sub_comm] at hh
  exact ((le_abs_self _).trans hh).trans
    ((mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans
      (penalty_ineq (modulus k p.size) p.size.t _ (distanceSq_nonneg _ _)))

end Problem
end FairPCA.Complexity
