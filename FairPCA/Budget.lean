import FairPCA.Reduction
import FairPCA.ColumnSelection

/-! # Computable dyadic search lengths

An explicit rational R suffices. No approximation to a real logarithm
is needed. The costs here count Boolean oracle calls only. -/
namespace FairPCA
open Bisection

def radiusBits (R : ℚ) : ℕ := R.num.natAbs.size
def valueSteps (R : ℚ) (t : ℕ) : ℕ := t + radiusBits R + 3
def matrixSteps (n : ℕ) (R : ℚ) (t : ℕ) : ℕ := t + radiusBits R + 2*n.size + 7
def queries (n : ℕ) (R : ℚ) (t : ℕ) : ℕ := valueSteps R t + n^2 * matrixSteps n R t
def precision (n : ℕ) (R : ℚ) (t : ℕ) : ℚ := tolerance t / (32 * n * R)

theorem precision_cast (n : ℕ) (R : ℚ) (t : ℕ) :
    (precision n R t : ℝ) = (1 / (2:ℝ)^t) / (32 * n * R) := by simp [precision,tolerance]

theorem radius_le (R : ℚ) : (R : ℝ) ≤ 2 ^ radiusBits R := by
  have h₁ : (1 : ℝ) ≤ R.den := by exact_mod_cast R.den_pos
  have h₂ : (R.num : ℝ) ≤ R.num.natAbs := by
    have hh := (Int.cast_le (R := ℝ)).mpr (Int.le_natAbs (a := R.num))
    rwa [Int.cast_natCast] at hh
  rw [Rat.cast_def, div_le_iff₀ (by positivity)]
  have h₃ : (R.num.natAbs : ℝ) ≤ 2 ^ radiusBits R :=
    by exact_mod_cast (Nat.lt_size_self R.num.natAbs).le
  exact (h₂.trans h₃).trans (le_mul_of_one_le_right (by positivity) h₁)

theorem valueSteps_width (R : ℚ) (t : ℕ) :
    2 * (R : ℝ) / 2^valueSteps R t ≤ (1 / (2:ℝ)^t) / 4 := by
  rw [valueSteps,pow_add,pow_add]
  calc
    _ ≤ 2 * (2:ℝ)^radiusBits R / (2 ^ t * 2 ^ radiusBits R * 2 ^ 3) := by
      gcongr
      exact radius_le R
    _ = _ := by field_simp; ring

theorem matrixSteps_width {n : ℕ} (hn : 0 < n) {R : ℚ} (hR : 0 < (R : ℝ)) (t : ℕ) :
    4 / (2 : ℝ)^matrixSteps n R t ≤ (precision n R t : ℝ) / n := by
  have hn' : (n : ℝ) ≤ 2^n.size := by exact_mod_cast (Nat.lt_size_self n).le
  rw [precision_cast, matrixSteps, pow_add,pow_add,pow_add, mul_comm 2 n.size, pow_mul]
  rw [div_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 4 * ((2:ℝ)^t * (32 * 2^n.size * 2^radiusBits R * 2^n.size)) := by
      gcongr
      exact radius_le R
    _ = _ := by ring

theorem precision_bounds {n : ℕ} (hn : 0 < n) {R : ℚ} (hR : 1 ≤ (R : ℝ)) (t : ℕ) :
    0 < (precision n R t : ℝ) ∧ 2 * (precision n R t : ℝ) < 1 ∧
      n * (precision n R t : ℝ) < (1:ℝ)/2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (1 : ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have h : (n : ℝ) * R ≤ 2^t * (n * R : ℝ) := le_mul_of_one_le_left (by positivity) ht
  have hnr : (n : ℝ) ≤ (n : ℝ) * R := le_mul_of_one_le_right (by positivity) hR
  rw [precision_cast,div_div, ← mul_div_assoc, ← mul_div_assoc]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem query_count (n : ℕ) (R : ℚ) (t : ℕ) :
    calls (entries n (matrixSteps n R t)) + valueSteps R t = queries n R t := by
  rw [entries_calls,queries,add_comm]

theorem queries_le (n : ℕ) (R : ℚ) (t : ℕ) :
    queries n R t ≤ (1 + n^2) * (t + radiusBits R + 2*n + 7) := by
  have hs : n.size ≤ n := le_of_not_gt fun h =>
    (not_le_of_gt Nat.lt_two_pow_self) (Nat.lt_size.mp h)
  unfold queries valueSteps matrixSteps
  rw [add_mul,one_mul]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem exhaustive_recovery_spec {n d : ℕ} (hd : d ≤ n) :
    RecoverySpec d (selectProjector hd) := by
  exact fun Y _ => ⟨(selectProjector_spec hd Y).1,fun _ hp => selectProjector_residual hd Y hp⟩

end FairPCA
