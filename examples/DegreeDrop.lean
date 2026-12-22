import FairPCA

/-! # Specialization at a vanishing factor

For the pair a*t and t-1 the lowest nonzero coefficient in U is
a*t*(t-1) if a ≠ 0, and it is t-1 at index 1 if a = 0.
With both factors identically zero the first surviving coefficient
is 1 at index 2. All three are exact identities over the reals.
-/
open Polynomial FairPCA FairPCA.Sample
noncomputable section
namespace CheckProjection

def pair (a : ℝ) : Tests ℝ := [(.eq, C a * X), (.pos, X - C 1)]

example : (auxiliary (pair 0)).coeff 0 = 0 ∧
    (auxiliary (pair 0)).coeff 1 = X - C 1 := by
  have hh : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have h : zeroFactors (pair 0) = 1 := by simp [zeroFactors,pair,hh]
  refine ⟨auxiliary_lower (pair 0) (by omega),?_⟩
  rw [← h,auxiliary_coeff]
  simp [pair,Sample.product,hh]

example (a : ℝ) (ha : a ≠ 0) :
    (auxiliary (pair a)).coeff 0 = (C a * X)*(X-C 1) := by
  have hh : (X - 1 : ℝ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℝ)
  have hz : C a * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) X_ne_zero
  have h : zeroFactors (pair a) = 0 := by simp [zeroFactors,pair,hh,hz]
  rw [← h,auxiliary_coeff]
  simp [pair,Sample.product,hh,hz]

example : (auxiliary ([ (.eq,0),(.pos,0) ] : Tests ℝ)).coeff 2 = 1 := by
  let s : Tests ℝ := [(.eq,0),(.pos,0)]
  have h : zeroFactors s = 2 := by simp [zeroFactors,s]
  rw [← h]
  change (auxiliary s).coeff (zeroFactors s) = 1
  rw [auxiliary_coeff]
  simp [s,Sample.product]

end CheckProjection
