import FairPCA.Sample

/-!
# Recovering the product of all nonzero factors by one extra variable

Multiplying U + Fᵢ rather than Fᵢ gives one common polynomial, even when
specialization makes a subset of the Fᵢ vanish identically. Its first
nonzero coefficient in U equals the desired product. Only the number of
vanishing factors matters, so a family of m tests has m+1 candidate indices.
-/

noncomputable section
namespace FairPCA.Sample
open Polynomial
open scoped Classical
variable {K : Type} [Field K]

def zeroFactors : Tests K → ℕ
  | [] => 0
  | a :: s => if a.2 = 0 then zeroFactors s + 1 else zeroFactors s

def auxiliary (s : Tests K) : Polynomial (K[X]) :=
  (s.map (fun a => X + C a.2)).prod

theorem zeroFactors_le (s : Tests K) : zeroFactors s ≤ s.length := by
  induction s with
  | nil => simp [zeroFactors]
  | cons a s ih =>
    rw [zeroFactors, List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

theorem auxiliary_factor (s : Tests K) :
    ∃ q : Polynomial (K[X]), auxiliary s = X ^ zeroFactors s * q ∧ q.coeff 0 = product s := by
  induction s with
  | nil => exact ⟨1, by simp [auxiliary,zeroFactors], by simp [product]⟩
  | cons a s ih =>
    obtain ⟨q, hq, hc⟩ := ih
    have h : auxiliary (a :: s) = (X + C a.2) * auxiliary s := rfl
    rw [zeroFactors, h, hq, product]
    by_cases ha : a.2 = 0
    · refine ⟨q, ?_, ?_⟩
      · simp [ha, pow_succ', mul_assoc]
      · simp [ha, hc]
    · refine ⟨(X + C a.2) * q, ?_, ?_⟩
      · rw [if_neg ha, mul_left_comm]
      · rw [if_neg ha, add_mul, coeff_add, coeff_X_mul_zero, zero_add, coeff_C_mul, hc]

theorem auxiliary_coeff (s : Tests K) :
    (auxiliary s).coeff (zeroFactors s) = product s := by
  obtain ⟨q,hq,hc⟩ := auxiliary_factor s
  rw [hq, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hc]

theorem auxiliary_lower (s : Tests K) {i : ℕ} (hi : i < zeroFactors s) :
    (auxiliary s).coeff i = 0 := by
  obtain ⟨q,hq,_⟩ := auxiliary_factor s
  rw [hq, coeff_X_pow_mul', if_neg hi.not_ge]

theorem auxiliary_first (s : Tests K) :
    IsLeast {i | (auxiliary s).coeff i ≠ 0} (zeroFactors s) := by
  refine ⟨?_, fun i hi => le_of_not_gt (fun h => hi (auxiliary_lower s h))⟩
  change (auxiliary s).coeff (zeroFactors s) ≠ 0
  rw [auxiliary_coeff]
  exact product_ne_zero s

end FairPCA.Sample

