import Mathlib

/-! Diagonal deformation of a real polynomial. Its critical equations
have pure leading powers, so elementary reduction bounds the number
of critical points without a genericity assumption. -/
noncomputable section
namespace FairPCA.Critical
open MvPolynomial Finset Filter Topology
variable {r m d D : ℕ}
local notation "Pt" => Fin r → ℝ
local notation "Pol" => MvPolynomial (Fin r) ℝ


def shift (x : Pt) (i : Fin r) (t : ℝ) : Pt :=
  fun j => x j + t * (if j = i then 1 else 0)

@[simp] theorem shift_zero (x : Pt) (i : Fin r) : shift x i 0 = x := by
  funext j; simp [shift]

theorem deriv_shift (x : Pt) (i : Fin r) (p : Pol) :
    HasDerivAt (fun t => eval (shift x i t) p) (eval x (pderiv i p)) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℝ) c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    have hj := ((hasDerivAt_id' (0 : ℝ)).mul_const
      (if j = i then (1 : ℝ) else 0)).const_add (x j)
    have he : HasDerivAt (fun t => shift x i t j) (if j = i then 1 else 0) 0 := by
      simpa only [shift, one_mul] using hj
    simp only [pderiv_mul,map_mul,eval_X,map_add,pderiv_X,Pi.single_apply,apply_ite (eval x),map_one,map_zero]
    have h := hp.mul he
    simp only [shift_zero] at h
    exact h

theorem degree_partial (p : Pol) (i : Fin r) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono
    (show s - Finsupp.single i 1 ≤ s from tsub_le_self)).trans (le_totalDegree hs))

theorem partial_zero (p : Pol) (x : Pt)
    (h : IsLocalMax (fun y => eval y p) x) (i : Fin r) :
    eval x (pderiv i p) = 0 := by
  have h₀ : IsLocalMax (fun y => eval y p) (shift x i 0) := by simpa using h
  have hc : Continuous (shift x i) := continuous_pi fun j => by
    simp only [shift]; fun_prop
  exact (h₀.comp_continuous hc.continuousAt).hasDerivAt_eq_zero (deriv_shift x i p)

def deform (p : Pol) (D : ℕ) (ε : ℝ) : Pol :=
  p - C ε * ∑ i : Fin r, X i ^ (D+1)

def rhs (p : Pol) (D : ℕ) (ε : ℝ) (i : Fin r) : Pol :=
  C (ε * ((D+1 : ℕ) : ℝ))⁻¹ * pderiv i p

theorem rhs_degree (p : Pol) (ε : ℝ) (i : Fin r) (hd : p.totalDegree < D) :
    (rhs p D ε i).totalDegree < D := by
  refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
  rw [totalDegree_C,zero_add]
  exact (degree_partial p i).trans_lt hd

theorem critical_eq {ε : ℝ} (hε : 0 < ε) (p : Pol) (x : Pt)
    (h : IsLocalMax (fun y => eval y (deform p D ε)) x) (i : Fin r) :
    x i ^ D = eval x (rhs p D ε i) := by
  have hz := partial_zero _ _ h i
  have hs : pderiv i (∑ j : Fin r, (X j : Pol) ^ (D+1)) =
      ((D+1 : ℕ) : Pol) * X i ^ D := by
    rw [map_sum,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  simp only [deform,map_sub,pderiv_C_mul,hs,map_mul,eval_C,map_natCast,
    map_pow,eval_X,sub_eq_zero] at hz
  rw [rhs,map_mul,eval_C,hz]
  field_simp

theorem eval_deform (p : Pol) (D : ℕ) (ε : ℝ) (x : Pt) :
    eval x (deform p D ε) = eval x p - ε * ∑ i, x i^(D+1) := by
  simp [deform]

theorem deform_le (p : Pol) (T : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Pt) :
    eval x (deform p (2*T+1) ε) ≤ eval x p := by
  rw [eval_deform]
  apply sub_le_self
  apply mul_nonneg hε.le
  apply Finset.sum_nonneg
  intro i _
  exact (show Even (2*T+1+1) from ⟨T+1,by omega⟩).pow_nonneg _

end FairPCA.Critical

