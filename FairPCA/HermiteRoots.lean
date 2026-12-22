import FairPCA.HermiteInterpolation
import FairPCA.HermiteInertia

/-! # The weighted evaluation formula for the matrix quadratic form -/

noncomputable section
namespace FairPCA.Hermite

open Polynomial
open scoped ComplexConjugate

def extend (f : ℝ[X]) : ℂ[X] := f.map Complex.ofRealHom

def nodes (f : ℝ[X]) : Finset ℂ := (extend f).roots.toFinset

/-- Each distinct node receives the multiplicity of that root times its query weight. -/
def amplitude (f q : ℝ[X]) (z : ℂ) : ℂ :=
  ((extend f).roots.count z : ℂ) * (extend q).eval z

theorem extend_conj (f : ℝ[X]) : (extend f).map (conj : ℂ →+* ℂ) = extend f := by
  have h : (conj : ℂ →+* ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    simp
  rw [extend, map_map, h]

theorem eval_conj (f : ℝ[X]) (z : ℂ) :
    (extend f).eval (conj z) = conj ((extend f).eval z) := by
  rw [← eval₂_at_apply, ← eval_map, extend_conj]

theorem eval_real (f : ℝ[X]) (x : ℝ) :
    (extend f).eval (x : ℂ) = ((f.eval x : ℝ) : ℂ) := by
  rw [extend, eval_map]
  exact eval₂_at_apply Complex.ofRealHom x

theorem count_conj (f : ℝ[X]) (z : ℂ) :
    (extend f).roots.count (conj z) = (extend f).roots.count z := by
  have h := (IsAlgClosed.splits (extend f)).roots_map (conj : ℂ →+* ℂ)
  rw [extend_conj] at h
  have ht := Multiset.count_map_eq_count' (conj : ℂ →+* ℂ) (extend f).roots
    (RingHom.injective _) z
  rw [← h] at ht
  exact ht

theorem amplitude_conj (f q : ℝ[X]) (z : ℂ) :
    amplitude f q (conj z) = conj (amplitude f q z) := by
  rw [amplitude, amplitude, count_conj, eval_conj, _root_.map_mul, map_natCast]

theorem nodes_conj (f : ℝ[X]) (z : ℂ) (h : z ∈ nodes f) : conj z ∈ nodes f := by
  simp only [nodes, Multiset.mem_toFinset, ← Multiset.count_pos, count_conj] at h ⊢
  exact h

theorem nodes_card (f : ℝ[X]) : (nodes f).card ≤ f.natDegree := by
  apply (Multiset.toFinset_card_le _).trans
  apply (card_roots' _).trans
  exact (natDegree_map _).le

theorem nodes_real (f : ℝ[X]) (x : ℝ) : (x : ℂ) ∈ nodes f ↔ x ∈ f.roots.toFinset := by
  by_cases hf : f = 0
  · simp [hf, nodes, extend]
  have hne : extend f ≠ 0 := Polynomial.map_ne_zero hf
  rw [nodes, Multiset.mem_toFinset, Multiset.mem_toFinset, mem_roots hne,
    mem_roots hf, IsRoot.def, IsRoot.def, eval_real, Complex.ofReal_eq_zero]

theorem matrix_entry (f q : ℝ[X]) (i j : Fin f.natDegree) :
    (matrix f q i j : ℂ) = ∑ z ∈ nodes f, amplitude f q z * (z^i.val * z^j.val) := by
  change Complex.ofRealHom (moment f (q * X^(i.val+j.val))) = _
  rw [map_moment, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    moment_roots, Finset.sum_multiset_map_count]
  apply Finset.sum_congr rfl
  intro z _
  rw [nsmul_eq_mul, eval_mul, eval_pow, eval_X, pow_add, ← mul_assoc]
  rfl

theorem quadratic_value (f q : ℝ[X]) (x : Fin f.natDegree → ℝ) :
    ((matrix f q).toQuadraticForm' x : ℂ) =
      ∑ z ∈ nodes f, amplitude f q z * value x z ^ 2 := by
  change (((matrix f q).toBilin' x x : ℝ) : ℂ) = _
  rw [Matrix.toBilin'_apply]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, matrix_entry, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, j]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [value, pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end FairPCA.Hermite
