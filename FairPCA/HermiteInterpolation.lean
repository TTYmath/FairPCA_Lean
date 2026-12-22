import FairPCA.Basic

/-! # Independent real coordinates on conjugate root pairs

Interpolate arbitrary conjugation-compatible complex target values
at distinct nodes and take the real parts of the coefficients. One
coordinate on each nonreal pair records the real part and its partner
records the imaginary part. The construction allows any nonzero,
conjugation-compatible rescaling of the evaluation functional.
-/

noncomputable section
namespace FairPCA.Hermite
open Polynomial
open scoped ComplexConjugate

variable {n : ℕ}

def value (x : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ i, (x i : ℂ) * z^i.val

theorem value_conj (x : Fin n → ℝ) (z : ℂ) : value x (conj z) = conj (value x z) := by
  simp only [value, map_sum, _root_.map_mul, Complex.conj_ofReal, _root_.map_pow]

theorem interpolate {s : Finset ℂ} (hs : ∀ z ∈ s, conj z ∈ s) (hn : s.card ≤ n)
    (v : ℂ → ℂ) (hv : ∀ z, v (conj z) = conj (v z)) :
    ∃ x : Fin n → ℝ, ∀ z ∈ s, value x z = v z := by
  classical
  let p := Lagrange.interpolate s id v
  have hp (z : ℂ) (hz : z ∈ s) : p.eval z = v z :=
    Lagrange.eval_interpolate_at_node (v := id) v (Set.injOn_id (s : Set ℂ)) hz
  have hd : p.degree < n := (Lagrange.degree_interpolate_lt v (Set.injOn_id (s : Set ℂ))).trans_le
    (WithBot.coe_le_coe.mpr hn)
  have he (z : ℂ) : p.eval z = ∑ i : Fin n, p.coeff i.val * z^i.val := by
    by_cases h : p = 0
    · simp [h]
    rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).mpr hd)]
    exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * z^i) n).symm
  refine ⟨fun i => (p.coeff i.val).re, fun z hz => ?_⟩
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  calc
    _ = p.eval z + conj (p.eval (conj z)) := by
      rw [value, he, he, map_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [_root_.map_mul, _root_.map_pow, Complex.conj_conj,
        ← add_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
    _ = _ := by rw [hp _ hz, hp _ (hs z hz), hv, Complex.conj_conj, two_mul]

/-- A real linear functional at each node, selecting one of the two parts. -/
def coordinate (z t : ℂ) : ℝ := if z.im < 0 then t.im else t.re

def chart (n : ℕ) (s : Finset ℂ) (c : ℂ → ℂ) :
    (Fin n → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun x z := coordinate z (c z * value x z)
  map_add' x y := by
    funext z
    have h : value (x+y) z = value x z + value y z := by
      simp [value, add_mul, Finset.sum_add_distrib]
    rw [Pi.add_apply, h, mul_add]
    unfold coordinate
    split <;> simp
  map_smul' a x := by
    funext z
    have h : value (a • x) z = (a:ℂ) * value x z := by
      simp [value, Finset.mul_sum, mul_assoc]
    rw [Pi.smul_apply, h, mul_left_comm]
    unfold coordinate
    split <;> simp

private def target (t : ℂ → ℝ) (z : ℂ) : ℂ :=
  if z.im < 0 then (t (conj z) : ℂ) + t z * Complex.I
  else if 0 < z.im then (t z : ℂ) - t (conj z) * Complex.I
  else t z

private theorem target_conj (t : ℂ → ℝ) (z : ℂ) :
    target t (conj z) = conj (target t z) := by
  unfold target
  rw [Complex.conj_im, Complex.conj_conj]
  rcases lt_trichotomy z.im 0 with h|h|h
  · simp [h, not_lt_of_ge h.le, sub_eq_add_neg]
  · simp [h, Complex.conj_eq_iff_im.mpr h]
  · simp [h, not_lt_of_ge h.le]

private theorem coordinate_target (t : ℂ → ℝ) (z : ℂ) :
    coordinate z (target t z) = t z := by
  unfold coordinate target
  split_ifs <;> simp

theorem chart_surjective {s : Finset ℂ} (hs : ∀ z ∈ s, conj z ∈ s) (hn : s.card ≤ n)
    {c : ℂ → ℂ} (hc : ∀ z, c (conj z) = conj (c z)) (hnz : ∀ z, c z ≠ 0) :
    Function.Surjective (chart n s c) := by
  classical
  intro b
  let t : ℂ → ℝ := fun z => if h : z ∈ s then b ⟨z,h⟩ else 0
  let v : ℂ → ℂ := fun z => target t z / c z
  have hv (z : ℂ) : v (conj z) = conj (v z) := by
    unfold v
    rw [target_conj, hc, map_div₀]
  obtain ⟨x,hx⟩ := interpolate hs hn v hv
  refine ⟨x, ?_⟩
  funext z
  change coordinate z (c z * value x z) = _
  rw [hx _ z.property]
  unfold v
  rw [mul_div_cancel₀ _ (hnz _), coordinate_target]
  simp [t]

end FairPCA.Hermite
