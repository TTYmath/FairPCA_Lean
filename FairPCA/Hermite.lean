import FairPCA.HermitePairs

/-! # Hermite's signature theorem

The matrix is formed by polynomial arithmetic in the coefficient field.
Over the reals, its signature is the Tarski query on distinct real roots.
The proof uses polynomial interpolation and allows arbitrary repeated
roots, constant polynomials and vanishing values of the query polynomial.
-/

noncomputable section
namespace FairPCA.Hermite
open Polynomial
open scoped ComplexConjugate

private theorem sum_conj (f : ℝ[X]) {G : Type} [AddCommMonoid G] (b : ℂ → G) :
    ∑ z ∈ nodes f, b (conj z) = ∑ z ∈ nodes f, b z :=
  Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z)
    (nodes_conj f) (nodes_conj f) (fun z _ => Complex.conj_conj z)
    (fun z _ => Complex.conj_conj z) (fun _ _ => rfl)

private theorem sum_pairs (f : ℝ[X]) {G : Type} [AddCommGroup G] [IsAddTorsionFree G]
    (b c : ℂ → G) (h : ∀ z, b z + b (conj z) = c z + c (conj z)) :
    ∑ z ∈ nodes f, b z = ∑ z ∈ nodes f, c z := by
  have he := Finset.sum_congr (s₁ := nodes f) rfl (fun z _ => h z)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_conj f b, sum_conj f c,
    ← two_nsmul, ← two_nsmul] at he
  exact smul_right_injective G (by decide : (2:ℕ) ≠ 0) he

def factor (f q : ℝ[X]) (z : ℂ) := phase z (amplitude f q z)

theorem factor_conj (f q : ℝ[X]) (z : ℂ) :
    factor f q (conj z) = conj (factor f q z) := by
  rw [factor, factor, amplitude_conj, phase_conj]

theorem diagonal_form (f q : ℝ[X]) (x : Fin f.natDegree → ℝ) :
    (matrix f q).toQuadraticForm' x = ∑ z ∈ nodes f,
      weight z (amplitude f q z) * (coordinate z (factor f q z * value x z))^2 := by
  have h := congrArg Complex.re (quadratic_value f q x)
  rw [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  symm
  apply sum_pairs
  intro z
  simp only [factor, amplitude_conj, value_conj]
  apply pair_value
  · intro hz
    rw [← Complex.conj_eq_iff_im, ← amplitude_conj, Complex.conj_eq_iff_im.mpr hz]
  · intro hz
    rw [← Complex.conj_eq_iff_im, ← value_conj, Complex.conj_eq_iff_im.mpr hz]

theorem signature_nodes (f q : ℝ[X]) :
    signature (matrix f q) =
      ∑ z ∈ nodes f, if z.im = 0 then sign (amplitude f q z).re else 0 := by
  let L := chart f.natDegree (nodes f) (factor f q)
  have hs : Function.Surjective L := chart_surjective (nodes_conj f)
    (nodes_card f) (factor_conj f q) (fun _ => phase_ne _ _)
  let w := fun z : nodes f => weight z (amplitude f q z)
  have hd (x) : (matrix f q).toQuadraticForm' x = ∑ z, w z * (L x z)^2 := by
    rw [diagonal_form]
    exact Finset.sum_subtype _ (fun _ => Iff.rfl) _
  rw [signature_of_diagonal _ w L hs hd]
  calc
    _ = ∑ z ∈ nodes f, sign (weight z (amplitude f q z)) :=
      (Finset.sum_subtype _ (fun _ => Iff.rfl) _).symm
    _ = _ := by
      apply sum_pairs
      intro z
      rw [amplitude_conj]
      exact pair_sign _ _

/-- Multiplicities scale the nonzero real diagonal entries by a positive
integer, so they do not change the individual contributions. -/
theorem signature_real (f q : ℝ[X]) :
    signature (matrix f q) = ∑ x ∈ f.roots.toFinset, sign (q.eval x) := by
  rw [signature_nodes, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij' (fun (x : ℝ) _ => (x : ℂ)) (fun (z : ℂ) _ => z.re)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(nodes_real f x).mpr hx, Complex.ofReal_im x⟩
  · intro z hz
    obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hz
    rw [← nodes_real, Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hi)]
    exact hm
  · exact fun x _ => Complex.ofReal_re x
  · intro z hz
    exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (Finset.mem_filter.mp hz).2)
  · intro x hx
    have hm : 0 < (extend f).roots.count (x : ℂ) :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ((nodes_real f x).mpr hx))
    rw [amplitude, eval_real, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, zero_mul, sub_zero, sign_mul_pos (by exact_mod_cast hm)]

/-- The signature is the Tarski query on the distinct real roots of f. -/
theorem signature_matrix (f q : ℝ[X]) :
    signature (matrix f q) =
      ∑ x ∈ f.roots.toFinset, (if 0 < q.eval x then 1 else if q.eval x < 0 then -1 else 0 : ℤ) :=
  signature_real f q

end FairPCA.Hermite
