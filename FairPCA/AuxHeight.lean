import FairPCA.SystemDegree
import FairPCA.Height

/-! A common denominator for the finitely many rational literals added to
a query. Unlike the input data, these include the adaptive thresholds. -/
noncomputable section
namespace FairPCA.Complexity
open Perturb Bisection Height

def auxWidth (k : ℕ) (x : Size) :=
  multiplier k x + spectrum k x + window k x + maxExponent k x + value k x +
  radius k x + entry k x + coeffCap k x + k + 12

theorem auxWidth_poly (k : ℕ) : Poly (auxWidth k) :=
  (((((((((multiplier_poly k).add (spectrum_poly k)).add (window_poly k)).add
    (maxExponent_poly k)).add (value_poly k)).add (radius_poly k)).add (entry_poly k)).add
    (coeffCap_poly k)).add (Poly.const k)).add (Poly.const 12)

private theorem inc {z : ℚ} {a b : ℕ} (h : RatBits a z) (hab : a ≤ b) : RatBits b z :=
  ⟨h.1.trans hab,h.2.trans hab⟩

private theorem powTwo (r : ℕ) : RatBits (r+1) ((2:ℚ)^r) := by
  simpa using ratBits_of_nat_fraction (x := 2^r) (e := r) le_rfl (y := 1)
    (Nat.one_le_pow _ _ (by decide)) (by decide)

namespace Problem
variable {k : ℕ} (p : Problem k)

abbrev Extra (k : ℕ) (x : Size) :=
  Fin 6 ⊕ Index x.n ⊕ Fin (filterDegree k x + 1)

def constants : Fin 6 → ℚ :=
  ![(p.scale:ℚ), (p.range:ℚ), (p.range:ℚ)/2, cutoffRat k p.width, 1/2, (1/2)^p.exponent]

theorem constants_bits (i : Fin 6) : RatBits (auxWidth k p.size) (p.constants i) := by
  have he := p.exponent_bounds.2
  unfold auxWidth
  fin_cases i
  · change RatBits _ ((p.scale:ℕ):ℚ)
    rw [scale,Nat.cast_pow,Nat.cast_ofNat]
    exact inc (powTwo _) (by omega)
  · change RatBits _ ((p.range:ℕ):ℚ)
    have h : RatBits (spectrum k p.size + 2 + 1) (p.range:ℚ) := spectralRadius_bits _ _ _ _
    exact inc h (by omega)
  · change RatBits _ ((p.range:ℚ)/2)
    have heq : (p.range:ℚ)/2 = 2^(spectrum k p.size+1) := by
      simp only [range,Perturb.spectralRadius,spectrum,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_ofNat,pow_succ]
      ring
    rw [heq]
    exact inc (powTwo _) (by omega)
  · exact inc (cutoffRat_bits k (window k p.size)) (by omega)
  · exact inc (show RatBits 2 (1/2) by simpa using dyadic_bits 1) (by omega)
  · exact inc (dyadic_bits p.exponent) (by omega)

def extras (q : Thresholds p.size.n) : Extra k p.size → ℚ :=
  Sum.elim p.constants (Sum.elim q (fun i => p.filterQ.coeff i.val))

theorem extra_bits {bs : List Bool} {q : Thresholds p.size.n}
    (h : Plan.question p.tree bs = some q) (i : Extra k p.size) :
    RatBits (auxWidth k p.size) (p.extras q i) := by
  obtain ⟨hv,he⟩ := (p.safe.question h).2
  have hv' : valueSteps p.code.radius p.size.t ≤ value k p.size :=
    Nat.add_le_add_right (Nat.add_le_add_left p.radius_bound.1 _) _
  have he' := p.entry_bound
  rcases i with i|((_|⟨a,b⟩)|i)
  · exact p.constants_bits i
  · exact inc (hv.bits p.radius_bound) (by unfold auxWidth; omega)
  · exact inc ((he a b).bits (show RatBits 1 1 by unfold RatBits; decide))
      (by unfold auxWidth; omega)
  · exact inc (p.filter_bounds.2.2.2 i.val) (by unfold auxWidth; omega)

theorem extra_cover (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q →
      ∃ D : ℕ, 0 < D ∧ D ≤ 2^(p.size.total^j) ∧
      ∀ (σ : Type) i, Good D (MvPolynomial.C (p.extras q i) : MvPolynomial σ ℚ) (p.size.total^j) := by
  have hc : Poly (fun x => Fintype.card (Extra k x)) := by
    simp only [Extra,Index,Fintype.card_sum,Fintype.card_fin,Fintype.card_option,Fintype.card_prod]
    exact (Poly.const 6).add (((Poly.n.mul Poly.n).add (Poly.const 1)).add
      ((filterDegree_poly k).add (Poly.const 1)))
  have hw := auxWidth_poly k
  obtain ⟨j,hj⟩ := (hc.mul hw).add hw
  refine ⟨j,fun p bs q h => ?_⟩
  let f := p.extras q
  let D := ∏ i, (f i).den
  have hd : 0 < D := Finset.prod_pos (fun i _ => Rat.den_pos _)
  have hD : D ≤ 2^(p.size.total^j) := by
    calc
      D ≤ ∏ _i : Extra k p.size, 2^(auxWidth k p.size) :=
        Finset.prod_le_prod' fun i _ => (Nat.size_le.mp (p.extra_bits h i).2).le
      _ ≤ _ := by
        rw [Finset.prod_const,Finset.card_univ,← pow_mul,mul_comm]
        exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans (hj p.size))
  refine ⟨D,hd,hD,fun σ i => ?_⟩
  have hv : auxWidth k p.size ≤ p.size.total^j := (Nat.le_add_left _ _).trans (hj p.size)
  have hdiv : (f i).den ∣ D := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
  exact (Good.const (σ := σ) (by unfold auxWidth; omega : 1 ≤ auxWidth k p.size)
    hdiv (Nat.size_le.mp (p.extra_bits h i).1).le).mono hv

end Problem
end FairPCA.Complexity
