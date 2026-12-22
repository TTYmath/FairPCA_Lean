import FairPCA.AuxHeight
import FairPCA.SourceHeight
import FairPCA.PencilHeight

/-! The data and every adaptive threshold fit one common denominator of
polynomial length. The indices of a chart do not affect this bound. -/
namespace FairPCA.Complexity.Problem
open Perturb Bisection Height Systems
variable {k : ℕ} (p : Problem k)

structure Literals (q : Thresholds p.size.n) (D u : ℕ) : Prop where
  pos : 0 < D
  den : D ≤ 2^u
  rank : p.size.d ≤ u
  lin : ∀ σ : Type, Mat D (rationalMatrix (σ := σ) p.C) u
  data : ∀ (σ : Type) i, Mat D (rationalMatrix (σ := σ) (p.B i)) u
  pieces : ∀ (σ : Type) i j, Good D (lit (σ := σ) ((sparsePoly (p.g i)).coeff j)) u
  extra : ∀ (σ : Type) i, Good D (lit (σ := σ) (p.extras q i)) u

theorem literals_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q → ∃ D, p.Literals q D (p.size.total^j) := by
  obtain ⟨a,ha⟩ := source_height_poly k
  obtain ⟨b,hb⟩ := extra_cover k
  obtain ⟨j,hj⟩ := ((((Poly.total.pow a).add (Poly.total.pow b)).add Poly.L).add Poly.d).add
    (Poly.const 1)
  refine ⟨j,fun p bs q h => ?_⟩
  obtain ⟨d,hd,hd',hc,ht,hg⟩ := ha p
  obtain ⟨e,he,he',hx⟩ := hb p bs q h
  have hcap : p.size.total^a + p.size.total^b + p.size.L + p.size.d + 1 ≤ p.size.total^j :=
    hj p.size
  have hden : d*e ≤ 2^(p.size.total^j) :=
    (Nat.mul_le_mul hd' he').trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have input (σ : Type) (r : ℚ) (hr : RatBits p.size.L r) (ht : r.den ∣ d) :
      Good (d*e) (lit (σ := σ) r) (p.size.total^j) :=
    Good.const (by omega) (ht.trans (dvd_mul_right _ _))
      ((Nat.size_le.mp hr.1).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨d*e,Nat.mul_pos hd he,hden,by omega,?_,?_,?_,?_⟩
  · exact fun σ i l => input σ _ (p.hb.lin i l) (hc i l)
  · exact fun σ t i l => input σ _ (p.hb.data t i l) (ht t i l)
  · exact fun σ i l => ((hg σ i l).changeBase (dvd_mul_right d e)).mono (by omega)
  · exact fun σ i => ((hx σ i).changeBase (dvd_mul_left e d)).mono (by omega)

theorem Literals.filter_coeff {p : Problem k} {q : Thresholds p.size.n} {D u : ℕ}
    (hs : p.Literals q D u) (σ : Type) (i : ℕ) :
    Good D (lit (σ := σ) (p.filterQ.coeff i)) u := by
  by_cases hi : i < filterDegree k p.size + 1
  · exact hs.extra σ (.inr (.inr ⟨i,hi⟩))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt p.filter_bounds.2.2.1 (by omega)),lit,map_zero]
    exact (Good.zero _).mono (Nat.zero_le _)

end FairPCA.Complexity.Problem
