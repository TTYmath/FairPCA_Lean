import FairPCA.Height
import FairPCA.Quantitative

/-!
# A common denominator from the sparse rational input

One factor per input entry suffices, including the coefficient of every
listed monomial. Exponents identify variables and do not contribute a
denominator. The common product and every sparse polynomial have polynomial
weight for fixed k.
-/
namespace FairPCA

namespace Height
variable {σ : Type} {D E w L k : ℕ}

theorem Good.changeBase {p : MvPolynomial σ ℚ} (h : Good D p w) (hd : D ∣ E) :
    Good E p w :=
  ⟨h.mass_le, fun i => (h.den_dvd i).trans (pow_dvd_pow_of_dvd hd w)⟩

open MvPolynomial

/-- Accumulate the list with one bit of slack for each addition. -/
theorem good_sparse (g : Sparse k) (hc : ∀ q ∈ g, Perturb.RatBits L q.coeff)
    (hd : ∀ q ∈ g, q.coeff.den ∣ D) :
    Good D (sparsePoly g) (L+1+g.length) := by
  induction g with
  | nil =>
    simp only [sparsePoly, List.map_nil, List.sum_nil]
    exact (Good.zero D).mono (Nat.zero_le _)
  | cons q g ih =>
    have htail := ih (fun t ht => hc t (List.mem_cons_of_mem _ ht))
      (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    have hcoeff : Good D (C q.coeff : MvPolynomial (Fin k) ℚ) (L+1) :=
      Good.const (Nat.le_add_left 1 _) (hd q (List.mem_cons_self ..))
        ((Nat.size_le.mp (hc q (List.mem_cons_self ..)).1).le.trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ L)))
    have hprod : Good D (∏ i, (X i : MvPolynomial (Fin k) ℚ)^q.powers i) 0 := by
      have h (i : Fin k) : Good D ((X i : MvPolynomial (Fin k) ℚ)^q.powers i) 0 := by
        simpa using (Good.var D i).pow (q.powers i)
      simpa using Good.prod Finset.univ (fun i => (X i)^q.powers i)
        (fun i _ => h i)
    change Good D (C q.coeff * (∏ i, (X i)^q.powers i) + sparsePoly g) (L+1+g.length+1)
    exact ((hcoeff.mul hprod).mono (by omega : L+1+0 ≤ L+1+g.length)).add htail

end Height

namespace Complexity.Problem
open Height Perturb
variable {k : ℕ} (p : Problem k)

/-- Locations of the input rationals, allowing empty lists and zero multipliers. -/
abbrev SourceIndex :=
  ((Fin p.size.n × Fin p.size.n) ⊕ (Fin k × Fin p.size.n × Fin p.size.n)) ⊕
    (Σ a : Fin (p.size.s+1), Fin (p.g a).length)

def sourceEntry : p.SourceIndex → ℚ
  | .inl (.inl (i,j)) => p.C i j
  | .inl (.inr (a,i,j)) => p.B a i j
  | .inr ⟨a,i⟩ => ((p.g a).get i).coeff

def sourceDen : ℕ := ∏ i, (p.sourceEntry i).den

theorem sourceEntry_bits : ∀ i, RatBits p.size.L (p.sourceEntry i)
  | .inl (.inl (i,j)) => p.hb.lin i j
  | .inl (.inr (a,i,j)) => p.hb.data a i j
  | .inr ⟨a,i⟩ => p.hb.coeff a _ (List.get_mem (p.g a) i)

theorem sourceDen_pos : 0 < p.sourceDen :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem sourceEntry_dvd (i : p.SourceIndex) : (p.sourceEntry i).den ∣ p.sourceDen :=
  Finset.dvd_prod_of_mem (fun j => (p.sourceEntry j).den) (Finset.mem_univ i)

def sourceCount (k : ℕ) (x : Size) :=
  x.n*x.n + k*(x.n*x.n) + (x.s+1)*(x.degree+1)^k

theorem sourceCount_poly (k : ℕ) : Poly (sourceCount k) := by
  have hn := Poly.n.mul Poly.n
  exact (hn.add ((Poly.const k).mul hn)).add
    ((Poly.s.add (Poly.const 1)).mul ((Poly.degree.add (Poly.const 1)).pow k))

theorem sourceIndex_bound : Fintype.card p.SourceIndex ≤ sourceCount k p.size := by
  simp only [SourceIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
    Fintype.card_fin, sourceCount]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _i : Fin (p.size.s+1), (p.size.degree+1)^k :=
      Finset.sum_le_sum fun i _ => sparse_length _ (p.hb.powers i) (p.hb.distinct i)
    _ = _ := by simp

theorem sourceDen_bound : p.sourceDen ≤ 2^(p.size.L * sourceCount k p.size) := by
  calc
    _ ≤ ∏ _i : p.SourceIndex, 2^p.size.L :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
        (Nat.size_le.mp (p.sourceEntry_bits i).2).le
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ p.sourceIndex_bound)

theorem source_sparse (a : Fin (p.size.s+1)) :
    Good p.sourceDen (sparsePoly (p.g a)) (p.size.L+1+(p.size.degree+1)^k) := by
  have hd : ∀ q ∈ p.g a, q.coeff.den ∣ p.sourceDen := by
    intro q hq
    obtain ⟨i,rfl⟩ := List.get_of_mem hq
    exact p.sourceEntry_dvd (.inr ⟨a,i⟩)
  exact (good_sparse _ (p.hb.coeff a) hd).mono (Nat.add_le_add_left
    (sparse_length _ (p.hb.powers a) (p.hb.distinct a)) _)

/-- The exponent is uniform in the input and also in the variables of the
target polynomial ring. The same D is used for every piece and coefficient. -/
theorem source_height_poly (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k, ∃ D : ℕ, 0 < D ∧ D ≤ 2^(p.size.total^j) ∧
      (∀ i j, (p.C i j).den ∣ D) ∧
      (∀ a i j, (p.B a i j).den ∣ D) ∧
      ∀ (σ : Type) a m, Good D (MvPolynomial.C ((sparsePoly (p.g a)).coeff m) :
        MvPolynomial σ ℚ) (p.size.total^j) := by
  obtain ⟨j,hj⟩ := (Poly.L.mul (sourceCount_poly k)).add
    ((Poly.L.add (Poly.const 1)).add ((Poly.degree.add (Poly.const 1)).pow k))
  refine ⟨j,fun p => ⟨p.sourceDen, p.sourceDen_pos, ?_, ?_, ?_, ?_⟩⟩
  · exact p.sourceDen_bound.trans
      (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans (hj p.size)))
  · exact fun i j => p.sourceEntry_dvd (.inl (.inl (i,j)))
  · exact fun a i j => p.sourceEntry_dvd (.inl (.inr (a,i,j)))
  · exact fun σ a m => ((p.source_sparse a).coeff (τ := σ) m).mono
      ((Nat.le_add_left _ _).trans (hj p.size))

end Complexity.Problem
end FairPCA
