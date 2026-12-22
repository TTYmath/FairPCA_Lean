import FairPCA.ClearPoly
import FairPCA.Relations
import FairPCA.MatrixHeight

/-!
Height bounds for the rational polynomials in a chart. The determinant
estimate is applied to each principal minor and the number of minors only
contributes its binary logarithm. For a polynomial objective the sum of
monomial exponents controls all powers of the traces together.
-/

namespace FairPCA.Small
open Height Systems Polynomial
variable {σ : Type} {D n k w b u ℓ s : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ
variable {A : Sq P(σ) n}

private theorem neg_one_pow_height (D j : ℕ) : Good D ((-1 : P(σ)) ^ j) 0 := by
  simpa only [Nat.mul_zero] using ((Good.one (σ := σ) D).neg.pow j)

theorem charpolyCoeff_height (hA : Mat D A w) (j : ℕ) :
    Good D (A.charpoly.coeff j) (n*w+n*n+n) := by
  by_cases hj : j ≤ n
  · have h := Matrix.charpoly_coeff_eq_sum_minors A (n-j)
      (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
    rw [Fintype.card_fin, Nat.sub_sub_self hj] at h
    rw [h]
    have hs : ((Finset.univ : Finset (Fin n)).powersetCard (n-j)).card ≤ 2^n := by
      calc
        _ ≤ ((Finset.univ : Finset (Fin n)).powerset).card :=
          Finset.card_le_card fun _ ht =>
            Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1
        _ = _ := by simp
    have hm (t : Finset (Fin n)) (ht : t ∈ Finset.univ.powersetCard (n-j)) :
        Good D (A.submatrix (Subtype.val : t → Fin n) (Subtype.val : t → Fin n)).det
          (n*w+n*n) := by
      have hc : Fintype.card t ≤ n := by
        rw [Fintype.card_coe, (Finset.mem_powersetCard.mp ht).2]
        exact Nat.sub_le _ _
      exact (Height.det (A := A.submatrix (Subtype.val : t → Fin n) (Subtype.val : t → Fin n))
        (fun i l => hA i.val l.val)).mono
        (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul hc hc))
    exact ((neg_one_pow_height D (n-j)).mul (Good.sum _ _ hm hs)).mono (by omega)
  · have hj' : A.charpoly.natDegree < j := by
      rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, ← not_le]
    rw [coeff_eq_zero_of_natDegree_lt hj']
    exact (Good.zero D).mono (Nat.zero_le _)

theorem signCoeffPoly_height (hA : Mat D A w) (j : ℕ) :
    Good D (signCoeffPoly A j) (n*w+n*n+n) := by
  have h₁ : (-1 : Polynomial P(σ)) ^ n = C ((-1 : P(σ)) ^ n) := by simp
  have h₂ : -(X : Polynomial P(σ)) = C (-1) * X := by
    rw [_root_.map_neg, _root_.map_one]
    exact (neg_one_mul (X : Polynomial P(σ))).symm
  rw [signCoeffPoly, h₁, h₂, coeff_C_mul, comp_C_mul_X_coeff]
  exact ((neg_one_pow_height D n).mul ((charpolyCoeff_height hA j).mul
    (neg_one_pow_height D j))).mono (by omega)

theorem aeval_height (p : ℚ[X]) (hA : Mat D A w)
    (hp : ∀ i, Good D (MvPolynomial.C (p.coeff i) : P(σ)) u) :
    Mat D (aeval A p) (u + p.natDegree*(w+n) + (p.natDegree+1)) := by
  intro i j
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine Good.sum _ _ ?_ (by rw [Finset.card_range]; exact Nat.lt_two_pow_self.le)
  intro l hl
  rw [Matrix.smul_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact (hp l).mul ((hA.pow l i j).mono
    (Nat.mul_le_mul_right _ (Finset.mem_range_succ_iff.mp hl)))

def filterDenWeight (n m h w u : ℕ) :=
  u + (2*h*(m+1))*(w+n) + (2*h*(m+1)+1) + 1

def filterNumWeight (n m h w u : ℕ) :=
  let t := filterDenWeight n m h w u
  t + (n*t+n*n) + n

theorem filterAeval_height (R : ℚ) (m h : ℕ) (hA : Mat D A w)
    (hp : ∀ i, Good D (MvPolynomial.C ((filterPoly R m h).coeff i) : P(σ)) u) :
    Mat D (aeval A (filterPoly R m h)) (u + (2*h*(m+1))*(w+n) + (2*h*(m+1)+1)) := by
  simpa only [filterPoly_degree] using aeval_height (filterPoly R m h) hA hp

theorem filterDenPoly_height (R : ℚ) (m h : ℕ) (hA : Mat D A w)
    (hp : ∀ i, Good D (MvPolynomial.C ((filterPoly R m h).coeff i) : P(σ)) u) :
    Mat D (filterDenPoly R m h A) (filterDenWeight n m h w u) :=
  (filterAeval_height R m h hA hp).add (filterAeval_height R m h hA.neg hp)

theorem filterNumPoly_height (R : ℚ) (m h : ℕ) (hA : Mat D A w)
    (hp : ∀ i, Good D (MvPolynomial.C ((filterPoly R m h).coeff i) : P(σ)) u) :
    Mat D (filterNumPoly R m h A) (filterNumWeight n m h w u) :=
  ((filterAeval_height R m h hA hp).mono (Nat.le_succ _)).mul
    (filterDenPoly_height R m h hA hp).adjugate

theorem scaledPiecePoly_height {g : MvPolynomial (Fin k) ℚ} {q : P(σ)} {v : Fin k → P(σ)}
    (hq : Good D q b) (hv : ∀ i, Good D (v i) w)
    (hg : ∀ i, Good D (lit (g.coeff i) : P(σ)) u)
    (hℓ : g.totalDegree ≤ ℓ) (hs : g.support.card ≤ 2^s) :
    Good D (scaledPiecePoly g q v) (u + ℓ*b + ℓ*w + s) := by
  apply Good.sum _ _ _ hs
  intro e he
  have he' : ∑ i ∈ e.support, e i ≤ ℓ := (MvPolynomial.le_totalDegree he).trans hℓ
  have hp := Good.prod_weights e.support (fun i => v i ^ e i) (fun i => e i * w)
    (fun i _ => (hv i).pow (e i))
  rw [← Finset.sum_mul] at hp
  exact ((hg e).mul ((hq.pow _).mono
    (Nat.mul_le_mul_right b ((Nat.sub_le _ _).trans hℓ)))).mul
    (hp.mono (Nat.mul_le_mul_right _ he'))

def objectiveWeight (n b u ℓ s : ℕ) :=
  (ℓ+1)*b + (ℓ+1)*(u+b+n+n) + u + s + 2

theorem objectivePoly_height {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : MvPolynomial (Fin k) ℚ} {q : P(σ)} {N : Sq P(σ) n} {c : ℚ}
    (hN : Mat D N b) (hq : Good D q b) (hC : Mat D (rationalMatrix C : Sq P(σ) n) u)
    (hB : ∀ i, Mat D (rationalMatrix (B i) : Sq P(σ) n) u)
    (hc : Good D (lit c : P(σ)) u)
    (hg : ∀ i, Good D (lit (g.coeff i) : P(σ)) u)
    (hℓ : g.totalDegree ≤ ℓ) (hs : g.support.card ≤ 2^s) :
    Good D (objectivePoly C B g q N c) (objectiveWeight n b u ℓ s) := by
  let T := u+b+n+n
  let U := (ℓ+1)*b + (ℓ+1)*T + u + s
  have hT : Good D (tracePoly C N) T := (hC.mul hN).trace
  have hv (i : Fin k) : Good D (tracePoly (B i) N) T := ((hB i).mul hN).trace
  have ha : Good D (q ^ g.totalDegree * tracePoly C N) U := by
    apply ((hq.pow _).mul hT).mono
    have hh := Nat.mul_le_mul_right b hℓ
    dsimp only [U]
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
  have hb : Good D (q * scaledPiecePoly g q (fun i => tracePoly (B i) N)) U := by
    apply (hq.mul (scaledPiecePoly_height hq hv hg hℓ hs)).mono
    dsimp only [U]
    rw [Nat.succ_mul, Nat.succ_mul]
    omega
  have hq' : Good D (q ^ (g.totalDegree + 1) * lit c) (U+1) := by
    apply ((hq.pow _).mul hc).mono
    have hh := Nat.mul_le_mul_right b (Nat.add_le_add_right hℓ 1)
    dsimp only [U]
    omega
  exact (ha.add hb).sub hq'

end FairPCA.Small
