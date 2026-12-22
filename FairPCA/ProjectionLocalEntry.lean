import FairPCA.ProjectionLocalMatrix
import FairPCA.ProjectionLocalPoly
import FairPCA.ProjectionCramer

/-! # A linear number of tests per signature, on a single stratum

Use the same upper bound for the dividend degree over the entire cell.
This avoids any tests on the degree of the query product. In particular,
the formula remains valid when that product vanishes. -/
noncomputable section
namespace FairPCA.Projection
open Cramer Polynomial SignQueries
variable {r n : ℕ} {s : Set (Point r)} {f q : Point r → ℝ[X]}

theorem cramer_padded (f q : ℝ[X]) {l : ℕ} (hl : bound f q ≤ l) (i j : Fin f.natDegree) :
    Hermite.matrix f q i j = entry f q f.natDegree l i.val j.val := by
  have hi : 0 < f.natDegree := Nat.zero_lt_of_lt i.isLt
  let b : Fin (f.natDegree+l) := ⟨f.natDegree-1,by omega⟩
  have he : (divisionMatrix f l).updateCol b (fun t => (rhs f q i j).coeff t.val) =
      numerator f q f.natDegree l i.val j.val := by
    ext a c
    simp only [Matrix.updateCol_apply,numerator,Matrix.of_apply,Fin.ext_iff,b]
    rfl
  rw [entry,← he]
  change _ = _ / (divisionMatrix f l).det / _
  rw [← remainder_cramer hi ((rhs_bound f q i j).trans_le hl) b (by unfold b; dsimp; omega),
    coeff_natDegree]
  rfl

theorem local_table (hf : LocalPoly s f) (d l : ℕ) (a b : Fin (d+l)) :
    LocalRat s (fun x => divisionTable (f x) d l a b) := by
  simp only [divisionTable,Matrix.of_apply]
  by_cases hb : b.val < d
  · simp only [if_pos hb]
    exact (LocalPoly.X.pow _).coeff _
  · simp only [if_neg hb]
    exact (hf.mul (LocalPoly.X.pow _)).coeff _

theorem local_entry (hf : LocalPoly s f) (hq : LocalPoly s q)
    (hn : ∀ x ∈ s, (f x).natDegree = n) (hne : ∀ x ∈ s, f x ≠ 0) (l i j : ℕ) :
    LocalRat s (fun x => entry (f x) (q x) n l i j) := by
  have ht := LocalRat.det (A := fun x => divisionTable (f x) n l) (local_table hf n l)
  have hd (x) (hx : x ∈ s) : (divisionTable (f x) n l).det ≠ 0 := by
    rw [← hn x hx]
    exact divisionMatrix_det (hne x hx) l
  have hc (x) (hx : x ∈ s) : (f x).coeff n ≠ 0 := by
    rw [← hn x hx,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (hne x hx)
  have hu : LocalRat s (fun x => (numerator (f x) (q x) n l i j).det) := by
    refine LocalRat.det (A := fun x => numerator (f x) (q x) n l i j) ?_
    intro a b
    simp only [numerator,Matrix.of_apply]
    by_cases hb : b.val = n-1
    · simp only [if_pos hb]
      exact ((hq.mul (LocalPoly.X.pow (i+j))).mul hf.derivative).coeff _
    · simp only [if_neg hb]
      exact local_table hf n l a b
  exact (hu.div ht hd).div (hf.coeff n) hc

def padded (f q : ℝ[X]) (n l : ℕ) : Sq ℝ n :=
  Matrix.of fun i j => entry f q n l i.val j.val

private theorem padded_spec (f q : ℝ[X]) {l : ℕ} (hl : bound f q ≤ l)
    (hn : f.natDegree = n) :
    (padded f q n l).IsSymm ∧
      Hermite.signature (padded f q n l) = Hermite.signature (Hermite.matrix f q) := by
  subst n
  have he : Hermite.matrix f q = padded f q f.natDegree l :=
    Matrix.ext (cramer_padded f q hl)
  rw [← he]
  exact ⟨Hermite.matrix_symm f q,rfl⟩

theorem local_signature_tests (hf : LocalPoly s f) (hq : LocalPoly s q)
    (hn : ∀ x ∈ s, (f x).natDegree = n) (hne : ∀ x ∈ s, f x ≠ 0)
    {l : ℕ} (hl : ∀ x ∈ s, bound (f x) (q x) ≤ l) :
    ∃ T : Finset (Poly r), T.card ≤ 2*(n+1) ∧ ∀ x ∈ s, ∀ y ∈ s,
      (∀ p ∈ T, code (value p x) = code (value p y)) →
      Hermite.signature (Hermite.matrix (f x) (q x)) =
        Hermite.signature (Hermite.matrix (f y) (q y)) := by
  have hp := fun x hx => padded_spec (f x) (q x) (hl x hx) (hn x hx)
  obtain ⟨T,hT,h⟩ := local_matrix_tests (A := fun x => padded (f x) (q x) n l)
    (s := s) (fun i j => local_entry hf hq hn hne l i.val j.val) (fun x hx => (hp x hx).1)
  exact ⟨T,hT,fun x hx y hy he =>
    (hp x hx).2.symm.trans ((h x hx y hy he).trans (hp y hy).2)⟩

end FairPCA.Projection
