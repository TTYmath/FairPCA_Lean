import FairPCA.SampleSigns
import FairPCA.SignProducts
import FairPCA.Hermite

/-!
# Elimination by boundedly many Hermite signature queries

Each oracle answer is the signature of one explicit symmetric matrix.
For fixed trailing coordinates, the matrix order and the total number of
adaptive queries are bounded by polynomials in the degree and number of atoms.
-/
noncomputable section
namespace FairPCA.Sample
open Systems SignQueries Polynomial
variable {r m d : ℕ}

def sampler (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) : ℝ[X] :=
  sample (fiber (Rat.castHom ℝ) x B)

def queryMatrix (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (e : Pattern m) :
    Sq ℝ (sampler B x).natDegree :=
  Hermite.matrix (sampler B x) (queryPoly (family B x) e)

theorem queryMatrix_symm (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (e : Pattern m) :
    (queryMatrix B x e).IsSymm := Hermite.matrix_symm _ _

theorem query_bounds {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℝ) (e : Pattern m) :
    (sampler B x).natDegree ≤ 2*(m*d)+3 ∧
    (queryPoly (family B x) e).natDegree ≤ 2*(m*d) :=
  ⟨fiber_sample_degree _ _ hd, queryPoly_degree (family_degree hd x) e⟩

def signatures (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (e : Pattern m) : ℚ :=
  (Hermite.signature (queryMatrix B x e) : ℚ)

theorem signatures_eq (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) :
    signatures B x = moments B x := by
  funext e
  rw [signatures, queryMatrix, Hermite.signature_matrix]
  exact (moment_queryPoly (points B x) (family B x) e).symm

theorem run_signatures_iff {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℝ) :
    (signStrategy d B).run (signatures B x) = true ↔
      ∃ t : ℝ, B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x)) := by
  rw [signatures_eq]
  exact run_iff_feasible hd x

theorem sat_iff_signatures {B : Block (Fin (r+1)) m} (hd : B.Bounded d) :
    B.sat ↔ ∃ x : Fin r → ℝ, (signStrategy d B).run (signatures B x) = true := by
  simp_rw [signatures_eq]
  exact sat_iff_moments hd

theorem sat_iff_signatures_one {B : Block (Fin 1) m} (hd : B.Bounded d) :
    B.sat ↔ (signStrategy d B).run (signatures B 0) = true := by
  rw [signatures_eq]
  exact sat_iff_moments_one hd

end FairPCA.Sample
