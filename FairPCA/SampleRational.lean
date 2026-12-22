import FairPCA.SampleHermite
import FairPCA.SampleSignature

/-!
# Exact one-variable reduction to rational matrices

All sampling polynomials and query matrices at rational parameters are
defined over ℚ. The matrix signature formula uses only characteristic
coefficients. This is a mathematical strategy and an oracle count, without
an implementation of polynomial arithmetic on a tape.
-/
noncomputable section
namespace FairPCA.Sample
open Systems SignQueries Polynomial
variable {n r m d : ℕ}

private theorem transfer_signature {k : ℕ} (A : Sq ℚ n) (B : Sq ℝ k) (h : k = n)
    (ha : A.IsSymm)
    (he : ∀ i j, (A i j : ℝ) = B (i.cast h.symm) (j.cast h.symm)) :
    signatureQ A = Hermite.signature B := by
  subst k
  have heq : toReal A = B := Matrix.ext fun i j => he i j
  rw [signatureQ_correct ha, heq]

theorem rational_hermite (f q : ℚ[X]) :
    signatureQ (Hermite.matrix f q) =
      Hermite.signature (Hermite.matrix (f.map (Rat.castHom ℝ)) (q.map (Rat.castHom ℝ))) :=
  transfer_signature _ _ (natDegree_map _) (Hermite.matrix_symm _ _)
    (Hermite.map_matrix_entry (Rat.castHom ℝ) f q)

def samplerQ (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) : ℚ[X] :=
  sample (fiber (RingHom.id ℚ) x B)

def familyQ (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) (i : Fin m) : ℚ[X] :=
  slice (RingHom.id ℚ) x (atomAt B i).2

def castPoint (x : Fin r → ℚ) : Fin r → ℝ := fun i => (x i : ℝ)

theorem samplerQ_map (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) :
    (samplerQ B x).map (Rat.castHom ℝ) = sampler B (castPoint x) := by
  rw [samplerQ, ← sample_map, fiber_map, RingHom.comp_id]
  rfl

theorem familyQ_map (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) (i : Fin m) :
    (familyQ B x i).map (Rat.castHom ℝ) = family B (castPoint x) i := by
  have h : (Rat.castHom ℝ).comp (MvPolynomial.eval₂Hom (RingHom.id ℚ) x) =
      MvPolynomial.eval₂Hom (Rat.castHom ℝ) (castPoint x) := by
    refine RingHom.ext fun f => ?_
    rw [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
      RingHom.comp_id]
    rfl
  rw [familyQ, slice, Polynomial.map_map, h]
  rfl

def queryMatrixQ (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) (e : Pattern m) :
    Sq ℚ (samplerQ B x).natDegree :=
  Hermite.matrix (samplerQ B x) (queryPoly (familyQ B x) e)

def repliesQ (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) (e : Pattern m) : ℚ :=
  (signatureQ (queryMatrixQ B x e) : ℚ)

theorem repliesQ_eq (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) :
    repliesQ B x = signatures B (castPoint x) := by
  funext e
  rw [repliesQ, queryMatrixQ, rational_hermite, samplerQ_map, map_queryPoly]
  simp only [familyQ_map]
  rfl

theorem query_boundsQ {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℚ) (e : Pattern m) :
    (samplerQ B x).natDegree ≤ 2*(m*d)+3 ∧
    (queryPoly (familyQ B x) e).natDegree ≤ 2*(m*d) := by
  have h := query_bounds hd (castPoint x) e
  rw [← samplerQ_map, natDegree_map] at h
  refine ⟨h.1, ?_⟩
  rw [← natDegree_map (Rat.castHom ℝ), map_queryPoly]
  simpa only [familyQ_map] using h.2

def decideAt (d : ℕ) (B : Block (Fin (r+1)) m) (x : Fin r → ℚ) : Bool :=
  (signStrategy d B).run (repliesQ B x)

theorem decideAt_correct {B : Block (Fin (r+1)) m} (hd : B.Bounded d) (x : Fin r → ℚ) :
    decideAt d B x = true ↔ ∃ t : ℝ,
      B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t (castPoint x))) := by
  rw [decideAt, repliesQ_eq]
  exact run_signatures_iff hd _

def decideOne (d : ℕ) (B : Block (Fin 1) m) : Bool := decideAt d B 0

theorem decideOne_correct {B : Block (Fin 1) m} (hd : B.Bounded d) :
    decideOne d B = true ↔ B.sat := by
  rw [decideOne, decideAt, repliesQ_eq, Subsingleton.elim (castPoint (0 : Fin 0 → ℚ)) 0]
  exact (sat_iff_signatures_one hd).symm

end FairPCA.Sample
