import FairPCA.SampleFiber
import FairPCA.SignStrategy

/-!
# Sign patterns at the finite sample

The index of each sign is the position of its atom in the original block.
In particular identically zero polynomials retain a sign in the pattern.
-/
namespace FairPCA.Sample
open Systems SignQueries Polynomial
variable {σ : Type} {r m d : ℕ}

def atomAt (B : Block σ m) (i : Fin m) : Relation × MvPolynomial σ ℚ :=
  B.atoms.get (i.cast B.count.symm)

theorem holds_iff_index (B : Block σ m) (φ : MvPolynomial σ ℚ →+* ℝ) :
    B.Holds φ ↔ ∀ i : Fin m, (atomAt B i).1.holds (φ (atomAt B i).2) := by
  constructor
  · intro h i
    exact h _ (List.get_mem _ _)
  · intro h a ha
    obtain ⟨i,rfl⟩ := List.get_of_mem ha
    simpa only [atomAt, Fin.cast_cast, Fin.cast_refl,id_eq] using h (i.cast B.count)

def acceptSign : Relation → Fin 3 → Bool
  | .eq, v => decide (v = 0)
  | .pos, v => decide (v = 1)
  | .nonneg, v => decide (v ≠ 2)

def accept (B : Block σ m) (v : Pattern m) : Bool :=
  decide (∀ i, acceptSign (atomAt B i).1 (v i) = true)

noncomputable section

theorem acceptSign_iff (u : Relation) (x : ℝ) :
    acceptSign u (code x) = true ↔ u.holds x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · cases u <;> simp [acceptSign,code,h,h.ne,h.not_gt,h.not_ge,Relation.holds]
  · cases u <;> simp [acceptSign,code,Relation.holds]
  · cases u <;> simp [acceptSign,code,h,h.ne',h.le,Relation.holds]

def family (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (i : Fin m) : ℝ[X] :=
  slice (Rat.castHom ℝ) x (atomAt B i).2

def signs (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (t : ℝ) : Pattern m :=
  fun i => code ((family B x i).eval t)

theorem accept_iff (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (t : ℝ) :
    accept B (signs B x t) = true ↔
      B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x)) := by
  simp only [accept, decide_eq_true_eq, signs, family, slice_eval, acceptSign_iff,
    holds_iff_index]

theorem family_degree {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℝ) (i : Fin m) : (family B x i).natDegree ≤ d :=
  (slice_degree _ _ _).trans (hd _ (List.get_mem _ _))

def points (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) : Finset ℝ :=
  (sample (fiber (Rat.castHom ℝ) x B)).roots.toFinset

theorem points_card {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℝ) : (points B x).card ≤ 2*(m*d)+3 :=
  fiber_sample_count _ _ hd

theorem feasible_iff_signs (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) :
    (∃ t : ℝ, B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x))) ↔
      ∃ t ∈ points B x, accept B (signs B x t) = true := by
  simp only [points, Multiset.mem_toFinset, accept_iff, ← fiber_holds]
  exact feasible_iff_roots _

theorem sat_iff_signs (B : Block (Fin (r+1)) m) :
    B.sat ↔ ∃ x : Fin r → ℝ, ∃ t ∈ points B x, accept B (signs B x t) = true := by
  simp only [points, Multiset.mem_toFinset, accept_iff]
  exact sat_iff_roots _

def moments (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) : Pattern m → ℚ :=
  moment (points B x) (signs B x)

/-- The strategy only receives rational moment replies. No root or
specialized coefficient is supplied to it. -/
def signStrategy (d : ℕ) (B : Block (Fin (r+1)) m) :
    Strategy (Pattern m) Bool (1 + 3*(2*(m*d)+3)*m) :=
  test (2*(m*d)+3) (accept B)

theorem run_iff_feasible {B : Block (Fin (r+1)) m} (hd : B.Bounded d)
    (x : Fin r → ℝ) :
    (signStrategy d B).run (moments B x) = true ↔
      ∃ t : ℝ, B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x)) :=
  (test_correct (points B x) (signs B x) (points_card hd x) (accept B)).trans
    (feasible_iff_signs B x).symm

theorem sat_iff_moments {B : Block (Fin (r+1)) m} (hd : B.Bounded d) :
    B.sat ↔ ∃ x : Fin r → ℝ, (signStrategy d B).run (moments B x) = true :=
  (sat_iff_signs B).trans (exists_congr fun x =>
    (test_correct (points B x) (signs B x) (points_card hd x) (accept B)).symm)

theorem sat_iff_moments_one {B : Block (Fin 1) m} (hd : B.Bounded d) :
    B.sat ↔ (signStrategy d B).run (moments B (0 : Fin 0 → ℝ)) = true := by
  rw [sat_iff_moments hd]
  exact ⟨fun ⟨x,h⟩ => by rwa [Subsingleton.elim x 0] at h, fun h => ⟨0,h⟩⟩

end
end FairPCA.Sample
