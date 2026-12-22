import FairPCA.CriticalCells
import FairPCA.CriticalShift
import FairPCA.SignGlobal
import FairPCA.SampleHermite

/-! # A polynomial list of common queries for multivariate projection

Strict sign cells are sampled by critical points. Two small translations
of each polynomial distinguish all three signs, including zero. For the
projection step it suffices to extend the feasible patterns for m−1 tests
by the three possible signs of the last test. The resulting queries work
at every real specialization of the remaining variables. -/
noncomputable section
namespace FairPCA.Critical
open MvPolynomial SignQueries
variable {r m d : ℕ}

def cap (r m d : ℕ) := (2 * (m * 2 * d + r * 2) + 1)^r

theorem pattern_count {ι : Type} [Fintype ι] (x : ι → Fin r → ℝ)
    (f : Fin m → MvPolynomial (Fin r) ℝ) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hx : Function.Injective (fun j i => code (eval (x j) (f i)))) :
    Fintype.card ι ≤ cap r m d := by
  obtain ⟨g,hg,hn,hi⟩ := shift_patterns x f hd hx
  simpa [cap] using strict_count g x hg hn hi

def realized (f : Fin m → MvPolynomial (Fin r) ℝ) : Finset (Pattern m) := by
  classical
  exact Finset.univ.filter fun s => ∃ x, (fun i => code (eval x (f i))) = s

theorem mem_realized {f : Fin m → MvPolynomial (Fin r) ℝ} {s : Pattern m} :
    s ∈ realized f ↔ ∃ x, (fun i => code (eval x (f i))) = s := by
  classical
  simp [realized]

theorem realized_card {f : Fin m → MvPolynomial (Fin r) ℝ} (hd : ∀ i, (f i).totalDegree ≤ d) :
    (realized f).card ≤ cap r m d := by
  choose x hx using fun a : ↥(realized f) => mem_realized.mp a.property
  rw [← Fintype.card_coe]
  exact pattern_count x f hd (fun a b he => Subtype.ext ((hx a).symm.trans (he.trans (hx b))))

end FairPCA.Critical
namespace FairPCA.Sample
open Critical SignQueries Systems MvPolynomial
variable {r m d : ℕ}

def lifted (B : Block (Fin r) m) (i : Fin m) :=
  MvPolynomial.map (Rat.castHom ℝ) (atomAt B i).2

theorem lifted_degree {B : Block (Fin r) m} (hd : B.Bounded d) (i : Fin m) :
    (lifted B i).totalDegree ≤ d := by
  refine le_trans ?_ (hd (atomAt B i) (List.get_mem _ _))
  exact Finset.sup_mono (support_map_subset _ _)

theorem signs_eq (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (t : ℝ) :
    signs B x t = fun i => code (eval (Fin.cons t x) (lifted B i)) := by
  funext i
  simp only [signs, family, slice_eval, lifted, eval_map]
  rfl

/-- Only patterns for the shorter list are used for the next step. -/
def candidates (B : Block (Fin r) (m+1)) :=
  expand (realized (fun i : Fin m => lifted B i.succ)).toList

theorem candidates_mem (B : Block (Fin (r+1)) (m+1)) (x : Fin r → ℝ) (t : ℝ) :
    signs B x t ∈ candidates B := by
  have he : drop (signs B x t) ∈ realized (fun i : Fin m => lifted B i.succ) :=
    mem_realized.mpr ⟨Fin.cons t x, by rw [signs_eq]; rfl⟩
  unfold candidates SignQueries.expand
  exact List.mem_map.mpr ⟨((signs B x t) 0,drop (signs B x t)),
    List.mem_product.mpr ⟨List.mem_finRange _,Finset.mem_toList.mpr he⟩, prepend_drop (signs B x t)⟩

theorem candidates_bound {B : Block (Fin r) (m+1)} (hd : B.Bounded d) :
    (candidates B).length ≤ 3 * cap r m d := by
  rw [candidates, expand_length,Finset.length_toList]
  exact Nat.mul_le_mul_left _ (realized_card (fun i : Fin m => lifted_degree hd i.succ))

theorem fixed_signature_queries {B : Block (Fin (r+1)) (m+1)} (hd : B.Bounded d) :
    (globalRows (candidates B)).length ≤ 3 * cap (r+1) m d ∧
    (B.sat ↔ ∃ x : Fin r → ℝ, testGlobal (candidates B) (accept B)
      (fun i => signatures B x ((globalRows (candidates B)).get i)) = true) := by
  refine ⟨(globalRows_length _).trans
    ((List.toFinset_card_le _).trans (candidates_bound hd)),?_⟩
  simp_rw [signatures_eq]
  exact sat_iff_global B (candidates B) (fun x t _ => candidates_mem B x t)
end FairPCA.Sample

