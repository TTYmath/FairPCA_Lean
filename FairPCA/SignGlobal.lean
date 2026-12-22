import FairPCA.SignCompute
import FairPCA.SampleSigns

/-!
# Nonadaptive queries for every fiber of a common sign set

Simulate all adaptive steps once on the supplied list of sign vectors,
using only its own entries. The final rows are independent and separate
all candidates. Their number is bounded by the number of *distinct*
candidates. Each fiber uses these same rows, with no root-dependent
branching in the choice of queries. A fiber may realize only some or
none of the listed signs, and multiple roots may have the same signs.
-/
namespace FairPCA.SignQueries
variable {m : ℕ} {α : Type}

def simulation (S : List (Pattern m)) (e : Pattern m) : ℤ :=
  ∑ i, rowZ e (S.get i)

def prepare (S : List (Pattern m)) : Frontier m := compute m (simulation S)

def globalRows (S : List (Pattern m)) := (prepare S).rows

def decodeGlobal (S : List (Pattern m)) (answers : Fin (globalRows S).length → ℚ) :
    List (Pattern m) :=
  readSupport (prepare S).patterns (globalRows S).get (fun i => (answers i).num)

def testGlobal (S : List (Pattern m)) (accept : Pattern m → Bool)
    (answers : Fin (globalRows S).length → ℚ) : Bool :=
  (decodeGlobal S answers).any accept

theorem simulation_eq (S : List (Pattern m)) (e : Pattern m) :
    (simulation S e : ℚ) = moment Finset.univ S.get e := by
  simp only [simulation,Int.cast_sum,rowZ_cast,moment]

theorem prepare_valid (S : List (Pattern m)) : Valid Finset.univ S.get (prepare S) :=
  compute_correct _ _ _ (simulation_eq S)

theorem prepare_set (S : List (Pattern m)) :
    (prepare S).patterns.toFinset = S.toFinset := by
  rw [(prepare_valid S).support]
  ext e
  simp [List.mem_iff_get]

theorem globalRows_length (S : List (Pattern m)) :
    (globalRows S).length ≤ S.toFinset.card := by
  have hv := prepare_valid S
  rw [← prepare_set, List.toFinset_card_of_nodup hv.nodup]
  exact hv.small

theorem globalRows_separates (S : List (Pattern m)) : Separates S.toFinset (globalRows S).get := by
  rw [← prepare_set]
  exact (prepare_valid S).separates

theorem stage_independent (S L : List (Pattern m)) (o : Pattern m → ℤ) :
    LinearIndependent ℚ (listRows (values (stage S L o).patterns) (stage S L o).rows) := by
  rw [stage_eq]
  exact (chooseRows_spec _ _).1

theorem compute_independent (m : ℕ) (o : Pattern m → ℤ) :
    LinearIndependent ℚ (listRows (values (compute m o).patterns) (compute m o).rows) := by
  cases m <;> rw [compute] <;> exact stage_independent _ _ _

theorem moment_num (X : Finset α) (σ : α → Pattern m) (e : Pattern m) :
    ((moment X σ e).num : ℚ) = moment X σ e := by
  have hi : moment X σ e = ((∑ x ∈ X, rowZ e (σ x) : ℤ) : ℚ) := by
    simp only [moment,Int.cast_sum,rowZ_cast]
  rw [hi,Rat.num_intCast]

/-- The only input to the fiber decoder is the common candidate set
and the list of replies at the predetermined exponent vectors. -/
theorem decodeGlobal_correct (S : List (Pattern m)) (X : Finset α) (σ : α → Pattern m)
    (h : ∀ x ∈ X, σ x ∈ S)
    {answers : Fin (globalRows S).length → ℚ}
    (hq : ∀ i, answers i = moment X σ ((globalRows S).get i)) :
    (decodeGlobal S answers).toFinset = X.image σ := by
  apply readSupport_correct X σ _ (prepare_valid S).separates (compute_independent _ _)
  · exact fun i => by rw [hq i, moment_num]; rfl
  · intro x hx
    rw [prepare_set,List.mem_toFinset]
    exact h x hx

theorem testGlobal_correct (S : List (Pattern m)) (X : Finset α) (σ : α → Pattern m)
    (h : ∀ x ∈ X, σ x ∈ S)
    {answers : Fin (globalRows S).length → ℚ}
    (hq : ∀ i, answers i = moment X σ ((globalRows S).get i)) (accept : Pattern m → Bool) :
    testGlobal S accept answers = true ↔ ∃ x ∈ X, accept (σ x) = true := by
  rw [testGlobal,List.any_eq_true]
  simp only [← List.mem_toFinset,decodeGlobal_correct S X σ h hq]
  simp

end FairPCA.SignQueries

namespace FairPCA.Sample
open SignQueries Systems
variable {m r : ℕ}

noncomputable def globalReplies (B : Block (Fin (r+1)) m) (S : List (Pattern m))
    (x : Fin r → ℝ) (i : Fin (globalRows S).length) : ℚ :=
  moments B x ((globalRows S).get i)

theorem decodeGlobal_fiber (B : Block (Fin (r+1)) m) (S : List (Pattern m))
    (x : Fin r → ℝ) (h : ∀ t ∈ points B x, signs B x t ∈ S) :
    (decodeGlobal S (globalReplies B S x)).toFinset = (points B x).image (signs B x) :=
  decodeGlobal_correct S _ _ h (fun _ => rfl)

theorem feasible_iff_global (B : Block (Fin (r+1)) m) (S : List (Pattern m))
    (x : Fin r → ℝ) (h : ∀ t ∈ points B x, signs B x t ∈ S) :
    (∃ t : ℝ, B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) (Fin.cons t x))) ↔
      testGlobal S (accept B) (globalReplies B S x) = true :=
  (feasible_iff_signs B x).trans (testGlobal_correct S _ _ h (fun _ => rfl) _).symm

theorem sat_iff_global (B : Block (Fin (r+1)) m) (S : List (Pattern m))
    (h : ∀ x t, t ∈ points B x → signs B x t ∈ S) :
    B.sat ↔ ∃ x : Fin r → ℝ, testGlobal S (accept B) (globalReplies B S x) = true :=
  (sat_iff_signs B).trans (exists_congr fun x =>
    (testGlobal_correct S _ _ (h x) (fun _ => rfl) _).symm)

end FairPCA.Sample
