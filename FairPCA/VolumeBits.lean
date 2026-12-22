import FairPCA.VolumeSearch
import FairPCA.MinorHeight

/-! # Polynomial determinant-query bounds for local volume selection

The input matrix T is an integer multiple of the real matrix of interest.
Each score is an absolute determinant of a minor of T. All comparisons
are exact and the prescribed number of exchanges suffices for every input
of the stated height and rank.
-/

namespace FairPCA.VolumeSearch

open Matrix
open scoped Matrix.Norms.Frobenius
variable {n d b : ℕ} {T : Sq ℤ n} {Y : Sq ℝ n} {s : ℝ}

/-- Bound on the magnitude exponent of a minor. -/
def minorBits (d b : ℕ) := (d + b) * d

/-- One extra round certifies stability after the last possible increase. -/
def rounds (d b : ℕ) := minorBits d b + 1

def testBudget (n d b : ℕ) :=
  d * n^2 + rounds d b * (1 + n^2 * (d+1)^2)

def Bounded (T : Sq ℤ n) (b : ℕ) := ∀ i j, |T i j| ≤ (2 : ℤ)^b

theorem score_le (hb : Bounded T b) (D : Evaluator) (q : Key n d) :
    score D T q ≤ 2 ^ minorBits d b := by
  rw [score, D.correct]
  exact Perturb.int_det_exp (fun i j => hb (q.1 i) (q.2 j))

/-- Every tested determinant, including all smaller seed minors, has the
same polynomial bound on its bit length. -/
theorem trial_bound (hb : Bounded T b) (D : Evaluator) {m : ℕ}
    (hm : m ≤ d) (q : Key n m) :
    2 * score D T q < 2 ^ (minorBits d b + 2) := by
  have he : minorBits m b ≤ minorBits d b :=
    Nat.mul_le_mul (Nat.add_le_add_right hm _) hm
  have hs := (score_le hb D q).trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add]
  have := Nat.two_pow_pos (minorBits d b)
  omega

/-- Build a nonsingular minor from scratch, then apply the bounded
sequence of local volume improvements. -/
def run (D : Evaluator) (T : Sq ℤ n) (d b : ℕ) : Result n d :=
  let r := seed D T d
  match r.key with
  | none => ⟨none, r.tests⟩
  | some p =>
    let v := improve D T (rounds d b) p
    ⟨v.key, r.tests + v.tests⟩

theorem run_count (D : Evaluator) (T : Sq ℤ n) (d b : ℕ) :
    (run D T d b).tests ≤ testBudget n d b := by
  unfold run testBudget
  dsimp only
  split
  · exact (seed_count D T d).trans (Nat.le_add_right _ _)
  · exact Nat.add_le_add (seed_count D T d) (improve_count D T _ _)

theorem run_stable (D : Evaluator) (hs : Scaled T Y s) (hb : Bounded T b)
    (hr : d ≤ Y.rank) :
    ∃ q, (run D T d b).key = some q ∧ VolumeStable Y q.1 q.2 := by
  obtain ⟨p, hseed, hp⟩ := seed_success hs D hr
  have henough : 2 ^ minorBits d b < 2 ^ rounds d b * score D T p := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ hp)
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  simp only [run, hseed]
  exact improve_stable hs D (score_le hb D) p henough

/-- A single scaled integer search suffices for all comparison projectors. -/
theorem run_recovery (D : Evaluator) {Z : Sq ℚ n}
    (hs : Scaled T (toReal Z) s) (hb : Bounded T b)
    (hn : 0 < n) (hr : d ≤ (toReal Z).rank) :
    (run D T d b).tests ≤ testBudget n d b ∧
    ∃ q, (run D T d b).key = some q ∧
      let V := Z.submatrix id q.2
      LinearIndependent ℝ (V.map (Rat.castHom ℝ)).col ∧
      IsProjector d (frameProjector V) ∧
      ∀ P : Sq ℝ n, IsProjector d P →
        ‖toReal (frameProjector V) - P‖ ≤
          Real.sqrt 2 * (1 + 2 * n * ((d : ℝ) + 1)^2) * ‖toReal Z - P‖ := by
  obtain ⟨q, he, hv⟩ := run_stable D hs hb hr
  obtain ⟨P, hp⟩ := feasible_nonempty (n := n)
    (hr.trans (by simpa using Matrix.rank_le_card_width (toReal Z)))
  obtain ⟨hind, hQ, _⟩ := volume_recovery hn hv hp
  exact ⟨run_count .., q, he, hind, hQ, fun _ h => (volume_recovery hn hv h).2.2⟩

end FairPCA.VolumeSearch
