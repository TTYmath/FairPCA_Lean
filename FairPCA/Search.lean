import FairPCA.Bisection
import FairPCA.Cost

/-! # Search for the objective and a common rational approximation

The Boolean test is abstract. The queries passed to it, all intermediate
thresholds and the returned matrix are computed using only rationals.
-/
namespace FairPCA.Bisection

variable {X : Type} {n : ℕ}

abbrev Index (n : ℕ) := Option (Fin n × Fin n)
abbrev Thresholds (n : ℕ) := Index n → ℚ

def values (A : X → Sq ℝ n) (f : Sq ℝ n → ℝ) (x : X) : Index n → ℝ
  | none => f (A x)
  | some ij => A x ij.1 ij.2

def init (n : ℕ) (a : ℚ) : Thresholds n
  | none => a
  | some _ => -2

def entryStep (l : ℕ) (ij : Fin n × Fin n) : Step (Index n) :=
  ⟨some ij, -2, 4, l⟩

def entries (n l : ℕ) : List (Step (Index n)) :=
  ((List.finRange n).product (List.finRange n)).map (entryStep l)

theorem entries_calls (n l : ℕ) : calls (entries n l) = n^2*l := by
  have count (z : List (Fin n × Fin n)) : calls (z.map (entryStep l)) = z.length*l := by
    induction z with
    | nil => simp [calls]
    | cons a z h => simp [calls,h,entryStep,add_mul]
  unfold entries
  rw [count]
  erw [List.length_product (List.finRange n) (List.finRange n)]
  simp [pow_two]

def readMatrix (S : Thresholds n) : Sq ℚ n := Matrix.of fun i j => S (some (i,j))

/-- Each query keeps all earlier restrictions. Use the lower endpoints
to avoid even one extra bit of precision. -/
def search (n : ℕ) (R : ℚ) (m l : ℕ) :
    Plan (Thresholds n) (Thresholds n) (calls (entries n l) + m) :=
  (bisect (init n) m (-R) (2*R)).next (fun a => scan (entries n l) (init n a))

def approximate (test : Thresholds n → Bool) (R : ℚ) (m l : ℕ) : Sq ℚ n :=
  readMatrix (Plan.run test (search n R m l))

theorem search_count (n t : ℕ) (R η : ℝ) :
    calls (entries n (entryRounds n η)) + objectiveRounds R t =
      bisectionRounds n t R η := by rw [entries_calls,bisectionRounds,add_comm]

theorem search_spec {A : X → Sq ℝ n} {f : Sq ℝ n → ℝ}
    {test : Thresholds n → Bool} {R : ℚ} (m l : ℕ) (hne : Nonempty X)
    (ht : oracleSpec (values A f) test)
    (hb : ∀ x i j, |A x i j| < 2) (ho : ∀ x, |f (A x)| < (R : ℝ)) :
    ∃ x, (∀ z, f (A z) ≤ f (A x) + 2 * (R : ℝ) / (2:ℝ)^m) ∧
      ∀ i j, |toReal (approximate test R m l) i j - A x i j| ≤ 4 / (2:ℝ)^l := by
  let F := values A f
  let ok (a : ℚ) := ∃ x, meets F (init n a) x
  have entry (x : X) (a : ℚ) (h : (a : ℝ) < f (A x)) : meets F (init n a) x := by
    rintro (_|⟨i,j⟩)
    · exact h
    · simpa [F,values,init] using (abs_lt.mp (hb x i j)).1
  have hl : ok (-R) := by
    obtain ⟨x⟩ := hne
    exact ⟨x,entry x _ (by simpa using (abs_lt.mp (ho x)).1)⟩
  have hu : ¬ok (-R + 2 * R) := by
    rintro ⟨x,hx⟩
    rw [show -R + 2 * R = R by ring] at hx
    exact (not_lt_of_ge (abs_lt.mp (ho x)).2.le) (hx none)
  let a := Plan.run test (bisect (init n) m (-R) (2 * R))
  have ha : ok a ∧ ¬ok (a + 2 * R / 2^m) :=
    bisect_spec test (init n) ok (fun _ => ht _) _ _ _ hl hu
  have his : ∀ st ∈ entries n l, inRange F st := by
    intro st hs
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hs
    intro x
    have h := abs_lt.mp (hb x i j)
    norm_num [entryStep,F,values]
    exact ⟨h.1,h.2.le⟩
  let S := Plan.run test (scan (entries n l) (init n a))
  obtain ⟨⟨x,hx⟩,hle,hupp⟩ := scan_spec ht (entries n l) his (init n a) ha.1
  refine ⟨x,?_,?_⟩
  · intro z
    have low : (a : ℝ) < f (A x) := lt_of_le_of_lt (Rat.cast_le.mpr (hle none)) (hx none)
    have high : f (A z) ≤ ((a + 2 * R / 2^m : ℚ) : ℝ) :=
      le_of_not_gt fun h => ha.2 ⟨z,entry z _ h⟩
    push_cast at high
    exact high.trans (add_le_add_left low.le _)
  · intro i j
    have hh : entryStep l (i,j) ∈ entries n l :=
      List.mem_map.mpr ⟨(i,j),by simp,rfl⟩
    have low : (S (some (i,j)) : ℝ) < A x i j := hx _
    have high : A x i j ≤ (S (some (i,j)) : ℝ) + 4 / (2:ℝ)^l := by
      simpa [entryStep,values,S] using hupp _ hh x hx
    rw [approximate,search,Plan.run_next]
    change |(S (some (i,j)) : ℝ) - A x i j| ≤ _
    rw [abs_of_neg (sub_neg.mpr low)]
    linarith

end FairPCA.Bisection
