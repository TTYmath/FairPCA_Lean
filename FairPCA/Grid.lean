import FairPCA.Basic

/-! # Executable rational grids and enumeration of candidates

Each grid entry has denominator `m + 1` before reduction and numerator in
`[-(m + 1), m + 1]`. The candidate enumeration is independent of the grid
resolution, so any fixed rational matrix can be tested at every stage.
-/

namespace FairPCA

-- Use the computable integer order for the interval enumeration.
attribute [-instance] Int.instConditionallyCompleteLinearOrder in
private def gridEntries (m : ℕ) : Finset ℚ :=
  (Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1)).image
    fun (k : ℤ) => (k : ℚ) / ((m : ℚ) + 1)

/-- All rational matrices with entries from the same one-dimensional grid. -/
def grid (n m : ℕ) : Finset (Sq ℚ n) :=
  Fintype.piFinset fun _ : Fin n =>
    Fintype.piFinset fun _ : Fin n => gridEntries m

private theorem mem_grid {n m : ℕ} {Q : Sq ℚ n} :
    Q ∈ grid n m ↔ ∀ i j, Q i j ∈ gridEntries m := by
  suffices ∀ f : Fin n → Fin n → ℚ, f ∈
    (Fintype.piFinset fun _ : Fin n =>
      Fintype.piFinset fun _ : Fin n => gridEntries m) ↔ ∀ i j, f i j ∈ gridEntries m by exact this Q
  intro f
  simp only [Fintype.mem_piFinset]

theorem grid_inside {n m : ℕ} {Q : Sq ℚ n} (h : Q ∈ grid n m) :
    ∀ i j, |toReal Q i j| ≤ 1 := by
  intro i j
  obtain ⟨k, hk, hkQ⟩ := Finset.mem_image.mp (mem_grid.mp h i j)
  have hk' : |(k : ℝ)| ≤ (m : ℝ) + 1 := by
    rw [abs_le]
    exact_mod_cast Finset.mem_Icc.mp hk
  change |(↑(Q i j) : ℝ)| ≤ 1
  rw [← hkQ]
  push_cast
  rw [abs_div, abs_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity),
    div_le_iff₀ (by positivity), one_mul]
  exact hk'

private theorem gridEntries_cover (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ q ∈ gridEntries m, |x - (q : ℝ)| ≤ 1 / ((m : ℝ) + 1) := by
  let k := ⌊x * ((m : ℝ) + 1)⌋
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hx' : |x * ((m : ℝ) + 1)| ≤ (m : ℝ) + 1 := by
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_left hpos.le hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx'
  have hfloor : (k : ℝ) ≤ x * ((m : ℝ) + 1) := Int.floor_le _
  have hk : k ∈ Finset.Icc (-((m : ℤ) + 1)) ((m : ℤ) + 1) := by
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      exact hlo
    · exact_mod_cast hfloor.trans hhi
  refine ⟨_, Finset.mem_image.mpr ⟨k, hk, rfl⟩, ?_⟩
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hpos).mpr hfloor)),
    sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos, add_comm (1 : ℝ)]
  exact (Int.lt_floor_add_one (x * ((m : ℝ) + 1))).le

/-- The grid covers the entrywise unit cube at mesh size `1/(m+1)`. -/
theorem grid_cover {n : ℕ} (m : ℕ) {P : Sq ℝ n} (h : ∀ i j, |P i j| ≤ 1) :
    ∃ Q ∈ grid n m, ∀ i j, |P i j - toReal Q i j| ≤ 1 / ((m : ℝ) + 1) := by
  choose Q hQ hclose using fun i j => gridEntries_cover m (h i j)
  exact ⟨Q, mem_grid.mpr hQ, hclose⟩

/-- Even codes try the coordinate projectors of ranks 0 through n at
each successive stage. Odd codes enumerate all rational matrices and stages. -/
def candidate (n : ℕ) (z : ℕ) : Sq ℚ n × ℕ :=
  if z % 2 = 0 then
    let d := z / 2 % (n + 1)
    (Matrix.diagonal (fun i : Fin n => if i.val < d then 1 else 0), z / 2 / (n + 1))
  else
    (Encodable.decode (α := (Fin n → Fin n → ℚ) × ℕ) (z / 2)).getD (0, 0)

theorem candidate_surj (n : ℕ) : Function.Surjective (candidate n) := by
  intro p
  let c := Encodable.encode (α := (Fin n → Fin n → ℚ) × ℕ) p
  refine ⟨2 * c + 1, ?_⟩
  rw [candidate, if_neg (by omega), show (2 * c + 1) / 2 = c by omega]
  unfold c
  rw [Encodable.encodek]
  rfl

end FairPCA
