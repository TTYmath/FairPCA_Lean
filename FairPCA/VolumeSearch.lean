import FairPCA.Volume

/-! # Deterministic construction and improvement of a minor

All comparisons use integer determinants. Each result carries the number
of determinant evaluations made by the search. The evaluator is a parameter
so the search proof is independent of the algorithm used for one determinant.
-/

namespace FairPCA.VolumeSearch

open Matrix

variable {n d : ℕ}

/-- An exact evaluator for integer determinants. -/
structure Evaluator where
  eval : ∀ m, Sq ℤ m → ℤ
  correct : ∀ m A, eval m A = A.det

/-- Executable for testing small instances. No cost bound for the
implementation of `Matrix.det` is used in the search proof. -/
def reference : Evaluator := ⟨fun _ A => A.det, fun _ _ => rfl⟩

abbrev Key (n d : ℕ) := (Fin d → Fin n) × (Fin d → Fin n)

/-- The row and column choices together with an exact count of the
determinant calls. A failed extension returns none. -/
structure Result (n d : ℕ) where
  key : Option (Key n d)
  tests : ℕ

def score (D : Evaluator) (T : Sq ℤ n) (p : Key n d) : ℕ :=
  (D.eval d (T.submatrix p.1 p.2)).natAbs

def scan (D : Evaluator) (T : Sq ℤ n) (lo : ℕ) : List (Key n d) → Result n d
  | [] => ⟨none, 0⟩
  | p :: l =>
    if lo < score D T p then ⟨some p, 1⟩
    else
      let r := scan D T lo l
      ⟨r.key, r.tests + 1⟩

theorem scan_count (D : Evaluator) (T : Sq ℤ n) (lo : ℕ) (l : List (Key n d)) :
    (scan D T lo l).tests ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    rw [scan, List.length_cons]
    split
    · simp
    · exact Nat.succ_le_succ ih

theorem scan_some {D : Evaluator} {T : Sq ℤ n} {lo : ℕ} {l : List (Key n d)}
    {p : Key n d} (h : (scan D T lo l).key = some p) : lo < score D T p := by
  induction l with
  | nil => simp [scan] at h
  | cons q l ih =>
    rw [scan] at h
    split at h
    · obtain rfl : q = p := Option.some.inj h
      assumption
    · exact ih h

theorem scan_none {D : Evaluator} {T : Sq ℤ n} {lo : ℕ} {l : List (Key n d)}
    (h : (scan D T lo l).key = none) : ∀ p ∈ l, score D T p ≤ lo := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [scan] at h
    split at h
    · contradiction
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_of_not_gt (by assumption)
      · exact ih h p hp

def indexEquiv (d : ℕ) : Fin (d+1) ≃ Fin d ⊕ Unit :=
  (finSuccEquiv d).trans (Equiv.optionEquivSumPUnit _)

/-- Extend both index lists by one. The new index is placed first. -/
def extend (p : Key n d) (ij : Fin n × Fin n) : Key n (d+1) :=
  (borderIdx p.1 ij.1 ∘ indexEquiv d, borderIdx p.2 ij.2 ∘ indexEquiv d)

def pairs (n : ℕ) : List (Fin n × Fin n) :=
  List.finRange n ×ˢ List.finRange n

theorem mem_pairs (ij : Fin n × Fin n) : ij ∈ pairs n := by
  rcases ij with ⟨i,j⟩
  exact List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩

theorem length_pairs (n : ℕ) : (pairs n).length = n^2 := by
  simp [pairs, List.length_product, sq]

def extensions (p : Key n d) := (pairs n).map (extend p)

/-- Begin with the empty minor and increase its order once in each round. -/
def seed (D : Evaluator) (T : Sq ℤ n) : (d : ℕ) → Result n d
  | 0 => ⟨some (Fin.elim0, Fin.elim0), 0⟩
  | d+1 =>
    let r := seed D T d
    match r.key with
    | none => ⟨none, r.tests⟩
    | some p =>
      let t := scan D T 0 (extensions p)
      ⟨t.key, r.tests + t.tests⟩

theorem seed_count (D : Evaluator) (T : Sq ℤ n) (d : ℕ) :
    (seed D T d).tests ≤ d * n^2 := by
  induction d with
  | zero => simp [seed]
  | succ d ih =>
    rw [seed, Nat.succ_mul]
    dsimp only
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · rename_i p _
      apply Nat.add_le_add ih
      simpa only [extensions, List.length_map, length_pairs] using scan_count D T 0 (extensions p)

/-- The link between the integer comparisons and a possibly rescaled
real matrix. Scaling by a positive number preserves all pivot tests. -/
def Scaled (T : Sq ℤ n) (Y : Sq ℝ n) (s : ℝ) : Prop :=
  0 < s ∧ ∀ i j, (T i j : ℝ) = s * Y i j

variable {T : Sq ℤ n} {Y : Sq ℝ n} {s : ℝ}

theorem Scaled.score_eq (hs : Scaled T Y s) (D : Evaluator) (p : Key n d) :
    (score D T p : ℝ) = s ^ d * |(Y.submatrix p.1 p.2).det| := by
  have he : (T.submatrix p.1 p.2).map (fun x => (x : ℝ)) = s • Y.submatrix p.1 p.2 := by
    ext i j
    exact hs.2 _ _
  rw [score, D.correct, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
    Int.cast_det, he, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
    abs_of_pos hs.1]

theorem Scaled.score_pos (hs : Scaled T Y s) (D : Evaluator) (p : Key n d) :
    0 < score D T p ↔ (Y.submatrix p.1 p.2).det ≠ 0 := by
  rw [← Nat.cast_pos (α := ℝ), hs.score_eq, mul_pos_iff_of_pos_left (pow_pos hs.1 _), abs_pos]

theorem extend_det (Y : Sq ℝ n) (p : Key n d) (i j : Fin n) :
    (Y.submatrix (extend p (i,j)).1 (extend p (i,j)).2).det =
      (borderMinor Y p.1 p.2 i j).det :=
  Matrix.det_submatrix_equiv_self (indexEquiv d) (borderMinor Y p.1 p.2 i j)

theorem extend_exists (hs : Scaled T Y s) (D : Evaluator) (hr : d < Y.rank)
    (p : Key n d) (hp : 0 < score D T p) :
    ∃ q ∈ extensions p, 0 < score D T q := by
  have hu := (hs.score_pos D p).mp hp
  by_contra! h
  have he : Y = Y.submatrix id p.2 * (Y.submatrix p.1 p.2)⁻¹ * Y.submatrix p.1 id := by
    ext i j
    have hext := h (extend p (i,j))
      (List.mem_map.mpr ⟨(i,j), mem_pairs _, rfl⟩)
    have hz := not_lt_of_ge hext
    rw [hs.score_pos, extend_det, border_det hu, not_not, mul_eq_zero,
      or_iff_right hu, Matrix.sub_apply, sub_eq_zero] at hz
    exact hz
  apply hr.not_ge
  calc
    Y.rank = (Y.submatrix id p.2 * (Y.submatrix p.1 p.2)⁻¹ * Y.submatrix p.1 id).rank :=
      congrArg Matrix.rank he
    _ ≤ (Y.submatrix id p.2 * (Y.submatrix p.1 p.2)⁻¹).rank := Matrix.rank_mul_le_left _ _
    _ ≤ d := by
      simpa using Matrix.rank_le_card_width (Y.submatrix id p.2 * (Y.submatrix p.1 p.2)⁻¹)

theorem seed_success (hs : Scaled T Y s) (D : Evaluator) (hr : d ≤ Y.rank) :
    ∃ p, (seed D T d).key = some p ∧ 0 < score D T p := by
  induction d with
  | zero =>
    refine ⟨_, rfl, ?_⟩
    rw [hs.score_pos, Matrix.det_isEmpty]
    exact one_ne_zero
  | succ d ih =>
    obtain ⟨p, he, hp⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨q, hq, hpos⟩ := extend_exists hs D hr p hp
    simp only [seed, he]
    cases h : (scan D T 0 (extensions p)).key with
    | none => exact (hpos.not_ge (scan_none h q hq)).elim
    | some p' => exact ⟨p', rfl, scan_some h⟩

abbrev Exchange (n d : ℕ) := (Fin n × Fin n) × (Fin (d+1) × Fin (d+1))

/-- Extend by indices i,j, then delete the row and column specified by
the cofactor indices. The cofactor formula reverses the two indices. -/
def exchange (p : Key n d) (w : Exchange n d) : Key n d :=
  let z := extend p w.1
  (z.1 ∘ w.2.2.succAbove, z.2 ∘ w.2.1.succAbove)

def neighbors (p : Key n d) : List (Key n d) :=
  (pairs n ×ˢ pairs (d+1)).map (exchange p)

theorem exchange_mem (p : Key n d) (w : Exchange n d) : exchange p w ∈ neighbors p :=
  List.mem_map.mpr ⟨w, List.mem_product.mpr ⟨mem_pairs w.1, mem_pairs w.2⟩, rfl⟩

theorem neighbors_length (p : Key n d) :
    (neighbors p).length = n^2 * (d+1)^2 := by
  rw [neighbors, List.length_map, List.length_product, length_pairs, length_pairs]

theorem exchange_det (Y : Sq ℝ n) (p : Key n d) (i j : Fin n)
    (a b : Fin d ⊕ Unit) :
    let e := indexEquiv d
    let w : Exchange n d := ((i,j), (e.symm a, e.symm b))
    let q := exchange p w
    |(borderMinor Y p.1 p.2 i j).adjugate a b| = |(Y.submatrix q.1 q.2).det| := by
  intro e w q
  have h := Matrix.adjugate_fin_succ_eq_det_submatrix
    ((borderMinor Y p.1 p.2 i j).submatrix e e) (e.symm a) (e.symm b)
  rw [Matrix.adjugate_submatrix_equiv_self, Matrix.submatrix_apply,
    e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rfl

def pivot (D : Evaluator) (T : Sq ℤ n) (p : Key n d) : Result n d :=
  let r := scan D T (2 * score D T p) (neighbors p)
  ⟨r.key, 1 + r.tests⟩

theorem pivot_count (D : Evaluator) (T : Sq ℤ n) (p : Key n d) :
    (pivot D T p).tests ≤ 1 + n^2 * (d+1)^2 := by
  rw [← neighbors_length p]
  exact Nat.add_le_add_left (scan_count D T _ _) 1

theorem pivot_some {D : Evaluator} {p q : Key n d} (h : (pivot D T p).key = some q) :
    2 * score D T p < score D T q := scan_some h

theorem pivot_none (hs : Scaled T Y s) {D : Evaluator} {p : Key n d}
    (hp : 0 < score D T p) (h : (pivot D T p).key = none) :
    VolumeStable Y p.1 p.2 := by
  refine ⟨(hs.score_pos D p).mp hp, ?_⟩
  intro i j a b
  let e := indexEquiv d
  let w : Exchange n d := ((i,j), (e.symm a, e.symm b))
  have hb : score D T (exchange p w) ≤ 2 * score D T p :=
    scan_none h _ (exchange_mem p w)
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  rw [Nat.cast_mul, Nat.cast_ofNat, hs.score_eq, hs.score_eq, mul_left_comm] at hb'
  rw [exchange_det]
  exact (mul_le_mul_iff_right₀ (pow_pos hs.1 d)).mp hb'

/-- Improve at most `fuel` times. The proof below rules out timeout with
the prescribed budget, returning a locally stable key. -/
def improve (D : Evaluator) (T : Sq ℤ n) : ℕ → Key n d → Result n d
  | 0, p => ⟨some p, 0⟩
  | k+1, p =>
    let r := pivot D T p
    match r.key with
    | none => ⟨some p, r.tests⟩
    | some q =>
      let t := improve D T k q
      ⟨t.key, r.tests + t.tests⟩

theorem improve_count (D : Evaluator) (T : Sq ℤ n) (k : ℕ) (p : Key n d) :
    (improve D T k p).tests ≤ k * (1 + n^2 * (d+1)^2) := by
  induction k generalizing p with
  | zero => simp [improve]
  | succ k ih =>
    rw [improve, Nat.succ_mul, Nat.add_comm]
    dsimp only
    split
    · exact (pivot_count D T p).trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add (pivot_count D T p) (ih _)

/-- Integer scores double on every successful exchange. Consequently a
remaining budget k suffices if 2^k times the current score exceeds a
uniform upper bound on all minors. -/
theorem improve_stable (hs : Scaled T Y s) (D : Evaluator) {U k : ℕ}
    (hub : ∀ q : Key n d, score D T q ≤ U) (p : Key n d)
    (henough : U < 2^k * score D T p) :
    ∃ q, (improve D T k p).key = some q ∧ VolumeStable Y q.1 q.2 := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, one_mul] at henough
    exact (henough.not_ge (hub p)).elim
  | succ k ih =>
    have hp : 0 < score D T p := Nat.pos_of_ne_zero (fun h => by simp [h] at henough)
    rw [improve]
    dsimp only
    cases h : (pivot D T p).key with
    | none => exact ⟨p, rfl, pivot_none hs hp h⟩
    | some q =>
      rw [pow_succ, mul_assoc] at henough
      exact ih q (henough.trans_le (Nat.mul_le_mul_left _ (pivot_some h).le))

end FairPCA.VolumeSearch
