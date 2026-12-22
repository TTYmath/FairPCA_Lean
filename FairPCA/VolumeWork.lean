import FairPCA.VolumeSizes

/-! # Scalar arithmetic schedule for the integer determinant tests

A sum starts at zero and costs one addition per summand. A dot product
therefore costs two operations per term. A completed array is used
multiple times without a new charge for its production. This counts
scalar arithmetic, independently of memory access, list construction
and the cost of individual binary operations.
-/

namespace FairPCA.VolumeSearch.Arithmetic

open Matrix
variable {n d k : ℕ}

structure Computation (α : Type) where
  value : α
  ops : ℕ

def addUp (v : Fin n → Computation ℤ) : Computation ℤ :=
  ⟨∑ i, (v i).value, ∑ i, ((v i).ops + 1)⟩

def tabulate (f : Fin n → Fin n → Computation ℤ) : Computation (Sq ℤ n) :=
  ⟨FL.cache (Matrix.of fun i j => (f i j).value), ∑ i, ∑ j, (f i j).ops⟩

def product (A B : Sq ℤ n) : Computation (Sq ℤ n) :=
  tabulate fun i j => addUp fun k => ⟨A i k * B k j, 1⟩

def trace (P : Sq ℤ n) : Computation ℤ :=
  addUp fun i => ⟨P i i, 0⟩

def update (P : Sq ℤ n) (c : ℤ) : Computation (Sq ℤ n) :=
  tabulate fun i j => ⟨c * (1 : Sq ℤ n) i j - P i j, 2⟩

def recurrence (A : Sq ℤ n) : ℕ → Computation (Sq ℤ n × ℤ)
  | 0 => ⟨(1,1), 0⟩
  | k+1 =>
    let r := recurrence A k
    let p := product A r.value.1
    let t := trace p.value
    let c := t.value / ((k:ℤ) + 1)
    let u := update p.value c
    ⟨(u.value,c), r.ops + (p.ops + t.ops + 1 + u.ops)⟩

theorem product_spec (A B : Sq ℤ n) :
    product A B = ⟨A * B, 2 * n^3⟩ := by
  simp only [product, tabulate, addUp, FL.cache_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

theorem trace_spec (A : Sq ℤ n) : trace A = ⟨A.trace, n⟩ := by
  simp [trace, addUp, Matrix.trace]

theorem update_spec (A : Sq ℤ n) (c : ℤ) :
    update A c = ⟨c • (1 : Sq ℤ n) - A, 2*n^2⟩ := by
  simp only [update, tabulate, FL.cache_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

def stepOps (n : ℕ) := 2*n^3 + n + 1 + 2*n^2
def detOps (n : ℕ) := n * stepOps n

theorem recurrence_spec (A : Sq ℤ n) (k : ℕ) :
    recurrence A k = ⟨FL.compute A k, k * stepOps n⟩ := by
  induction k with
  | zero => simp [recurrence, FL.compute]
  | succ k ih =>
    simp only [recurrence, ih, product_spec, trace_spec, update_spec, FL.compute,
      FL.materialize_eq, Nat.succ_mul k (stepOps n)]
    rfl

theorem determinant_spec (A : Sq ℤ n) :
    (recurrence A n).value.2 = A.det ∧ (recurrence A n).ops = detOps n := by
  rw [recurrence_spec]
  exact ⟨by simpa only [FL.det, FL.materialize_eq] using FL.det_correct A, rfl⟩

theorem detOps_mono {m : ℕ} (hm : m ≤ d) : detOps m ≤ detOps d := by
  unfold detOps stepOps
  gcongr

/-- All seed and exchange tests are bounded by the cost of the largest
order d. The final Gram determinant and all d² adjugate entries are
included, even if an unsuccessful search would skip this final stage. -/
def determinantBudget (n d b : ℕ) :=
  (testBudget n d b + (d^2 + 1)) * detOps d

/-- In the seed construction, each extension evaluates determinants of
order one greater than the preceding minor. -/
def seedOps (T : Sq ℤ n) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let s := seed FL.evaluator T k
    match s.key with
    | none => seedOps T k
    | some p => seedOps T k + (scan FL.evaluator T 0 (extensions p)).tests * detOps (k+1)

theorem seedOps_bound (T : Sq ℤ n) (d : ℕ) :
    seedOps T d ≤ (seed FL.evaluator T d).tests * detOps d := by
  induction d with
  | zero => simp [seedOps]
  | succ k ih =>
    have h := ih.trans (Nat.mul_le_mul_left _ (detOps_mono (Nat.le_succ k)))
    cases he : (seed FL.evaluator T k).key with
    | none =>
      simp only [seedOps, seed, he]
      exact h
    | some p =>
      simp only [seedOps, seed, he, add_mul]
      exact Nat.add_le_add_right h _

/-- Every exchange uses order-d minors. -/
def searchOps (T : Sq ℤ n) (d b : ℕ) :=
  let s := seed FL.evaluator T d
  match s.key with
  | none => seedOps T d
  | some p => seedOps T d + (improve FL.evaluator T (rounds d b) p).tests * detOps d

theorem searchOps_bound (T : Sq ℤ n) (d b : ℕ) :
    searchOps T d b ≤ testBudget n d b * detOps d := by
  apply le_trans _ (Nat.mul_le_mul_right _ (run_count FL.evaluator T d b))
  cases he : (seed FL.evaluator T d).key with
  | none =>
    simp only [searchOps, run, he]
    exact seedOps_bound T d
  | some p =>
    simp only [searchOps, run, he, add_mul]
    exact Nat.add_le_add_right (seedOps_bound T d) _

def gram (V : Matrix (Fin n) (Fin d) ℤ) : Computation (Sq ℤ d) :=
  tabulate fun i j => addUp fun k => ⟨V k i * V k j, 1⟩

/-- Conservative schedule for the numerator. Each entry recomputes
the inner dot products, so sharing the intermediate product is optional. -/
def numerator (V : Matrix (Fin n) (Fin d) ℤ) (H : Sq ℤ d) : Computation (Sq ℤ n) :=
  tabulate fun i j => addUp fun k =>
    let row := addUp fun a => ⟨V i a * H a k, 1⟩
    ⟨row.value * V j k, row.ops + 1⟩

theorem gram_spec (V : Matrix (Fin n) (Fin d) ℤ) :
    gram V = ⟨Vᵀ * V, 2*n*d^2⟩ := by
  simp only [gram, tabulate, addUp, FL.cache_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

theorem numerator_spec (V : Matrix (Fin n) (Fin d) ℤ) (H : Sq ℤ d) :
    numerator V H = ⟨V * H * Vᵀ, n^2 * d * (2*d + 2)⟩ := by
  simp only [numerator, tabulate, addUp, FL.cache_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  congr 1
  ring

def adjugateSchedule (G : Sq ℤ d) : Computation (Sq ℤ d) :=
  tabulate fun i j =>
    let r := recurrence (G.updateRow j (Pi.single i 1)) d
    ⟨r.value.2, r.ops⟩

theorem adjugate_spec (G : Sq ℤ d) :
    adjugateSchedule G = ⟨G.adjugate, d^2 * detOps d⟩ := by
  have he (A : Sq ℤ d) : (recurrence A d).value.2 = A.det := (determinant_spec A).1
  have hw (A : Sq ℤ d) : (recurrence A d).ops = detOps d := (determinant_spec A).2
  simp only [adjugateSchedule, tabulate, FL.cache_eq, he, hw, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  · ext i j
    exact (Matrix.adjugate_apply G i j).symm
  · ring

/-- One rational reciprocal and a multiplication for each output entry. -/
def output (V : Matrix (Fin n) (Fin d) ℤ) : Computation (Sq ℚ n) :=
  let g := gram V
  let den := recurrence g.value d
  let h := adjugateSchedule g.value
  let num := numerator V h.value
  ⟨(den.value.2 : ℚ)⁻¹ • num.value.map (Int.castRingHom ℚ),
   g.ops + den.ops + h.ops + num.ops + 1 + n^2⟩

def outputOps (n d : ℕ) :=
  2*n*d^2 + (d^2+1)*detOps d + n^2*d*(2*d+2) + 1 + n^2

theorem output_spec (V : Matrix (Fin n) (Fin d) ℤ) :
    output V = ⟨finish V, outputOps n d⟩ := by
  simp only [output, gram_spec, adjugate_spec, numerator_spec, (determinant_spec _).1,
    (determinant_spec _).2, finish, FL.materialize_eq, FL.det_correct, cofactors_eq, outputOps]
  congr 1
  ring

/-- Bound for the determinant arithmetic and projection formula combined.
Index manipulation, branch tests, input conversion and binary arithmetic
costs are outside this scalar schedule. -/
theorem recovery_arithmetic_bound (T : Sq ℤ n) (d b : ℕ)
    (V : Matrix (Fin n) (Fin d) ℤ) :
    searchOps T d b + (output V).ops ≤
      determinantBudget n d b + 2*n*d^2 + n^2*d*(2*d+2) + 1 + n^2 := by
  rw [output_spec]
  apply (Nat.add_le_add_right (searchOps_bound T d b) _).trans
  dsimp only [outputOps, determinantBudget]
  exact le_of_eq (by ring)

end FairPCA.VolumeSearch.Arithmetic
