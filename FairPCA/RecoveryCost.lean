import FairPCA.VolumeWork
import FairPCA.Quantitative

/-! # Uniform polynomial bounds for recovery

For fixed k, the same exponent works for all precision levels and all
integer tables of the prescribed shape. The operation schedule starts
at the cleared integer table. Integer lengths count magnitude bits.
-/

namespace FairPCA.VolumeSearch

open Matrix Arithmetic

variable {n m d b B : ℕ}

private theorem bits_le {z : ℤ} (h : |z| ≤ (2:ℤ)^b) (hb : b+1 ≤ B) :
    z.natAbs.size ≤ B := by
  rw [Int.abs_eq_natAbs] at h
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt (by exact_mod_cast h : z.natAbs ≤ 2^b)
    (Nat.pow_lt_pow_right (by decide) hb)

/-- One determinant schedule, including all intermediate accumulators.
A singleton summation set covers an individual scalar product. -/
structure RecurrenceBudget (A : Sq ℤ m) (B : ℕ) : Prop where
  arithmetic : (recurrence A m).ops ≤ B
  input : ∀ i j, (A i j).natAbs.size ≤ B
  state : ∀ r ≤ m, ((FL.compute A r).2).natAbs.size ≤ B ∧
    ∀ i j, ((FL.compute A r).1 i j).natAbs.size ≤ B
  round : ∀ r < m,
    let prev := (FL.compute A r).1
    let prod := A * prev
    (∀ i j S, (∑ u ∈ S, A i u * prev u j).natAbs.size ≤ B) ∧
    (∀ S, (∑ u ∈ S, prod u u).natAbs.size ≤ B) ∧
    (r+1).size ≤ B ∧
    (FL.compute A (r+1)).2 * ((r:ℤ)+1) = prod.trace

def recurrenceBudget (d b : ℕ) :=
  detOps d + b + d + FL.stateBits d b d + 1

theorem recurrence_bound {A : Sq ℤ m} (ha : Height A b) (hm : m ≤ d)
    (hb : recurrenceBudget d b ≤ B) : RecurrenceBudget A B := by
  unfold recurrenceBudget at hb
  have hs : FL.stateBits m b m ≤ FL.stateBits d b d := by
    unfold FL.stateBits
    gcongr
  refine ⟨?_, fun i j => bits_le (ha i j) (by omega), ?_, ?_⟩
  · rw [(determinant_spec A).2]
    exact (detOps_mono hm).trans (by omega)
  · intro r hr
    have hr' : FL.stateBits m b r ≤ FL.stateBits m b m :=
      Nat.mul_le_mul_right _ hr
    rw [FL.compute_spec]
    have h := FL.state_height ha r
    exact ⟨bits_le h.2 (by omega), fun i j => bits_le (h.1 i j) (by omega)⟩
  · intro r hr
    obtain ⟨hp, ht, he, _⟩ := FL.round_height ha hr
    refine ⟨fun i j S => bits_le (hp i j S) (by omega),
      fun S => bits_le (ht S) (by omega), ?_, he⟩
    exact Nat.size_le.mpr (lt_of_le_of_lt (by omega : r + 1 ≤ B) Nat.lt_two_pow_self)

def recoveryOps (n d b : ℕ) :=
  determinantBudget n d b + 2*n*d^2 + n^2*d*(2*d+2) + 1 + n^2

def operandBits (n d b : ℕ) :=
  recurrenceBudget d (gramBits n b) + minorBits d b + outputBits n d b + 2

/-- A bound for every minor of every admissible order, the comparison
threshold, Gram and cofactor evaluations, both matrix products in the
numerator, and the final reduced rational entries. -/
structure RecoveryOperands (T : Sq ℤ n) (V : Matrix (Fin n) (Fin d) ℤ)
    (B : ℕ) : Prop where
  minors : ∀ m ≤ d, ∀ q : Key n m, RecurrenceBudget (T.submatrix q.1 q.2) B
  threshold : ∀ m ≤ d, ∀ q : Key n m, (2 * score FL.evaluator T q).size ≤ B
  gramPartial : ∀ i j S, (∑ u ∈ S, V u i * V u j).natAbs.size ≤ B
  gramDet : RecurrenceBudget (Vᵀ * V) B
  cofactor : ∀ i j, RecurrenceBudget ((Vᵀ * V).updateRow j (Pi.single i 1)) B
  inner : ∀ i j S, (∑ u ∈ S, V i u * cofactors (Vᵀ * V) u j).natAbs.size ≤ B
  outer : ∀ i j S, (∑ u ∈ S, (V * cofactors (Vᵀ * V)) i u * V j u).natAbs.size ≤ B
  entries : ∀ i j, Perturb.RatBits B (finish V i j)

theorem operand_bound {T : Sq ℤ n} {V : Matrix (Fin n) (Fin d) ℤ}
    (ht : Height T b) (hv : Height V b) (hb : operandBits n d b ≤ B) :
    RecoveryOperands T V B := by
  unfold operandBits at hb
  have hd : recurrenceBudget d (gramBits n b) ≤ B := by omega
  have ho : outputBits n d b ≤ B := by omega
  have hg := gram_height hv
  refine ⟨?_, ?_, ?_, recurrence_bound hg le_rfl hd,
    fun i j => recurrence_bound (cofactor_input hg i j) le_rfl hd, ?_, ?_, ?_⟩
  · intro m hm q
    apply recurrence_bound (b := gramBits n b) _ hm hd
    exact fun i j => (ht (q.1 i) (q.2 j)).trans
      (pow_le_pow_right₀ (by norm_num) (by unfold gramBits; omega))
  · intro m hm q
    exact (Nat.size_le.mpr (trial_bound ht FL.evaluator hm q)).trans (by omega)
  · intro i j S
    have ht' : Height Vᵀ b := fun i j => hv j i
    apply bits_le (partial_product_bound ht' hv i j S)
    unfold recurrenceBudget gramBits at hd
    omega
  · intro i j S
    apply bits_le (partial_product_bound hv (cofactor_height hv) i j S)
    unfold outputBits numeratorBits at ho
    omega
  · intro i j S
    have ht' : Height Vᵀ b := fun i j => hv j i
    exact bits_le (partial_product_bound (height_mul hv (cofactor_height hv)) ht' i j S) ho
  · intro i j
    have h := finish_bits hv i j
    exact ⟨h.1.trans ho, h.2.trans ho⟩

end FairPCA.VolumeSearch

namespace FairPCA.Complexity

open Fast VolumeSearch VolumeSearch.Arithmetic

variable {u v w : Size → ℕ}

theorem recurrenceBudget_poly (hu : Poly u) (hv : Poly v) :
    Poly (fun x => recurrenceBudget (u x) (v x)) := by
  unfold recurrenceBudget detOps stepOps FL.stateBits
  repeat' first | exact hu | exact hv | apply Poly.const | apply Poly.add |
    apply Poly.mul

/-- Applicable to any polynomial order and input height, including
the larger integer determinants in the perturbation step. -/
theorem recurrence_poly (hu : Poly u) (hv : Poly v) :
    ∃ j : ℕ, ∀ x : Size, ∀ m ≤ u x, ∀ A : Sq ℤ m, Height A (v x) →
      RecurrenceBudget A (x.total^j) := by
  obtain ⟨j, hj⟩ := recurrenceBudget_poly hu hv
  exact ⟨j, fun x _ hm _ ha => recurrence_bound ha hm (hj x)⟩

theorem recoveryOps_poly (hu : Poly u) (hv : Poly v) (hw : Poly w) :
    Poly (fun x => recoveryOps (u x) (v x) (w x)) := by
  unfold recoveryOps determinantBudget detOps stepOps testBudget rounds minorBits
  repeat' first | exact hu | exact hv | exact hw | apply Poly.const | apply Poly.add |
    apply Poly.mul

theorem operandBits_poly (hu : Poly u) (hv : Poly v) (hw : Poly w) :
    Poly (fun x => operandBits (u x) (v x) (w x)) := by
  unfold operandBits outputBits numeratorBits cofactorBits minorBits gramBits
  repeat' first | exact hu | exact hv | exact hw | apply recurrenceBudget_poly |
    apply Poly.const | apply Poly.add | apply Poly.mul

namespace Problem

/-- A single polynomial for all integer tables, regardless of the
pivot path followed. Only the operand bounds require height hypotheses. -/
theorem recovery_budget_poly (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k,
      let n := p.size.n
      let d := p.size.d
      let b := entryBits n d p.code.radius p.size.t + 1
      ∀ (T : Sq ℤ n) (V : Matrix (Fin n) (Fin d) ℤ),
        searchOps T d b + (output V).ops ≤ p.size.total^j ∧
        (Height T b → Height V b → RecoveryOperands T V (p.size.total^j)) := by
  have he := (entry_poly k).add (Poly.const 1)
  obtain ⟨j, hj⟩ := (recoveryOps_poly Poly.n Poly.d he).add
    (operandBits_poly Poly.n Poly.d he)
  refine ⟨j, fun p T V => ?_⟩
  have h := hj p.size
  have hl := p.entry_bound
  constructor
  · refine (recovery_arithmetic_bound T _ _ V).trans (le_trans ?_
      ((Nat.le_add_right _ _).trans h))
    unfold recoveryOps determinantBudget testBudget rounds minorBits
    gcongr
  · intro ht hv
    apply operand_bound ht hv
    refine le_trans ?_ ((Nat.le_add_left _ _).trans h)
    unfold operandBits recurrenceBudget FL.stateBits outputBits numeratorBits cofactorBits
      minorBits gramBits
    gcongr

theorem recovery_cost_poly (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k,
      ∀ (T : Sq ℤ p.size.n) (V : Matrix (Fin p.size.n) (Fin p.size.d) ℤ),
        searchOps T p.size.d (entryBits p.size.n p.size.d p.code.radius p.size.t + 1) +
          (output V).ops ≤ p.size.total^j := by
  obtain ⟨j, hj⟩ := recovery_budget_poly k
  exact ⟨j, fun p T V => (hj p T V).1⟩

open Bisection

/-- Applied to the actual dyadic table on any branch of bisection.
Every possible choice of output columns satisfies the bound. The
selected columns yield exactly the stated answer. -/
theorem recovery_actual_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (test : Thresholds p.size.n → Bool),
      let l := entryBits p.size.n p.size.d p.code.radius p.size.t
      let T := clearDyadic l
        (approximate test p.code.radius (valueSteps p.code.radius p.size.t) l)
      ∀ q : Key p.size.n p.size.d,
        let V := T.submatrix id q.2
        searchOps T p.size.d (l+1) + (output V).ops ≤ p.size.total^j ∧
        RecoveryOperands T V (p.size.total^j) ∧
        ((run FL.evaluator T p.size.d (l+1)).key = some q →
          p.answer test = (output V).value) := by
  obtain ⟨j, hj⟩ := recovery_budget_poly k
  refine ⟨j, fun p test => ?_⟩
  intro l T q V
  have ht : Height T (l+1) :=
    (clear_spec (l := l) (integer_matrix _ _ _ _)).2.1
  obtain ⟨hc, hb⟩ := hj p T V
  refine ⟨hc, hb ht (fun i j => ht i (q.2 j)), ?_⟩
  intro hq
  change recover p.size.d l
    (approximate test p.code.radius (valueSteps p.code.radius p.size.t) l) = _
  dsimp only [T] at hq
  simp only [recover, FL.materialize_eq, hq, output_spec, V, T]

end Problem
end FairPCA.Complexity
