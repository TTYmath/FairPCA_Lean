import FairPCA.Batch

/-! # Separating construction of systems from real feasibility

A solver consumes just a list of polynomial sign systems, independently
of PCA. Its time is measured in the actual number of bits supplied to
it. This module uses a sparse monomial encoding. FairPCA.FairTime
implements the data operations using a grid of exact evaluations. The
sparse assembly interface below is retained as a separate reduction. -/
namespace FairPCA.Complexity
open Systems Machine Bisection

/-- Unconditional reduction with sizes. The transcript is arbitrary. Every
complete answer function for these systems gives a correct projector. -/
theorem polynomial_query_reduction (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k, p.Symmetric →
      p.branchCount ≤ p.size.total^j ∧
      (∀ bs q, Plan.question p.tree bs = some q →
        (Batch.word (p.batch q)).length ≤ p.size.total^j) ∧
      (∀ q, ∀ z ∈ p.batch q, z.r ≤ (k+1)*(k+3)) ∧
      ∀ test : Thresholds p.size.n → Bool,
        (∀ q, test q = true ↔ Batch.feasible (p.batch q)) →
        OutputSpec p.size.d p.size.t p.objectiveR (p.answer test) ∧
        (Problem.Header.matrix (p.answer test)).length ≤ p.size.total^j := by
  obtain ⟨a,ha⟩ := Problem.batch_length k
  have hout := Poly.n.mul (Poly.n.mul (((Poly.const 4).mul (out_poly k)).add (Poly.const 3)))
  obtain ⟨j,hj⟩ := (calls_poly k).add ((Poly.total.pow a).add hout)
  refine ⟨j,fun p hp => ?_⟩
  have h := (Nat.le_add_left _ _).trans (hj p.size)
  refine ⟨p.count_bound.trans ((Nat.le_add_right _ _).trans (hj p.size)),
    fun bs q hq => (ha p bs q hq).trans ((Nat.le_add_right _ _).trans h),
    p.batch_vars,fun test ht => ⟨?_,(p.answer_length test).trans ((Nat.le_add_left _ _).trans h)⟩⟩
  have he : test = fun q => Batch.accepts (p.batch q) := by
    funext q
    exact Bool.eq_iff_iff.mpr ((ht q).trans (Batch.accepts_iff _).symm)
  rw [he]
  exact p.correct_of_decision hp p.batch_decides

/-- Explicit fixed-dimensional decision task. Each disjunct uses at most r
real variables with rational coefficients in binary and exponents in unary. -/
structure FeasibilityMachine (r : ℕ) where
  program : Tape.T
  exponent : ℕ
  solves : ∀ b : Batch, (∀ z ∈ b, z.r ≤ r) →
    Tape.Runs program (Batch.word b) (((Batch.word b).length + 2)^exponent) [Batch.accepts b]

/-- The order of the disjuncts is immaterial, even for binary length.
The assembly machine may use any effective enumeration of charts. -/
theorem reorder {b c : Batch} (h : List.Perm b c) :
    (Batch.word b).length = (Batch.word c).length ∧ Batch.accepts b = Batch.accepts c := by
  constructor
  · induction h with
    | nil => rfl
    | cons z h ih => simp only [Batch.word,List.length_cons,List.length_append,ih]
    | swap x y l =>
      simp only [Batch.word,List.length_cons,List.length_append]
      omega
    | trans h g ih ig => exact ih.trans ig
  · apply Bool.eq_iff_iff.mpr
    simp only [Batch.accepts_iff,Batch.feasible,h.mem_iff]

/-- These programs must be uniform over all problem sizes and work on all
prefixes. Their specifications require no decisions about real numbers. -/
structure DataMachines (k : ℕ) where
  prepare : Tape.T
  assemble : Tape.T
  finish : Tape.T
  exponent : ℕ
  start : ∀ p : Problem k, p.Symmetric →
    Tape.Runs prepare p.header (p.size.total^exponent) p.prepared
  builds : ∀ p : Problem k, p.Symmetric → ∀ bs q, Plan.question p.tree bs = some q →
    ∃ b : Batch, List.Perm b (p.batch q) ∧
      Tape.Runs assemble (Plan.record p.header bs) (p.size.total^exponent) (Batch.word b)
  output : ∀ p : Problem k, p.Symmetric → p.finishCorrect finish (p.size.total^exponent)

/-- All query costs, including the dependence of solver time on its own
input length, can be absorbed in one power fixed before seeing the input. -/
theorem programs_of_machines {k : ℕ} (U : DataMachines k)
    (S : FeasibilityMachine (variableCap k)) : Nonempty (Programs k) := by
  obtain ⟨a,ha⟩ := Problem.batch_length k
  obtain ⟨j,hj⟩ := (Poly.total.pow U.exponent).add
    (((Poly.total.pow a).add (Poly.const 2)).pow S.exponent)
  have hs (x : Size) : x.total^U.exponent ≤ x.total^j :=
    (Nat.le_add_right _ _).trans (hj x)
  refine ⟨⟨U.prepare,Tape.seq U.assemble S.program,U.finish,j,
    fun p hp => (U.start p hp).mono (hs _),?_,
    fun p hp bs Q h => (U.output p hp bs Q h).mono (hs _)⟩⟩
  intro p hp
  refine ⟨fun q => Batch.accepts (p.batch q),(p.test_iff _).mp p.batch_decides,?_⟩
  intro bs q h
  obtain ⟨b,hb,hu⟩ := U.builds p hp bs q h
  have hv : ∀ z ∈ b, z.r ≤ variableCap k :=
    fun z hz => p.batch_vars q z (hb.mem_iff.mp hz)
  have hstep := Tape.seq_runs hu (S.solves _ hv)
  obtain ⟨hlen,hans⟩ := reorder hb
  rw [hlen,hans] at hstep
  exact hstep.mono ((Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ha p bs q h) 2) S.exponent) _).trans (hj p.size))

/-- Conditional polynomial bit-time theorem. No instance of either
machine structure is presumed in the library. -/
theorem polynomial_time_of_machines (k : ℕ) (U : DataMachines k)
    (S : FeasibilityMachine ((k+1)*(k+3))) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Multitape.Writes M p.header (p.size.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨B⟩ := programs_of_machines U S
  exact polynomial_time_of_programs k B

end FairPCA.Complexity
