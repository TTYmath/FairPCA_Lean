import FairPCA.Penalty
import FairPCA.Header
import FairPCA.ScalarTests

/-! # Polynomial bit time for the controller and a conditional machine theorem

The input is the self-delimiting rational data. The three machine premises
below are separate and visible. The query machine is responsible for decoding
the dyadic thresholds, constructing the systems and deciding their union.
No constant-time real arithmetic is part of the tape model. -/
namespace FairPCA.Complexity
open Fast Machine Bisection

namespace Problem
variable {k : ℕ} (p : Problem k)

/-- This is the specification of a Boolean test, not its implementation. -/
def scalarTest (test : Thresholds p.size.n → Bool) : Prop :=
  Small.ScalarDecides (pencilAt p.C p.B p.exponent) (p.scale:ℝ) (p.range:ℝ)
    (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ p.size.d
    p.C p.B (fun j => sparsePoly (p.g j)) test

theorem test_iff (test : Thresholds p.size.n → Bool) :
    p.Decision test ↔ p.scalarTest test := Small.decides_iff_scalar

/-- Classical truth of the exact real queries is used only to prove a
size theorem about rational output. -/
theorem exists_decision : ∃ test, p.Decision test := by
  classical
  unfold Decision Small.Decides
  have h {α : Type} (P : α → Prop) : ∃ f : α → Bool, ∀ i, f i = true ↔ P i :=
    ⟨fun i => decide (P i),fun i => by simp⟩
  exact h (fun q : Thresholds p.size.n => ∃ r : Small.Params p.size.n k,
    Small.Valid (pencilAt p.C p.B p.exponent) p.scale p.range (cutoffRadius ((1/2:ℝ)^p.width) k)
      p.toleranceQ p.size.d r ∧
    (q none:ℝ) < p.objectiveR (r.approx (pencilAt p.C p.B p.exponent) p.range
      (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ) ∧
    ∀ i j, (q (some (i,j)):ℝ) < r.approx (pencilAt p.C p.B p.exponent) p.range
      (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ i j)

def decoded (S : Thresholds p.size.n) : Sq ℚ p.size.n :=
  VolumeSearch.recover p.size.d (entryBits p.size.n p.size.d p.code.radius p.size.t)
    (readMatrix S)

theorem answer_eq (test : Thresholds p.size.n → Bool) :
    p.answer test = p.decoded (Plan.run test p.tree) := rfl

theorem safe : Plan.Safe
    (small p.code.radius (valueSteps p.code.radius p.size.t)
      (entryBits p.size.n p.size.d p.code.radius p.size.t))
    (small p.code.radius (valueSteps p.code.radius p.size.t)
      (entryBits p.size.n p.size.d p.code.radius p.size.t)) p.tree :=
  search_grid _ _ _ _

theorem query_length {bs : List Bool} {q : Thresholds p.size.n}
    (h : Plan.question p.tree bs = some q) :
    (Plan.record p.header bs).length ≤ p.header.length + 3*calls k p.size := by
  rw [Plan.record_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((p.safe.question h).1.le.trans p.count_bound)) _

theorem answer_length (test : Thresholds p.size.n → Bool) :
    (Header.matrix (p.answer test)).length ≤ p.size.n*(p.size.n*(4*out k p.size+3)) :=
  Header.matrix_bound (p.output_bits test)

def prepared := Plan.inputWord p.branchCount p.header
def nextCorrect (A : Tape.T) (t : ℕ) : Prop :=
  ∃ test, p.scalarTest test ∧ Plan.Tests A p.tree p.header test t

/-- The last stage receives the instance and binary answers. It is required
to work on every complete transcript, not just an optimal one. -/
def finishCorrect (B : Tape.T) (t : ℕ) : Prop :=
  ∀ (bs : List Bool) (S : Thresholds p.size.n), Plan.decode p.tree bs = some S →
    Tape.Runs B (Plan.record p.header bs) t (Header.matrix (p.decoded S))

/-- A fixed exponent bounds the encoding of an actual near-optimal answer
for every input. This theorem requires no oracle or multiplier hypothesis. -/
theorem polynomial_output (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k, p.Symmetric → ∃ Q : Sq ℚ p.size.n,
      OutputSpec p.size.d p.size.t p.objectiveR Q ∧
      (Header.matrix Q).length ≤ p.size.total^j := by
  obtain ⟨j,hj⟩ := Poly.n.mul (Poly.n.mul
    (((Poly.const 4).mul (out_poly k)).add (Poly.const 3)))
  refine ⟨j,fun p hs => ?_⟩
  obtain ⟨test, ht⟩ := p.exists_decision
  exact ⟨p.answer test,p.correct_of_decision hs ht,(p.answer_length test).trans (hj p.size)⟩

end Problem

/-- The input word includes explicit metadata. A call is charged for every
transition to decode, construct and decide its query. -/
def queryTime (k i : ℕ) (x : Size) :=
  Plan.driverSteps (calls k x) (Problem.Header.cap k x) (x.total^i)

theorem queryTime_poly (k i : ℕ) : Poly (queryTime k i) := by
  have hc := calls_poly k
  have hh := Problem.Header.cap_poly k
  have ht := Poly.total.pow i
  have h₁ := Poly.const 1
  have h₂ := Poly.const 2
  have h₃ := Poly.const 3
  have hu := (Poly.const 10).mul ((((hh.add (h₃.mul hc)).add ht).add h₁).add h₁)
  exact (((hc.mul ((h₂.mul hu).add h₂)).add h₁).add (h₂.mul hc)).add h₃

theorem controller_bound {k i : ℕ} (p : Problem k) :
    Plan.driverSteps p.branchCount p.header.length (p.size.total^i) ≤ queryTime k i p.size := by
  have hc := p.count_bound
  have hh := p.header_bound
  unfold queryTime Plan.driverSteps
  gcongr

/-- Uniform conditional controller statement. The answer is a transcript
which decodes to the rational matrix used by the recovery algorithm. -/
theorem controller {k i : ℕ} (A : Tape.T)
    (ha : ∀ p : Problem k, p.Symmetric → p.nextCorrect A (p.size.total^i)) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ (y : Tape.W) (S : Thresholds p.size.n),
        Multitape.Writes M p.prepared (p.size.total^j) y ∧
        Plan.decode p.tree (Plan.unpack p.branchCount y) = some S ∧
        OutputSpec p.size.d p.size.t p.objectiveR (p.decoded S) := by
  obtain ⟨j,hj⟩ := (Poly.const 2).mul (queryTime_poly k i)
  refine ⟨Multitape.compile (Plan.driver A),j,fun p hp => ?_⟩
  obtain ⟨test,hd,ht⟩ := ha p hp
  obtain ⟨y,⟨w,hw,hy⟩,he,_⟩ := Plan.driver_writes ht
  exact ⟨y,_,⟨w,hw.mono ((Nat.mul_le_mul_left _ (controller_bound p)).trans (hj p.size)),hy⟩,he,
    p.correct_of_decision hp ((p.test_iff _).mpr hd)⟩

/-- The three uniform programs required by the controller, with their exponents chosen before
the data. Preparation computes the initial loop counter. Recovery decodes
the digit word and computes a rational projection by integer exchanges. -/
structure Programs (k : ℕ) where
  prepare : Tape.T
  decideNext : Tape.T
  finish : Tape.T
  exponent : ℕ
  start : ∀ p : Problem k, p.Symmetric →
    Tape.Runs prepare p.header (p.size.total^exponent) p.prepared
  query : ∀ p : Problem k, p.Symmetric → p.nextCorrect decideNext (p.size.total^exponent)
  output : ∀ p : Problem k, p.Symmetric → p.finishCorrect finish (p.size.total^exponent)

/-- Exact bit-machine consequence. FairPCA.GridTime constructs Programs
given a fixed-dimensional grid solver. The entire output word is written
on a designated tape. -/
theorem polynomial_time_of_programs (k : ℕ) (B : Programs k) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Multitape.Writes M p.header (p.size.total^j) (Problem.Header.matrix Q) := by
  let A := Tape.seq (Tape.seq B.prepare (Plan.driver B.decideNext)) B.finish
  have h := Poly.total.pow B.exponent
  obtain ⟨j,hj⟩ := (Poly.const 2).mul ((h.add (queryTime_poly k B.exponent)).add h)
  refine ⟨Multitape.compile A,j,fun p hp => ?_⟩
  obtain ⟨test,hd,ht⟩ := B.query p hp
  have run₁ := B.start p hp
  have run₂ := (Plan.driver_runs ht).mono (controller_bound p)
  have run₃ := B.output p hp _ _ (Plan.decode_answers test p.tree)
  have ran := Multitape.simulate_word (Tape.seq_runs (Tape.seq_runs run₁ run₂) run₃)
  obtain ⟨w,hw,hy⟩ := ran
  exact ⟨p.answer test,p.correct_of_decision hp ((p.test_iff _).mpr hd),
    w,hw.mono (hj p.size),hy⟩

end FairPCA.Complexity
