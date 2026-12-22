import FairPCA.TapeReply
import FairPCA.TapeProjectRecover
import FairPCA.DecisionTime

/-! Exact output recovery and the remaining interface for query construction.
The caller supplies only a header and a reply stack. -/

namespace FairPCA.Plan
theorem Safe.decode {I O : Type} {m : ℕ} {p : Plan I O m} {Q : I → Prop} {P : O → Prop}
    (hp : Safe Q P p) {bs : List Bool} {o : O} (h : Plan.decode p bs = some o) :
    bs.length = m ∧ P o := by
  induction p generalizing bs with
  | done x =>
    cases bs <;> simp [Plan.decode] at h
    exact ⟨rfl,h ▸ hp⟩
  | ask j k ih =>
    cases bs with
    | nil => cases h
    | cons b bs =>
      obtain ⟨hl,ho⟩ := ih b (hp.2 b) (bs := bs) h
      exact ⟨congrArg Nat.succ hl,ho⟩
end FairPCA.Plan

namespace FairPCA.Complexity
open Machine Bisection

/-- Either a pending question or a completed branch. -/
structure Stage (k : ℕ) where
  p : Problem k
  bs : List Bool
  q : Thresholds p.size.n
  view : Reply.View p.tree bs q

namespace Stage
variable {k : ℕ}
def input (s : Stage k) := Plan.record s.p.header s.bs
def numbers (s : Stage k) := Tape.pair s.p.header
  (Tape.pair (Machine.Binary.rational (s.q none)) (Problem.Header.matrix (readMatrix s.q)))

theorem bounded (s : Stage k) :
    s.input.length ≤ Problem.Header.cap k s.p.size + 3*calls k s.p.size := by
  have hl : s.bs.length ≤ s.p.branchCount := by
    rcases s.view with h | h
    · exact (s.p.safe.question h).1.le
    · exact (s.p.safe.decode h).1.le
  rw [input,Plan.record_length]
  exact Nat.add_le_add s.p.header_bound (Nat.mul_le_mul_left _ (hl.trans s.p.count_bound))

def ctx (k : ℕ) : Uniform.Ctx (Stage k) where
  input := input
  size s := s.p.size.total
  two s := s.p.size.two
  bound := by
    obtain ⟨j,hj⟩ := (Problem.Header.cap_poly k).add ((Poly.const 3).mul (calls_poly k))
    exact ⟨j,fun s => s.bounded.trans (hj _)⟩

theorem dyadic (s : Stage k) :
    VolumeSearch.Dyadic (Fast.entryBits s.p.size.n s.p.size.d s.p.code.radius s.p.size.t)
      (readMatrix s.q) := by
  have hs : small s.p.code.radius (valueSteps s.p.code.radius s.p.size.t)
      (Fast.entryBits s.p.size.n s.p.size.d s.p.code.radius s.p.size.t) s.q := by
    rcases s.view with h | h
    · exact (s.p.safe.question h).2
    · exact (s.p.safe.decode h).2
  choose z hz he using hs.2
  refine ⟨Matrix.of z,hz,?_⟩
  intro i j
  have hu := he i j
  rw [mul_one] at hu
  change (z i j : ℝ) = (2 : ℝ)^_ * ((s.q (some (i,j)) : ℚ) : ℝ)
  exact_mod_cast hu.symm

theorem parsed (k : ℕ) :
    Uniform.Fast (ctx k) (fun s => s.p.header) ∧
    Uniform.Q (ctx k) (fun s => s.q none) ∧
    Uniform.ReadyMatrix (ctx k) (fun s => readMatrix s.q) := by
  have h : Uniform.Fast (ctx k) (fun s => Plan.record s.p.header s.bs) := Uniform.Fast.input _
  exact ⟨Uniform.header_of_record (p := Stage.p) h,
    Uniform.readThresholds (p := Stage.p) h Stage.view⟩

theorem query_machine (k : ℕ) :
    ∃ (M : Tape.T) (j : ℕ), ∀ s : Stage k,
      Tape.Runs M s.input (s.p.size.total^j) s.numbers := by
  obtain ⟨hh,hq,hy⟩ := parsed k
  have hr := Uniform.readHeader (p := Stage.p) hh
  exact hh.pair (hq.pair (hy.header hr.n))

theorem output_machine (k : ℕ) :
    ∃ (M : Tape.T) (j : ℕ), ∀ s : Stage k,
      Tape.Runs M s.input (s.p.size.total^j)
        (Problem.Header.matrix (s.p.decoded s.q)) := by
  obtain ⟨hh,_,hy⟩ := parsed k
  have hr := Uniform.readHeader (p := Stage.p) hh
  exact Uniform.recoverReady hr.n hr.d hr.entryBits hy Stage.dyadic

end Stage

theorem finish_machine (k : ℕ) :
    ∃ (M : Tape.T) (j : ℕ), ∀ p : Problem k, p.finishCorrect M (p.size.total^j) := by
  obtain ⟨M,j,hM⟩ := Stage.output_machine k
  exact ⟨M,j,fun p bs q h => hM ⟨p,bs,q,.inr h⟩⟩

open Systems

/-- Remaining deterministic program. Its input gives the rational scalar and
matrix thresholds explicitly. It need not implement bisection or recovery. -/
structure AssemblyMachine (k : ℕ) where
  program : Tape.T
  exponent : ℕ
  builds : ∀ s : Stage k, s.p.Symmetric → Plan.question s.p.tree s.bs = some s.q →
    ∃ b : Batch, List.Perm b (s.p.batch s.q) ∧
      Tape.Runs program s.numbers (s.p.size.total^exponent) (Batch.word b)

theorem data_of_assembly {k : ℕ} (A : AssemblyMachine k) : Nonempty (DataMachines k) := by
  obtain ⟨P,u,hP⟩ := Uniform.prepare_machine k
  obtain ⟨Q,v,hQ⟩ := Stage.query_machine k
  obtain ⟨F,w,hF⟩ := finish_machine k
  obtain ⟨j,hj⟩ := ((Poly.total.pow u).add
    (((Poly.total.pow v).add (Poly.total.pow A.exponent)).add (Poly.total.pow w)))
  refine ⟨⟨P,Tape.seq Q A.program,F,j,?_,?_,?_⟩⟩
  · exact fun p _ => (hP p).mono ((Nat.le_add_right _ _).trans (hj p.size))
  · intro p hp bs q h
    let s : Stage k := ⟨p,bs,q,.inl h⟩
    obtain ⟨b,hb,hA⟩ := A.builds s hp h
    exact ⟨b,hb,(Tape.seq_runs (hQ s) hA).mono ((Nat.le_add_right _ _).trans
      ((Nat.le_add_left _ _).trans (hj p.size)))⟩
  · exact fun p _ bs q h => (hF p bs q h).mono ((Nat.le_add_left _ _).trans
      ((Nat.le_add_left _ _).trans (hj p.size)))

theorem polynomial_time_of_assembly (k : ℕ) (A : AssemblyMachine k)
    (S : FeasibilityMachine ((k+1)*(k+3))) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Multitape.Writes M p.header (p.size.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨D⟩ := data_of_assembly A
  exact polynomial_time_of_machines k D S

end FairPCA.Complexity

