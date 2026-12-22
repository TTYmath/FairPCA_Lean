import FairPCA.Bisection
import FairPCA.Machine.UniformDualLoop
import FairPCA.Machine.Multitape

/-! # Binary implementation of an adaptive decision tree

The query word consists of the previous replies (each framed in three bits)
followed by the fixed instance. In bisection these replies are digits of the
lower endpoints. The query machine must implement the entire next question
from this word. Its time includes any decoding and decision work.
The controller is one fixed machine for all instances and tree depths. -/

namespace FairPCA.Plan
open Machine Machine.Tape
variable {I O : Type} {m : ℕ}

def answers (test : I → Bool) : {m : ℕ} → Plan I O m → List Bool
  | _, .done _ => []
  | _, .ask q k => test q :: answers test (k (test q))

def question : {m : ℕ} → Plan I O m → List Bool → Option I
  | _, .done _, _ => none
  | _, .ask q _, [] => some q
  | _, .ask _ k, b::bs => question (k b) bs

def decode : {m : ℕ} → Plan I O m → List Bool → Option O
  | _, .done x, [] => some x
  | _, .done _, _::_ => none
  | _, .ask _ _, [] => none
  | _, .ask _ k, b::bs => decode (k b) bs

theorem answers_length (test : I → Bool) (p : Plan I O m) :
    (answers test p).length = m := by
  induction p with
  | done => rfl
  | ask q k ih => simp [answers,ih]

theorem decode_answers (test : I → Bool) (p : Plan I O m) :
    decode p (answers test p) = some (run test p) := by
  induction p with
  | done => rfl
  | ask q k ih => simp only [answers,decode,run,ih]

theorem next_answer (test : I → Bool) (p : Plan I O m) (j : ℕ) (hj : j < m) :
    ∃ q, question p ((answers test p).take j) = some q ∧
      (answers test p).take (j+1) = (answers test p).take j ++ [test q] := by
  induction p generalizing j with
  | done => omega
  | ask q k ih =>
    cases j with
    | zero => exact ⟨q,rfl,rfl⟩
    | succ j =>
      obtain ⟨a,h₁,h₂⟩ := ih (test q) j (by omega)
      refine ⟨a,h₁,?_⟩
      simp only [answers,List.take_succ_cons,List.cons_append]
      exact congrArg (List.cons (test q)) h₂

def record (h : W) (bs : List Bool) : W :=
  bs.foldl (fun w b => pair [b] w) h

theorem record_snoc (h bs : W) (b : Bool) :
    record h (bs ++ [b]) = pair [b] (record h bs) := by simp [record]

theorem record_length (h bs : W) :
    (record h bs).length = h.length + 3*bs.length := by
  induction bs generalizing h with
  | nil => simp [record]
  | cons b bs ih =>
    change (record (pair [b] h) bs).length = _
    rw [ih,pair_length,List.length_cons]
    simp
    omega

/-- Recover the digits, in chronological order, from the front of the output tape. -/
def unpack : ℕ → W → List Bool
  | 0, _ => []
  | _+1, [] => []
  | _+1, [_] => []
  | _+1, [_,_] => []
  | l+1, _::b::_::w => unpack l w ++ [b]

theorem unpack_record (h bs : W) : unpack bs.length (record h bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [record_snoc,List.length_append,List.length_singleton]
    change unpack bs.length (record h bs) ++ [b] = _
    rw [ih]

/-- The hypothesis is on every path, including paths not taken. -/
def Tests (A : T) (p : Plan I O m) (h : W) (test : I → Bool) (u : ℕ) : Prop :=
  ∀ bs q, question p bs = some q → Runs A (record h bs) u [test q]

def keep : T where
  State := Unit
  Stack := Unit
  start := ()
  input := ()
  next _ _ := .inl ()

theorem keep_runs (x : W) : Runs keep x 1 x := by
  have e : BitMachine.initial keep x keep.input = x := by simp [BitMachine.initial]
  nth_rw 2 [← e]
  exact .halt rfl

def driver (A : T) : T := loopMachine (fork A keep)
def inputWord (m : ℕ) (h : W) : W := pair (Binary.unary m) h

def driverSteps (m H u : ℕ) : ℕ :=
  m * (2 * (10 * (H + 3 * m + u + 1 + 1)) + 2) + 1 + 2*m + 3

theorem inputWord_size (m : ℕ) (h : W) :
    (inputWord m h).length = 2 * (m+1) + 1 + h.length := by
  simp [inputWord,Binary.unary]

theorem driver_runs {A : T} {p : Plan I O m} {h : W} {test : I → Bool} {u : ℕ}
    (ht : Tests A p h test u) :
    Runs (driver A) (inputWord m h) (driverSteps m h.length u) (record h (answers test p)) := by
  let f := fun j => record h ((answers test p).take j)
  have hs (j : ℕ) (hj : j < m) :
      Runs (fork A keep) (f j) (10 * (h.length + 3*m + u + 1 + 1)) (f (j + 1)) := by
    obtain ⟨q,hq,he⟩ := next_answer test p j hj
    unfold f
    rw [he, record_snoc]
    refine (fork_runs A keep (ht _ q hq) (keep_runs _)).mono ?_
    rw [record_length,List.length_take,answers_length]
    omega
  have hf : f m = record h (answers test p) := by
    simp [f,List.take_of_length_le (answers_length test p).le]
  rw [← hf]
  exact loop_runs f m _ hs

/-- Actual tape transitions, counting all copying, unary control and stack erasure. -/
theorem driver_writes {A : T} {p : Plan I O m} {h : W} {test : I → Bool} {u : ℕ}
    (ht : Tests A p h test u) :
    ∃ y, Multitape.Writes (Multitape.compile (driver A)) (inputWord m h)
      (2 * driverSteps m h.length u) y ∧ decode p (unpack m y) = some (run test p) ∧
      y.length = h.length + 3*m := by
  refine ⟨_,Multitape.simulate_word (driver_runs ht),?_,?_⟩
  · have hu : unpack m (record h (answers test p)) = answers test p :=
      by simpa only [answers_length] using unpack_record h (answers test p)
    rw [hu,decode_answers]
  · rw [record_length,answers_length]

theorem driver_polynomial {m H u N e : ℕ} (hN : 1 ≤ N) (hm : m ≤ N^e)
    (hh : H ≤ N^e) (hu : u ≤ N^e) :
    2 * driverSteps m H u ≤ 300 * N^(2*e) := by
  have h₀ : 1 ≤ N^e := one_le_pow₀ hN
  have h₁ : 10 * (H + 3*m + u + 1 + 1) ≤ 70 * N^e := by omega
  unfold driverSteps
  have h₂ : m * (2 * (10 * (H + 3*m + u + 1 + 1)) + 2) ≤ N^e * (142 * N^e) :=
    Nat.mul_le_mul hm (by omega)
  rw [two_mul e, pow_add]
  nlinarith

end FairPCA.Plan
