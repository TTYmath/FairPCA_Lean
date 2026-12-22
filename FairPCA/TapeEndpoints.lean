import FairPCA.TapeFinish
import FairPCA.AllRanks
import FairPCA.TapeNat

/-! # Uniform tape computation over all feasible ranks

The header format is unchanged. Testing the rank from the unary prefix
allows a single tape program to handle the zero and full projections, even
at dimension zero, without invoking the interior algorithm there.
-/

namespace FairPCA.Complexity
open Machine
open Problem.Header

variable {k : ℕ}

def allHeader (x : Size) (C : Sq ℚ x.n) (B : Fin k → Sq ℚ x.n)
    (g : Fin (x.s+1) → Sparse k) : Tape.W :=
  false :: (dimensions x ++ matrix C ++ array matrix B ++ array sparse g)

theorem allHeader_eq (p : Problem k) : allHeader p.size p.C p.B p.g = p.header := rfl

theorem allHeader_bound (x : Size) (C : Sq ℚ x.n) (B : Fin k → Sq ℚ x.n)
    (g : Fin (x.s+1) → Sparse k) (hb : InputBounds C B g x.L x.degree) :
    (allHeader x C B g).length ≤ cap k x := by
  have hd : (dimensions x).length =
      x.n + x.s + x.d + x.degree + x.t + x.L + 6 := by
    simp [dimensions, unary]
    omega
  have hc := matrix_bound hb.lin
  have hB := array_bound (f := matrix) B fun i => matrix_bound (hb.data i)
  have hg : (array sparse g).length ≤ (x.s+1) * ((x.degree+1)^k *
      (1 + (4*x.L+3) + k*(x.degree+1)) + 1) := by
    apply array_bound
    intro j
    exact (sparse_bound _ (hb.coeff j) (hb.powers j)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (sparse_length _ (hb.powers j) (hb.distinct j))) _)
  simp only [allHeader, List.length_cons, List.length_append, hd, cap]
  omega

/-- Obtain the interior transducer before compiling it to the multitape model. -/
theorem tape_of_programs (k : ℕ) (B : Programs k) :
    ∃ (M : Tape.T) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Tape.Runs M p.header (p.size.total^j) (matrix Q) := by
  let A := Tape.seq (Tape.seq B.prepare (Plan.driver B.decideNext)) B.finish
  have h := Poly.total.pow B.exponent
  obtain ⟨j,hj⟩ := (h.add (queryTime_poly k B.exponent)).add h
  refine ⟨A,j,fun p hp => ?_⟩
  obtain ⟨test,hd,ht⟩ := B.query p hp
  have run₁ := B.start p hp
  have run₂ := (Plan.driver_runs ht).mono (controller_bound p)
  have run₃ := B.output p hp _ _ (Plan.decode_answers test p.tree)
  exact ⟨p.answer test,p.correct_of_decision hp ((p.test_iff _).mpr hd),
    (Tape.seq_runs (Tape.seq_runs run₁ run₂) run₃).mono (hj p.size)⟩

namespace Endpoints
open Uniform

structure Legal (k : ℕ) where
  x : Size
  C : Sq ℚ x.n
  B : Fin k → Sq ℚ x.n
  g : Fin (x.s+1) → Sparse k
  bounds : InputBounds C B g x.L x.degree
  symC : C.IsSymm
  symB : ∀ i, (B i).IsSymm

def input (p : Legal k) := allHeader p.x p.C p.B p.g

def ctx (k : ℕ) : Ctx (Legal k) where
  input := input
  size p := p.x.total
  two p := p.x.two
  bound := by
    obtain ⟨j,hj⟩ := cap_poly k
    exact ⟨j,fun p => (allHeader_bound _ _ _ _ p.bounds).trans (hj p.x)⟩

def interior (p : Legal k) : Bool := if p.x.d = 0 then false else decide (p.x.d < p.x.n)

def endpoint (p : Legal k) : Sq ℚ p.x.n := if p.x.d = 0 then 0 else 1

theorem read (k : ℕ) :
    N (ctx k) (fun p => p.x.n) ∧ N (ctx k) (fun p => p.x.d) := by
  have h : Fast (ctx k) (fun p => allHeader p.x p.C p.B p.g) := Fast.input _
  simp only [allHeader, dimensions, List.append_assoc, show unary = Binary.unary from rfl] at h
  obtain ⟨hn,h⟩ := splitUnary h.tail
  obtain ⟨_,h⟩ := splitUnary h
  exact ⟨hn,(splitUnary h).1⟩

theorem branch (k : ℕ) : Fast (ctx k) (fun p => [interior p]) := by
  obtain ⟨hn,hd⟩ := read k
  refine ((hd.eq (N.fixed _ 0)).cond (Fast.const _ [false]) (hd.lt hn)).congr fun p => ?_
  by_cases hz : p.x.d = 0 <;> simp [interior,hz]

theorem endpoint_fast (k : ℕ) : Fast (ctx k) (fun p => matrix (endpoint p)) := by
  obtain ⟨hn,hd⟩ := read k
  have hz : ReadyMatrix (ctx k) (fun p => (0 : Sq ℚ p.x.n)) :=
    assembleMatrix hn.fin _ fun _ _ _ _ _ _ => Q.const _ 0
  have hf : ReadyMatrix (ctx k) (fun p => (1 : Sq ℚ p.x.n)) :=
    assembleMatrix hn.fin _ fun _ _ _ _ hi hj => Q.eye hi hj
  refine ((hd.eq (N.fixed _ 0)).cond (hz.header hn) (hf.header hn)).congr fun p => ?_
  by_cases he : p.x.d = 0 <;> simp [endpoint,he]

theorem machine (k : ℕ) (B : Programs k) :
    ∃ (M : Tape.T) (j : ℕ), ∀ p : Legal k,
      ∃ Q : Sq ℚ p.x.n, OutputSpec p.x.d p.x.t
        (objective p.C p.B (fun i => sparsePoly (p.g i))) Q ∧
        Tape.Runs M (input p) (p.x.total^j) (matrix Q) := by
  obtain ⟨M,j,hM⟩ := tape_of_programs k B
  have sol (p : Legal k) :
      ∃ Q : Sq ℚ p.x.n, OutputSpec p.x.d p.x.t
        (objective p.C p.B (fun i => sparsePoly (p.g i))) Q ∧
        (interior p = true → Tape.Runs M (input p) (p.x.total^j) (matrix Q)) ∧
        (interior p = false → endpoint p = Q) := by
    by_cases hz : p.x.d = 0
    · exact ⟨0,by rw [hz]; exact zero_output _ _,by simp [interior,hz],by simp [endpoint,hz]⟩
    rcases p.x.hd.eq_or_lt with hf | hi
    · exact ⟨1,by rw [hf]; exact full_output _ _,by simp [interior,hf],by simp [endpoint,hz]⟩
    · let x : Problem k := ⟨p.x,p.C,p.B,p.g,p.bounds,Nat.pos_of_ne_zero hz,hi⟩
      obtain ⟨Q,hQ,hR⟩ := hM x ⟨p.symC,p.symB⟩
      exact ⟨Q,hQ,fun _ => hR,by simp [interior,hz,hi]⟩
  choose out hout hmid hend using sol
  have hg : Fast (ctx k) (fun p => if interior p then matrix (out p) else matrix (endpoint p)) := by
    apply (branch k).cases
    · exact ⟨M,j,fun p => hmid p.val p.property⟩
    · exact (endpoint_fast k).pull (Pull.restrict _ _)
  have ho : Fast (ctx k) (fun p => matrix (out p)) := by
    refine hg.congr fun p => ?_
    cases he : interior p with
    | false => simp [hend p he]
    | true => rfl
  obtain ⟨A,u,hA⟩ := ho
  exact ⟨A,u,fun p => ⟨out p,hout p,hA p⟩⟩

end Endpoints

/-- The same transducer and polynomial bound work for every legal rank. -/
theorem polynomial_time_all_of_programs (k : ℕ) (B : Programs k) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (x : Size) (C : Sq ℚ x.n)
        (A : Fin k → Sq ℚ x.n) (g : Fin (x.s+1) → Sparse k),
      InputBounds C A g x.L x.degree → C.IsSymm → (∀ i, (A i).IsSymm) →
      ∃ Q : Sq ℚ x.n, OutputSpec x.d x.t (objective C A (fun i => sparsePoly (g i))) Q ∧
        Multitape.Writes M (allHeader x C A g) (x.total^j) (Problem.Header.matrix Q) := by
  obtain ⟨A,e,hA⟩ := Endpoints.machine k B
  obtain ⟨j,hj⟩ := (Poly.const 2).mul (Poly.total.pow e)
  refine ⟨Multitape.compile A,j,fun x C F g hb hc hf => ?_⟩
  obtain ⟨Q,hQ,hR⟩ := hA ⟨x,C,F,g,hb,hc,hf⟩
  obtain ⟨w,hw,he⟩ := Multitape.simulate_word hR
  exact ⟨Q,hQ,w,hw.mono (hj x),he⟩

/-- Group Fair PCA uses the same rational header with coordinate objectives. -/
def fairHeader {n d : ℕ} (L t : ℕ) (B : Fin (k+1) → Sq ℚ n) (hd : d ≤ n) :=
  allHeader ⟨n,k,d,L+1,1,t,hd⟩ 0 B groupCoordinate

theorem fairPCA_time_of_programs (k : ℕ) (A : Programs (k+1)) :
    ∃ (M : Multitape.Machine Unit) (j : ℕ), ∀ (n d L t : ℕ) (B : Fin (k+1) → Sq ℚ n)
        (hd : d ≤ n), (∀ i, (B i).IsSymm) → (∀ l i j, Perturb.RatBits L (B l i j)) →
      ∃ Q : Sq ℚ n, OutputSpec d t (fairValue B) Q ∧
        Multitape.Writes M (fairHeader L t B hd) ((n+(k+1)+L+t+4)^j)
          (Problem.Header.matrix Q) := by
  obtain ⟨M,j,hj⟩ := polynomial_time_all_of_programs (k+1) A
  refine ⟨M,j,fun n d L t B hd hB hb => ?_⟩
  let x : Size := ⟨n,k,d,L+1,1,t,hd⟩
  obtain ⟨Q,hQ,hR⟩ := hj x 0 B groupCoordinate (group_bounds hb) (by simp [Matrix.IsSymm]) hB
  have ht : x.total = n+(k+1)+L+t+4 := by unfold Size.total x; dsimp; omega
  refine ⟨Q,?_,by rw [← ht]; exact hR⟩
  simpa only [groupCoordinate_poly, fair_specialization] using hQ

end FairPCA.Complexity
