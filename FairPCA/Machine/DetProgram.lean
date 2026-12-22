-- Adapted from SmoothedSDPLean, SmoothedSDP/DetProgram.lean.
import FairPCA.Machine.DetEncoding
import FairPCA.Machine.FLRecurrence

/-!
# Computing the determinant by a uniform trace recurrence

The counter and both matrices are binary words. The program is the same
for all orders, all encodings of the index set, and singular inputs.
-/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape

variable {α : Type} {c : Ctx α}

/-- Iterate a single transition program. The iteration count is actually
computed. Only the proof, and no part of the execution, sees the bound b. -/
theorem Fast.iterate [Closure] (F : α → ℕ → W) {n b : α → ℕ} (hn : N c n)
    (init : Fast c (fun a => F a 0))
    (step : Fast (Words.context (fun p : α × ℕ => F p.1 p.2))
      (fun p => F p.1 (p.2 + 1)))
    (hb : Poly c b) (length : ∀ a i, i ≤ n a → (F a i).length ≤ b a) :
    Fast c (fun a => F a (n a)) := by
  obtain ⟨M,k,hk⟩ := step
  have h₂ := Poly.const c 2
  have ht := (hb.add h₂).pow k
  have hl := hn.poly
  have hp := (((hl.mul ((h₂.mul ht).add h₂)).add
    (Poly.const c 1)).add (h₂.mul hl)).add (Poly.const c 3)
  refine (hn.pair init).thenRun (M := loopMachine M) hp fun a => ?_
  apply loop_runs (A := M) (F a) (n a) ((b a + 2)^k)
  intro i hi
  exact (hk (a,i)).mono (Nat.pow_le_pow_left (Nat.add_le_add_right (length a i hi.le) 2) _)

namespace Det
open FL

variable {I : Type} [Code I] [Fintype I] [DecidableEq I]

def state (A : Matrix I I ℚ) (k : ℕ) : W :=
  pair (mat A) (pair (Binary.unary k) (pair (mat (B A k)) (Binary.rational (coef A k))))

variable {J : α → Type} [∀ a, Code (J a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
  {A : ∀ a, Matrix (J a) (J a) ℚ} [Closure] [Basic]

theorem start (hA : ReadyMatrix c A) : Fast c (fun a => state (A a) 0) := by
  have h1 : ReadyMatrix c (fun a => (1 : Matrix (J a) (J a) ℚ)) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr i j hi hj
    exact Q.eye hi hj
  simp only [state,B_zero,coef_zero]
  exact hA.pair ((Fast.const c (Binary.unary 0)).pair (h1.pair (Q.const c 1)))

theorem nextState {k : α → ℕ} (h : Fast c (fun a => state (A a) (k a))) :
    Fast c (fun a => state (A a) (k a + 1)) := by
  unfold state at h ⊢
  have hA : ReadyMatrix c A := h.first
  have hk : N c k := h.second.first
  have hB : ReadyMatrix c (fun a => B (A a) (k a)) := h.second.second.first
  have hP := hA.product hB
  have hq : Q c (fun a => coef (A a) (k a + 1)) := by
    simp only [coef_succ]
    exact hP.trace.div (hk.rat.add (Q.const c 1))
  have hY : ReadyMatrix c (fun a => B (A a) (k a + 1)) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr i j hi hj
    simp only [B_succ,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((hq.pull hr).mul (Q.eye hi hj)).sub ((hP.pull hr).get hi hj)
  exact hA.pair (hk.succ.pair (hY.pair hq))

theorem step (A : ∀ a, Matrix (J a) (J a) ℚ) :
    Fast (Words.context (fun p : α × ℕ => state (A p.1) p.2))
      (fun p => state (A p.1) (p.2 + 1)) :=
  nextState (A := fun p : α × ℕ => A p.1) (k := Prod.snd) (Fast.input _)

theorem result {c : Ctx α}
    (h : Fast c (fun a => state (A a) (Fintype.card (J a)))) :
    Q c (fun a => (A a).det) := by
  simp only [state,coef_last] at h
  exact h.second.second.second

end Det
end FairPCA.Machine.Uniform
