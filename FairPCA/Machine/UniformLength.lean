-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformLength.lean.
import FairPCA.Machine.UniformParse

/-! Counting the input bits in unary using one scratch stack. -/
namespace FairPCA.Machine.Uniform
open Tape
namespace CountBits

abbrev machine : T where
  State := Bool
  Stack := Bool
  start := false
  input := false
  next q v :=
    if q then
      match v true with
      | none => .inl ()
      | some _ => .inr (true, fun i : Bool => if i then .pop else .push true)
    else
      match v false with
      | none => .inr (true, fun i : Bool => if i then .stay else .push false)
      | some _ => .inr (false, fun i : Bool => if i then .push true else .pop)

def cells (x y : W) : BitMachine.Stacks Bool := fun i : Bool => if i then y else x

theorem return_count (k l : ℕ) :
    Exec machine true (cells (Binary.unary l) (List.replicate k true)) (k+1)
      (Binary.unary (l+k)) := by
  induction k generalizing l with
  | zero => rw [Nat.add_zero]; exact Exec.halt rfl
  | succ k ih =>
    rw [show l + k.succ = l.succ + k by omega, List.replicate_succ]
    refine .step (q' := true) (c := fun i : Bool => if i then .pop else .push true) rfl ?_
    have he : BitMachine.advance (cells (Binary.unary l) (true :: List.replicate k true))
        (fun i : Bool => if i then .pop else .push true) =
        cells (Binary.unary (l+1)) (List.replicate k true) := by
      funext i
      cases i <;> simp [BitMachine.advance,cells,Binary.unary,List.replicate_succ,
        BitMachine.Action.apply]
    rw [he]
    exact ih _

theorem count (x : W) (k : ℕ) :
    Exec machine false (cells x (List.replicate k true)) (2*x.length+k+2)
      (Binary.unary (k+x.length)) := by
  induction x generalizing k with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add, Nat.add_zero]
    refine .step (q' := true) (c := fun i : Bool => if i then .stay else .push false) rfl ?_
    have he : BitMachine.advance (cells [] (List.replicate k true))
        (fun i : Bool => if i then .stay else .push false) =
        cells (Binary.unary 0) (List.replicate k true) := by funext i; cases i <;> rfl
    rw [he]
    simpa only [zero_add] using return_count k 0
  | cons b x ih =>
    rw [List.length_cons, show 2*(x.length+1)+k+2 = (2*x.length+(k+1)+2)+1 by omega,
      show k+(x.length+1) = k+1+x.length by omega]
    refine .step (q' := false) (c := fun i : Bool => if i then .push true else .pop) rfl ?_
    have he : BitMachine.advance (cells (b :: x) (List.replicate k true))
        (fun i : Bool => if i then .push true else .pop) =
        cells x (List.replicate (k+1) true) := by
      rw [List.replicate_succ]
      funext i; cases i <;> rfl
    rw [he]
    exact ih _

theorem run (x : W) : Runs machine x (2*x.length+2) (Binary.unary x.length) := by
  have he : BitMachine.initial machine x = cells x [] := by funext i; cases i <;> rfl
  rw [Runs,he]
  have ht := count x 0
  rw [List.replicate_zero, zero_add, Nat.add_zero] at ht
  exact ht
end CountBits

variable {α : Type} {c : Ctx α} {x : α → W} {n : α → ℕ} [Closure]

theorem Fast.count (hx : Fast c x) : N c (fun a => (x a).length) :=
  hx.thenRun (((Poly.const c 2).mul hx.length).add (Poly.const c 2))
    (fun a => CountBits.run (x a))

theorem N.pow [Basic] [ReadOps] (hn : N c n) (k : ℕ) : N c (fun a => n a ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Fast.const c (Binary.unary 1)
  | succ k ih => simp only [pow_succ]; exact ih.mul hn

end FairPCA.Machine.Uniform
