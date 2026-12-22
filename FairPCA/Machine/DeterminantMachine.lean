-- Adapted from SmoothedSDPLean, SmoothedSDP/DeterminantMachine.lean.
import FairPCA.Machine.DetTime
import FairPCA.Machine.NatMachines
import FairPCA.Machine.RationalMachines
import FairPCA.Machine.UniformClosure

/-! Exact determinant evaluation with all arithmetic implemented on binary stacks. -/
namespace FairPCA.Machine
open Uniform

/-- One finite transducer computes exact determinants of all rational square
matrices, with running time polynomial in the length of the input word. -/
theorem rationalDet : RationalDet := by
  letI : Closure := closure
  letI : NatOps := natOps
  letI : Arithmetic := arithmetic
  letI : Basic := basicOfArithmetic
  exact Det.universal

/-- Explicit quantifier order for the determinant theorem. Both the program
and its time exponent precede the choice of the finite index type. -/
theorem determinant_machine :
    ∃ (M : Tape.T) (k : ℕ), ∀ (I : Type) [Fintype I] [DecidableEq I] [Code I]
      (A : Matrix I I ℚ),
      Tape.Runs M (mat A) (((mat A).length + 2)^k) (Binary.rational A.det) := by
  obtain ⟨M,k,hM⟩ := rationalDet
  exact ⟨M,k,fun I _ _ _ A => hM _ _ ⟨I,_,_,_,A,rfl,rfl⟩⟩

end FairPCA.Machine
