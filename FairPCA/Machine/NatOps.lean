-- Adapted from SmoothedSDPLean, SmoothedSDP/NatOps.lean.
import FairPCA.Machine.UniformBase

/-! Binary arithmetic interface for the rational normalization proof.
All fields are implemented in NatMachines. -/
namespace FairPCA.Machine.Uniform
open Binary

class NatOps : Prop where
  add : binaryRel natural natural (fun x y => natural (x + y))
  sub : binaryRel natural natural (fun x y => natural (x - y))
  mul : binaryRel natural natural (fun x y => natural (x * y))
  div : binaryRel natural natural (fun x y => natural (x / y))
  mod : binaryRel natural natural (fun x y => natural (x % y))
  le : binaryRel natural natural (fun x y => [decide (x ≤ y)])

end FairPCA.Machine.Uniform
