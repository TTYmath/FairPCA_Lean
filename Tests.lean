import FairPCA
/-! Executable regression checks, including a two-witness adaptive search. -/
open FairPCA FairPCA.Bisection

#guard (grid 1 1).card == 5
#guard (grid 2 0).card == 81
#guard (fairPCA (n := 1) (k := 0) (d := 1) (fun _ => !![(1:ℚ)]) (by decide) 1) 0 0 == 1
#guard (fairPCA (n := 1) (k := 1) (d := 0) (fun _ => !![(0:ℚ)]) (by decide) 1) 0 0 == 0
#guard (optimize (n := 1) (k := 1) (s := 0) (d := 1) !![(0:ℚ)] (fun _ => !![(1:ℚ)])
  (fun _ => .mul (.var 0) (.var 0)) (by decide) 1) 0 0 == 1
#guard selectProjector (show 1 ≤ 1 by decide) (1 : Sq ℚ 1) 0 0 == 1
#guard selectProjector (show 0 ≤ 1 by decide) (0 : Sq ℚ 1) 0 0 == 0

#guard (optimizeSparse (n := 1) (k := 1) (s := 0) (d := 1) !![(0:ℚ)] (fun _ => !![(1:ℚ)])
  (fun _ => [⟨1,fun _ => 2⟩]) (by decide) 1) 0 0 == 1

namespace SearchTest
def P : Sq ℚ 2 := !![9/25,12/25;12/25,16/25]
def Q : Sq ℚ 2 := !![1,0;0,0]
#guard IsProjector 1 P
#guard IsProjector 1 Q

def passes (Y : Sq ℚ 2) (q : Thresholds 2) : Bool :=
  decide (q none < Y 1 1 ∧ ∀ i j : Fin 2, q (some (i,j)) < Y i j)

def test (q : Thresholds 2) := passes P q || passes Q q
def result := approximate test 2 9 10
#guard ∀ i j, |result i j - P i j| ≤ (4:ℚ)/2^10

-- Equal objective values. Taking independent coordinate maxima would give
-- both diagonal entries equal to 1. The sequential search keeps one witness.
def tie (Y : Sq ℚ 2) (q : Thresholds 2) : Bool :=
  decide (q none < Y.trace ∧ ∀ i j : Fin 2, q (some (i,j)) < Y i j)
def T : Sq ℚ 2 := !![0,0;0,1]
def tied := approximate (fun q => tie Q q || tie T q) 2 9 10
#guard ∀ i j, |tied i j - Q i j| ≤ (4:ℚ)/2^10
end SearchTest

namespace VolumeExamples
open FairPCA FairPCA.VolumeSearch

private def sample : Sq ℤ 3 := !![1,0,0; 0,4,0; 0,0,64]
private def exampleY : Sq ℚ 2 := !![3/4, 1/4; 1/4, 1/4]
private def target : Sq ℚ 2 := !![9/10, 3/10; 3/10, 1/10]

#guard FL.det (!![3,1; 2,4] : Sq ℤ 2) == 10
#guard FL.det (!![2,-1,3; 1,2,-4; 1,4,-1] : Sq ℤ 3) == 37
#guard FL.det (!![3,1; 6,2] : Sq ℤ 2) == 0
#guard FL.det (0 : Sq ℤ 0) == 1
#guard (run FL.evaluator sample 1 6).key.map (fun q => (q.1 0, q.2 0)) == some (2,2)
#guard (run FL.evaluator (0 : Sq ℤ 2) 1 1).key.isNone
#guard (recover 1 2 exampleY) == target
#guard (recover 2 0 (1 : Sq ℚ 2)) == 1
#guard (recover 0 0 (0 : Sq ℚ 2)) == 0
#guard (run FL.evaluator sample 1 6).tests ≤ testBudget 3 1 6
end VolumeExamples

namespace PerturbationExamples
open FairPCA FairPCA.Perturb Matrix
def sampleC : Sq ℚ 2 := !![1, 0; 0, 0]
def sampleB : Fin 0 → Sq ℚ 2 := Fin.elim0
def A₃ : Sq ℚ 3 := Matrix.diagonal ![-1/2, -1, -3/2]
def B₃ : Fin 1 → Sq ℚ 3 := fun _ => 0

#guard chooseExponent sampleC sampleB 0 == 1
#guard goodExponent A₃ B₃ 1 == false
#guard goodExponent A₃ B₃ 2
#guard chooseExponent A₃ B₃ 1 == 2
#guard chooseExponent (0 : Sq ℚ 3) (fun _ : Fin 3 => (0 : Sq ℚ 3)) 11 == 11
#guard rationalFilterLog (9/2) == 3
#guard rationalFilterLog (1/8) == 0
end PerturbationExamples

-- An exact two-point predicate is used to exercise the adaptive path
-- through the new recovery algorithm, independently of real feasibility.
namespace SearchTest
def fastResult := Fast.solveWith 2 1 2 2 test
#guard IsProjector 1 fastResult
#guard ∀ i j, |fastResult i j - P i j| ≤ (1:ℚ)/100
end SearchTest

namespace ArithmeticExamples
open FairPCA.BinaryCells
#guard (zadd 8 (-123) 71).val == -52
#guard (zadd 8 255 255).val == 510
#guard (zsub 8 (-15) 8).val == -23
#guard (zmul 8 (-127) 103).val == -13081
#guard (zdiv 16 (-13081) 103).val == -127
#guard (divide 8 8 153 19).val == (8,1)
#guard (divide 8 8 255 255).val == (1,0)
end ArithmeticExamples

namespace ChartExamples
open FairPCA.Small
#guard Fintype.card (SystemIndex 0 0) == 3
#guard Fintype.card (SystemIndex 2 1) == 6
#guard Fintype.card (SystemIndex 3 1) == 34
#guard anyChart (n := 3) (k := 1) (fun I _ => decide (chartVars I = 8)) (fun _ => 0)
#guard !(anyChart (n := 3) (k := 1) (fun I _ => decide (chartVars I = 9)) (fun _ => 0))
end ChartExamples

namespace WordExamples
open FairPCA.Complexity.Problem
#guard (Header.matrix (1 : Sq ℚ 5)).length == 135
#guard (Header.matrix (0 : Sq ℚ 5)).length == 125
#guard (Header.matrix (1 : Sq ℚ 0)).length == 0
#guard (Plan.unpack 4 (Plan.record [false,true] [true,true,false,false])) == [true,true,false,false]
end WordExamples

-- The same formula reads both the pending midpoint and the last lower endpoints.
namespace ReplyExamples
def partialQuery := Reply.thresholds 2 3 2 2 [true,true,false,true]
#guard partialQuery none == 3/2
#guard partialQuery (some (0,0)) == -1
#guard partialQuery (some (0,1)) == 0
#guard partialQuery (some (1,1)) == -2
#guard (Reply.thresholds 1 3 2 2 [true,true,false,true] (some (0,0))) == -1
#guard (Reply.thresholds 1 3 0 0 [] none) == -3
#guard (Machine.Binary.rational (-17/53)) == Complexity.Problem.Header.rational (-17/53)
#guard (Machine.Binary.mat SearchTest.P) == Complexity.Problem.Header.matrix SearchTest.P
end ReplyExamples

namespace SignExamples
open SignQueries
def u : Pattern 1 := fun _ => 1
def v : Pattern 1 := fun _ => 2
def z : Pattern 1 := fun _ => 0
def samples : List (Pattern 1) := [u,v,u]
def data := compute 1 (simulation samples)
#guard (compute 1 (fun _ => 0)).patterns.isEmpty
#guard data.patterns.length == 2
#guard data.patterns.contains u && data.patterns.contains v
#guard !data.patterns.contains z
#guard (globalRows samples).length == 2
def found := decodeGlobal samples (fun i => (rowZ ((globalRows samples).get i) v : ℚ))
#guard found.length == 1 && found.contains v
end SignExamples
