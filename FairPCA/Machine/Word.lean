import Mathlib.Data.List.Basic

/-! Binary words with a self-delimiting list format. -/
namespace FairPCA.Machine.Tape
abbrev W := List Bool

def frame : W → W
  | [] => [false]
  | b :: bs => true :: b :: frame bs

def pair (x y : W) : W := frame x ++ y
def pack (xs : List W) : W := xs.flatMap frame

@[simp] theorem frame_length (x : W) : (frame x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b x ih => simp only [frame, List.length_cons, ih]; omega

@[simp] theorem pair_length (x y : W) :
    (pair x y).length = 2*x.length+1+y.length := by simp [pair]

@[simp] theorem pack_nil : pack [] = [] := rfl

theorem pack_cons (x : W) (xs : List W) : pack (x :: xs) = pair x (pack xs) := rfl
end FairPCA.Machine.Tape
