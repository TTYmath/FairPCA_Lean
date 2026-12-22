import FairPCA.FixedK
import FairPCA.Compress
import FairPCA.MinorSearch

/-! # Explicit spectral reduction for sparse rational data

All parameters are now specified. The reduced question has no unconstrained
eigenbasis. The remaining analytic input is the existence of a second-order
multiplier at an optimizer. The decision procedure is an explicit premise.
-/
namespace FairPCA.Complexity
open Fast Perturb Bisection

/-- A nontrivial rank. The endpoint ranks have unique feasible projectors. -/
structure Problem (k : ℕ) where
  size : Size
  C : Sq ℚ size.n
  B : Fin k → Sq ℚ size.n
  g : Fin (size.s+1) → Sparse k
  hb : InputBounds C B g size.L size.degree
  pos : 0 < size.d
  lt : size.d < size.n

namespace Problem
variable {k : ℕ} (p : Problem k)

def code := objectiveCode p.C p.B (fun j => encodeSparse (p.g j))
noncomputable def objectiveR := objective p.C p.B (fun j => sparsePoly (p.g j))

theorem code_eq : p.code.evalR = p.objectiveR := by
  unfold code objectiveR
  rw [objectiveCode_correct]
  simp only [encodeSparse_correct]

def exponent := chooseExponent p.C p.B (initial k p.size)
def width := window k p.size
def range := spectralRadius p.size.n k p.size.L (multiplier k p.size)
def scale := (2 : ℕ)^multiplier k p.size
def toleranceQ := eta p.size.n p.size.d p.code.radius p.size.t

def branchCount := count p.size.n p.size.d p.code.radius p.size.t
def tree : Plan (Thresholds p.size.n) (Thresholds p.size.n) p.branchCount :=
  decisionTree p.size.n p.size.d p.code.radius p.size.t

def answer (test : Thresholds p.size.n → Bool) :=
  solveWith p.size.n p.size.d p.code.radius p.size.t test

def Analytic : Prop := GradientMultiplier p.C p.B p.g p.size.d p.exponent

def Decision (test : Thresholds p.size.n → Bool) : Prop :=
  Small.Decides (pencilAt p.C p.B p.exponent) (p.scale:ℝ) (p.range:ℝ)
    (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ p.size.d p.objectiveR test

theorem exponent_bounds :
    initial k p.size ≤ p.exponent ∧ p.exponent ≤ maxExponent k p.size := by
  obtain ⟨h₁,h₂,_⟩ := chooseExponent_spec p.C p.B (initial k p.size)
  exact ⟨h₁,h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _)) _)⟩

theorem radius_bound : RatBits (radius k p.size) p.code.radius :=
  (Prices.input_sizes p.hb p.size.t).1

theorem entry_bound :
    entryBits p.size.n p.size.d p.code.radius p.size.t ≤ entry k p.size := by
  have hs (z : ℕ) : z.size ≤ z := le_of_not_gt fun h =>
    (not_le_of_gt Nat.lt_two_pow_self) (Nat.lt_size.mp h)
  have h : radiusBits p.code.radius ≤ radius k p.size := p.radius_bound.1
  unfold entryBits matrixSteps entry
  have := hs p.size.n
  have := hs (factor p.size.n p.size.d)
  omega

theorem count_bound : p.branchCount ≤ calls k p.size := by
  rw [branchCount,count_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ p.entry_bound)
    (Nat.add_le_add_right (Nat.add_le_add_left p.radius_bound.1 _) _)

theorem output_bits (test : Thresholds p.size.n → Bool) (i j : Fin p.size.n) :
    RatBits (out k p.size) (p.answer test i j) := by
  let l := entryBits p.size.n p.size.d p.code.radius p.size.t
  have h := VolumeSearch.recover_bits
    (Y := approximate test p.code.radius (valueSteps p.code.radius p.size.t) l)
    (l := l) (integer_matrix _ _ _ _) p.size.d i j
  have hb : VolumeSearch.outputBits p.size.n p.size.d (l+1) ≤ out k p.size := by
    have he : l ≤ entry k p.size := p.entry_bound
    unfold out VolumeSearch.outputBits VolumeSearch.numeratorBits VolumeSearch.cofactorBits
      VolumeSearch.minorBits VolumeSearch.gramBits
    gcongr
  exact ⟨h.1.trans hb,h.2.trans hb⟩

theorem box :
    (∀ w (μ : ℝ), p.size.n-k-1 ≤
      (pencilAt p.C p.B p.exponent w - μ • (1 : Sq ℝ p.size.n)).rank) ∧
    SpectralBox (pencilAt p.C p.B p.exponent) p.scale p.range ((1/2:ℝ)^p.width) := by
  exact spectral_box_of_dyadic_minor p.C p.B (initial k p.size) p.exponent
    (w := multiplier k p.size) (by simp [scale]) p.hb.lin p.hb.data
    (chooseExponent_minor p.C p.B _ p.hb.lin p.hb.data)

/-- A single certified matrix for all rational inputs and all correct test
implementations. Bounded, executable determinant search is used both for the
perturbation and for the final recovery. -/
theorem correct (ha : p.Analytic) {test : Thresholds p.size.n → Bool} (ht : p.Decision test) :
    OutputSpec p.size.d p.size.t p.objectiveR (p.answer test) := by
  have hn := Nat.zero_lt_of_lt p.lt
  let g := fun j => encodeSparse (p.g j)
  let G := lossAt p.C p.B g p.exponent
  have hm : OptimalMultiplier (pencilAt p.C p.B p.exponent) p.scale G p.size.d := by
    rw [scale,Nat.cast_pow,Nat.cast_ofNat]
    obtain ⟨P,v,hp,ho,hv,hm⟩ := GradientMultiplier.bounded ha p.hb.data
      (fun j => sparse_length _ (p.hb.powers j) (p.hb.distinct j)) p.hb.coeff p.hb.powers
    exact ⟨P,v,hp,ho,fun i => (hv i).trans (exp_mono (Nat.le_add_right _ _)),hm⟩
  obtain ⟨hr,hbox⟩ := p.box
  have hg : 0 < (1/2:ℝ)^p.width := by positivity
  have hrange : (1/2:ℝ)^p.width ≤ (p.range:ℝ)/4 := by
    have hh : (4:ℝ) ≤ p.range := by
      unfold range
      exact_mod_cast spectralRadius_ge_four p.size.n k p.size.L (multiplier k p.size)
    exact (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by linarith)
  obtain ⟨hp,_,hsmall,_⟩ := eta_bounds hn p.size.d p.code.one_le_radius p.size.t
  have hstart : initialExponent p.size.t p.C p.B g ≤ p.exponent :=
    (Prices.input_sizes p.hb p.size.t).2.1.trans (le_trans
      (Nat.add_le_add_right (Nat.add_le_add_left (by decide : 3 ≤ 4) _) _) p.exponent_bounds.1)
  have hloss : ∀ Z, IsProjector p.size.d Z → |G Z - p.code.evalR Z| ≤ (1 / (2:ℝ)^p.size.t)/8 := by
    intro Z hZ
    change |G Z - (objectiveCode p.C p.B g).evalR Z| ≤ _
    rw [objectiveCode_correct]
    exact objective_dyadic_loss_explicit p.size.t p.C p.B g hstart hZ
  have hs := Small.compressed_systems p.pos hm hg hrange hbox hr hp hsmall hloss
  unfold Decision at ht
  rw [← p.code_eq] at ht ⊢
  exact solveWith_correct _ p.lt hs (Small.oracle ht)

end Problem
end FairPCA.Complexity
