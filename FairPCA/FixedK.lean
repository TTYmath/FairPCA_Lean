import FairPCA.InputBits
import FairPCA.FastRecovery
import FairPCA.QuantFilter
import FairPCA.VolumeSizes

/-! # A uniform polynomial with the exponent outside the input quantifiers

The record has s+1 pieces. The term 2 ensures that constant factors can
always be absorbed into a power. Numerical degree and precision are used,
as in the statement of the paper. -/
namespace FairPCA.Complexity
open Perturb Fast
structure Size where
  n : ℕ
  s : ℕ
  d : ℕ
  L : ℕ
  degree : ℕ
  t : ℕ
  hd : d ≤ n

def Size.total (x : Size) := x.n + (x.s+1) + x.degree + x.L + x.t + 2
theorem Size.two (x : Size) : 2 ≤ x.total := by unfold Size.total; omega

def Poly (f : Size → ℕ) : Prop := ∃ p : ℕ, ∀ x : Size, f x ≤ x.total^p
namespace Poly
variable {f g : Size → ℕ}

theorem const (b : ℕ) : Poly (fun _ => b) :=
  ⟨b,fun x => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x.two _)⟩

theorem add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun x => ?_⟩
  have h := x.two
  have h₁ := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h₂ := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ h))

theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => by rw [pow_add]; exact Nat.mul_le_mul (ha x) (hb x)⟩

theorem pow (p : ℕ) (hf : Poly f) : Poly (fun x => f x ^ p) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a*p,fun x => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha x) _⟩

theorem mono (hf : Poly f) (h : ∀ x, g x ≤ f x) : Poly g := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun x => (h x).trans (ha x)⟩

theorem n : Poly Size.n := ⟨1, fun x => by simp only [pow_one,Size.total]; omega⟩
theorem d : Poly Size.d := n.mono (fun x => x.hd)
theorem s : Poly Size.s := ⟨1, fun x => by simp only [pow_one,Size.total]; omega⟩
theorem L : Poly Size.L := ⟨1, fun x => by simp only [pow_one,Size.total]; omega⟩
theorem degree : Poly Size.degree := ⟨1, fun x => by simp only [pow_one,Size.total]; omega⟩
theorem t : Poly Size.t := ⟨1, fun x => by simp only [pow_one,Size.total]; omega⟩
theorem total : Poly Size.total := ⟨1,fun _ => (pow_one _).symm.le⟩
end Poly

/-- Explicit parameter bounds, all depending only on dimensions and bit limits. -/
def weight (k : ℕ) (x : Size) := Prices.full x.n k x.s x.L x.degree
def radius (k : ℕ) (x : Size) := 4*weight k x+1
def initial (k : ℕ) (x : Size) := x.t + 4 + weight k x
def maxExponent (k : ℕ) (x : Size) := initial k x + x.n * x.n^(k+1)
def measurement (k : ℕ) (x : Size) := measurementExponent x.n k x.L
def modulus (k : ℕ) (x : Size) :=
  (x.s+1)*Prices.piece k x.degree x.L (measurement k x + 4)
def penalty (k : ℕ) (x : Size) := 2*modulus k x + x.t + 4
def multiplier (k : ℕ) (x : Size) :=
  multiplierExponent x.n k x.L x.degree ((x.degree+1)^k) + (penalty k x + measurement k x + 2)
def spectrum (k : ℕ) (x : Size) := pencilSpectralExponent x.n k x.L (multiplier k x)
def window (k : ℕ) (x : Size) := windowExponent x.n k x.L (multiplier k x) (initial k x)
def scales (k : ℕ) (x : Size) := scaleCap k (spectrum k x) (window k x)
def accuracy (k : ℕ) (x : Size) := accuracyCap x.n x.d x.t (radius k x)
def filterDegree (k : ℕ) (x : Size) := 2 * accuracy k x * (scales k x + 1)
def value (k : ℕ) (x : Size) := x.t + radius k x + 3
def entry (k : ℕ) (x : Size) := x.t + radius k x + 2*x.n + 7 + factor x.n x.d
def calls (k : ℕ) (x : Size) := x.n^2 * entry k x + value k x
def out (k : ℕ) (x : Size) := VolumeSearch.outputBits x.n x.d (entry k x + 1)
def pivots (k : ℕ) (x : Size) := VolumeSearch.testBudget x.n x.d (entry k x+1)
def systems (k : ℕ) (x : Size) := (k+2)^2 * (x.n+1)^((k+1)^2)

local macro "poly_bound" : tactic =>
  `(tactic| repeat' first | exact Poly.n | exact Poly.d | exact Poly.s | exact Poly.L | exact Poly.degree | exact Poly.t | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.pow)

variable (k : ℕ)
theorem weight_poly : Poly (weight k) := by
  unfold weight Prices.full Prices.piece Prices.shift Prices.linear
  poly_bound

theorem radius_poly : Poly (radius k) :=
  ((Poly.const 4).mul (weight_poly k)).add (Poly.const 1)
theorem initial_poly : Poly (initial k) := (Poly.t.add (Poly.const 4)).add (weight_poly k)
theorem maxExponent_poly : Poly (maxExponent k) :=
  (initial_poly k).add (Poly.n.mul (Poly.n.pow (k+1)))

theorem multiplier_poly : Poly (multiplier k) := by
  unfold multiplier multiplierExponent penalty modulus Prices.piece measurement measurementExponent
  poly_bound

theorem spectrum_poly : Poly (spectrum k) := by
  unfold spectrum pencilSpectralExponent pencilEntryExponent
  dsimp only
  have hw := multiplier_poly k
  repeat' first | exact hw | exact Poly.n | exact Poly.L | apply Poly.const | apply Poly.add | apply Poly.mul

theorem window_poly : Poly (window k) := by
  have ha := maxExponent_poly k
  have he := spectrum_poly k
  change Poly (fun x => gapExponent x.n (spectrum k x) (minorBits x.n k x.L (initial k x)))
  unfold gapExponent minorBits massBits testBits pencilBits
  dsimp only
  repeat' first | exact ha | exact he | exact (initial_poly k) | exact Poly.n | exact Poly.L | apply Poly.const | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem scales_poly : Poly (scales k) :=
  (((spectrum_poly k).add (window_poly k)).add (Poly.const 4)).add (Poly.const (k+2))
theorem accuracy_poly : Poly (accuracy k) := by
  unfold accuracy accuracyCap
  have hr := radius_poly k
  repeat' first | exact hr | exact Poly.n | exact Poly.d | exact Poly.t | apply Poly.const | apply Poly.add

theorem filterDegree_poly : Poly (filterDegree k) :=
  ((Poly.const 2).mul (accuracy_poly k)).mul ((scales_poly k).add (Poly.const 1))

theorem value_poly : Poly (value k) := (Poly.t.add (radius_poly k)).add (Poly.const 3)

theorem entry_poly : Poly (entry k) := by
  unfold entry factor
  have hr := radius_poly k
  repeat' first | exact hr | exact Poly.n | exact Poly.d | exact Poly.t | apply Poly.const | apply Poly.add | apply Poly.mul

theorem calls_poly : Poly (calls k) :=
  ((Poly.n.pow 2).mul (entry_poly k)).add (value_poly k)

theorem out_poly : Poly (out k) := by
  unfold out VolumeSearch.outputBits VolumeSearch.numeratorBits VolumeSearch.cofactorBits
    VolumeSearch.minorBits VolumeSearch.gramBits
  have he := entry_poly k
  repeat' first | exact he | exact Poly.n | exact Poly.d | apply Poly.const | apply Poly.add | apply Poly.mul

theorem pivots_poly : Poly (pivots k) := by
  unfold pivots VolumeSearch.testBudget VolumeSearch.rounds VolumeSearch.minorBits
  have he := entry_poly k
  repeat' first | exact he | exact Poly.n | exact Poly.d | apply Poly.const | apply Poly.add | apply Poly.mul

theorem systems_poly : Poly (systems k) :=
  (Poly.const _).mul ((Poly.n.add (Poly.const 1)).pow ((k+1)^2))

end FairPCA.Complexity
