import FairPCA.FastRecovery
import FairPCA.Coordinates

/-! # Search in a fixed number of real coordinates

There is one discrete chart and q real coordinates per eigenvector.
The corrected projector is used in the proof only. A query uses the rational
filter and the compressed columns. No unknown n-by-n eigenbasis occurs in it.
-/
noncomputable section
namespace FairPCA.Small
open Matrix Bisection
variable {n k a b d t : ℕ} {W R δ η : ℝ} {M : (Fin k → ℝ) → Sq ℝ n}

structure Columns (n k a : ℕ) where
  μ : Fin a → ℝ
  chart : Fin a → (Fin (min n (k+1)) ↪o Fin n)
  z : Fin a → Fin (min n (k+1)) → ℝ

def Columns.gram (v : Columns n k a) (A : Sq ℝ n) (i : Fin a) :=
  correctionMatrix (A - v.μ i • (1 : Sq ℝ n)) (coordinateColumns (v.chart i))

def Columns.matrix (v : Columns n k a) (A : Sq ℝ n) : Matrix (Fin n) (Fin a) ℝ :=
  Matrix.of fun i j => ((v.gram A j)⁻¹ *ᵥ (coordinateColumns (v.chart j) *ᵥ v.z j)) i

structure Params (n k : ℕ) where
  w : Fin k → ℝ
  θ : ℝ
  a : ℕ
  b : ℕ
  few : a+b ≤ k+1
  drop : Columns n k a
  take : Columns n k b

theorem real_variables (p : Params n k) :
    k + 1 + (p.a + p.b) * (min n (k + 1) + 1) ≤ (k+1)*(k+3) :=
  variable_count_le _ p.few

namespace Params

def shifted (p : Params n k) (M : (Fin k → ℝ) → Sq ℝ n) :=
  M p.w - p.θ • (1 : Sq ℝ n)

def edit (p : Params n k) (A : Sq ℝ n) :=
  -(p.drop.matrix A * (p.drop.matrix A).transpose) +
    p.take.matrix A * (p.take.matrix A).transpose

def approx (p : Params n k) (M : (Fin k → ℝ) → Sq ℝ n) (R δ η : ℝ) :=
  filterMatrix R (filterLog (R/δ)) (filterLog (1/η)) (p.shifted M) + p.edit (p.shifted M)

end Params

structure Valid (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ) (p : Params n k) : Prop where
  box : ∀ i, |p.w i| ≤ W
  cut : |p.θ| ≤ R/2
  symm : (p.shifted M).IsHermitian
  gap : ((p.shifted M)^2 - δ^2 • (1 : Sq ℝ n)).PosDef
  upper : operatorNorm (p.shifted M) ≤ R
  chartsX : ∀ i, (p.drop.gram (p.shifted M) i).PosDef
  chartsY : ∀ i, (p.take.gram (p.shifted M) i).PosDef
  orthX : (p.drop.matrix (p.shifted M)).transpose * p.drop.matrix (p.shifted M) = 1
  orthY : (p.take.matrix (p.shifted M)).transpose * p.take.matrix (p.shifted M) = 1
  pos : ∀ i, 0 < p.drop.μ i
  neg : ∀ i, p.take.μ i < 0
  eigX : p.shifted M * p.drop.matrix (p.shifted M) =
    p.drop.matrix (p.shifted M) * diagonal p.drop.μ
  eigY : p.shifted M * p.take.matrix (p.shifted M) =
    p.take.matrix (p.shifted M) * diagonal p.take.μ
  trace : |(p.approx M R δ η).trace - (d:ℝ)| < 1/2

abbrev Point (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ) :=
  {p : Params n k // Valid M W R δ η d p}

def exactP (x : Point M W R δ η d) :=
  positiveProjector x.property.symm + x.val.edit (x.val.shifted M)
def approxP (x : Point M W R δ η d) := x.val.approx M R δ η

theorem sound (x : Point M W R δ η d) (hR : 0 < R) (hδ : 0 < δ)
    (hη : 0 < η) (hs : n*η < (1:ℝ)/2) :
    IsProjector d (exactP x) ∧ operatorNorm (approxP x - exactP x) ≤ η := by
  have h := x.property
  have hp := corrected_positiveProjector h.symm _ _ h.orthX h.orthY _ _ h.pos h.neg h.eigX h.eigY
  dsimp only at hp
  have hproj : (exactP x).transpose = exactP x ∧ exactP x * exactP x = exactP x := by
    simpa only [exactP,Params.edit,sub_eq_add_neg,add_assoc] using hp
  have hf := corrected_filter_rank h.symm hR hδ hη h.gap h.upper (by simpa using hs)
    (x.val.edit (x.val.shifted M)) d hproj.2
  have hr : (exactP x).rank = d := hf.2.2.mp h.trace
  exact ⟨⟨hproj.1,hproj.2,by rw [idempotent_trace_eq_rank hproj.2,hr]⟩,hf.1⟩

/-- The only real variables of the question are in Params. Each tuple also
contains the discrete choice of two correction counts and coordinate charts. -/
def Decides (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (f : Sq ℝ n → ℝ) (test : Thresholds n → Bool) : Prop :=
  ∀ q, test q = true ↔ ∃ p : Params n k, Valid M W R δ η d p ∧
    (q none : ℝ) < f (p.approx M R δ η) ∧
    ∀ i j, (q (some (i,j)) : ℝ) < p.approx M R δ η i j

theorem oracle {f : Sq ℝ n → ℝ} {test : Thresholds n → Bool}
    (ht : Decides M W R δ η d f test) :
    oracleSpec (values (approxP (M := M) (W := W) (R := R) (δ := δ) (η := η) (d := d)) f)
      test := by
  intro q
  rw [ht]
  constructor
  · rintro ⟨p,hp,h,qv⟩
    refine ⟨⟨p,hp⟩,?_⟩
    rintro (_|⟨i,j⟩)
    · exact h
    · exact qv i j
  · rintro ⟨x,h⟩
    exact ⟨x.val,x.property,h none,fun i j => h (some (i,j))⟩

end FairPCA.Small
