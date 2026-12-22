import FairPCA.Relations
import FairPCA.ClearPoly
import FairPCA.PolyColumns

/-! A finite list of polynomial tests, before specializing the variables to
the coordinate projections of a particular chart. -/
noncomputable section
namespace FairPCA.Systems
open Matrix Small Block
local infixr:60 " ⋏ᵦ " => Block.join
variable {σ : Type} {n k a b d s : ℕ}
local notation "P" => MvPolynomial σ ℚ

def clearedDen (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b)
    (A : Sq P n) (R : ℚ) (m h : ℕ) :=
  (filterDenPoly R m h A).det * (X.den A ^ 2 * Y.den A ^ 2)

def clearedNum (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b)
    (A : Sq P n) (R : ℚ) (m h : ℕ) :=
  (X.den A ^ 2 * Y.den A ^ 2) • filterNumPoly R m h A +
   (filterDenPoly R m h A).det •
    (-(Y.den A ^ 2 • (X.num A * (X.num A)ᵀ)) + X.den A ^ 2 • (Y.num A * (Y.num A)ᵀ))

def frame (v : PolyColumns σ n k a) (A : Sq P n) :=
  each (fun i => each fun j : Fin (n+1) => strict 0 (signCoeffPoly (v.gram A i) j.val)) ⋏ᵦ
  each (fun i => each fun j => eqn (((v.num A)ᵀ * v.num A) i j)
    (v.den A ^ 2 * (1 : Sq P a) i j)) ⋏ᵦ
  each (fun i => each fun j => eqn ((A * v.num A) i j) ((v.num A * diagonal v.μ) i j))

theorem holds_frame (φ : P →+* ℝ) (v : PolyColumns σ n k a) (A : Sq P n) :
    Holds φ (frame v A) ↔
      (∀ i, ∀ j : Fin (n+1), 0 < (signPoly ((v.real φ).gram (A.map φ) i)).coeff j.val) ∧
      (∀ i j, (((v.real φ).num (A.map φ))ᵀ * (v.real φ).num (A.map φ)) i j =
        (v.real φ).den (A.map φ) ^ 2 * (1 : Sq ℝ a) i j) ∧
      (∀ i j, (A.map φ * (v.real φ).num (A.map φ)) i j =
        ((v.real φ).num (A.map φ) * diagonal (v.real φ).μ) i j) := by
  simp only [frame,holds_join,holds_each,holds_eqn,holds_strict,map_zero,_root_.map_pow,
    _root_.map_mul,map_entry,Matrix.map_mul,map_t,map_signCoeffPoly,PolyColumns.map_gram,
    PolyColumns.map_num,PolyColumns.map_den,Matrix.diagonal_map (map_zero φ),map_eye]
  rfl

def boxTests (w : Fin k → P) (θ : P) (W R δ : ℚ) (A : Sq P n) :=
  each (fun i => weak (-(lit W)) (w i) ⋏ᵦ weak (w i) (lit W)) ⋏ᵦ
  weak (-(lit (R/2))) θ ⋏ᵦ weak θ (lit (R/2)) ⋏ᵦ
  each (fun i => each fun j => eqn (A j i) (A i j)) ⋏ᵦ
  each (fun j : Fin (n+1) => strict 0 (signCoeffPoly (A^2 - (lit δ : P) ^ 2 • (1 : Sq P n)) j.val)) ⋏ᵦ
  each (fun j : Fin (n+1) => weak 0 (signCoeffPoly ((lit R : P) ^ 2 • (1 : Sq P n) - A^2) j.val))

theorem holds_box (φ : P →+* ℝ) (w : Fin k → P) (θ : P) (W R δ : ℚ) (A : Sq P n) :
    Holds φ (boxTests w θ W R δ A) ↔
      (∀ i, -(W:ℝ) ≤ φ (w i) ∧ φ (w i) ≤ (W:ℝ)) ∧
      -((R:ℝ)/2) ≤ φ θ ∧ φ θ ≤ (R:ℝ)/2 ∧
      (∀ i j, A.map φ j i = A.map φ i j) ∧
      (∀ j : Fin (n+1), 0 < (signPoly ((A.map φ)^2 - (δ:ℝ)^2 • (1 : Sq ℝ n))).coeff j.val) ∧
      (∀ j : Fin (n+1), 0 ≤ (signPoly ((R:ℝ)^2 • (1 : Sq ℝ n) - (A.map φ)^2)).coeff j.val) := by
  simp only [boxTests,holds_join,holds_each,holds_weak,holds_eqn,holds_strict,map_zero,
    _root_.map_neg,map_lit,Rat.cast_div,Rat.cast_ofNat,map_entry,map_signCoeffPoly,
    Matrix.map_sub _ (_root_.map_sub φ),Matrix.map_pow,map_scale,_root_.map_pow,map_eye]

def postTests (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d : ℕ) (q : Bisection.Thresholds n) (D : P) (N : Sq P n) :=
  strict (D * -lit (1/2)) (N.trace - D*(d:P)) ⋏ᵦ
  strict (N.trace - D*(d:P)) (D * lit (1/2)) ⋏ᵦ
  each (fun j => strict 0 (objectivePoly C B (g j) D N (q none))) ⋏ᵦ
  each (fun i => each fun j => strict (D * lit (q (some (i,j)))) (N i j))

theorem holds_post (φ : P →+* ℝ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d : ℕ) (q : Bisection.Thresholds n) (D : P) (N : Sq P n) :
    Holds φ (postTests C B g d q D N) ↔
      φ D * -(1/2) < (N.map φ).trace - φ D * d ∧
      (N.map φ).trace - φ D * d < φ D * (1/2) ∧
      (∀ j, pieceTest C B (g j) (φ D) (N.map φ) (q none:ℝ)) ∧
      ∀ i j, φ D * (q (some (i,j)) : ℝ) < N.map φ i j := by
  simp only [postTests,holds_join,holds_each,holds_strict,_root_.map_mul,_root_.map_neg,
    _root_.map_sub,map_natCast,map_zero,map_trace,map_lit,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat,map_objectivePoly_iff,map_entry]

end FairPCA.Systems
