import FairPCA.ClearTests
import FairPCA.Main

/-! Finite conjunctions of sign tests on rational polynomials. The type
records the exact number of atoms. An atom has just one polynomial. -/
noncomputable section
namespace FairPCA.Systems
open Matrix Perturb
variable {σ : Type} {n k m l : ℕ}
local notation "P" => MvPolynomial σ ℚ

inductive Relation where
  | eq | pos | nonneg
  deriving DecidableEq

def Relation.holds : Relation → ℝ → Prop
  | .eq, r => r = 0
  | .pos, r => 0 < r
  | .nonneg, r => 0 ≤ r

structure Block (σ : Type) (m : ℕ) where
  atoms : List (Relation × MvPolynomial σ ℚ)
  count : atoms.length = m

namespace Block

def Holds (φ : P →+* ℝ) (B : Block σ m) : Prop :=
  ∀ r ∈ B.atoms, r.1.holds (φ r.2)

def sat (B : Block σ m) : Prop :=
  ∃ x : σ → ℝ, Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) B

def join (u : Block σ m) (v : Block σ l) : Block σ (m+l) :=
  ⟨u.atoms ++ v.atoms, by simp [u.count,v.count]⟩

theorem holds_join (φ : P →+* ℝ) (u : Block σ m) (v : Block σ l) :
    Holds φ (join u v) ↔ Holds φ u ∧ Holds φ v := by
  simp only [Holds,join,List.forall_mem_append]

def each (f : Fin n → Block σ m) : Block σ (n*m) :=
  ⟨(List.finRange n).flatMap (fun i => (f i).atoms), by
    simp [List.length_flatMap,Block.count,List.map_const']⟩

theorem holds_each (φ : P →+* ℝ) (f : Fin n → Block σ m) :
    Holds φ (each f) ↔ ∀ i, Holds φ (f i) := by
  simp only [Holds,each,List.mem_flatMap,List.mem_finRange,true_and]
  constructor
  · exact fun h i r hr => h r ⟨i,hr⟩
  · rintro h r ⟨i,hi⟩
    exact h i r hi

def eqn (x y : P) : Block σ 1 := ⟨[(.eq,x-y)],rfl⟩
def strict (x y : P) : Block σ 1 := ⟨[(.pos,y-x)],rfl⟩
def weak (x y : P) : Block σ 1 := ⟨[(.nonneg,y-x)],rfl⟩

theorem holds_eqn (φ : P →+* ℝ) (x y : P) :
    Holds φ (eqn x y) ↔ φ x = φ y := by simp [Holds,eqn,Relation.holds,sub_eq_zero]
theorem holds_strict (φ : P →+* ℝ) (x y : P) :
    Holds φ (strict x y) ↔ φ x < φ y := by simp [Holds,strict,Relation.holds,sub_pos]
theorem holds_weak (φ : P →+* ℝ) (x y : P) :
    Holds φ (weak x y) ↔ φ x ≤ φ y := by simp [Holds,weak,Relation.holds,sub_nonneg]
end Block

def lit (q : ℚ) : MvPolynomial σ ℚ := MvPolynomial.C q

theorem map_lit (φ : P →+* ℝ) (q : ℚ) : φ (lit q) = (q:ℝ) :=
  φ.map_rat_algebraMap q

def rationalMatrix (A : Sq ℚ n) : Sq P n := A.map lit

theorem map_rationalMatrix (φ : P →+* ℝ) (A : Sq ℚ n) :
    (rationalMatrix A).map φ = toReal A := by
  ext i j
  exact map_lit φ _

theorem map_entry (φ : P →+* ℝ) (A : Matrix (Fin n) (Fin m) P) (i j) :
    φ (A i j) = (A.map φ) i j := rfl
theorem map_trace (φ : P →+* ℝ) (A : Sq P n) :
    φ A.trace = (A.map φ).trace := by simp [Matrix.trace]
theorem map_t (φ : P →+* ℝ) (A : Matrix (Fin n) (Fin m) P) :
    Aᵀ.map φ = (A.map φ)ᵀ := rfl
theorem map_scale (φ : P →+* ℝ) (u : P) (A : Sq P n) :
    (u • A).map φ = φ u • A.map φ := Matrix.map_smulₛₗ _ φ _ (_root_.map_mul φ u) _
theorem map_det (φ : P →+* ℝ) (A : Sq P n) :
    φ A.det = (A.map φ).det := φ.map_det A
theorem map_matSum (φ : P →+* ℝ) (A : Fin k → Sq P n) :
    (∑ i, A i).map φ = ∑ i, (A i).map φ := by
  ext i j
  simp [Matrix.sum_apply]
theorem map_eye (φ : P →+* ℝ) :
    (1 : Sq P n).map φ = 1 := Matrix.map_one _ (map_zero φ) (map_one φ)

def nodal (σ : Type) (n : ℕ) : Sq (MvPolynomial σ ℚ) n :=
  diagonal fun i => (i.val : MvPolynomial σ ℚ) + 1

theorem map_nodal (φ : P →+* ℝ) : (nodal σ n).map φ = D n := by
  rw [nodal,Matrix.diagonal_map (map_zero φ)]
  simp [D,node]

def pencilPoly (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a : ℕ) (w : Fin k → P) (θ : P) :=
  let u : P := lit ((1/2 : ℚ)^a)
  rationalMatrix C + u • nodal σ n +
    (∑ i, w i • (rationalMatrix (B i) + u • nodal σ n ^ (i.val+2))) - θ • (1 : Sq P n)

theorem map_pencilPoly (φ : P →+* ℝ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a : ℕ)
    (w : Fin k → P) (θ : P) :
    (pencilPoly C B a w θ).map φ =
    pencilAt C B a (fun i => φ (w i)) - φ θ • (1 : Sq ℝ n) := by
  simp only [pencilPoly,Matrix.map_sub _ (map_sub φ),Matrix.map_add _ (map_add φ),
    map_scale,map_nodal,map_matSum,map_rationalMatrix,map_eye,Matrix.map_pow,map_lit,
    Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,pencilAt,perturbed]

end FairPCA.Systems
