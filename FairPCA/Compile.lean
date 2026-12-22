import FairPCA.PolyTests
import FairPCA.Resources
import FairPCA.ChartData

/-! # Compiling each chart to rational polynomial sign tests

No unknown matrix entries remain as variables. All matrices below are
over a polynomial ring in the chart coordinates. This file proves the
semantics of the list. It does not assume that a real decision procedure
is available. -/
noncomputable section
namespace FairPCA.Systems
open Matrix Small Block Bisection Perturb Complexity
local infixr:60 " ⋏ᵦ " => Block.join
variable {σ : Type} {n k a b s : ℕ}
local notation "P" => MvPolynomial σ ℚ

def build (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d e : ℕ) (q : Thresholds n) (W R δ : ℚ) (m h : ℕ)
    (w : Fin k → P) (θ : P) (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b) :=
  let A := pencilPoly C B e w θ
  boxTests w θ W R δ A ⋏ᵦ frame X A ⋏ᵦ frame Y A ⋏ᵦ
    each (fun i => strict 0 (X.μ i)) ⋏ᵦ each (fun i => strict (Y.μ i) 0) ⋏ᵦ
    postTests C B g d q (clearedDen X Y A R m h) (clearedNum X Y A R m h)

theorem build_count (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d e : ℕ) (q : Thresholds n) (W R δ : ℚ) (m h : ℕ)
    (w : Fin k → P) (θ : P) (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b) :
    (build C B g d e q W R δ m h w θ X Y).atoms.length = scalarCount n k s a b := by
  rw [Block.count,scalarCount]
  ring

def passed (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d e : ℕ) (q : Thresholds n) (W R δ η : ℝ) (p : Params n k) : Prop :=
  let M := pencilAt C B e
  ClearedValid M W R δ η d p ∧
    (∀ j, pieceTest C B (g j) (p.commonDen M R δ η) (p.numerator M R δ η) (q none : ℝ)) ∧
    ∀ i j, p.commonDen M R δ η * (q (some (i,j)) : ℝ) < p.numerator M R δ η i j

set_option maxHeartbeats 900000 in
theorem holds_build (φ : P →+* ℝ)
    (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (d e : ℕ) (q : Thresholds n) (W R δ : ℚ) (η : ℝ) (m h : ℕ)
    (hm : m = filterLog ((R:ℝ)/δ)) (hh : h = filterLog (1/η))
    (w : Fin k → P) (θ : P) (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b)
    (hf : a+b ≤ k+1) :
    Holds φ (build C B g d e q W R δ m h w θ X Y) ↔
      passed C B g d e q W R δ η
        ⟨fun i => φ (w i),φ θ,a,b,hf,X.real φ,Y.real φ⟩ := by
  let p : Params n k := ⟨fun i => φ (w i),φ θ,a,b,hf,X.real φ,Y.real φ⟩
  let M := pencilAt C B e
  let A := pencilPoly C B e w θ
  have hA : A.map φ = p.shifted M := map_pencilPoly φ C B e w θ
  have hd : φ (clearedDen X Y A R m h) = p.commonDen M R δ η := by
    simp only [clearedDen,_root_.map_mul,_root_.map_pow,map_det,map_filterDenPoly,
      PolyColumns.map_den,hA,hm,hh]
    rfl
  have hn : (clearedNum X Y A R m h).map φ = p.numerator M R δ η := by
    simp only [clearedNum,Matrix.map_add _ (_root_.map_add φ),
      Matrix.map_neg _ (_root_.map_neg φ),map_scale,Matrix.map_mul,
      map_t,_root_.map_mul,_root_.map_pow,map_det,map_filterDenPoly,
      map_filterNumPoly,PolyColumns.map_den,PolyColumns.map_num,hA,hm,hh]
    rfl
  unfold A at hd hn hA
  simp only [build,holds_join,holds_box,holds_frame,holds_each,holds_strict,map_zero,
    holds_post,hd,hn,hA]
  constructor
  · rintro ⟨⟨hw,hl,hu,hs,hg,hr⟩,⟨hx,hox,hex⟩,⟨hy,hoy,hey⟩,hp,hneg,ht,ht',hf',hq⟩
    exact ⟨⟨hw,⟨hl,hu⟩,hs,hg,hr,hx,hy,hox,hoy,hp,hneg,hex,hey,ht,ht'⟩,hf',hq⟩
  · rintro ⟨v,hf',hq⟩
    exact ⟨⟨v.box,v.cut.1,v.cut.2,v.symm,v.gap,v.upper⟩,
      ⟨v.chartsX,v.orthX,v.eigX⟩,⟨v.chartsY,v.orthY,v.eigY⟩,
      v.pos,v.neg,v.trace.1,v.trace.2,hf',hq⟩

open ChartData

def leftColumns (I : SystemIndex n k) : PolyColumns (Fin (chartVars I)) n k I.1.val.1 :=
  ⟨dropμ I,dropChart I,dropZ I⟩

def rightColumns (I : SystemIndex n k) : PolyColumns (Fin (chartVars I)) n k I.1.val.2 :=
  ⟨takeμ I,takeChart I,takeZ I⟩

end FairPCA.Systems

namespace FairPCA.Complexity.Problem
open Systems Small ChartData Perturb Bisection
variable {k : ℕ} (p : Problem k)

def restrictions (q : Thresholds p.size.n) (I : SystemIndex p.size.n k) :=
  build p.C p.B (fun j => sparsePoly (p.g j)) p.size.d p.exponent q
    p.scale p.range (cutoffRat k p.width) p.scaleIndex p.accuracyIndex
    (w I) (θ I) (leftColumns I) (rightColumns I)

theorem eval_restrictions (q : Thresholds p.size.n) (I : SystemIndex p.size.n k)
    (x : Fin (chartVars I) → ℝ) :
    Block.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) (p.restrictions q I) ↔
    passed p.C p.B (fun j => sparsePoly (p.g j)) p.size.d p.exponent q
      p.scale p.range (cutoffRadius ((1/2:ℝ)^p.width) k) p.toleranceQ (chartParams I x) := by
  have hm : p.scaleIndex = filterLog (((p.range:ℚ):ℝ)/(cutoffRat k p.width:ℝ)) := by
    rw [Rat.cast_natCast,cutoffRat_cast]
    exact p.indices.1
  rw [chartParams_eq,restrictions,holds_build _ _ _ _ _ _ _ _ _ _ _ _ _ hm p.indices.2 _ _ _ _
    (mem_correctionPairs.mp I.1.property),Rat.cast_natCast,Rat.cast_natCast,cutoffRat_cast]
  rfl

/-- The abstract test is exactly a disjunction of finite rational systems. -/
theorem decision_iff_systems {test : Thresholds p.size.n → Bool} :
    p.Decision test ↔ ∀ q, test q = true ↔
      ∃ I : SystemIndex p.size.n k, (p.restrictions q I).sat := by
  have hr : 0 < (p.range:ℝ) := by
    have : 4 ≤ p.range := spectralRadius_ge_four _ _ _ _
    exact_mod_cast (by omega : 0 < p.range)
  rw [Decision,objectiveR,decides_iff_cleared hr,ClearedDecides]
  apply forall_congr'
  intro q
  apply iff_congr Iff.rfl
  simp only [Block.sat,eval_restrictions]
  exact exists_iff_charts _

theorem correct_of_systems (hs : p.Symmetric)
    {test : Thresholds p.size.n → Bool}
    (ht : ∀ q, test q = true ↔ ∃ I : SystemIndex p.size.n k, (p.restrictions q I).sat) :
    OutputSpec p.size.d p.size.t p.objectiveR (p.answer test) :=
  p.correct_of_decision hs (p.decision_iff_systems.mpr ht)

theorem restrictions_count (q : Thresholds p.size.n) (I : SystemIndex p.size.n k) :
    (p.restrictions q I).atoms.length = scalarCount p.size.n k p.size.s I.1.val.1 I.1.val.2 :=
  build_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end FairPCA.Complexity.Problem
