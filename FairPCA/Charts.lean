import FairPCA.ScalarTests
import FairPCA.Cost

/-!
# Exact splitting of the parameter space into charts

An increasing embedding is specified by its image. The two ordered lists
of these images form the coordinate choices counted in `SystemIndex`.
For each discrete index, the remaining data are a single finite real tuple.
-/
namespace FairPCA.Small
open Finset Bisection
variable {n k a b d s : ℕ} {W R δ η : ℝ} {M : (Fin k → ℝ) → Sq ℝ n}

/-- Encode a sorted injection by the set it enumerates, with inverse given by sorting. -/
def imageEquiv (q n : ℕ) :
    (Fin q ↪o Fin n) ≃ ↥((univ : Finset (Fin n)).powersetCard q) where
  toFun f := ⟨univ.map f.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by simp⟩⟩
  invFun t := t.val.orderEmbOfFin (mem_powersetCard.mp t.property).2
  left_inv f := by
    symm
    apply orderEmbOfFin_unique'
    intro i
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  right_inv t := Subtype.ext (map_orderEmbOfFin_univ _ _)

abbrev ChartPair (n k a b : ℕ) :=
  (Fin a → (Fin (min n (k+1)) ↪o Fin n)) × (Fin b → (Fin (min n (k+1)) ↪o Fin n))

def chartPairEquiv (n k a b : ℕ) : ChartPair n k a b ≃ CoordinateChoices n k a b :=
  (Fin.appendEquiv a b).trans
    (Equiv.arrowCongr (Equiv.refl _) (imageEquiv (min n (k+1)) n))

abbrev Discrete (n k : ℕ) :=
  Σ p : ↥(correctionPairs k), ChartPair n k p.val.1 p.val.2

def indexEquiv (n k : ℕ) : Discrete n k ≃ SystemIndex n k :=
  Equiv.sigmaCongrRight fun p => chartPairEquiv n k p.val.1 p.val.2

theorem discrete_card (n k : ℕ) :
    Fintype.card (Discrete n k) =
      ∑ p ∈ correctionPairs k, (n.choose (min n (k+1)))^(p.1+p.2) :=
  (Fintype.card_congr (indexEquiv n k)).trans (systemIndex_card n k)

theorem discrete_card_le {N : ℕ} (k : ℕ) (hn : n+1 ≤ N) :
    Fintype.card (Discrete n k) ≤ (k+2)^2 * N^((k+1)^2) := by
  rw [Fintype.card_congr (indexEquiv n k)]
  exact systemIndex_card_le k hn

def chartVars (I : SystemIndex n k) : ℕ :=
  k+1 + (I.1.val.1 + I.1.val.2) * (min n (k+1) + 1)

theorem chartVars_le (I : SystemIndex n k) : chartVars I ≤ (k+1)*(k+3) :=
  variable_count_le n (mem_correctionPairs.mp I.1.property)

private abbrev Payload (n k a b : ℕ) :=
  ((Fin k → ℝ) × ℝ) × ((Fin a → ℝ × (Fin (min n (k+1)) → ℝ)) ×
    (Fin b → ℝ × (Fin (min n (k+1)) → ℝ)))

private def unpack (n k : ℕ) : Params n k ≃
    Σ c : Discrete n k, Payload n k c.1.val.1 c.1.val.2 where
  toFun p := ⟨⟨⟨(p.a, p.b), mem_correctionPairs.mpr p.few⟩, p.drop.chart, p.take.chart⟩,
    (p.w, p.θ), (fun i => (p.drop.μ i, p.drop.z i)), (fun i => (p.take.μ i, p.take.z i))⟩
  invFun r := ⟨r.2.1.1, r.2.1.2, r.1.1.val.1, r.1.1.val.2, mem_correctionPairs.mp r.1.1.property,
    ⟨fun i => (r.2.2.1 i).1, r.1.2.1, fun i => (r.2.2.1 i).2⟩,
    ⟨fun i => (r.2.2.2 i).1, r.1.2.2, fun i => (r.2.2.2 i).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def payloadEquiv (n k a b : ℕ) : Payload n k a b ≃
    (Fin (k+1 + (a+b) * (min n (k+1) + 1)) → ℝ) := by
  let q := min n (k+1)
  let head : ((Fin k → ℝ) × ℝ) ≃ (Fin (k+1) → ℝ) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique (Fin 1) ℝ).symm).trans
      (Fin.appendEquiv k 1)
  let row : (ℝ × (Fin q → ℝ)) ≃ (Fin (q+1) → ℝ) :=
    Fin.consEquiv (fun _ : Fin (q+1) => ℝ)
  let rows := (Fin.appendEquiv (α := ℝ × (Fin q → ℝ)) a b).trans
    ((Equiv.arrowCongr (Equiv.refl _) row).trans
      ((Equiv.curry (Fin (a+b)) (Fin (q+1)) ℝ).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))))
  exact (Equiv.prodCongr head rows).trans (Fin.appendEquiv _ _)

/-- A bijection, including zero columns and the case q = n. -/
def paramsEquiv (n k : ℕ) : Params n k ≃
    Σ I : SystemIndex n k, (Fin (chartVars I) → ℝ) :=
  (unpack n k).trans (Equiv.sigmaCongr (indexEquiv n k)
    (fun c => payloadEquiv n k c.1.val.1 c.1.val.2))

def chartParams (I : SystemIndex n k) (x : Fin (chartVars I) → ℝ) : Params n k :=
  (paramsEquiv n k).symm ⟨I, x⟩

theorem exists_iff_charts (F : Params n k → Prop) :
    (∃ p, F p) ↔ ∃ I : SystemIndex n k, ∃ x : Fin (chartVars I) → ℝ,
      F (chartParams I x) := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨(paramsEquiv n k p).1, (paramsEquiv n k p).2,
      by simpa only [chartParams, Sigma.eta, Equiv.symm_apply_apply] using h⟩
  · rintro ⟨I,x,h⟩
    exact ⟨chartParams I x,h⟩

/-- Read only the discrete fields of a parameter record. -/
def Params.index (p : Params n k) : SystemIndex n k :=
  ⟨⟨(p.a,p.b), mem_correctionPairs.mpr p.few⟩,
    chartPairEquiv n k p.a p.b (p.drop.chart,p.take.chart)⟩

theorem Params.index_eq (p : Params n k) : p.index = (paramsEquiv n k p).1 := rfl

@[simp] theorem chartParams_index (I : SystemIndex n k) (x : Fin (chartVars I) → ℝ) :
    (chartParams I x).index = I := by
  rw [Params.index_eq, chartParams, Equiv.apply_symm_apply]

theorem index_surjective (n k : ℕ) :
    Function.Surjective (Params.index : Params n k → SystemIndex n k) :=
  fun I => ⟨chartParams I 0, chartParams_index I 0⟩

theorem chartParams_injective (I : SystemIndex n k) : Function.Injective (chartParams I) := by
  intro x y h
  exact Sigma.mk.inj_iff.mp ((paramsEquiv n k).symm.injective h) |>.2 |> eq_of_heq

noncomputable section

/-- The scalar tests in one fixed chart. There are no existential discrete
choices left inside this predicate. -/
def ChartQuery (M : (Fin k → ℝ) → Sq ℝ n) (W R δ η : ℝ) (d : ℕ)
    (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    (q : Thresholds n) (I : SystemIndex n k) (x : Fin (chartVars I) → ℝ) : Prop :=
  let p := chartParams I x
  ScalarValid M W R δ η d p ∧
    (∀ j, (q none : ℝ) < (toReal C * p.approx M R δ η).trace +
      MvPolynomial.eval₂ (Rat.castHom ℝ) (measurements B (p.approx M R δ η)) (g j)) ∧
    ∀ i j, (q (some (i,j)) : ℝ) < p.approx M R δ η i j

variable {C : Sq ℚ n} {B : Fin k → Sq ℚ n} {g : Fin (s+1) → MvPolynomial (Fin k) ℚ}
    {test : Thresholds n → Bool}

theorem scalarDecides_iff_charts :
    ScalarDecides M W R δ η d C B g test ↔
      ∀ q, test q = true ↔ ∃ I : SystemIndex n k, ∃ x : Fin (chartVars I) → ℝ,
        ChartQuery M W R δ η d C B g q I x := by
  unfold ScalarDecides
  apply forall_congr'
  intro q
  exact iff_congr Iff.rfl (exists_iff_charts _)

theorem decides_iff_charts :
    Decides M W R δ η d (objective C B g) test ↔
      ∀ q, test q = true ↔ ∃ I : SystemIndex n k, ∃ x : Fin (chartVars I) → ℝ,
        ChartQuery M W R δ η d C B g q I x :=
  decides_iff_scalar.trans scalarDecides_iff_charts

end

/-- Boolean disjunction of a finite family of chart tests. -/
def anyChart (tests : SystemIndex n k → Thresholds n → Bool) (q : Thresholds n) : Bool :=
  decide (∃ I, tests I q = true)

theorem anyChart_decides {C : Sq ℚ n} {B : Fin k → Sq ℚ n}
    {g : Fin (s+1) → MvPolynomial (Fin k) ℚ}
    {tests : SystemIndex n k → Thresholds n → Bool}
    (h : ∀ I q, tests I q = true ↔ ∃ x : Fin (chartVars I) → ℝ,
      ChartQuery M W R δ η d C B g q I x) :
    Decides M W R δ η d (objective C B g) (anyChart tests) := by
  apply decides_iff_charts.mpr
  intro q
  simp only [anyChart, decide_eq_true_eq, h]

end FairPCA.Small
