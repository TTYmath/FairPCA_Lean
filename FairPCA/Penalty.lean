import FairPCA.PenaltyBounds
import FairPCA.Quadratic

/-! # Eliminating the nonsmooth multiplier premise

Fix the measurements z of a maximizer of the perturbed objective, solely
for this proof of existence. At a global maximizer of the quadratic penalty,
the smooth second-order conditions apply. This new point need not maximize
the original objective. The loss is absorbed by one extra bit of precision.
-/
noncomputable section
namespace FairPCA.Complexity.Problem
open Perturb Matrix
variable {k : ℕ} (p : Problem k)

def Symmetric : Prop := p.C.IsSymm ∧ ∀ i, (p.B i).IsSymm

def stepSize := (1/2 : ℝ)^p.exponent
def linear := toReal p.C + p.stepSize • D p.size.n
def data (i : Fin k) := toReal (p.B i) + p.stepSize • D p.size.n ^ (i.val+2)
def ys := perturbedMeasurements p.B p.stepSize
def target := lossAt p.C p.B p.polys p.exponent
def strength := (2:ℝ)^penalty k p.size

theorem target_eq (P : Sq ℝ p.size.n) :
    p.target P = (p.linear * P).trace + lower p.polys (p.ys P) := rfl

theorem target_close (P : Sq ℝ p.size.n) (hP : IsProjector p.size.d P) :
    |p.target P - p.code.evalR P| ≤ (1/(2:ℝ)^p.size.t)/16 := by
  have hstart : initialExponent (p.size.t+1) p.C p.B p.polys ≤ p.exponent := by
    have he := (Prices.input_sizes p.hb (p.size.t+1)).2.1
    apply he.trans
    exact p.exponent_bounds.1
  have h := objective_dyadic_loss_explicit (p.size.t+1) p.C p.B p.polys hstart hP
  change |p.target P - (objectiveCode p.C p.B p.polys).evalR P| ≤ _
  rw [objectiveCode_correct]
  exact h.trans (le_of_eq (by rw [pow_succ]; ring))

theorem measurements_le (P : Sq ℝ p.size.n) (hP : IsProjector p.size.d P) :
    ∀ i, |p.ys P i| ≤ (2:ℝ)^measurement k p.size := by
  have hu : |p.stepSize| ≤ 1 := by
    unfold stepSize
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  exact perturbedMeasurements_bound (fun j i l => (p.hb.data j i l).abs_cast_le) hu hP

theorem symmetric_data (hs : p.Symmetric) :
    p.linear.IsSymm ∧ ∀ i, (p.data i).IsSymm := by
  have hD : (D p.size.n).IsSymm := Matrix.isSymm_diagonal _
  have hr {Z : Sq ℚ p.size.n} (hZ : Z.IsSymm) : (toReal Z).IsSymm := by
    change Z.transpose.map (Rat.castHom ℝ) = _
    rw [show Z.transpose = Z from hZ]
    rfl
  exact ⟨(hr hs.1).add (hD.smul _),fun i => (hr (hs.2 i)).add ((hD.pow _).smul _)⟩

theorem weight_limit {P Z : Sq ℝ p.size.n} (hp : IsProjector p.size.d P)
    (hz : IsProjector p.size.d Z) (i : Fin k) :
    |quadraticWeights p.data (p.ys Z) p.strength P i| ≤ (p.scale:ℝ) := by
  change |-2 * p.strength * (p.ys P i - p.ys Z i)| ≤ _
  have hh : |p.ys P i - p.ys Z i| ≤ (2:ℝ)^measurement k p.size +
      (2:ℝ)^measurement k p.size :=
    (abs_sub _ _).trans (add_le_add (p.measurements_le P hp i) (p.measurements_le Z hz i))
  rw [scale,Nat.cast_pow,Nat.cast_ofNat,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
    strength,abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  calc
    _ = (2:ℝ)^(penalty k p.size + measurement k p.size + 2) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := exp_mono (Nat.le_add_left _ _)

/-- Comparison with the center and the quadratic penalty inequality. -/
theorem close_max {P Z : Sq ℝ p.size.n} (hp : IsProjector p.size.d P)
    (hz : IsProjector p.size.d Z)
    (hmax : quadraticScore p.linear p.data (p.ys Z) p.strength Z ≤
      quadraticScore p.linear p.data (p.ys Z) p.strength P) :
    p.target Z - p.target P ≤ (1/(2:ℝ)^p.size.t)/16 := by
  change (p.linear * Z).trace - p.strength * distanceSq (p.ys Z) (p.ys Z) ≤
    (p.linear * P).trace - p.strength * distanceSq (p.ys P) (p.ys Z) at hmax
  have h0 : distanceSq (p.ys Z) (p.ys Z) = 0 := by simp [distanceSq]
  rw [h0,mul_zero,sub_zero] at hmax
  have h := p.lower_gap (p.ys P) (p.ys Z) (p.measurements_le P hp) (p.measurements_le Z hz)
  unfold strength at hmax
  rw [target_eq,target_eq]
  linarith only [h,hmax]

private theorem targetContinuous {n s : ℕ} (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) (a : ℕ) : Continuous (lossAt C B g a) := by
  have hh : Continuous (fun X : Sq ℝ n => ((1/2:ℝ)^a,X)) :=
    continuous_const.prodMk continuous_id
  have h := (continuous_perturbedObjective C B (fun j => (g j).poly)).comp hh
  simp only [Function.comp_def] at h
  unfold lossAt
  exact h

set_option maxHeartbeats 600000 in
/-- Clipping at the attained value expresses the near-optimal point in the
same interface as an exact maximizer. No clipping is used in the algorithm. -/
theorem penalty_witness (hs : p.Symmetric) :
    ∃ f, OptimalMultiplier (pencilAt p.C p.B p.exponent) p.scale f p.size.d ∧
      ∀ Z, IsProjector p.size.d Z → |f Z - p.code.evalR Z| ≤ (1/(2:ℝ)^p.size.t)/8 := by
  have hc : Continuous p.target := targetContinuous p.C p.B p.polys p.exponent
  obtain ⟨Z,hZ,hopt⟩ := attained p.size.hd hc
  let F := quadraticScore p.linear p.data (p.ys Z) p.strength
  have hF : Continuous F := quadraticScore_continuous _ _ _ _
  obtain ⟨P,hP,hmax⟩ := attained p.size.hd hF
  obtain ⟨hC,hB⟩ := p.symmetric_data hs
  have hm := quadratic_multiplier (z := p.ys Z) (T := p.strength) hC hB hP hmax
  let v := quadraticWeights p.data (p.ys Z) p.strength P
  refine ⟨fun X => min (p.target X) (p.target P),
    ⟨P,v,hP,fun X _ => by simp, p.weight_limit hP hZ,hm⟩,?_⟩
  intro X hX
  have h := abs_le.mp (p.target_close X hX)
  have hq := p.close_max hP hZ (hmax Z hZ)
  rw [abs_le,le_sub_iff_add_le, le_min_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · linarith only [h.1,h.2]
  · linarith only [h.1,h.2,hq,hopt X hX]
  · linarith only [h.1,h.2,min_le_left (p.target X) (p.target P)]

/-- Unconditional spectral reduction to exact fixed-variable decisions.
No external second-order theorem, column oracle or spectral radius is assumed. -/
theorem correct_of_decision (hs : p.Symmetric)
    {test : Bisection.Thresholds p.size.n → Bool} (ht : p.Decision test) :
    OutputSpec p.size.d p.size.t p.objectiveR (p.answer test) := by
  obtain ⟨f,hm,hloss⟩ := p.penalty_witness hs
  obtain ⟨hr,hbox⟩ := p.box
  have hg : 0 < (1/2:ℝ)^p.width := by positivity
  have hrange : (1/2:ℝ)^p.width ≤ (p.range:ℝ)/4 := by
    have hh : (4:ℝ) ≤ p.range := by
      unfold range
      exact_mod_cast spectralRadius_ge_four p.size.n k p.size.L (multiplier k p.size)
    exact (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans (by linarith)
  obtain ⟨hp,_,hsmall,_⟩ := Fast.eta_bounds (Nat.zero_lt_of_lt p.lt) p.size.d
    p.code.one_le_radius p.size.t
  have hy := Small.compressed_systems p.pos hm hg hrange hbox hr hp hsmall hloss
  unfold Decision at ht
  rw [← p.code_eq] at ht ⊢
  exact Fast.solveWith_correct _ p.lt hy (Small.oracle ht)

end FairPCA.Complexity.Problem
