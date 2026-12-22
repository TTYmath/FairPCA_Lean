import FairPCA.PerturbedWindow
import FairPCA.Objective
import FairPCA.Projectors

/-!
# Uniform objective error for the actual dyadic perturbation

Compactness supplies a threshold exponent for the objective loss. The
perturbation rank certificate may then start at that exponent. This argument
gives no bit bound for the gap parameter. For polynomial syntax the final
section supplies an executable initial exponent as well.
-/

noncomputable section
namespace FairPCA.Perturb
open Matrix Filter Topology Finset
variable {n k s : ℕ}

/-- For all sufficiently small dyadic data perturbations, the same error bound
holds simultaneously at every feasible projector. -/
theorem uniform_dyadic_loss (d t : ℕ) (g : ℝ → Sq ℝ n → ℝ) (f : Sq ℝ n → ℝ)
    (hc : Continuous (fun p : ℝ × Sq ℝ n => g p.1 p.2)) (h0 : g 0 = f) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ Z, IsProjector d Z →
      |g ((1 / 2 : ℝ)^a) Z - f Z| ≤ (1 / (2 : ℝ)^t) / 8 := by
  let ε := (1 / (2 : ℝ)^t) / 8
  have hε : 0 < ε := by unfold ε; positivity
  have hf : Continuous (fun p : ℝ × Sq ℝ n => f p.2) := by
    rw [← h0]
    exact hc.comp (continuous_const.prodMk continuous_snd)
  let O := {p : ℝ × Sq ℝ n | |g p.1 p.2 - f p.2| < ε}
  have ho : IsOpen O := isOpen_lt (hc.sub hf).abs continuous_const
  have hs : ({0} : Set ℝ) ×ˢ {Z : Sq ℝ n | IsProjector d Z} ⊆ O := by
    rintro ⟨u, Z⟩ ⟨hu, _⟩
    change u = 0 at hu
    subst u
    simpa [O, h0] using hε
  obtain ⟨U, V, hu, _, hu0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (compact_feasible n d) ho hs
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨a₀, ha⟩ := eventually_atTop.1 (hlim.eventually (hu.mem_nhds (hu0 rfl)))
  refine ⟨a₀, ?_⟩
  intro a h Z hZ
  have hm : ((1 / 2 : ℝ)^a, Z) ∈ O := huv ⟨ha a h, hv hZ⟩
  exact le_of_lt hm

/-- Apply the perturbation in Section 2 to the linear part and to every trace
measurement before evaluating the unchanged rational polynomials. -/
def perturbedObjective (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (u : ℝ) (P : Sq ℝ n) : ℝ :=
  ((toReal C + u • D n) * P).trace + univ.inf' univ_nonempty
    (fun j => MvPolynomial.eval₂ (Rat.castHom ℝ)
      (fun i => ((toReal (B i) + u • D n ^ (i.val + 2)) * P).trace) (g j))

@[simp] theorem perturbedObjective_zero (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) :
    perturbedObjective C B g 0 = objective C B g := by
  funext P
  simp [perturbedObjective, objective]
  rfl

private theorem eval₂_continuous {X : Type*} [TopologicalSpace X]
    (v : X → Fin k → ℝ) (hv : ∀ i, Continuous fun x => v x i)
    (q : MvPolynomial (Fin k) ℚ) :
    Continuous (fun x => MvPolynomial.eval₂ (Rat.castHom ℝ) (v x) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact continuous_const
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul (hv i)

theorem continuous_perturbedObjective (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) :
    Continuous (fun p : ℝ × Sq ℝ n => perturbedObjective C B g p.1 p.2) := by
  have htr (A H : Sq ℝ n) :
      Continuous (fun p : ℝ × Sq ℝ n => ((A + p.1 • H) * p.2).trace) :=
    ((continuous_const.add (continuous_fst.smul continuous_const)).matrix_mul
      continuous_snd).matrix_trace
  let v := fun p : ℝ × Sq ℝ n => fun i =>
    ((toReal (B i) + p.1 • D n ^ (i.val + 2)) * p.2).trace
  have hv : ∀ i, Continuous fun p => v p i := fun i => htr (toReal (B i)) (D n ^ (i.val + 2))
  exact (htr (toReal C) (D n)).add (Continuous.finset_inf'_apply
    (f := fun j p => MvPolynomial.eval₂ (Rat.castHom ℝ) (v p) (g j))
    univ_nonempty (fun j _ => eval₂_continuous v hv (g j)))

theorem objective_dyadic_loss (d t : ℕ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ Z, IsProjector d Z →
      |perturbedObjective C B g ((1 / 2 : ℝ)^a) Z - objective C B g Z| ≤
        (1 / (2 : ℝ)^t) / 8 :=
  uniform_dyadic_loss d t _ _ (continuous_perturbedObjective C B g) (perturbedObjective_zero C B g)

/-- One dyadic perturbation achieves the objective accuracy and the shifted
rank bound. A single dyadic window then works on the entire multiplier set. -/
theorem objective_rank_window (d t : ℕ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {R : ℝ} (hR : 0 < R) :
    ∃ a b : ℕ, (1 / 2 : ℝ)^b ≤ 1 ∧ (1 / 2 : ℝ)^b ≤ R / 4 ∧
      (∀ Z, IsProjector d Z →
        |perturbedObjective C B g ((1 / 2 : ℝ)^a) Z - objective C B g Z| ≤
          (1 / (2 : ℝ)^t) / 8) ∧
      (∀ (w : Fin k → ℝ) (μ : ℝ), n - k - 1 ≤
        (perturbed (toReal C) (fun i => toReal (B i)) ((1 / 2 : ℝ)^a) w -
          μ • (1 : Sq ℝ n)).rank) ∧
      ∀ w ∈ K, ∀ (U : Sq ℝ n) (β : Fin n → ℝ), U * U.transpose = 1 →
        perturbed (toReal C) (fun i => toReal (B i)) ((1 / 2 : ℝ)^a) w =
          U * diagonal β * U.transpose → WindowBound β ((1 / 2 : ℝ)^b) k := by
  obtain ⟨a₀, h₀⟩ := objective_dyadic_loss d t C B g
  obtain ⟨a, b, ha, _, hb, hR', hr, hw⟩ :=
    common_dyadic_window (toReal C) (fun i => toReal (B i)) hK a₀ hR
  exact ⟨a, b, hb, hR', h₀ a ha, hr, hw⟩

end FairPCA.Perturb

end

namespace FairPCA.Perturb
open Matrix Finset
variable {n k s d : ℕ}

/-! ## A computable starting exponent for polynomial syntax

The first row and column of an enlarged matrix store u. The remaining block
stores the projector. The perturbation loss follows from the expression
Lipschitz bound in the enlarged cube. -/

private noncomputable def augment (u : ℝ) (P : Sq ℝ n) : Sq ℝ (n+1) :=
  Matrix.of fun i j => Fin.cases u (fun l => Fin.cases u (P l) j) i

private theorem augment_bound {u : ℝ} (hu : |u| ≤ 1) {P : Sq ℝ n} (hp : IsProjector d P) :
    ∀ i j, |augment u P i j| ≤ 1 := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [augment, hu, hp.entry_le]

private theorem augment_diff (u : ℝ) (P : Sq ℝ n) :
    ∀ i j, |augment u P i j - augment 0 P i j| ≤ |u| := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [augment, abs_nonneg]

def scoreUp (A : Sq ℚ n) : Expr (n + 1) :=
  Expr.sumFin fun i : Fin n => Expr.sumFin fun j : Fin n =>
    .mul (.const (A i j)) (.entry j.succ i.succ)

private theorem scoreUp_eval (A : Sq ℚ n) (u : ℝ) (P : Sq ℝ n) :
    (scoreUp A).evalR (augment u P) = (toReal A * P).trace := by
  simp [scoreUp, Expr.eval_sumFin, Expr.evalR, augment, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, toReal]

def rationalD (n : ℕ) : Sq ℚ n :=
  diagonal fun i => (i.val : ℚ) + 1

private theorem rationalD_cast (n m : ℕ) : toReal (rationalD n ^ m) = D n ^ m := by
  rw [toReal, Matrix.map_pow]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [rationalD, D, node, h]

def shiftedScore (A : Sq ℚ n) (m : ℕ) : Expr (n + 1) :=
  .add (scoreUp A) (.mul (.entry 0 0) (scoreUp (rationalD n ^ m)))

private theorem shiftedScore_eval (A : Sq ℚ n) (m : ℕ) (u : ℝ) (P : Sq ℝ n) :
    (shiftedScore A m).evalR (augment u P) = ((toReal A + u • D n ^ m) * P).trace := by
  simp only [shiftedScore, Expr.evalR, scoreUp_eval, rationalD_cast, Matrix.add_mul,
    Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
  simp [augment]

/-- The perturbed objective as a single executable expression in u and P. -/
def perturbedCode (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → PolyCode k) :
    Expr (n + 1) :=
  .add (shiftedScore C 1)
    (least fun j => (g j).compile fun i => shiftedScore (B i) (i.val + 2))

private theorem perturbedCode_eval (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) (u : ℝ) (P : Sq ℝ n) :
    (perturbedCode C B g).evalR (augment u P) =
      perturbedObjective C B (fun j => (g j).poly) u P := by
  simp only [perturbedCode, Expr.evalR, least_correct, PolyCode.compile_correct,
    shiftedScore_eval, pow_one, perturbedObjective]

/-- Computable initial dyadic exponent. -/
def initialExponent (t : ℕ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) : ℕ :=
  t + 3 + Nat.clog 2 ⌈(perturbedCode C B g).lip⌉₊

private theorem dyadic_lip_loss (t a : ℕ) (L : ℚ)
    (ha : t + 3 + Nat.clog 2 ⌈L⌉₊ ≤ a) :
    (L : ℝ) * (1 / 2 : ℝ)^a ≤ (1 / (2 : ℝ)^t) / 8 := by
  let m := Nat.clog 2 ⌈L⌉₊
  have hL : (L : ℝ) ≤ (2 : ℝ)^m := by
    have h : L ≤ (2 : ℚ)^m := (Nat.le_ceil L).trans
      (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈L⌉₊)
    exact_mod_cast h
  calc
    _ ≤ (2 : ℝ)^m * (1 / 2 : ℝ)^a := mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ (2 : ℝ)^m * (1 / 2 : ℝ)^(t + 3 + m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
        (by positivity)
    _ = _ := by rw [div_pow, one_pow, pow_add, pow_add]; field_simp; ring

/-- The objective error bound with a fully specified starting exponent. -/
theorem objective_dyadic_loss_explicit (t : ℕ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) {a : ℕ} (ha : initialExponent t C B g ≤ a)
    {Z : Sq ℝ n} (hZ : IsProjector d Z) :
    |perturbedObjective C B (fun j => (g j).poly) ((1 / 2 : ℝ)^a) Z -
      objective C B (fun j => (g j).poly) Z| ≤ (1 / (2 : ℝ)^t) / 8 := by
  let u := (1 / 2 : ℝ)^a
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : |u| ≤ 1 := by
    rw [abs_of_nonneg hu]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have h := (perturbedCode C B g).lip_bound (augment_bound hu' hZ)
    (augment_bound (by norm_num : |(0 : ℝ)| ≤ 1) hZ) (abs_nonneg u) (augment_diff u Z)
  rw [perturbedCode_eval, perturbedCode_eval, perturbedObjective_zero, abs_of_nonneg hu] at h
  exact h.trans (dyadic_lip_loss t a _ ha)

/-- Combine the computable starting exponent with the polynomial bound on
the number of additional dyadic perturbations to try. The common window
exponent b here is existential. -/
theorem objective_rank_window_explicit (d t : ℕ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k)
    {K : Set (Fin k → ℝ)} (hK : IsCompact K) {R : ℝ} (hR : 0 < R) :
    ∃ a b : ℕ, initialExponent t C B g ≤ a ∧
      a ≤ initialExponent t C B g + (n - k - 1) * n.choose (k + 1) ∧
      (1 / 2 : ℝ)^b ≤ 1 ∧ (1 / 2 : ℝ)^b ≤ R / 4 ∧
      (∀ Z, IsProjector d Z →
        |perturbedObjective C B (fun j => (g j).poly) ((1 / 2 : ℝ)^a) Z -
          objective C B (fun j => (g j).poly) Z| ≤ (1 / (2 : ℝ)^t) / 8) ∧
      (∀ (w : Fin k → ℝ) (μ : ℝ), n - k - 1 ≤
        (perturbed (toReal C) (fun i => toReal (B i)) ((1 / 2 : ℝ)^a) w -
          μ • (1 : Sq ℝ n)).rank) ∧
      ∀ w ∈ K, ∀ (U : Sq ℝ n) (β : Fin n → ℝ), U * U.transpose = 1 →
        perturbed (toReal C) (fun i => toReal (B i)) ((1 / 2 : ℝ)^a) w =
          U * diagonal β * U.transpose → WindowBound β ((1 / 2 : ℝ)^b) k := by
  obtain ⟨a, b, ha, hu, hb, hR', hr, hw⟩ :=
    common_dyadic_window (toReal C) (fun i => toReal (B i)) hK (initialExponent t C B g) hR
  exact ⟨a, b, ha, hu, hb, hR', fun _ hZ => objective_dyadic_loss_explicit t C B g ha hZ,
    hr, hw⟩

end FairPCA.Perturb
