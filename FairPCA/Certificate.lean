import FairPCA.Residual
import FairPCA.Grid
import FairPCA.Density

/-! # A complete, decidable certificate for strict additive accuracy

This certificate uses the entire matrix cube. It supplies a reference
algorithm for the accuracy conclusion, *not* the paper's efficient search.
-/

namespace FairPCA

variable {n d : ℕ}

def positiveGrid (g : Expr n) (m : ℕ) : Prop :=
  ∀ Q ∈ grid n m, g.lip * (1 / ((m : ℚ) + 1)) < g.evalQ Q

instance (g : Expr n) (m : ℕ) : Decidable (positiveGrid g m) := by
  unfold positiveGrid
  infer_instance

theorem positiveGrid_sound {g : Expr n} {m : ℕ} (h : positiveGrid g m)
    {P : Sq ℝ n} (hp : P ∈ cube n) : 0 < g.evalR P := by
  obtain ⟨Q, hQ, hc⟩ := grid_cover m hp
  have hb := g.lip_bound hp (grid_inside hQ) (by positivity) hc
  have hh : (g.lip : ℝ) * (1 / ((m : ℝ) + 1)) < g.evalR (toReal Q) := by
    rw [← Expr.cast_eval]
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
      using (Rat.cast_lt (K := ℝ)).mpr (h Q hQ)
  linarith [(abs_le.mp hb).1]

theorem positiveGrid_complete {g : Expr n} (h : ∀ P ∈ cube n, 0 < g.evalR P) :
    ∃ m, positiveGrid g m := by
  have hn : (cube n).Nonempty := ⟨0, by intro i j; simp⟩
  obtain ⟨X,hx,hmin⟩ := (compact_cube n).exists_isMinOn hn g.continuous.continuousOn
  have hx0 := h X hx
  obtain ⟨m,hm⟩ := exists_nat_gt ((g.lip : ℝ) / g.evalR X)
  have hs : (g.lip : ℝ) * (1 / ((m : ℝ) + 1)) < g.evalR X := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity : 0 < (m : ℝ) + 1)]
    nlinarith [(div_lt_iff₀ hx0).mp hm]
  refine ⟨m, fun Q hQ => ?_⟩
  have hu := hs.trans_le (hmin (show toReal Q ∈ cube n from grid_inside hQ))
  rw [← Expr.cast_eval] at hu
  apply (Rat.cast_lt (K := ℝ)).mp
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using hu

/-- A positive margin means that either a constraint fails, or the
candidate is within the requested strict tolerance of the tested point. -/
def margin (d : ℕ) (f : Expr n) (ε : ℚ) (Q : Sq ℚ n) : Expr n :=
  .max (residual n d) (.diff (.const (f.evalQ Q + ε)) f)

theorem margin_pos_iff {f : Expr n} {ε : ℚ} {Q : Sq ℚ n} {P : Sq ℝ n} :
    0 < (margin d f ε Q).evalR P ↔
      (IsProjector d P → f.evalR P < f.evalR (toReal Q) + ε) := by
  simp only [margin, Expr.evalR, Expr.eval_diff, Rat.cast_add, Expr.cast_eval, lt_max_iff,
    sub_pos]
  rw [lt_iff_le_and_ne, and_iff_right (residual_nonneg P d), ne_comm, Ne, residual_zero]
  tauto

instance projectorDecidable (d : ℕ) (P : Sq ℚ n) : Decidable (IsProjector d P) := by
  unfold IsProjector
  infer_instance

def certified (d : ℕ) (f : Expr n) (ε : ℚ) (z : ℕ) : Prop :=
  IsProjector d (candidate n z).1 ∧
    positiveGrid (margin d f ε (candidate n z).1) (candidate n z).2

instance (d : ℕ) (f : Expr n) (ε : ℚ) (z : ℕ) : Decidable (certified d f ε z) := by
  unfold certified
  infer_instance

theorem certified_sound {f : Expr n} {ε : ℚ} {z : ℕ} (hz : certified d f ε z) :
    IsProjector d (candidate n z).1 ∧
    ∀ P : Sq ℝ n, IsProjector d P →
      f.evalR P < f.evalR (toReal (candidate n z).1) + ε := by
  refine ⟨hz.1, fun P hP => ?_⟩
  exact (margin_pos_iff.mp (positiveGrid_sound hz.2 (P := P) hP.entry_le)) hP

theorem certified_exists (hd : d ≤ n) (f : Expr n) {ε : ℚ} (he : 0 < ε) :
    ∃ z, certified d f ε z := by
  obtain ⟨P,hP,hmax⟩ := attained hd f.continuous
  have hop : IsOpen {X : Sq ℝ n | f.evalR P - ε < f.evalR X} :=
    isOpen_lt continuous_const f.continuous
  have hmem : P ∈ {X : Sq ℝ n | f.evalR P - ε < f.evalR X} :=
    sub_lt_self (f.evalR P) (show (0 : ℝ) < (ε : ℝ) by exact_mod_cast he)
  obtain ⟨_,hnear,Q,hQ,rfl⟩ := (mem_closure_iff.mp (rational_dense hP)) _ hop hmem
  change f.evalR P - ε < f.evalR (toReal Q) at hnear
  have hpos : ∀ X ∈ cube n, 0 < (margin d f ε Q).evalR X := by
    intro X _
    apply margin_pos_iff.mpr
    exact fun hX => (hmax X hX).trans_lt (sub_lt_iff_lt_add.mp hnear)
  obtain ⟨m,hm⟩ := positiveGrid_complete hpos
  obtain ⟨z,hz⟩ := candidate_surj n (Q,m)
  refine ⟨z, ?_⟩
  unfold certified
  rw [hz]
  exact ⟨hQ,hm⟩

/-- A total reference implementation. Only the termination proof uses
compactness and real coordinates. The search evaluates rational tests. -/
def solve (f : Expr n) (hd : d ≤ n) (ε : ℚ) (he : 0 < ε) : Sq ℚ n :=
  (candidate n (Nat.find (certified_exists hd f he))).1

theorem solve_spec (f : Expr n) (hd : d ≤ n) (ε : ℚ) (he : 0 < ε) :
    let Q := solve f hd ε he
    IsProjector d Q ∧ Q.rank = d ∧ IsProjector d (toReal Q) ∧ (toReal Q).rank = d ∧
    ∀ P : Sq ℝ n, IsProjector d P → f.evalR P < f.evalR (toReal Q) + ε := by
  obtain ⟨hQ,h⟩ := certified_sound (Nat.find_spec (certified_exists hd f he))
  exact ⟨hQ,hQ.rank_eq,hQ.real,hQ.real.rank_eq,h⟩

end FairPCA
