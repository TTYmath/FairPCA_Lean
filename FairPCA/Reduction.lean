import FairPCA.Search
import FairPCA.Recovery
import FairPCA.Theorem

/-! # The last step of the paper's reduction

An explicit contract for the approximation systems and for rational recovery.
The oracle must decide simultaneous strict inequalities. The proof below never
assumes that the surrogate objective attains its supremum. -/

namespace FairPCA
open Bisection
open scoped Matrix.Norms.Frobenius
variable {n d t : ℕ} {X : Type}

/-- The error bound required of a recovery procedure at rank d. -/
def RecoverySpec (d : ℕ) (recover : Sq ℚ n → Sq ℚ n) : Prop :=
  ∀ (Y : Sq ℚ n), d ≤ (toReal Y).rank →
    IsProjector d (recover Y) ∧
    ∀ P : Sq ℝ n, IsProjector d P →
      ‖(1 - toReal (recover Y)) * toReal Y‖ ≤ Real.sqrt ((d : ℝ) + 1) * ‖toReal Y - P‖

/-- How the paper's independent-column and residual guarantees suffice. -/
theorem recovery_of_columns (choose : Sq ℚ n → Matrix (Fin n) (Fin d) ℚ)
    (hind : ∀ Y, d ≤ (toReal Y).rank →
      LinearIndependent ℝ ((choose Y).map (Rat.castHom ℝ)).col)
    (herr : ∀ Y, d ≤ (toReal Y).rank → ∀ P : Sq ℝ n, IsProjector d P →
      ‖(1 - frameProjector ((choose Y).map (Rat.castHom ℝ))) * toReal Y‖ ≤
        Real.sqrt ((d : ℝ) + 1) * ‖toReal Y - P‖) :
    RecoverySpec d (fun Y => frameProjector (choose Y)) := by
  intro Y hy
  let V := (choose Y).map (Rat.castHom ℝ)
  have hpos : (V.transpose * V).PosDef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.PosDef.conjTranspose_mul_self V (Matrix.mulVec_injective_iff.mpr (hind Y hy))
  obtain ⟨hQ,he⟩ := rational_frame_cast (choose Y)
    (((Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit).ne_zero)
  exact ⟨hQ,by rw [he]; exact herr Y hy⟩

/-- One feasible witness for each admissible parameter tuple. P is the exact
corrected projector, A is its filtered surrogate, and g is the perturbed objective. -/
structure Systems (d t : ℕ) (P A : X → Sq ℝ n) (f g : Sq ℝ n → ℝ) (η : ℝ) : Prop where
  projector : ∀ x, IsProjector d (P x)
  accuracy : ∀ x, operatorNorm (A x - P x) ≤ η
  perturb : ∀ Z, IsProjector d Z → |g Z - f Z| ≤ (1 / (2 : ℝ)^t) / 8
  represents : ∃ z, ∀ Z, IsProjector d Z → g Z ≤ g (P z)

/-- The rational part of the last step, with two explicit query budgets. -/
def reduce (test : Thresholds n → Bool) (recover : Sq ℚ n → Sq ℚ n)
    (R : ℚ) (m l : ℕ) : Sq ℚ n :=
  recover (approximate test R m l)

theorem reduction_correct {P A : X → Sq ℝ n} {f g : Sq ℝ n → ℝ} {R : ℚ} {η : ℝ}
    {test : Thresholds n → Bool} {recover : Sq ℚ n → Sq ℚ n}
    (hd : d < n) (hf : Continuous f) (hR : 0 < (R : ℝ))
    (hη : η = (1 / (2 : ℝ)^t) / (32 * n * R)) (hsmall : 2 * η < 1)
    (hs : Systems d t P A f g η)
    (hb : ∀ x i j, |A x i j| < 2) (ho : ∀ x, |f (A x)| < (R : ℝ))
    (hlip : ∀ U V : Sq ℝ n, (∀ i j, |U i j| < 2) → (∀ i j, |V i j| < 2) →
      |f U - f V| ≤ (R : ℝ) * operatorNorm (U - V))
    (ht : oracleSpec (values A f) test) (hrec : RecoverySpec d recover)
    (m l : ℕ) (hm : 2 * (R : ℝ) / 2^m ≤ (1 / (2 : ℝ)^t) / 4)
    (hl : 4 / (2 : ℝ)^l ≤ η / n) :
    OutputSpec d t f (reduce test recover R m l) := by
  let ε := 1 / (2 : ℝ)^t
  have he : 0 < ε := by unfold ε; positivity
  have hn := Nat.zero_lt_of_lt hd
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hηp : 0 < η := by rw [hη]; positivity
  have heta : (R : ℝ) * η ≤ ε / 8 := by
    rw [hη,← mul_div_assoc]
    change (R : ℝ) * ε / (32 * n * R) ≤ ε / 8
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hn' (mul_pos he hR).le]
  have hinside (Z : Sq ℝ n) (hz : IsProjector d Z) : ∀ i j, |Z i j| < 2 :=
    fun i j => lt_of_le_of_lt (hz.entry_le i j) (by norm_num)
  have evalErr (x : X) : |f (A x) - f (P x)| ≤ ε / 8 :=
    (hlip _ _ (hb x) (hinside _ (hs.projector x))).trans
      ((mul_le_mul_of_nonneg_left (hs.accuracy x) hR.le).trans heta)
  obtain ⟨Z,hZ,hopt⟩ := attained hd.le hf
  obtain ⟨z,hz⟩ := hs.represents
  let Y := approximate test R m l
  obtain ⟨x,hvalue,hentries⟩ := search_spec m l ⟨z⟩ ht hb ho
  have hY : ∀ i j, |toReal Y i j - A x i j| ≤ η / n := fun i j => (hentries i j).trans hl
  have hy := recovery_input hn hηp.le hY (hs.accuracy x)
  have hrank := (recovery_input_rank hn hηp.le hY (hs.accuracy x) hsmall (hs.projector x)).2
  obtain ⟨hQ,hres⟩ := hrec Y hrank
  have hfinal : ‖toReal (recover Y) - P x‖ ≤ ε / (4 * R) :=
    recovery_tolerance hd he.le hR (hs.projector x) hQ.real (hres _ (hs.projector x))
      (by rw [hη] at hy; exact hy)
  have heval : |f (toReal (recover Y)) - f (P x)| ≤ ε / 4 := by
    refine (hlip _ _ (hinside _ hQ.real) (hinside _ (hs.projector x))).trans ?_
    refine (mul_le_mul_of_nonneg_left ((operatorNorm_le_frobenius _).trans hfinal) hR.le).trans ?_
    exact le_of_eq (by field_simp)
  refine ⟨hQ,hQ.rank_eq,hQ.real,hQ.real.rank_eq,Z,hZ,hopt,sub_nonneg.mpr (hopt _ hQ.real),?_⟩
  change f Z - f (toReal (recover Y)) ≤ ε
  have h₁ := (abs_le.mp (hs.perturb Z hZ)).1
  have h₂ := (abs_le.mp (hs.perturb (P z) (hs.projector z))).2
  change -(ε / 8) ≤ _ at h₁
  change _ ≤ ε / 8 at h₂
  change _ ≤ ε / 4 at hm
  linarith only [h₁,h₂,hz Z hZ,(abs_le.mp (evalErr z)).1,(abs_le.mp (evalErr x)).2,
    hvalue z,hm,(abs_le.mp heval).1]

end FairPCA
