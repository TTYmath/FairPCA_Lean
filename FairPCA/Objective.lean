import FairPCA.Residual

/-! # Compiling the trace-polynomial objective of equation (1)

'PolyCode' is rational polynomial syntax. The map to Mathlib's
'MvPolynomial' is onto. The minimum is indexed by Fin (s+1), so every
positive number of pieces is allowed.
-/

namespace FairPCA
open Matrix Finset
variable {n k s : ℕ}

inductive PolyCode (k : ℕ) where
  | const (q : ℚ)
  | var (i : Fin k)
  | add (p q : PolyCode k)
  | mul (p q : PolyCode k)
  deriving Repr

namespace PolyCode

noncomputable def poly : PolyCode k → MvPolynomial (Fin k) ℚ
  | .const q => MvPolynomial.C q
  | .var i => MvPolynomial.X i
  | .add a b => a.poly + b.poly
  | .mul a b => a.poly * b.poly

theorem poly_surjective (k : ℕ) : Function.Surjective (@poly k) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C q => exact ⟨.const q, rfl⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨.add a b,rfl⟩
  | mul_X p i h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨.mul a (.var i),rfl⟩

def compile (y : Fin k → Expr n) : PolyCode k → Expr n
  | .const q => .const q
  | .var i => y i
  | .add a b => .add (a.compile y) (b.compile y)
  | .mul a b => .mul (a.compile y) (b.compile y)

theorem compile_correct (y : Fin k → Expr n) (g : PolyCode k) (P : Sq ℝ n) :
    (g.compile y).evalR P =
      MvPolynomial.eval₂ (Rat.castHom ℝ) (fun i => (y i).evalR P) g.poly := by
  induction g <;> simp_all [compile, poly, Expr.evalR, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul]

end PolyCode

def score (B : Sq ℚ n) : Expr n :=
  Expr.sumFin fun i : Fin n => Expr.sumFin fun j : Fin n =>
    .mul (.const (B i j)) (.entry j i)

@[simp] theorem score_correct (B : Sq ℚ n) (P : Sq ℝ n) :
    (score B).evalR P = (toReal B * P).trace := by
  simp [score, Expr.eval_sumFin, Expr.evalR, trace, Matrix.mul_apply, toReal, Matrix.diag]

def least : {s : ℕ} → (Fin (s + 1) → Expr n) → Expr n
  | 0, f => f 0
  | s + 1, f => .neg (.max (.neg (f 0)) (.neg (least (s := s) fun i => f i.succ)))

theorem least_le_iff (f : Fin (s+1) → Expr n) (P : Sq ℝ n) (r : ℝ) :
    r ≤ (least f).evalR P ↔ ∀ i, r ≤ (f i).evalR P := by
  induction s with
  | zero => simp [least, Fin.forall_fin_one]
  | succ s ih =>
    rw [least]
    simp only [Expr.evalR, le_neg, max_le_iff, neg_le_neg_iff, ih, Fin.forall_fin_succ]

theorem least_correct (f : Fin (s+1) → Expr n) (P : Sq ℝ n) :
    (least f).evalR P = univ.inf' univ_nonempty (fun i => (f i).evalR P) := by
  apply le_antisymm
  · exact le_inf' _ _ fun i _ => (least_le_iff f P _).mp le_rfl i
  · exact (least_le_iff f P _).mpr fun i => inf'_le _ (mem_univ i)

noncomputable def measurements (B : Fin k → Sq ℚ n) (P : Sq ℝ n) : Fin k → ℝ :=
  fun i => (toReal (B i) * P).trace

/-- The exact objective f from (1), evaluated on arbitrary real matrices. -/
noncomputable def objective (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (P : Sq ℝ n) : ℝ :=
  (toReal C * P).trace + univ.inf' univ_nonempty
    (fun j => MvPolynomial.eval₂ (Rat.castHom ℝ) (measurements B P) (g j))

def objectiveCode (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) : Expr n :=
  .add (score C) (least fun j => (g j).compile (fun i => score (B i)))

theorem objectiveCode_correct (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → PolyCode k) :
    (objectiveCode C B g).evalR = objective C B (fun j => (g j).poly) := by
  funext P
  simp only [objectiveCode, Expr.evalR, score_correct, least_correct, PolyCode.compile_correct,
    objective]
  rfl

noncomputable def fairValue (B : Fin (k+1) → Sq ℚ n) (P : Sq ℝ n) : ℝ :=
  univ.inf' univ_nonempty (fun i => (toReal (B i) * P).trace)

theorem fair_specialization (B : Fin (k+1) → Sq ℚ n) :
    objective 0 B (fun i : Fin (k+1) => MvPolynomial.X i) = fairValue B := by
  have h0 : toReal (0 : Sq ℚ n) = 0 := by ext; simp [toReal]
  funext P
  simp [objective, measurements, fairValue, h0]

end FairPCA
