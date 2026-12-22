import FairPCA.Charts

/-!
# Rational coordinate polynomials in a fixed chart

The first k+1 variables encode the multiplier and the cutoff. Each following
block contains one eigenvalue and the selected entries of one eigenvector.
The column embeddings are fixed by the chart and are independent of the variables.
-/

namespace FairPCA.Small.ChartData
open MvPolynomial

variable {n k : ℕ} (I : SystemIndex n k)

def dropChart : Fin I.1.val.1 → (Fin (min n (k+1)) ↪o Fin n) :=
  ((chartPairEquiv n k I.1.val.1 I.1.val.2).symm I.2).1

def takeChart : Fin I.1.val.2 → (Fin (min n (k+1)) ↪o Fin n) :=
  ((chartPairEquiv n k I.1.val.1 I.1.val.2).symm I.2).2

def headIndex (i : Fin (k+1)) : Fin (chartVars I) :=
  Fin.castAdd ((I.1.val.1 + I.1.val.2) * (min n (k+1) + 1)) i

def rowIndex (i : Fin (I.1.val.1 + I.1.val.2)) (j : Fin (min n (k+1)+1)) :
    Fin (chartVars I) :=
  Fin.natAdd (k+1) (finProdFinEquiv (i,j))

noncomputable section

def w (i : Fin k) : MvPolynomial (Fin (chartVars I)) ℚ :=
  X (headIndex I (Fin.castAdd 1 i))

def θ : MvPolynomial (Fin (chartVars I)) ℚ :=
  X (headIndex I (Fin.natAdd k 0))

def dropμ (i : Fin I.1.val.1) : MvPolynomial (Fin (chartVars I)) ℚ :=
  X (rowIndex I (Fin.castAdd I.1.val.2 i) 0)

def dropZ (i : Fin I.1.val.1) (j : Fin (min n (k+1))) :
    MvPolynomial (Fin (chartVars I)) ℚ :=
  X (rowIndex I (Fin.castAdd I.1.val.2 i) j.succ)

def takeμ (i : Fin I.1.val.2) : MvPolynomial (Fin (chartVars I)) ℚ :=
  X (rowIndex I (Fin.natAdd I.1.val.1 i) 0)

def takeZ (i : Fin I.1.val.2) (j : Fin (min n (k+1))) :
    MvPolynomial (Fin (chartVars I)) ℚ :=
  X (rowIndex I (Fin.natAdd I.1.val.1 i) j.succ)

variable (x : Fin (chartVars I) → ℝ)

/-- Changing the discrete representation of the chart transports the real
tuple along an equality. Its entries are unchanged by this transport. -/
private abbrev transported : Fin (chartVars I) → ℝ :=
  ((Equiv.sigmaCongrLeft (β := fun J => Fin (chartVars J) → ℝ)
    (indexEquiv n k)).symm ⟨I,x⟩).2

private theorem eval_coord (i : Fin (chartVars I)) :
    eval₂ (Rat.castHom ℝ) x (X i) = transported I x i := by
  let e := Equiv.sigmaCongrLeft (β := fun J => Fin (chartVars J) → ℝ) (indexEquiv n k)
  have he : transported I x = x := eq_of_heq (Sigma.mk.inj_iff.mp (e.apply_symm_apply ⟨I,x⟩)).2
  rw [eval₂_X, he]

@[simp] theorem dropChart_eq : (chartParams I x).drop.chart = dropChart I := rfl
@[simp] theorem takeChart_eq : (chartParams I x).take.chart = takeChart I := rfl

@[simp] theorem eval_w (i : Fin k) :
    eval₂ (Rat.castHom ℝ) x (w I i) = (chartParams I x).w i :=
  eval_coord I x (headIndex I (Fin.castAdd 1 i))

@[simp] theorem eval_θ :
    eval₂ (Rat.castHom ℝ) x (θ I) = (chartParams I x).θ :=
  eval_coord I x (headIndex I (Fin.natAdd k 0))

@[simp] theorem eval_dropμ (i : Fin I.1.val.1) :
    eval₂ (Rat.castHom ℝ) x (dropμ I i) = (chartParams I x).drop.μ i :=
  eval_coord I x (rowIndex I (Fin.castAdd I.1.val.2 i) 0)

@[simp] theorem eval_dropZ (i : Fin I.1.val.1) (j : Fin (min n (k+1))) :
    eval₂ (Rat.castHom ℝ) x (dropZ I i j) = (chartParams I x).drop.z i j :=
  eval_coord I x (rowIndex I (Fin.castAdd I.1.val.2 i) j.succ)

@[simp] theorem eval_takeμ (i : Fin I.1.val.2) :
    eval₂ (Rat.castHom ℝ) x (takeμ I i) = (chartParams I x).take.μ i :=
  eval_coord I x (rowIndex I (Fin.natAdd I.1.val.1 i) 0)

@[simp] theorem eval_takeZ (i : Fin I.1.val.2) (j : Fin (min n (k+1))) :
    eval₂ (Rat.castHom ℝ) x (takeZ I i j) = (chartParams I x).take.z i j :=
  eval_coord I x (rowIndex I (Fin.natAdd I.1.val.1 i) j.succ)

/-- Replacing all continuous fields by polynomial evaluations reconstructs
the exact input to the scalar tests. -/
theorem chartParams_eq :
    chartParams I x =
      ⟨fun i => eval₂ (Rat.castHom ℝ) x (w I i), eval₂ (Rat.castHom ℝ) x (θ I),
       I.1.val.1, I.1.val.2, mem_correctionPairs.mp I.1.property,
       ⟨fun i => eval₂ (Rat.castHom ℝ) x (dropμ I i), dropChart I,
        fun i j => eval₂ (Rat.castHom ℝ) x (dropZ I i j)⟩,
       ⟨fun i => eval₂ (Rat.castHom ℝ) x (takeμ I i), takeChart I,
        fun i j => eval₂ (Rat.castHom ℝ) x (takeZ I i j)⟩⟩ := by
  simp only [eval_w, eval_θ, eval_dropμ, eval_dropZ, eval_takeμ, eval_takeZ]
  rfl

end
end FairPCA.Small.ChartData
