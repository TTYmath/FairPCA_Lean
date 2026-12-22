import FairPCA.VolumeDet
import FairPCA.MinorBits

/-!
Exact integer evaluation of the perturbation certificate. Indexing the large
minors by their small complements keeps the enumeration polynomial for fixed k.
Every determinant is evaluated by the cached integer Faddeev–LeVerrier recurrence.
-/

namespace FairPCA.Perturb
open Matrix Polynomial
variable {n k m r q : ℕ}

/-- Reindex a square integer matrix for the verified determinant evaluator.
All enumerations give the same determinant. -/
def finiteDet {ι : Type} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι ℤ) : ℤ :=
  Trunc.lift (fun e : ι ≃ Fin (Fintype.card ι) =>
    VolumeSearch.FL.det (M.submatrix e.symm e.symm)) (by
      intro a b
      simp [VolumeSearch.FL.det_correct, det_submatrix_equiv_self])
    (Fintype.truncEquivFin ι)

theorem finiteDet_correct {ι : Type} [DecidableEq ι] [Fintype ι] (M : Matrix ι ι ℤ) :
    finiteDet M = M.det := by
  unfold finiteDet
  generalize Fintype.truncEquivFin ι = e
  induction e using Trunc.induction_on with
  | _ e => rw [Trunc.lift_mk, VolumeSearch.FL.det_correct, det_submatrix_equiv_self]

theorem finiteDet_real {ι : Type} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) (N : Matrix ι ι ℝ) (he : ∀ i j, (M i j : ℝ) = N i j) :
    (finiteDet M : ℝ) = N.det := by
  rw [finiteDet_correct]
  change (Int.castRingHom ℝ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact he i j

def rationalFamily (C : Sq ℚ n) (B : Fin k → Sq ℚ n) : Fin (k+2) → Sq ℚ n :=
  Fin.cons 1 (Fin.cons C B)

noncomputable def realFamily (H : Fin m → Sq ℚ n) := fun j => toReal (H j)

theorem realFamily_eq (C : Sq ℚ n) (B : Fin k → Sq ℚ n) :
    realFamily (rationalFamily C B) = family (toReal C) (fun i => toReal (B i)) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    ext i l
    simp [realFamily, rationalFamily, family, toReal, Matrix.one_apply, apply_ite]
  | succ j => cases j using Fin.cases <;> rfl

abbrev InputIndex (n m : ℕ) := Fin m × Fin n × Fin n

def entryDen (H : Fin m → Sq ℚ n) (p : InputIndex n m) : ℕ :=
  (H p.1 p.2.1 p.2.2).den

def commonDen (H : Fin m → Sq ℚ n) := ∏ p, entryDen H p

theorem commonDen_pos (H : Fin m → Sq ℚ n) : 0 < commonDen H :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

def clearedEntry (H : Fin m → Sq ℚ n) (t : Fin m) (i j : Fin n) : ℤ :=
  let p := (t,i,j)
  (H t i j).num * (↑(∏ l ∈ Finset.univ.erase p, entryDen H l) : ℤ)

theorem clearedEntry_real (H : Fin m → Sq ℚ n) (t : Fin m) (i j : Fin n) :
    (clearedEntry H t i j : ℝ) = commonDen H * realFamily H t i j := by
  unfold clearedEntry commonDen
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (t,i,j))]
  simp only [entryDen, realFamily, toReal, Matrix.map_apply, Rat.coe_castHom, Rat.cast_def,
    Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  have hd : ((H t i j).den : ℝ) ≠ 0 := by positivity
  field_simp

/-- The reciprocal pencil, scaled by the common denominator. -/
def integerFamily (H : Fin m → Sq ℚ n) (a : ℕ) (t : Fin m) : Sq ℤ n :=
  Matrix.of fun i j =>
    (commonDen H : ℤ) * (if i = j then ((i.val : ℤ) + 1) ^ t.val else 0)
      + 2 ^ a * clearedEntry H t i j

theorem integerFamily_real (H : Fin m → Sq ℚ n) (a : ℕ) (t : Fin m) (i j : Fin n) :
    (integerFamily H a t i j : ℝ) = commonDen H *
      affine (diagPowers n m) (realFamily H) ((2 : ℝ) ^ a) t i j := by
  simp only [integerFamily, of_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ite,
    Int.cast_pow, Int.cast_ofNat, Int.cast_one, Int.cast_zero, clearedEntry_real,
    affine, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagPowers, D,
    Matrix.diagonal_pow, Matrix.diagonal_apply, Pi.pow_apply, node]
  ring

/-- Index an r-subset by its complement of cardinality q. -/
def complementEquiv (h : q + r = n) : Samples n q ≃ Samples n r where
  toFun T := ⟨T.valᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_compl, Fintype.card_fin, sample_size T]; omega⟩⟩
  invFun T := ⟨T.valᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_compl, Fintype.card_fin, sample_size T]; omega⟩⟩
  left_inv _ := Subtype.ext (compl_compl _)
  right_inv _ := Subtype.ext (compl_compl _)

/-- Coefficients of a product of q linear factors. The recursion depth is q = k + 1. -/
def nodeCoeff : List (Fin n) → ℕ → ℤ
  | [], j => if j = 0 then 1 else 0
  | i :: l, 0 => 0 - nodeCoeff l 0 * ((i.val : ℤ) + 1)
  | i :: l, j + 1 => nodeCoeff l j - nodeCoeff l (j + 1) * ((i.val : ℤ) + 1)

theorem nodeCoeff_real (l : List (Fin n)) (j : ℕ) :
    (nodeCoeff l j : ℝ) = ((l.map fun i => X - C (node i)).prod).coeff j := by
  induction l generalizing j with
  | nil => simp [nodeCoeff, coeff_one]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm]
    cases j with
    | zero => simp [nodeCoeff, mul_sub, coeff_sub, ih, node]
    | succ j => rw [coeff_mul_X_sub_C]; simp [nodeCoeff, ih, node]

def probeZ (T : Samples n q) (j : ℕ) : ℤ :=
  nodeCoeff (T.val.sort (· ≤ ·)) j

theorem probeZ_real (h : q + r = n) (T : Samples n q) (j : Fin m) :
    (probeZ T j.val : ℝ) = probe m (complementEquiv h T) j := by
  unfold probeZ probe probePoly
  rw [nodeCoeff_real]
  simp only [complementEquiv, Equiv.coe_fn_mk, compl_compl]
  simpa only [Finset.sort_toFinset] using congrArg (fun p : ℝ[X] => p.coeff j.val)
    (List.prod_toFinset (fun i => X - C (node i)) (T.val.sort_nodup (· ≤ ·))).symm

/-- One row of the integer certificate, before restricting to principal submatrices. -/
def integerPencil (H : Fin m → Sq ℚ n) (a : ℕ) (T : Samples n q) : Sq ℤ n :=
  Matrix.of fun i j => ∑ t, integerFamily H a t i j * probeZ T t.val

theorem integerPencil_real (H : Fin m → Sq ℚ n) (a : ℕ) (h : q + r = n)
    (T : Samples n q) (i j : Fin n) :
    (integerPencil H a T i j : ℝ) = commonDen H *
      pencil (affine (diagPowers n m) (realFamily H) ((2 : ℝ) ^ a))
        (probe m (complementEquiv h T)) i j := by
  simp only [integerPencil, pencil, of_apply, Int.cast_sum, Int.cast_mul,
    integerFamily_real, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun t _ => by rw [probeZ_real h T t]

def integerTest (H : Fin m → Sq ℚ n) (a q : ℕ) : Matrix (Samples n q) (Samples n q) ℤ :=
  Matrix.of fun T S => finiteDet ((integerPencil H a T).submatrix
    (fun i : ↥(S.valᶜ) => i.val) (fun i : ↥(S.valᶜ) => i.val))

theorem integerTest_real (H : Fin m → Sq ℚ n) (a : ℕ) (h : q + r = n)
    (T S : Samples n q) :
    (integerTest H a q T S : ℝ) = (commonDen H : ℝ) ^ r *
      testMatrix (affine (diagPowers n m) (realFamily H) ((2 : ℝ) ^ a))
        (probe m) (complementEquiv h T) (complementEquiv h S) := by
  have hc : Fintype.card (complementEquiv h S).val = r := by
    rw [Fintype.card_coe, sample_size]
  simp only [integerTest, testMatrix, of_apply, principalMinor]
  conv_rhs => lhs; rhs; rw [← hc]
  rw [← Matrix.det_smul]
  exact finiteDet_real _ _ fun i j => integerPencil_real H a h T i.val j.val

def certificateDet (H : Fin m → Sq ℚ n) (q a : ℕ) : ℤ := finiteDet (integerTest H a q)

/-- Scaling by the product of input denominators never changes the nonzero test. -/
theorem certificateDet_ne_zero_iff (H : Fin m → Sq ℚ n) (a : ℕ) (h : q + r = n) :
    certificateDet H q a ≠ 0 ↔ (testPoly (diagPowers n m) (realFamily H)
      (probe m (r := r))).eval ((2 : ℝ) ^ a) ≠ 0 := by
  let E := complementEquiv h
  let T := testMatrix (affine (diagPowers n m) (realFamily H) ((2 : ℝ) ^ a))
    (probe m (r := r))
  have he : (certificateDet H q a : ℝ) =
      ((commonDen H : ℝ) ^ r • T.submatrix E E).det :=
    finiteDet_real _ _ (integerTest_real H a h)
  rw [Matrix.det_smul, det_submatrix_equiv_self] at he
  have hd : (commonDen H : ℝ) ≠ 0 := by exact_mod_cast (commonDen_pos H).ne'
  rw [testPoly_eval, ← Int.cast_ne_zero (α := ℝ), he]
  exact mul_ne_zero_iff.trans (and_iff_right (pow_ne_zero _ (pow_ne_zero _ hd)))

end FairPCA.Perturb
