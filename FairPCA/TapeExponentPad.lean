import FairPCA.MinorSearch

/-! # Fixed-length tuples for the perturbation determinant

We extend a matrix by identity rows outside a selected subset. This allows
the tape program to enumerate all tuples and all original coordinates,
without constructing dependent subtypes or computing binomial coefficients.
-/

namespace FairPCA.Perturb
open Matrix

variable {n q m : ℕ}

/-- Additional rows are identity rows. The other rows may be dense. -/
def pad {I : Type} [DecidableEq I] (P : I → Prop) [DecidablePred P]
    (M : Matrix I I ℚ) : Matrix I I ℚ :=
  Matrix.of fun i j => if P i then M i j else (1 : Matrix I I ℚ) i j

theorem pad_det {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    (P : I → Prop) [DecidablePred P] (M : Matrix I I ℚ) (e : J → I)
    (hi : Function.Injective e) (hp : ∀ i, P i ↔ i ∈ Set.range e) :
    (pad P M).det = (M.submatrix e e).det := by
  classical
  let K := {i // i ∉ Set.range e}
  let E : J ⊕ K ≃ I := ((Equiv.ofInjective e hi).sumCongr (Equiv.refl K)).trans
    (Equiv.sumCompl (fun i => i ∈ Set.range e))
  have hl (j : J) : E (.inl j) = e j := rfl
  have hr (i : K) : E (.inr i) = i.val := rfl
  have h : (pad P M).submatrix E E = fromBlocks (M.submatrix e e)
      (M.submatrix e (fun i : K => i.val)) 0 1 := by
    ext i j
    cases i with
    | inl i =>
      have hpi := (hp (e i)).mpr ⟨i,rfl⟩
      cases j <;> simp [pad, hl, hr, hpi]
    | inr i =>
      have hpi : ¬ P i.val := mt (hp _).mp i.property
      cases j with
      | inl j =>
        have hij : i.val ≠ e j := fun he => i.property ⟨_, he.symm⟩
        simp [pad, hl, hr, hpi, one_apply, hij]
      | inr j => simp [pad, hr, hpi, one_apply, Subtype.val_inj]
  rw [← det_submatrix_equiv_self E, h, det_fromBlocks_zero₂₁, det_one, mul_one]

abbrev Tuple (n q : ℕ) := Fin q → Fin n

def tuple (S : Samples n q) : Tuple n q := S.val.orderEmbOfFin (sample_size S)

theorem tuple_range (S : Samples n q) : Set.range (tuple S) = ↑S.val :=
  Finset.range_orderEmbOfFin _ _

theorem tuple_injective : Function.Injective (tuple (n := n) (q := q)) := by
  intro S T he
  exact Subtype.ext (Finset.coe_injective ((tuple_range S).symm.trans
    ((congrArg Set.range he).trans (tuple_range T))))

def valid (u : Tuple n q) := ∀ i j, i < j → u i < u j
instance (u : Tuple n q) : Decidable (valid u) := by unfold valid; infer_instance

theorem valid_iff (u : Tuple n q) : valid u ↔ u ∈ Set.range tuple := by
  constructor
  · intro h
    have hm : StrictMono u := fun {i j} hij => h i j hij
    let S := Finset.univ.image u
    have hs : S.card = q := by
      rw [show S = _ from rfl, Finset.card_image_of_injective _ hm.injective,
        Finset.card_univ, Fintype.card_fin]
    let s : Samples n q := ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩⟩
    exact ⟨s,(Finset.orderEmbOfFin_unique hs (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x))
      hm).symm⟩
  · rintro ⟨S,rfl⟩ i j hij
    exact (S.val.orderEmbOfFin (sample_size S)).strictMono hij

theorem tuple_list (S : Samples n q) : List.ofFn (tuple S) = S.val.sort (· ≤ ·) := by
  apply List.ext_get (by simp [sample_size S])
  intro i hi hj
  simp [tuple, Finset.orderEmbOfFin_apply]

def kept (u : Tuple n q) (i : Fin n) := ∀ t, u t ≠ i
instance (u : Tuple n q) (i : Fin n) : Decidable (kept u i) := by unfold kept; infer_instance

theorem kept_iff (S : Samples n q) (i : Fin n) :
    kept (tuple S) i ↔ i ∈ Set.range (fun j : ↥(S.valᶜ) => j.val) := by
  have h : kept (tuple S) i ↔ i ∉ Set.range (tuple S) := by simp [kept, Set.mem_range]
  rw [h, tuple_range]
  simp

def tuplePencil (H : Fin m → Sq ℚ n) (a : ℕ) (u : Tuple n q) : Sq ℚ n :=
  Matrix.of fun i j => ∑ t, (integerFamily H a t i j : ℚ) *
    (nodeCoeff (List.ofFn u) t.val : ℚ)

def tupleTest (H : Fin m → Sq ℚ n) (a q : ℕ) : Matrix (Tuple n q) (Tuple n q) ℚ :=
  pad valid (Matrix.of fun u v => (pad (kept v) (tuplePencil H a u)).det)

theorem finiteDet_rat {ι : Type} [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι ℤ) (N : Matrix ι ι ℚ) (he : ∀ i j, (M i j : ℚ) = N i j) :
    (finiteDet M : ℚ) = N.det := by
  rw [finiteDet_correct]
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact he i j

theorem tupleTest_det (H : Fin m → Sq ℚ n) (a q : ℕ) :
    (certificateDet H q a : ℚ) = (tupleTest H a q).det := by
  unfold tupleTest
  rw [pad_det _ _ tuple tuple_injective valid_iff]
  apply finiteDet_rat
  intro T S
  simp only [integerTest, of_apply, submatrix_apply]
  rw [pad_det _ _ _ Subtype.val_injective (kept_iff S)]
  apply finiteDet_rat
  intro i j
  simp [tuplePencil, integerPencil, probeZ, tuple_list]

end FairPCA.Perturb
