import FairPCA.ProjectionProfiles
import FairPCA.ProjectionProduct

/-!
# A common list of candidate products

Multiplication takes place before choosing the trailing coordinates.
The m+1 coefficients of this product in U have total degree at most md.
Testing the signs of their coefficients in the eliminated variable gives
(m+1)(md+1) rational polynomial tests of degree at most md. The first
nonempty support identifies the required product even on zero fibers.
-/
noncomputable section
namespace FairPCA.Projection
open Sample Polynomial SignQueries
variable {r m d : ℕ}

def marked (s : List (Systems.Relation × Poly r)) : Polynomial (Poly r) :=
  (s.map (fun a => X + C a.2)).prod

theorem marked_degree {s : List (Systems.Relation × Poly r)}
    (h : ∀ a ∈ s, a.2.totalDegree ≤ d) (i : ℕ) :
    ((marked s).coeff i).totalDegree ≤ s.length*d := by
  induction s generalizing i with
  | nil =>
    simp only [marked,List.map_nil,List.prod_nil,coeff_one]
    split <;> simp
  | cons a s ih =>
    have hc := h a (List.mem_cons_self ..)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have he : marked (a :: s) = (X+C a.2) * marked s := rfl
    rw [he, add_mul, coeff_add, coeff_C_mul, List.length_cons, Nat.succ_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact (hb i).trans (Nat.le_add_right _ _)
    · rw [Nat.add_comm]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hc (hb i))

def candidates (B : Family (r+1) m) : Family (r+1) (m+1) :=
  ⟨List.ofFn (fun i : Fin (m+1) => (.eq, (marked B.atoms).coeff i.val)), by simp⟩

theorem candidates_degree {B : Family (r+1) m} (hd : B.Bounded d) :
    (candidates B).Bounded (m*d) := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  simpa only [B.count] using marked_degree (s := B.atoms) hd i.val

theorem candidate_tests_degree {B : Family (r+1) m} (hd : B.Bounded d) :
    (coefficientBlock (candidates B) (m*d)).Bounded (m*d) :=
  coefficientBlock_degree (candidates_degree hd)

private def specialize (x : Point r) : Poly (r+1) →+* ℝ[X] :=
  (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x)).comp
    (MvPolynomial.finSuccEquiv ℚ r).toRingEquiv.toRingHom

theorem marked_slice (B : Family (r+1) m) (x : Point r) (i : ℕ) :
    slice (Rat.castHom ℝ) x ((marked B.atoms).coeff i) =
      (auxiliary (fiber (Rat.castHom ℝ) x B)).coeff i := by
  change specialize x _ = _
  rw [← coeff_map]
  simp only [marked, auxiliary, fiber, Polynomial.map_list_prod, List.map_map,
    Function.comp_def, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rfl

theorem candidate_slice (B : Family (r+1) m) (x : Point r) (i : Fin (m+1)) :
    family (candidates B) x i = (auxiliary (fiber (Rat.castHom ℝ) x B)).coeff i.val := by
  rw [← marked_slice]
  simp only [family,candidates,atomAt,List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]

def readIndex (d : ℕ) (v : Pattern ((m+1)*(m*d+1))) : ℕ :=
  sInf {i | ∃ hi : i < m+1, readProfile (m*d) v ⟨i,hi⟩ ≠ ∅}

theorem index_correct {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) :
    readIndex (m := m) d (signAt (coefficientBlock (candidates B) (m*d)) x) =
      zeroFactors (fiber (Rat.castHom ℝ) x B) := by
  unfold readIndex
  rw [readProfile_signAt (candidates_degree hd) x]
  let s := fiber (Rat.castHom ℝ) x B
  apply IsLeast.csInf_eq
  constructor
  · have hz := zeroFactors_le s
    rw [show s.length = m from fiber_length _ _ _] at hz
    refine ⟨Nat.lt_succ_of_le hz, ?_⟩
    rw [profile, candidate_slice, Ne, support_eq_empty]
    exact (auxiliary_first s).1
  · rintro i ⟨hi, h⟩
    rw [profile, candidate_slice, Ne, support_eq_empty] at h
    exact (auxiliary_first s).2 h

theorem recover_product {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) :
    slice (Rat.castHom ℝ) x ((marked B.atoms).coeff
      (readIndex (m := m) d (signAt (coefficientBlock (candidates B) (m*d)) x))) =
      product (fiber (Rat.castHom ℝ) x B) := by
  rw [index_correct hd, marked_slice, auxiliary_coeff]

/-- The same signs give the specialized degree used in the root bound. -/
def readProductDegree (d : ℕ) (v : Pattern ((m+1)*(m*d+1))) : ℕ :=
  let z := readIndex (m := m) d v
  if hz : z < m+1 then (readProfile (m*d) v ⟨z,hz⟩).max.unbotD 0 else 0

theorem recover_product_degree {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) :
    readProductDegree (m := m) d (signAt (coefficientBlock (candidates B) (m*d)) x) =
      (product (fiber (Rat.castHom ℝ) x B)).natDegree := by
  let s := fiber (Rat.castHom ℝ) x B
  have hz := zeroFactors_le s
  rw [show s.length = m from fiber_length _ _ _] at hz
  simp only [readProductDegree,index_correct hd,
    readProfile_signAt (candidates_degree hd),profile,candidate_slice,auxiliary_coeff]
  exact dif_pos (Nat.lt_succ_of_le hz)

end FairPCA.Projection

