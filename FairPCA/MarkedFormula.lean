import FairPCA.ProjectionAuxWidth

/-! # Polynomial sampler and query on each degree branch

A common power of the leading coefficient clears the root-radius
denominators. The resulting sampler can be evaluated on all points of
a rational grid, even where the selected degree branch is invalid. -/
noncomputable section
namespace FairPCA.Projection.Marked
open Sample SignQueries Polynomial
variable {r m d : ℕ}

def candidate (B : Family (r+1) m) (i : ℕ) : Polynomial (Poly r) :=
  MvPolynomial.finSuccEquiv ℚ r ((marked B.atoms).coeff i)

def test (B : Family (r+1) m) (z : Branch m d) : Poly r :=
  (candidate B z.1.val).coeff z.2.val

def guardNum {R : Type} [CommRing R] (p : R[X]) (a : ℕ) :=
  (∑ i : Fin a, ((p.coeff a)^2 + (p.coeff i.val)^2)) + (p.coeff a)^2

def border {R : Type} [CommRing R] (p : R[X]) (a : ℕ) : R[X] :=
  p * (C ((p.coeff a)^2)*X - C (guardNum p a)) *
      (C ((p.coeff a)^2)*X + C (guardNum p a))

def sam (B : Family (r+1) m) (z : Branch m d) : Polynomial (Poly r) :=
  let h := border (candidate B z.1.val) z.2.val
  h * derivative h

def qry (B : Family (r+1) m) (e : Pattern m) : Polynomial (Poly r) :=
  queryPoly (fun i => MvPolynomial.finSuccEquiv ℚ r (atomAt B i).2) e

abbrev ev (x : Point r) := MvPolynomial.eval₂Hom (Rat.castHom ℝ) x

theorem candidate_map (B : Family (r+1) m) (z : Branch m d) {x : Point r}
    (hx : x ∈ branchSet B z) :
    (candidate B z.1.val).map (ev x) = product (fiber (Rat.castHom ℝ) x B) := by
  change slice _ _ _ = _
  rw [marked_slice, ← hx.1, auxiliary_coeff]

theorem qry_map (B : Family (r+1) m) (e : Pattern m) (x : Point r) :
    (qry B e).map (ev x) = queryPoly (family B x) e := by
  rw [qry,map_queryPoly]
  rfl

theorem guardNum_spec (p : ℝ[X]) (hp : p ≠ 0) :
    guardNum p p.natDegree = p.leadingCoeff^2 * radius p := by
  have hl := leadingCoeff_ne_zero.mpr hp
  rw [guardNum,coeff_natDegree,radius,mul_add,mul_one,Finset.mul_sum,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

theorem border_spec (s : Tests ℝ) :
    border (product s) (product s).natDegree =
      C ((product s).leadingCoeff^4) * boundary s (radius (product s)) := by
  rw [border,boundary,guardNum_spec _ (product_ne_zero _),coeff_natDegree]
  simp only [_root_.map_mul,_root_.map_neg,_root_.map_pow]
  ring

theorem border_map {R S : Type} [CommRing R] [CommRing S] (p : R[X]) (a : ℕ) (φ : R →+* S) :
    (border p a).map φ = border (p.map φ) a := by
  simp only [border,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_add,map_C,map_X]
  simp only [guardNum,coeff_map,_root_.map_pow,_root_.map_add,map_sum]

theorem sam_map (B : Family (r+1) m) (z : Branch m d) {x : Point r}
    (hx : x ∈ branchSet B z) :
    ∃ c : ℝ, c ≠ 0 ∧ (sam B z).map (ev x) = C c * sampler B x := by
  let s := fiber (Rat.castHom ℝ) x B
  refine ⟨(product s).leadingCoeff^8,pow_ne_zero _ (leadingCoeff_ne_zero.mpr (product_ne_zero s)),?_⟩
  simp only [sam,Polynomial.map_mul,← derivative_map,border_map,candidate_map _ _ hx,← hx.2,
    border_spec,derivative_C_mul,sampler,sample,sampleAt]
  simp only [_root_.map_pow]
  unfold s
  ring

theorem sam_degree (B : Family (r+1) m) (z : Branch m d) {x : Point r}
    (hx : x ∈ branchSet B z) :
    ((sam B z).map (ev x)).natDegree = 2*z.2.val+3 := by
  obtain ⟨c,hc,he⟩ := sam_map B z hx
  rw [he,natDegree_C_mul hc,sampler,sample,sampleAt_degree,hx.2]

theorem signature (B : Family (r+1) m) (z : Branch m d) (e : Pattern m) {x : Point r}
    (hx : x ∈ branchSet B z) :
    (Hermite.signature (Hermite.matrix ((sam B z).map (ev x)) ((qry B e).map (ev x))) : ℚ) =
      signatures B x e := by
  obtain ⟨c,hc,he⟩ := sam_map B z hx
  rw [he,qry_map,signatures,queryMatrix,Hermite.signature_matrix,Hermite.signature_matrix,
    roots_C_mul _ hc]

theorem candidate_degree {B : Family (r+1) m} (hd : B.Bounded d) (i : ℕ) :
    (candidate B i).natDegree ≤ m*d := by
  rw [candidate,MvPolynomial.natDegree_finSuccEquiv]
  apply (MvPolynomial.degreeOf_le_totalDegree _ _).trans
  simpa only [B.count] using marked_degree (s := B.atoms) hd i

theorem qry_degree {B : Family (r+1) m} (hd : B.Bounded d) (e : Pattern m) :
    (qry B e).natDegree ≤ 2*(m*d) := by
  apply queryPoly_degree _ e
  intro i
  rw [MvPolynomial.natDegree_finSuccEquiv]
  exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans (hd _ (List.get_mem _ _))

theorem border_degree {R : Type} [CommRing R] (p : R[X]) (a : ℕ) :
    (border p a).natDegree ≤ p.natDegree+2 := by
  have h (u : R) : (C u * X).natDegree ≤ 1 :=
    natDegree_mul_le.trans (by simp [natDegree_X_le])
  unfold border
  rw [show p.natDegree+2 = (p.natDegree+1)+1 by omega]
  refine natDegree_mul_le.trans (Nat.add_le_add (b := p.natDegree+1) (d := 1)
    (natDegree_mul_le.trans (Nat.add_le_add (b := p.natDegree) (d := 1) le_rfl ((natDegree_sub_le _ _).trans ?_)))
    ((natDegree_add_le _ _).trans ?_))
  · exact max_le (h _) (by simp)
  · exact max_le (h _) (by simp)

theorem sam_bound {B : Family (r+1) m} (hd : B.Bounded d) (z : Branch m d) :
    (sam B z).natDegree ≤ 2*(m*d)+3 := by
  have hb := (border_degree (candidate B z.1.val) z.2.val).trans
    (Nat.add_le_add_right (candidate_degree hd _) _)
  exact natDegree_mul_le.trans ((Nat.add_le_add hb (natDegree_derivative_le _)).trans (by omega))

end FairPCA.Projection.Marked
