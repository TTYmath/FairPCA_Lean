import FairPCA.SignProjection
import FairPCA.ProjectionLocalSample
import FairPCA.ProjectionLocalEntry
import FairPCA.ProjectionAuxiliary

/-!
# A projection width independent of the trailing dimension

The coefficient signs from the auxiliary construction choose a pair
(z, n) of integers. They are the number of identically vanishing factors
and the degree of the product of the remaining factors. Each pair gives a
single sampler formula. All (m+1)(md+1) pairs can be included in advance,
even if some of the corresponding sets are empty.
-/
noncomputable section
namespace FairPCA.Projection
open Sample SignQueries
open scoped Classical
variable {r m d : ℕ}

abbrev Branch (m d : ℕ) := Fin (m+1) × Fin (m*d+1)

def branchSet (B : Family (r+1) m) (z : Branch m d) : Set (Point r) :=
  {x | zeroFactors (fiber (Rat.castHom ℝ) x B) = z.1.val ∧
    (product (fiber (Rat.castHom ℝ) x B)).natDegree = z.2.val}

theorem branch_cover {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) :
    ∃ z : Branch m d, x ∈ branchSet B z := by
  let s := fiber (Rat.castHom ℝ) x B
  have hz : zeroFactors s ≤ m := (zeroFactors_le s).trans (fiber_length _ _ B).le
  have hn : (product s).natDegree ≤ m*d :=
    (product_degree s (fiber_degree _ _ hd)).trans (Nat.mul_le_mul_right d (fiber_length _ _ B).le)
  exact ⟨(⟨_,Nat.lt_succ_of_le hz⟩,⟨_,Nat.lt_succ_of_le hn⟩),rfl,rfl⟩

theorem branch_transfer {B : Family (r+1) m} (hd : B.Bounded d) {x y : Point r}
    (h : signAt (coefficientBlock (candidates B) (m*d)) x =
      signAt (coefficientBlock (candidates B) (m*d)) y) (z : Branch m d)
    (hx : x ∈ branchSet B z) : y ∈ branchSet B z := by
  refine ⟨?_,?_⟩
  · rw [← index_correct hd, ← h, index_correct hd]
    exact hx.1
  · rw [← recover_product_degree hd, ← h, recover_product_degree hd]
    exact hx.2

theorem branch_sampler (B : Family (r+1) m) (z : Branch m d) :
    LocalPoly (branchSet B z) (sampler B) ∧
      ∀ x ∈ branchSet B z, (sampler B x).natDegree = 2*z.2.val+3 := by
  have hp : LocalPoly (branchSet B z) (fun x => product (fiber (Rat.castHom ℝ) x B)) := by
    refine (slice_local ((marked B.atoms).coeff z.1.val)).congr (fun x hx => ?_)
    rw [marked_slice, ← hx.1, auxiliary_coeff]
  have hr := radius_local hp (fun _ _ => product_ne_zero _) z.2.val (fun _ hx => hx.2)
  have hb := (hp.mul (LocalPoly.X.sub (LocalPoly.C hr))).mul
    (LocalPoly.X.sub (LocalPoly.C hr.neg))
  refine ⟨hb.mul hb.derivative, fun x hx => ?_⟩
  rw [sampler, sample, sampleAt_degree, hx.2]

private theorem branch_tests {B : Family (r+1) m} (hd : B.Bounded d) (z : Branch m d)
    (e : Pattern m) :
    ∃ T : Finset (Poly r), T.card ≤ 2*(2*(m*d)+4) ∧
      ∀ x ∈ branchSet B z, ∀ y ∈ branchSet B z,
      (∀ p ∈ T, code (value p x) = code (value p y)) → signatures B x e = signatures B y e := by
  obtain ⟨hf, hn⟩ := branch_sampler B z
  have hl (x) (_ : x ∈ branchSet B z) :
      Cramer.bound (sampler B x) (queryPoly (family B x) e) ≤
        2*(m*d) + 3*(2*(m*d)+3) + 1 := by
    obtain ⟨a,b⟩ := query_bounds hd x e
    unfold Cramer.bound
    omega
  obtain ⟨T,hT,ht⟩ := local_signature_tests hf (query_local B e) hn
    (fun x _ => sample_ne_zero _) hl
  exact ⟨T,by have := z.2.isLt; omega,fun x hx y hy hxy =>
    congrArg (Int.cast : ℤ → ℚ) (ht x hx y hy hxy)⟩

def widthCap (m d rows : ℕ) := (m+1)*(m*d+1) * (1 + rows * (2*(2*(m*d)+4)))

private theorem from_tests (B : Family (r+1) m) (S : List (Pattern m)) (T : Finset (Poly r))
    (h : ∀ x y, (∀ p ∈ T, code (value p x) = code (value p y)) →
      ∀ i, signatures B x ((globalRows S).get i) = signatures B y ((globalRows S).get i)) :
    ∃ P : Data B S, P.width = T.card := by
  let tests : Family r T.card :=
    ⟨List.ofFn (fun i : Fin T.card => (.eq, (T.equivFin.symm i).val)), by simp⟩
  have he (x : Point r) (p : T) :
      signAt tests x (T.equivFin p) = code (value p.val x) := by
    have hp : (atomAt tests (T.equivFin p)).2 = p.val := by simp [atomAt,tests]
    simp only [signAt,lifted,hp,MvPolynomial.eval_map]
    rfl
  refine ⟨⟨T.card,tests,fun z i =>
    signatures B (Function.invFun (signAt tests) z) ((globalRows S).get i),?_⟩,rfl⟩
  intro x i
  apply h _ x _ i
  intro p hp
  rw [← he _ ⟨p,hp⟩, ← he x ⟨p,hp⟩, Function.apply_invFun_apply (f := signAt tests)]

theorem projection_width {B : Family (r+1) m} (hd : B.Bounded d) (S : List (Pattern m)) :
    ∃ P : Data B S, P.width ≤ widthCap m d (globalRows S).length := by
  let C := coefficientBlock (candidates B) (m*d)
  let F := Finset.univ.image (fun i => (atomAt C i).2)
  have hF : F.card ≤ (m+1)*(m*d+1) := Finset.card_image_le.trans (by simp)
  let I := Fin (globalRows S).length
  choose T ht hh using fun z (i : I) => branch_tests hd z ((globalRows S).get i)
  let U := fun z => Finset.univ.biUnion (T z)
  have hU (z) : (U z).card ≤ (globalRows S).length * (2*(2*(m*d)+4)) := by
    simpa [I] using Finset.card_biUnion_le_card_mul Finset.univ (T z)
      (2*(2*(m*d)+4)) (fun i _ => ht z i)
  let V := F ∪ Finset.univ.biUnion U
  have hV : V.card ≤ widthCap m d (globalRows S).length := by
    unfold widthCap
    rw [Nat.mul_add, Nat.mul_one]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add hF ?_)
    simpa [Branch] using Finset.card_biUnion_le_card_mul Finset.univ U _ (fun z _ => hU z)
  suffices ∃ P : Data B S, P.width = V.card from
    this.imp (fun _ he => he.le.trans hV)
  apply from_tests
  intro x y hxy i
  have he : signAt C x = signAt C y := by
    funext j
    simp only [signAt,lifted,MvPolynomial.eval_map]
    exact hxy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  obtain ⟨z,hz⟩ := branch_cover hd x
  refine hh z i x hz y (branch_transfer hd he z hz) (fun p hp => hxy _ ?_)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_,Finset.mem_univ z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩⟩)

end FairPCA.Projection

