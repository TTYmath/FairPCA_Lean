import FairPCA.ProjectionLocal

/-!
# How many degree drops can occur at once?

Before constructing the boundary product, project just the coefficients
in the eliminated variable. The signs of these m(d+1) polynomials recover
the support of every specialized slice, including the empty support of
a zero polynomial. Only polynomially many joint supports occur for fixed r.
-/
noncomputable section
namespace FairPCA.Projection
open Sample Polynomial SignQueries Critical
variable {r m d : ℕ}

def coefficientBlock (B : Family (r+1) m) (d : ℕ) : Family r (m*(d+1)) :=
  ⟨List.ofFn (fun j : Fin (m*(d+1)) =>
    let ij := finProdFinEquiv.symm j
    (.eq, (MvPolynomial.finSuccEquiv ℚ r (atomAt B ij.1).2).coeff ij.2.val)), by simp⟩

theorem coefficientBlock_degree {B : Family (r+1) m} (hd : B.Bounded d) :
    (coefficientBlock B d).Bounded d := by
  intro a ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective j
  simp only [Equiv.symm_apply_apply]
  by_cases h : (MvPolynomial.finSuccEquiv ℚ r (atomAt B i).2).coeff t.val = 0
  · simp [h]
  exact (Nat.le_add_right _ _).trans
    ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le _ _ h).trans
      (hd (atomAt B i) (List.get_mem _ _)))

theorem coefficientBlock_sign (B : Family (r+1) m) (x : Point r)
    (i : Fin m) (t : Fin (d+1)) :
    signAt (coefficientBlock B d) x (finProdFinEquiv (i,t)) =
      code ((family B x i).coeff t.val) := by
  have he : (atomAt (coefficientBlock B d) (finProdFinEquiv (i,t))).2 =
      (MvPolynomial.finSuccEquiv ℚ r (atomAt B i).2).coeff t.val := by
    simp only [atomAt,coefficientBlock,List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq,
      Equiv.symm_apply_apply]
  simp only [signAt,lifted,he,MvPolynomial.eval_map,family,slice,coeff_map]
  rfl

abbrev Profile (m : ℕ) := Fin m → Finset ℕ

def profile (B : Family (r+1) m) (x : Point r) : Profile m :=
  fun i => (family B x i).support

def readProfile (d : ℕ) (v : Pattern (m*(d+1))) : Profile m :=
  fun i => (Finset.univ.filter (fun t : Fin (d+1) => v (finProdFinEquiv (i,t)) ≠ 0)).image Fin.val

private theorem code_zero_iff (z : ℝ) : code z = 0 ↔ z = 0 := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · simp [code,h,h.not_gt,h.ne]
  · simp [code]
  · simp [code,h,h.ne']

theorem readProfile_signAt {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) :
    readProfile d (signAt (coefficientBlock B d) x) = profile B x := by
  funext i
  ext n
  simp only [readProfile,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    coefficientBlock_sign,Ne,code_zero_iff,profile,mem_support_iff]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ht
  · intro hn
    have hl := (le_natDegree_of_ne_zero hn).trans (family_degree hd x i)
    exact ⟨⟨n,Nat.lt_succ_of_le hl⟩,hn,rfl⟩

/-- A recursive call on the coefficient block suffices to enumerate the
joint supports. No representative points need to be returned. -/
theorem profiles_exact {B : Family (r+1) m} (hd : B.Bounded d)
    {L : List (Pattern (m*(d+1)))} (h : Exact (coefficientBlock B d) L) :
    ↑(L.toFinset.image (readProfile d)) = Set.range (profile B) := by
  ext v
  simp only [Finset.mem_coe,Finset.mem_image,List.mem_toFinset,h _,Set.mem_range]
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(readProfile_signAt hd x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,readProfile_signAt hd x⟩

theorem profile_count {B : Family (r+1) m} (hd : B.Bounded d) :
    (Set.range (profile B)).ncard ≤ cap r (m*(d+1)) d := by
  let L := realized (lifted (coefficientBlock B d))
  have h : Exact (coefficientBlock B d) L.toList := by
    intro v
    rw [Finset.mem_toList,mem_realized]
    rfl
  rw [← profiles_exact hd h,Set.ncard_coe_finset,Finset.toList_toFinset]
  exact Finset.card_image_le.trans (realized_card (lifted_degree (coefficientBlock_degree hd)))

end FairPCA.Projection
