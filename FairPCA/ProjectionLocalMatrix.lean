import FairPCA.ProjectionLocal

/-!
# Projection tests for a rational matrix on one specialization stratum

On the set where each entry has one rational expression, the coefficients
of both characteristic polynomials at X and at -X also have such expressions.
One polynomial sign per coefficient suffices, even if the matrix is singular.
-/
noncomputable section
namespace FairPCA.Projection
open Polynomial SignQueries
variable {r n : ℕ} {s : Set (Point r)}

private def localScalars (s : Set (Point r)) : Subring (Point r → ℝ) where
  carrier := {f | LocalRat s f}
  zero_mem' := LocalRat.zero
  one_mem' := LocalRat.one
  add_mem' := fun hf hg => LocalRat.add hf hg
  mul_mem' := fun hf hg => LocalRat.mul hf hg
  neg_mem' := fun hf => LocalRat.neg hf

private def evalLocal (s : Set (Point r)) (x : Point r) : localScalars s →+* ℝ :=
  (Pi.evalRingHom (fun _ : Point r => ℝ) x).comp (localScalars s).subtype

theorem LocalRat.det {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Point r → Matrix ι ι ℝ} (ha : ∀ i j, LocalRat s (fun x => A x i j)) :
    LocalRat s (fun x => (A x).det) := by
  let B : Matrix ι ι (localScalars s) := Matrix.of fun i j => ⟨fun x => A x i j,ha i j⟩
  have he : B.det.val = fun x => (A x).det :=
    funext fun x => (evalLocal s x).map_det B
  rw [← he]
  exact B.det.property

private theorem sign_of_code {x y : ℝ} (h : code x = code y) :
    SignType.sign x = SignType.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all [code,sign_pos,sign_neg] <;> split at h <;> contradiction

private theorem variation_tests (p : Polynomial (localScalars s)) (hd : p.natDegree ≤ n) :
    ∃ T : Finset (Poly r), T.card ≤ n+1 ∧
      ∀ x ∈ s, ∀ y ∈ s, (∀ a ∈ T, code (value a x) = code (value a y)) →
        (p.map (evalLocal s x)).signVariations = (p.map (evalLocal s y)).signVariations := by
  have h (i : Fin (n+1)) := LocalRat.test (f := (p.coeff i.val).val) (p.coeff i.val).property
  choose tests ht using h
  refine ⟨Finset.univ.image tests, Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx y hy hxy
  let a := p.map (evalLocal s x)
  let b := p.map (evalLocal s y)
  have hs (i : ℕ) : SignType.sign (a.coeff i) = SignType.sign (b.coeff i) := by
    simp only [a,b,coeff_map]
    by_cases hi : i ≤ n
    · let j : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
      exact (ht j x hx).trans ((sign_of_code (hxy _ (Finset.mem_image_of_mem tests
        (Finset.mem_univ j)))).trans (ht j y hy).symm)
    · simp only [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (Nat.lt_of_not_ge hi)),map_zero]
  have hu : a.support = b.support := by
    ext i
    rw [mem_support_iff,mem_support_iff,Ne,Ne,← sign_eq_zero_iff,
      ← sign_eq_zero_iff (a := b.coeff i),hs]
  have he : a.degree = b.degree := congrArg Finset.max hu
  have hl : SignType.sign ∘ a.coeff = SignType.sign ∘ b.coeff := funext hs
  change a.signVariations = b.signVariations
  simp only [signVariations,coeffList,List.map_map,he,hl]

theorem local_matrix_tests {A : Point r → Sq ℝ n}
    (ha : ∀ i j, LocalRat s (fun x => A x i j)) (hs : ∀ x ∈ s, (A x).IsSymm) :
    ∃ T : Finset (Poly r), T.card ≤ 2*(n+1) ∧
      ∀ x ∈ s, ∀ y ∈ s, (∀ p ∈ T, code (value p x) = code (value p y)) →
        Hermite.signature (A x) = Hermite.signature (A y) := by
  let B : Sq (localScalars s) n := Matrix.of fun i j => ⟨fun x => A x i j,ha i j⟩
  have he (x : Point r) : B.map (evalLocal s x) = A x := rfl
  have hd : B.charpoly.natDegree ≤ n := by simp [Matrix.charpoly_natDegree_eq_dim]
  obtain ⟨T,ht,hT⟩ := variation_tests B.charpoly hd
  obtain ⟨U,hu,hU⟩ := variation_tests (n := n) (B.charpoly.comp (-X))
    (by simpa only [natDegree,degree_comp_neg_X] using hd)
  refine ⟨T ∪ U, (Finset.card_union_le _ _).trans (by omega),?_⟩
  intro x hx y hy hxy
  have h := hT x hx y hy (fun p hp => hxy p (Finset.mem_union_left _ hp))
  have k := hU x hx y hy (fun p hp => hxy p (Finset.mem_union_right _ hp))
  simp only [Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X,← Matrix.charpoly_map,
    he] at h k
  rw [Sample.signature_eq_variations (hs x hx),Sample.signature_eq_variations (hs y hy),h,k]

end FairPCA.Projection
