import FairPCA.SignReadout

/-!
# Deterministic adaptive sign queries

Each round starts from at most three extensions per surviving pattern and
three extensions per retained row. Greedy integer Gram tests compress the
rows before querying, then compress them again on the recovered support.
All oracle replies in a batch are materialized once in an array.
-/

namespace FairPCA.SignQueries
variable {m D : ℕ} {α : Type}

def expand (L : List (Pattern m)) : List (Pattern (m+1)) :=
  (List.finRange 3 ×ˢ L).map (fun p => prepend p.1 p.2)

theorem expand_length (L : List (Pattern m)) : (expand L).length = 3*L.length := by
  rw [expand, List.length_map, List.length_product, List.length_finRange]

theorem expand_nodup {L : List (Pattern m)} (h : L.Nodup) : (expand L).Nodup := by
  refine ((List.nodup_finRange _).product h).map ?_
  rintro ⟨a,x⟩ ⟨b,y⟩ he
  exact Prod.ext (prepend_inj.mp he).1 (prepend_inj.mp he).2

theorem expand_set (L : List (Pattern m)) :
    (expand L).toFinset = candidates L.toFinset := by
  ext x
  simp [expand,candidates]

structure Frontier (m : ℕ) where
  patterns : List (Pattern m)
  rows : List (Pattern m)

def basisRows (S L : List (Pattern m)) := chooseRows (values S) L

def answerBatch (S L : List (Pattern m)) (q : Fin (basisRows S L).length → ℤ) :
    Frontier m :=
  let B := basisRows S L
  let T := readSupport S B.get q
  ⟨T, basisRows T B⟩

def stage (S L : List (Pattern m)) (oracle : Pattern m → ℤ) : Frontier m :=
  let B := basisRows S L
  let a := Array.ofFn (fun i : Fin B.length => oracle (B.get i))
  answerBatch S L (fun i => a[i.val]'(by simpa only [a,Array.size_ofFn] using i.isLt))

theorem stage_eq (S L : List (Pattern m)) (oracle : Pattern m → ℤ) :
    stage S L oracle = answerBatch S L (fun i => oracle ((basisRows S L).get i)) := by
  simp [stage]

structure Valid (X : Finset α) (σ : α → Pattern m) (p : Frontier m) : Prop where
  support : p.patterns.toFinset = X.image σ
  nodup : p.patterns.Nodup
  separates : Separates p.patterns.toFinset p.rows.get
  small : p.rows.length ≤ p.patterns.length

theorem Valid.size {X : Finset α} {σ : α → Pattern m} {p : Frontier m}
    (h : Valid X σ p) : p.patterns.length ≤ X.card := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.support]
  exact Finset.card_image_le

theorem stage_correct (X : Finset α) (σ : α → Pattern m)
    {S L : List (Pattern m)} {oracle : Pattern m → ℤ}
    {I : Type} [Fintype I] {R : I → Pattern m} (hs : Separates S.toFinset R)
    (hr : ∀ i, R i ∈ L) (hn : S.Nodup) (hx : ∀ x ∈ X, σ x ∈ S.toFinset)
    (hq : ∀ e, (oracle e : ℚ) = moment X σ e) :
    Valid X σ (stage S L oracle) := by
  let B := basisRows S L
  let q := fun i : Fin B.length => oracle (B.get i)
  let T := readSupport S B.get q
  have hB : Separates S.toFinset B.get := greedy_separates S L hs hr
  have hT : T.toFinset = X.image σ := readSupport_correct X σ hx hB
    (chooseRows_spec (values S) L).1 (fun i => hq (B.get i))
  have hsub : T.toFinset ⊆ S.toFinset := fun _ h =>
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  rw [stage_eq]
  change Valid X σ ⟨T, basisRows T B⟩
  exact ⟨hT,hn.filter _,greedy_separates T B (hB.mono hsub) (fun i => List.get_mem _ i),
    chooseRows_length (values T) B⟩

def compute : (m : ℕ) → (Pattern m → ℤ) → Frontier m
  | 0, o => stage [Fin.elim0] [Fin.elim0] o
  | m+1, o =>
    let p := compute m (fun e => o (prepend 0 e))
    stage (expand p.patterns) (expand p.rows) o

theorem compute_correct (X : Finset α) (σ : α → Pattern m) (oracle : Pattern m → ℤ)
    (hq : ∀ e, (oracle e : ℚ) = moment X σ e) :
    Valid X σ (compute m oracle) := by
  induction m with
  | zero =>
    rw [compute]
    apply stage_correct X σ (R := fun _ : Unit => blank) _ _ _ _ hq
    · simpa [blank] using base_separates
    · intro i; exact List.mem_cons_self
    · simp
    · intro x _; simp [Subsingleton.elim (σ x) (Fin.elim0 : Pattern 0)]
  | succ m ih =>
    let p := compute m (fun e => oracle (prepend 0 e))
    have hp : Valid X (fun x => drop (σ x)) p :=
      ih _ _ (fun e => (hq (prepend 0 e)).trans (moment_drop X σ e))
    change Valid X σ (stage (expand p.patterns) (expand p.rows) oracle)
    apply stage_correct X σ (R := liftRows p.rows.get) _ _ (expand_nodup hp.nodup) _ hq
    · rw [expand_set]; exact hp.separates.lift
    · intro i
      exact List.mem_map.mpr ⟨(i.1,p.rows.get i.2),List.mem_product.mpr
        ⟨List.mem_finRange _,List.get_mem _ _⟩,rfl⟩
    · intro x hx
      rw [expand_set,mem_candidates,hp.support]
      exact Finset.mem_image_of_mem _ hx

def decideSigns (oracle : Pattern m → ℤ) (accept : Pattern m → Bool) : Bool :=
  (compute m oracle).patterns.any accept

theorem decideSigns_correct (X : Finset α) (σ : α → Pattern m) (oracle : Pattern m → ℤ)
    (hq : ∀ e, (oracle e : ℚ) = moment X σ e) (accept : Pattern m → Bool) :
    decideSigns oracle accept = true ↔ ∃ x ∈ X, accept (σ x) = true := by
  rw [decideSigns, List.any_eq_true]
  simp only [← List.mem_toFinset, (compute_correct X σ oracle hq).support]
  simp

open Polynomial in
theorem decideSigns_roots (p : ℝ[X]) (f : Fin m → ℝ[X]) (accept : Pattern m → Bool) :
    decideSigns (fun e => tarski p.roots.toFinset (queryPoly f e)) accept = true ↔
      ∃ x ∈ p.roots.toFinset, accept (fun i => code ((f i).eval x)) = true :=
  decideSigns_correct p.roots.toFinset (fun x i => code ((f i).eval x)) _
    (fun e => (moment_queryPoly _ _ e).symm) accept


/-- A budget-checked batch, with the empty batch as fallback on an invalid transcript. -/
def stagePlan (k : ℕ) (S L : List (Pattern m)) : Strategy (Pattern m) (Frontier m) k :=
  if hk : (basisRows S L).length ≤ k then
    .ask (t := 0) (Fin (basisRows S L).length) (by simpa using hk) (basisRows S L).get
      (fun q => .done (answerBatch S L (fun i => (q i).num)))
  else .ask (t := 0) Empty (by simp) Empty.elim (fun _ => .done ⟨[],[]⟩)

theorem stagePlan_run {k : ℕ} (S L : List (Pattern m)) (oracle : Pattern m → ℤ)
    (hk : S.length ≤ k) :
    (stagePlan k S L).run (fun e => (oracle e : ℚ)) = stage S L oracle := by
  have h : (basisRows S L).length ≤ k := (chooseRows_length (values S) L).trans hk
  rw [stage_eq]
  simp [stagePlan, h, Strategy.run]

noncomputable def computePlan (D : ℕ) :
    (m : ℕ) → Strategy (Pattern m) (Frontier m) (budget D m)
  | 0 => stagePlan 1 [blank] [blank]
  | m+1 => (computePlan D m).extend (prepend 0)
      (fun p => stagePlan (3*D) (expand p.patterns) (expand p.rows))

theorem computePlan_run (X : Finset α) (σ : α → Pattern m) (oracle : Pattern m → ℤ)
    (hq : ∀ e, (oracle e : ℚ) = moment X σ e) (hX : X.card ≤ D) :
    (computePlan D m).run (fun e => (oracle e : ℚ)) = compute m oracle := by
  induction m with
  | zero => exact stagePlan_run [blank] [blank] oracle (le_refl 1)
  | succ m ih =>
    change ((computePlan D m).extend (prepend 0) (fun p =>
      stagePlan (3*D) (expand p.patterns) (expand p.rows))).run _ = _
    let o := fun e => oracle (prepend 0 e)
    have ho : ∀ e, (o e : ℚ) = moment X (fun x => drop (σ x)) e :=
      fun e => (hq (prepend 0 e)).trans (moment_drop X σ e)
    rw [Strategy.run_extend, ih _ o ho, compute]
    apply stagePlan_run
    rw [expand_length]
    exact Nat.mul_le_mul_left _ ((compute_correct X _ o ho).size.trans hX)

end FairPCA.SignQueries
