import FairPCA.SignRows

/-! # Exact reconstruction and compression of sign rows

Given a separating family on a candidate list, the answers to its moment
queries determine every multiplicity. The next round needs only a subset
of these rows. Linear independence on the retained patterns bounds its size.
-/
noncomputable section
namespace FairPCA.SignQueries
variable {m D : ℕ} {α I : Type} [Fintype I]
variable {S : Finset (Pattern m)} {R : I → Pattern m}

def Separates.weights (h : Separates S R) (t : Pattern m) : I → ℚ :=
  if ht : t ∈ S then (h t ht).choose else 0

def Separates.count (h : Separates S R) (q : I → ℚ) (t : Pattern m) :=
  ∑ i, h.weights t i * q i

def Separates.decode (h : Separates S R) (q : I → ℚ) :=
  S.filter fun t => h.count q t ≠ 0

theorem Separates.count_correct (h : Separates S R) (X : Finset α) (σ : α → Pattern m)
    (hσ : ∀ x ∈ X, σ x ∈ S) {t : Pattern m} (ht : t ∈ S) :
    h.count (fun i => moment X σ (R i)) t = ((X.filter (fun x => σ x = t)).card : ℚ) := by
  simp only [count, weights, dif_pos ht, moment, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_boole]
  exact Finset.sum_congr rfl fun x hx => (h t ht).choose_spec (σ x) (hσ x hx)

theorem Separates.decode_correct (h : Separates S R) (X : Finset α) (σ : α → Pattern m)
    (hσ : ∀ x ∈ X, σ x ∈ S) :
    h.decode (fun i => moment X σ (R i)) = X.image σ := by
  ext t
  rw [decode, Finset.mem_filter, Finset.mem_image]
  by_cases ht : t ∈ S
  · rw [h.count_correct X σ hσ ht, and_iff_right ht, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero,
      Finset.card_pos]
    simp [Finset.Nonempty]
  · exact iff_of_false (fun h => ht h.1) (by
      rintro ⟨x,hx,rfl⟩
      exact ht (hσ x hx))

/-- The type of the retained index set can vary from one reply to another. -/
structure State (m D : ℕ) where
  support : Finset (Pattern m)
  size : support.card ≤ D
  index : Type
  [finite : Fintype index]
  rows : index → Pattern m
  small : Fintype.card index ≤ support.card
  separates : Separates support rows

attribute [instance] State.finite

theorem Separates.compress (h : Separates S R) (hD : S.card ≤ D) :
    ∃ p : State m D, p.support = S ∧
      ∃ a : p.index → I, Function.Injective a ∧ p.rows = R ∘ a := by
  let v : I → (↥S → ℚ) := fun i t => row (R i) t.val
  obtain ⟨J,a,ha,hspan,hind⟩ := exists_linearIndependent' ℚ v
  letI : Fintype J := Fintype.ofInjective a ha
  have hsmall : Fintype.card J ≤ S.card := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using hind.fintype_card_le_finrank
  have hsep : Separates S (R ∘ a) := by
    intro t ht
    obtain ⟨c,hc⟩ := h t ht
    have hmem : ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
      rw [hspan]
      exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c,rfl⟩
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    refine ⟨d, fun x hx => ?_⟩
    have hdx := congrFun hd ⟨x,hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, v] at hdx
    exact hdx.trans (hc x hx)
  exact ⟨⟨S,hD,J,R ∘ a,hsmall,hsep⟩,rfl,a,ha,rfl⟩

/-- Impossible replies cannot increase the bound on subsequent queries. -/
def trim (D : ℕ) (T : Finset (Pattern m)) := if T.card ≤ D then T else ∅

theorem trim_card (D : ℕ) (T : Finset (Pattern m)) : (trim D T).card ≤ D := by
  unfold trim
  split <;> simp_all

theorem trim_subset (D : ℕ) (T : Finset (Pattern m)) : trim D T ⊆ T := by
  unfold trim
  split <;> simp

def Separates.update (h : Separates S R) (D : ℕ) (q : I → ℚ) : State m D :=
  ((h.mono ((trim_subset D (h.decode q)).trans (Finset.filter_subset _ _))).compress
    (trim_card D (h.decode q))).choose

theorem Separates.update_support (h : Separates S R) (D : ℕ) (q : I → ℚ) :
    (h.update D q).support = trim D (h.decode q) :=
  ((h.mono ((trim_subset D (h.decode q)).trans (Finset.filter_subset _ _))).compress
    (trim_card D (h.decode q))).choose_spec.1

theorem Separates.update_correct (h : Separates S R) (X : Finset α) (σ : α → Pattern m)
    (hX : X.card ≤ D) (hσ : ∀ x ∈ X, σ x ∈ S) :
    (h.update D (fun i => moment X σ (R i))).support = X.image σ := by
  rw [h.update_support, h.decode_correct X σ hσ, trim, if_pos (Finset.card_image_le.trans hX)]

end FairPCA.SignQueries
