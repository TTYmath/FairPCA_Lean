import FairPCA.SignGreedy

/-!
# Reading support with integer determinants

Prepend the Tarski replies to the independent query rows. On their span
the new coordinate is the sum of values on the sample, with multiplicity.
The row indicating a single pattern with first coordinate zero increases
rank exactly when that pattern occurs. This avoids solving a linear system.
-/

namespace FairPCA.SignQueries
variable {m r : ℕ} {α : Type}

def augmented (S : List (Pattern m)) (R : Fin r → Pattern m)
    (q : Fin r → ℤ) (i : Fin r) : Fin (S.length+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) (q i) (values S (R i))

def probe (S : List (Pattern m)) (t : Pattern m) : Fin (S.length+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) 0 (fun j => if S.get j = t then 1 else 0)

def occurs (S : List (Pattern m)) (R : Fin r → Pattern m) (q : Fin r → ℤ)
    (t : Pattern m) : Bool :=
  independent (Fin.cons (α := fun _ => Fin (S.length+1) → ℤ)
    (probe S t) (augmented S R q))

def readSupport (S : List (Pattern m)) (R : Fin r → Pattern m) (q : Fin r → ℤ) :=
  S.filter (occurs S R q)

variable {S : List (Pattern m)} {R : Fin r → Pattern m} {q : Fin r → ℤ}

theorem augmented_independent
    (hi : LinearIndependent ℚ (fun i => overQ (values S (R i)))) (q : Fin r → ℤ) :
    LinearIndependent ℚ (fun i => overQ (augmented S R q i)) := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℚ ℚ (Fin.succ (n := S.length)))
  have he : (LinearMap.funLeft ℚ ℚ (Fin.succ (n := S.length))) ∘
      (fun i => overQ (augmented S R q i)) = fun i => overQ (values S (R i)) := by
    funext i j
    change overQ (augmented S R q i) j.succ = _
    simp only [overQ, augmented, Fin.cons_succ]
  rw [he]
  exact hi

theorem occurs_iff (hi : LinearIndependent ℚ (fun i => overQ (values S (R i))))
    (q : Fin r → ℤ) (t : Pattern m) :
    occurs S R q t = true ↔ overQ (probe S t) ∉
      Submodule.span ℚ (Set.range (fun i => overQ (augmented S R q i))) := by
  unfold occurs
  rw [independent_iff]
  have he : (fun i => overQ (Fin.cons (α := fun _ => Fin (S.length+1) → ℤ)
      (probe S t) (augmented S R q) i)) =
      Fin.cons (α := fun _ => Fin (S.length+1) → ℚ)
        (overQ (probe S t)) (fun i => overQ (augmented S R q i)) := by
    funext i
    cases i using Fin.cases <;> simp
  rw [he, linearIndependent_finCons, and_iff_right (augmented_independent hi q)]

theorem probe_span_iff (S : List (Pattern m)) (R : Fin r → Pattern m) (q : Fin r → ℤ)
    (t : Pattern m) :
    overQ (probe S t) ∈ Submodule.span ℚ (Set.range (fun i => overQ (augmented S R q i))) ↔
      ∃ c : Fin r → ℚ, (∑ i, c i * q i) = 0 ∧
        ∀ x ∈ S.toFinset, ∑ i, c i * row (R i) x = if x = t then 1 else 0 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  have h₀ : (∑ i, c i • overQ (augmented S R q i)) 0 = overQ (probe S t) 0 ↔
      (∑ i, c i * q i) = 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, overQ, augmented, probe,
      Fin.cons_zero, Int.cast_zero]
  have hj (j : Fin S.length) :
      (∑ i, c i • overQ (augmented S R q i)) j.succ = overQ (probe S t) j.succ ↔
        ∑ i, c i * row (R i) (S.get j) = if S.get j = t then 1 else 0 := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, overQ, augmented, probe,
      Fin.cons_succ, values, rowZ_cast, Int.cast_ite, Int.cast_zero, Int.cast_one]
  constructor
  · intro h
    refine ⟨h₀.mp (congrFun h 0), ?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact (hj j).mp (congrFun h _)
  · rintro ⟨h,hc⟩
    funext j
    cases j using Fin.cases with
    | zero => exact h₀.mpr h
    | succ j => exact (hj j).mpr (hc _ (List.mem_toFinset.mpr (List.get_mem _ _)))

theorem occurs_correct (X : Finset α) (σ : α → Pattern m)
    (hσ : ∀ x ∈ X, σ x ∈ S.toFinset)
    (hs : Separates S.toFinset R)
    (hi : LinearIndependent ℚ (fun i => overQ (values S (R i))))
    (hq : ∀ i, (q i : ℚ) = moment X σ (R i)) {t : Pattern m} (ht : t ∈ S.toFinset) :
    occurs S R q t = true ↔ t ∈ X.image σ := by
  have hmass (c : Fin r → ℚ)
      (hc : ∀ x ∈ S.toFinset, ∑ i, c i * row (R i) x = if x = t then 1 else 0) :
      ∑ i, c i * q i = ((X.filter (fun x => σ x = t)).card : ℚ) := by
    simp only [hq, moment, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_boole]
    exact Finset.sum_congr rfl fun x hx => hc _ (hσ x hx)
  have hp : ((X.filter (fun x => σ x = t)).card : ℚ) ≠ 0 ↔ t ∈ X.image σ := by
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
    simp [Finset.Nonempty]
  rw [occurs_iff hi, probe_span_iff, ← hp]
  constructor
  · intro hn hz
    obtain ⟨c,hc⟩ := hs t ht
    exact hn ⟨c,(hmass c hc).trans hz,hc⟩
  · rintro hn ⟨c,hz,hc⟩
    exact hn ((hmass c hc).symm.trans hz)

theorem readSupport_correct (X : Finset α) (σ : α → Pattern m)
    (hσ : ∀ x ∈ X, σ x ∈ S.toFinset)
    (hs : Separates S.toFinset R)
    (hi : LinearIndependent ℚ (fun i => overQ (values S (R i))))
    (hq : ∀ i, (q i : ℚ) = moment X σ (R i)) :
    (readSupport S R q).toFinset = X.image σ := by
  ext t
  simp only [readSupport, List.mem_toFinset, List.mem_filter]
  by_cases ht : t ∈ S
  · rw [and_iff_right ht, occurs_correct X σ hσ hs hi hq (List.mem_toFinset.mpr ht)]
  · refine iff_of_false (fun h => ht h.1) ?_
    intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact ht (List.mem_toFinset.mp (hσ x hx))

end FairPCA.SignQueries
