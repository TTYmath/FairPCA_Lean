import FairPCA.SignProducts
import FairPCA.VolumeDet

/-!
# Computable selection of separating rows

The independence test is an integer Gram determinant, evaluated by the
verified Faddeev–LeVerrier recurrence. The list traversal makes exactly
one decision per candidate row. The accepted vectors remain independent
and span all vectors seen so far, including when the column list is empty.
-/

namespace FairPCA.SignQueries
open Matrix
variable {m n : ℕ} {α : Type}

def overQ (v : Fin n → ℤ) : Fin n → ℚ := fun j => v j

def independent (v : Fin m → Fin n → ℤ) : Bool :=
  let A := Matrix.of v
  decide (VolumeSearch.FL.det (A * Aᵀ) ≠ 0)

private theorem rows_iff {M : Matrix (Fin m) (Fin n) ℚ} :
    LinearIndependent ℚ M.row ↔ Fintype.card (Fin m) = M.rank := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_row]
  rfl

theorem independent_iff (v : Fin m → Fin n → ℤ) :
    independent v = true ↔ LinearIndependent ℚ (fun i => overQ (v i)) := by
  let A := Matrix.of v
  have h : ((A * Aᵀ).det : ℚ) =
      ((A.map (Int.castRingHom ℚ)) * (A.map (Int.castRingHom ℚ))ᵀ).det := by
    rw [Int.cast_det]
    change ((A * Aᵀ).map (Int.castRingHom ℚ)).det = _
    rw [Matrix.map_mul, Matrix.transpose_map]
  simp only [independent, decide_eq_true_eq, VolumeSearch.FL.det_correct]
  change (A * Aᵀ).det ≠ 0 ↔ LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).row
  rw [← Int.cast_ne_zero (α := ℚ), h, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit,
    rows_iff, Matrix.rank_self_mul_transpose, rows_iff]

def chooseRows (v : α → Fin n → ℤ) : List α → List α
  | [] => []
  | x::xs =>
    let t := chooseRows v xs
    if independent (fun i => v ((x::t).get i)) then x::t else t

def listRows (v : α → Fin n → ℤ) (l : List α) : Fin l.length → Fin n → ℚ :=
  fun i => overQ (v (l.get i))

theorem listRows_cons (v : α → Fin n → ℤ) (x : α) (l : List α) :
    listRows v (x::l) = (Fin.cons (overQ (v x)) (listRows v l) : Fin (l.length + 1) → _) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; rfl
  | succ j => rw [Fin.cons_succ]; rfl

theorem chooseRows_sublist (v : α → Fin n → ℤ) (l : List α) :
    (chooseRows v l).Sublist l := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    rw [chooseRows]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

theorem chooseRows_spec (v : α → Fin n → ℤ) (l : List α) :
    LinearIndependent ℚ (listRows v (chooseRows v l)) ∧
    ∀ x ∈ l, overQ (v x) ∈ Submodule.span ℚ (Set.range (listRows v (chooseRows v l))) := by
  induction l with
  | nil =>
    letI : IsEmpty (Fin (chooseRows v []).length) := ⟨fun i => Fin.elim0 i⟩
    exact ⟨linearIndependent_empty_type, by simp⟩
  | cons x xs ih =>
    let t := chooseRows v xs
    by_cases h : independent (fun i => v ((x::t).get i)) = true
    · have e : chooseRows v (x::xs) = x::t := by rw [chooseRows]; exact if_pos h
      rw [e]
      refine ⟨(independent_iff _).mp h, ?_⟩
      intro y hy
      rw [listRows_cons]
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Submodule.subset_span ⟨0,Fin.cons_zero ..⟩
      · refine Submodule.span_mono ?_ (ih.2 _ hy)
        rintro _ ⟨i,rfl⟩
        exact ⟨i.succ, Fin.cons_succ ..⟩
    · have e : chooseRows v (x::xs) = t := by rw [chooseRows]; exact if_neg h
      rw [e]
      have hx : overQ (v x) ∈ Submodule.span ℚ (Set.range (listRows v t)) := by
        by_contra hn
        apply h
        apply (independent_iff _).mpr
        change LinearIndependent ℚ (listRows v (x::t))
        rw [listRows_cons, linearIndependent_finCons]
        exact ⟨ih.1,hn⟩
      exact ⟨ih.1, fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx) (ih.2 y)⟩

theorem chooseRows_length (v : α → Fin n → ℤ) (l : List α) :
    (chooseRows v l).length ≤ n := by
  simpa only [Fintype.card_fin, Module.finrank_pi] using
    (chooseRows_spec v l).1.fintype_card_le_finrank

def valZ (s : Fin 3) : ℤ := if s = 1 then 1 else if s = 2 then -1 else 0

def rowZ (e x : Pattern m) : ℤ := ∏ i, valZ (x i) ^ (e i).val

theorem rowZ_cast (e x : Pattern m) : (rowZ e x : ℚ) = row e x := by
  simp only [rowZ, row, Int.cast_prod, Int.cast_pow]
  apply Finset.prod_congr rfl
  intro i _
  have h (a : Fin 3) : (valZ a : ℚ) = val a := by
    unfold valZ val
    split_ifs <;> norm_num
  rw [h]

def values (S : List (Pattern m)) (e : Pattern m) (j : Fin S.length) : ℤ := rowZ e (S.get j)

theorem values_overQ (S : List (Pattern m)) (e : Pattern m) (j : Fin S.length) :
    overQ (values S e) j = row e (S.get j) := rowZ_cast _ _

/-- Compress any collection covering a separating family, without enumerating
all possible exponents on the new pattern space. -/
theorem greedy_separates {I : Type} [Fintype I] (S L : List (Pattern m))
    {R : I → Pattern m} (h : Separates S.toFinset R) (hr : ∀ i, R i ∈ L) :
    Separates S.toFinset (chooseRows (values S) L).get := by
  let v := values S
  let T := chooseRows v L
  intro t ht
  obtain ⟨c,hc⟩ := h t ht
  have hmem : ∑ i, c i • overQ (v (R i)) ∈ Submodule.span ℚ (Set.range (listRows v T)) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((chooseRows_spec v L).2 _ (hr i))
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  refine ⟨d,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
  have he := congrFun hd j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, listRows, v, values_overQ] at he
  exact he.trans (hc _ hx)

end FairPCA.SignQueries
