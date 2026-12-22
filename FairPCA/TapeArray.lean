import FairPCA.TapeRead

/-! Array and sparse term access without padding the input. -/
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

variable {A : Type} {f : A → W}

theorem readFlat (hf : Skips f) {l : α → List A} {t : α → W}
    (h : Fast c (fun a => (l a).flatMap f ++ t a)) {n : α → ℕ} (hn : N c n)
    (hl : ∀ a, n a ≤ (l a).length) :
    Fast c (fun a => ((l a).drop (n a)).flatMap f ++ t a) := by
  refine Fast.bounded (fun a i => ((l a).drop i).flatMap f ++ t a) hn
    (by simpa using h) ?_ h.length ?_
  · let D := {p : α × ℕ // p.2 < n p.1}
    have hh (p : D) : p.val.2 < (l p.val.1).length := p.property.trans_le (hl _)
    refine hf (x := fun p => (l p.val.1).get ⟨_, hh p⟩) ((Fast.input _).congr ?_)
    intro p
    change ((l p.val.1).drop p.val.2).flatMap f ++ _ = _
    rw [List.drop_eq_getElem_cons (hh p)]
    simp only [List.flatMap_cons,List.append_assoc,List.get_eq_getElem]
  · intro a i _
    have e := congrArg List.length (congrArg (List.flatMap f)
      (List.take_append_drop i (l a)))
    simp only [List.flatMap_append,List.length_append] at e
    simp only [List.length_append]
    omega

theorem array_flat {m : ℕ} (f : A → W) (v : Fin m → A) :
    Header.array f v = (List.ofFn v).flatMap f := by
  induction m with
  | zero => simp [Header.array]
  | succ m ih => simp [Header.array, List.ofFn_succ, ih]

theorem skipArray (hf : Skips f) {m : α → ℕ} (hm : N c m)
    {v : ∀ a, Fin (m a) → A} {t : α → W}
    (h : Fast c (fun a => Header.array f (v a) ++ t a)) : Fast c t := by
  simp only [array_flat] at h
  refine (readFlat hf h hm (by simp)).congr fun a => ?_
  rw [List.drop_eq_nil_of_le (show (List.ofFn (v a)).length ≤ m a by simp)]
  rfl

theorem getArray (hf : Skips f) {m : α → ℕ}
    {v : ∀ a, Fin (m a) → A} {t : α → W}
    (h : Fast c (fun a => Header.array f (v a) ++ t a))
    {i : ∀ a, Fin (m a)} (hi : Key c i) :
    ∃ u : α → W, Fast c (fun a => f (v a (i a)) ++ u a) := by
  simp only [array_flat] at h
  have hh (a : α) : (i a).val < (List.ofFn (v a)).length := by simp
  refine ⟨fun a => ((List.ofFn (v a)).drop ((i a).val+1)).flatMap f ++ t a,
    (readFlat hf h hi.val fun a => (hh a).le).congr fun a => ?_⟩
  rw [List.drop_eq_getElem_cons (hh a)]
  simp only [List.flatMap_cons,List.append_assoc,List.getElem_ofFn,Fin.eta]

theorem skipsArray (hf : Skips f) (m : ℕ) : Skips (Header.array f (n := m)) := by
  intro β d x t h
  exact skipArray hf (m := fun _ => m) (Fast.const _ _) h

variable {k : ℕ}

theorem skipTerm (k : ℕ) : Skips (Header.monomial (k := k)) := by
  intro β d x t h
  simp only [Header.monomial,List.append_assoc] at h
  exact skipsArray skipUnary k (skipRat h)

theorem sparse_marked : Header.sparse (k := k) = marked Header.monomial := by
  funext l
  induction l <;> simp_all [Header.sparse,marked]

theorem skipSparse (k : ℕ) : Skips (Header.sparse (k := k)) := by
  rw [sparse_marked]
  intro β d x t h
  exact (splitMarked (skipTerm _) h).2

theorem getTerm {l : α → Sparse k} {t : α → W}
    (h : Fast c (fun a => Header.sparse (l a) ++ t a))
    {i : ∀ a, Fin (l a).length} (hi : Key c i) :
    ∃ u : α → W, Fast c (fun a => Header.monomial ((l a).get (i a)) ++ u a) := by
  rw [sparse_marked] at h
  refine ⟨fun a => marked Header.monomial ((l a).drop ((i a).val+1)) ++ t a, ?_⟩
  apply Fast.tail (b := fun _ => true)
  refine (readMarked (skipTerm _) h hi.val).second.congr fun a => ?_
  rw [List.drop_eq_getElem_cons (i a).isLt]
  simp [marked]

theorem matrix_binary {m : ℕ} (v : Sq ℚ m) : Header.matrix v = Binary.mat v := by
  have e {I : Type} {n : ℕ} (g : I → W) (z : Fin n → I) :
      Header.array g z = Binary.vector (fun i => g (z i)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Header.array,Binary.vector,ih]
  unfold Header.matrix Binary.mat
  simp only [e, rational_eq]

theorem readCount {w t : α → W} {n : α → ℕ} (hn : N c n)
    (h : Fast c (fun a => w a ++ t a)) (hw : ∀ a, Layout.Count (w a) (n a)) :
    Fast c t := by
  choose l hl he using hw
  simp only [he,← rational_eq] at h
  have hr := readFlat skipRat h hn fun a => (hl a).symm.le
  exact hr.congr fun a => by rw [List.drop_eq_nil_of_le (hl a).le]; rfl

theorem array_binary {n : ℕ} (v : Fin k → Sq ℚ n) :
    Header.array Header.matrix v = Binary.vector (fun i => Binary.mat (v i)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Header.array,Binary.vector,matrix_binary,ih]


end FairPCA.Machine.Uniform

