import FairPCA.BitTheorem

/-! Random access to any threshold of a whole or partial bisection.
Append a single one (the current midpoint), then read zeros indefinitely.
The same formula applies to every prefix and to the final output. -/
namespace FairPCA.Reply
open Bisection
variable {n m l : ℕ} {I : Type}

def View (p : Plan I I m) (bs : List Bool) (q : I) : Prop :=
  p.question bs = some q ∨ p.decode bs = some q

def bit (w : List Bool) (i : ℕ) := w[i]?.getD false

def fraction (w : List Bool) (k : ℕ) : ℚ :=
  ∑ i : Fin k, if bit w i.val then 1 / (2 : ℚ) ^ (i.val + 1) else 0

theorem frac_nonneg (w : List Bool) (k : ℕ) : 0 ≤ fraction w k := by
  apply Finset.sum_nonneg
  intro i _
  split <;> positivity

theorem frac_nil (k : ℕ) : fraction [] k = 0 := by simp [fraction,bit]

theorem frac_cons (b : Bool) (w : List Bool) (k : ℕ) :
    fraction (b::w) (k+1) = (if b then 1/2 else 0) + fraction w k / 2 := by
  unfold fraction
  rw [Fin.sum_univ_succ, Finset.sum_div]
  apply congrArg₂ (· + ·)
  · simp [bit]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, bit,List.getElem?_cons_succ]
    split
    · rw [pow_succ _ (_+1),div_div]
    · simp

theorem view_next {k : ℕ} (test : ℚ → I) (f : ℚ → Plan I I l)
    {a w : ℚ} {bs : List Bool} {q : I}
    (h : View ((bisect test k a w).next f) bs q) :
    let v := a + w * fraction (bs ++ [true]) k
    (bs.length < k ∧ q = test v) ∨
      (k ≤ bs.length ∧ View (f v) (bs.drop k) q) := by
  induction k generalizing a w bs with
  | zero => simpa [fraction,bisect,Plan.next] using h
  | succ k ih =>
    cases bs with
    | nil =>
      simp [View,bisect,Plan.next,Plan.question,Plan.decode] at h
      simp [frac_cons,frac_nil,← h,div_eq_mul_inv]
    | cons b bs =>
      have hg := ih (a := if b then a+w/2 else a) (w := w/2) (bs := bs)
        (by simpa only [View,bisect,Plan.next,Plan.question,Plan.decode] using h)
      have e : a + w * fraction ((b::bs) ++ [true]) (k+1) =
          (if b then a+w/2 else a) + w/2 * fraction (bs ++ [true]) k := by
        rw [List.cons_append,frac_cons]
        cases b <;> simp <;> ring
      simpa only [e,List.length_cons,List.drop_succ_cons,Nat.succ_lt_succ_iff,
        Nat.succ_le_succ_iff] using hg

abbrev Pos (n : ℕ) := Fin n × Fin n

def Sweep (l : ℕ) (z : List (Pos n)) (s : Thresholds n) (bs : List Bool)
    (q : Thresholds n) := View (Bisection.scan (z.map (entryStep l)) s) bs q

theorem sweep_next {x : Pos n} {z : List (Pos n)} {s q : Thresholds n} {bs : List Bool}
    (h : Sweep l (x::z) s bs q) :
    let v := raiseAt s (some x) (-2 + 4 * fraction (bs ++ [true]) l)
    (bs.length < l ∧ q = v) ∨ (l ≤ bs.length ∧ Sweep l z v (bs.drop l) q) :=
  view_next (k := l) (a := -2) (w := 4) (raiseAt s (some x))
    (fun a => Bisection.scan (z.map (entryStep l)) (raiseAt s (some x) a)) h

theorem untouched {z : List (Pos n)} {s q : Thresholds n} {bs : List Bool}
    (h : Sweep l z s bs q) (u : Index n) (hu : ∀ x ∈ z, u ≠ some x) :
    q u = s u := by
  induction z generalizing s bs with
  | nil =>
    cases bs <;> simp [Sweep,View,Bisection.scan,Plan.question,Plan.decode] at h
    rw [h]
  | cons x z ih =>
    rcases sweep_next h with ⟨_,rfl⟩ | ⟨_,h'⟩
    · simp [raiseAt,hu x (by simp)]
    · rw [ih h' (fun y hy => hu y (List.mem_cons_of_mem x hy))]
      simp [raiseAt,hu x (by simp)]

theorem entry {x : Pos n} {z : List (Pos n)} (y : List (Pos n))
    {s q : Thresholds n} {bs : List Bool} (h : Sweep l (y ++ x::z) s bs q)
    (hy : x ∉ y) (hz : x ∉ z) (hx : s (some x) = -2) :
    q (some x) = -2 + 4 * fraction ((bs ++ [true]).drop (y.length * l)) l := by
  induction y generalizing s bs with
  | nil =>
    have hp := frac_nonneg (bs ++ [true]) l
    simp only [List.nil_append] at h
    rcases sweep_next h with ⟨_,rfl⟩ | ⟨_,h'⟩
    · simp [raiseAt,hx,max_eq_right (show (-2:ℚ) ≤ -2 + 4 * fraction (bs ++ [true]) l by linarith)]
    · rw [untouched h' (some x) (fun a ha he => hz ((Option.some.inj he).symm ▸ ha))]
      simp [raiseAt,hx,max_eq_right (show (-2:ℚ) ≤ -2 + 4 * fraction (bs ++ [true]) l by linarith)]
  | cons u y ih =>
    simp only [List.mem_cons,not_or] at hy
    simp only [List.cons_append] at h
    rcases sweep_next h with ⟨hl,rfl⟩ | ⟨hl,h'⟩
    · have he : (bs ++ [true]).length ≤ (u::y).length * l := by
        simp only [List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
        omega
      rw [List.drop_eq_nil_of_le he,frac_nil]
      simp [raiseAt,hy.1,hx]
    · rw [ih h' hy.2 (by simp [raiseAt,hy.1,hx])]
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ l,← List.drop_drop,
        List.drop_append_of_le_length hl]


theorem split_range (i : Fin n) : ∃ L R : List (Fin n),
    List.finRange n = L ++ i::R ∧ L.length = i.val := by
  let z := List.finRange n
  have hi : i.val < z.length := by simp [z]
  refine ⟨z.take i.val,z.drop (i.val+1),?_, by simp [z]⟩
  have he := List.take_append_drop i.val z
  rw [List.drop_eq_getElem_cons hi,show z[i.val] = i from by apply Fin.ext; simp [z]] at he
  exact he.symm

theorem position (i j : Fin n) : ∃ L R : List (Pos n),
    (List.finRange n).product (List.finRange n) = L ++ (i,j)::R ∧
    L.length = i.val * n + j.val ∧ (i,j) ∉ L ∧ (i,j) ∉ R := by
  obtain ⟨a,b,ea,ha⟩ := split_range i
  obtain ⟨u,v,eu,hu⟩ := split_range j
  let z := List.finRange n
  let L := a.product z ++ u.map (Prod.mk i)
  let R := v.map (Prod.mk i) ++ b.product z
  have e : z.product z = L ++ (i,j)::R := by
    conv_lhs => arg 1; rw [show z = _ from ea]
    simp only [List.product,List.flatMap_append,List.flatMap_cons]
    rw [show z.map (Prod.mk i) = u.map (Prod.mk i) ++ (i,j)::v.map (Prod.mk i) from by
      rw [show z = _ from eu,List.map_append,List.map_cons]]
    simp [L,R,List.product]
  have hd : (z.product z).Nodup := (List.nodup_finRange n).product (List.nodup_finRange n)
  rw [e,List.nodup_append,List.nodup_cons] at hd
  refine ⟨L,R,e,?_,fun hm => hd.2.2 _ hm _ (by simp) rfl,hd.2.1.1⟩
  unfold L
  erw [List.length_append,List.length_product a z,List.length_map,ha,hu]
  simp [z]

def thresholds (n : ℕ) (R : ℚ) (m l : ℕ) (bs : List Bool) : Thresholds n
  | none => -R + (2*R)*fraction (bs ++ [true]) m
  | some (i,j) =>
    -2 + 4 * fraction ((bs ++ [true]).drop (m + (i.val*n+j.val)*l)) l

theorem view_search {R : ℚ} {q : Thresholds n} {bs : List Bool}
    (h : View (search n R m l) bs q) :
    q = thresholds n R m l bs := by
  have hh := view_next (k := m) (a := -R) (w := 2*R) (init n)
    (fun v => Bisection.scan (entries n l) (init n v)) h
  funext u
  rcases hh with ⟨hl,rfl⟩ | ⟨hl,ht⟩
  · rcases u with _ | ⟨i,j⟩
    · rfl
    · have he : (bs ++ [true]).length ≤ m + (i.val*n+j.val)*l := by
        simp only [List.length_append,List.length_cons,List.length_nil]; omega
      simp [init,thresholds,List.drop_eq_nil_of_le he,frac_nil]
  · have hs : Sweep l ((List.finRange n).product (List.finRange n))
        (init n (-R + 2 * R * fraction (bs ++ [true]) m)) (bs.drop m) q := ht
    rcases u with _ | ⟨i,j⟩
    · exact untouched hs none (by simp)
    · obtain ⟨L,T,e,hL,hl₁,hl₂⟩ := position i j
      rw [e] at hs
      rw [entry L hs hl₁ hl₂ rfl,hL,thresholds, ← List.drop_drop,
        List.drop_append_of_le_length hl]

end FairPCA.Reply

