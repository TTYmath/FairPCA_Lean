import FairPCA.TapeChartTuple

/-! # Uniform enumeration of all correction charts for fixed k

For each admissible count pair, enumerate a rectangular array of coordinates
with k+1 entries per row. Only the first min(n,k+1) entries matter. Each
invalid row represents the initial segment instead. Every valid choice has
a preimage, so the possible duplicates do not change existential tests.
-/

namespace FairPCA.Machine.Uniform
open Perturb Small ChartData
open scoped Classical

variable {k q : ℕ} {α : Type} {c : Ctx α}

namespace ChartCode

section Index
variable {n : ℕ}

def increasing (x : Tuple n (k+1)) : Prop :=
  ∀ i j, i < j → j.val < n → x i < x j

instance (x : Tuple n (k+1)) : Decidable (increasing x) := by
  unfold increasing
  infer_instance

def initial (x : Tuple n (k+1)) (i : Fin (min n (k+1))) : Fin n :=
  x (i.castLE (min_le_right _ _))

theorem strict {x : Tuple n (k+1)} (h : increasing x) : StrictMono (initial x) :=
  fun {_ j} hij => h _ _ hij (lt_of_lt_of_le j.isLt (min_le_left _ _))

def rowChart (x : Tuple n (k+1)) : Fin (min n (k+1)) ↪o Fin n :=
  if h : increasing x then OrderEmbedding.ofStrictMono (initial x) (strict h)
  else Fin.castLEOrderEmb (min_le_left _ _)

theorem rowChart_apply (x : Tuple n (k+1)) (i : Fin (min n (k+1))) :
    rowChart x i = if increasing x then initial x i else i.castLE (min_le_left _ _) := by
  by_cases h : increasing x <;> simp [rowChart,h]

theorem rowChart_surjective (hn : 0 < n) :
    Function.Surjective (rowChart (n := n) (k := k)) := by
  intro f
  let x := fun j : Fin (k+1) =>
    if h : j.val < min n (k+1) then f ⟨j.val,h⟩ else (⟨0,hn⟩ : Fin n)
  have hi : increasing x := by
    intro i j hij hj
    have hj' := lt_min hj j.isLt
    have hi' := lt_trans (show i.val < j.val from hij) hj'
    simp only [x,dif_pos hi',dif_pos hj']
    exact f.strictMono hij
  refine ⟨x,?_⟩
  ext i
  rw [rowChart_apply, if_pos hi]
  simp only [initial,x,Fin.val_castLE,dif_pos i.isLt]

def row (x : Tuple n (q * (k+1))) (i : Fin q) : Tuple n (k+1) :=
  fun j => x (finProdFinEquiv (i,j))

def index (p : ↥(correctionPairs k))
    (x : Tuple n ((p.val.1+p.val.2)*(k+1))) : SystemIndex n k :=
  ⟨p,fun i => imageEquiv _ _ (rowChart (row x i))⟩

theorem onto (hn : 0 < n) (I : SystemIndex n k) :
    ∃ x : Tuple n ((I.1.val.1+I.1.val.2)*(k+1)), index I.1 x = I := by
  obtain ⟨p,t⟩ := I
  choose y hy using fun i => rowChart_surjective (k := k) hn ((imageEquiv _ _).symm (t i))
  let x : Tuple n ((p.val.1+p.val.2)*(k+1)) := fun j =>
    y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  refine ⟨x,?_⟩
  have he (i : Fin (p.val.1+p.val.2)) : row x i = y i := by
    funext j
    simp only [row,x,Equiv.symm_apply_apply]
  simp [index,he,hy]

end Index

variable {n : α → ℕ}

theorem increasing_fast (hn : N c n) {x : ∀ a, Tuple (n a) (k+1)}
    (hx : TupleAccess.Read c x) : Fast c (fun a => [decide (increasing (x a))]) := by
  unfold increasing
  refine TupleAccess.fixedAll _ fun i => TupleAccess.fixedAll _ fun j => ?_
  by_cases h : i < j
  · have ht := (N.fixed c j.val).lt hn
    refine (ht.cond ((hx i).val.lt (hx j).val) (Fast.const c [true])).congr fun a => ?_
    by_cases hj : j.val < n a <;> simp [h,hj]
  · simpa [h] using Fast.const c [true]

theorem row_fast {x : ∀ a, Tuple (n a) (q*(k+1))} (hx : TupleAccess.Read c x)
    {i : α → Fin q} (hi : Key c i) : TupleAccess.Read c (fun a => row (x a) (i a)) := by
  intro j
  have hj : Key c (fun a => finProdFinEquiv (i a,j)) :=
    (N.fixed c j.val).add ((N.fixed c (k+1)).mul hi.val)
  exact hx.get hj

theorem rowChart_fast (hn : N c n) {x : ∀ a, Tuple (n a) (k+1)}
    (hx : TupleAccess.Read c x) {j : ∀ a, Fin (min (n a) (k+1))} (hj : Key c j) :
    Key c (fun a => rowChart (x a) (j a)) := by
  have hj' : Key c (fun a => (j a).castLE (min_le_right _ _)) := hj
  have h := (increasing_fast hn hx).cond (hx.get hj') hj
  refine h.congr fun a => ?_
  simp only [rowChart_apply,decide_eq_true_eq]
  split <;> rfl

theorem access (hn : N c n) (p : ↥(correctionPairs k))
    {x : ∀ a, Tuple (n a) ((p.val.1+p.val.2)*(k+1))}
    (hx : TupleAccess.Read c x) : ChartAccess c (fun a => index p (x a)) := by
  refine ⟨N.fixed c p.val.1,N.fixed c p.val.2,?_,?_⟩
  · intro β d r hr i j hi hj
    let t := fun b => Fin.castAdd p.val.2 (i b)
    have ht : Key d t := hi
    change Key d (fun b => ((imageEquiv _ _).symm
      (imageEquiv _ _ (rowChart (row (x (r b)) (t b))))) (j b))
    simp only [Equiv.symm_apply_apply]
    exact rowChart_fast (hn.pull hr) (row_fast (hx.pull hr) ht) hj
  · intro β d r hr i j hi hj
    let t := fun b => Fin.natAdd p.val.1 (i b)
    have ht : Key d t := (N.fixed d p.val.1).add hi.val
    change Key d (fun b => ((imageEquiv _ _).symm
      (imageEquiv _ _ (rowChart (row (x (r b)) (t b))))) (j b))
    simp only [Equiv.symm_apply_apply]
    exact rowChart_fast (hn.pull hr) (row_fast (hx.pull hr) ht) hj

end ChartCode

/-- Existential quantification over charts costs polynomial tape time
whenever the test on a chart is uniform in the coordinate accesses. -/
theorem existsChart {n : α → ℕ} (hn : N c n) (hpos : ∀ a, 0 < n a)
    (F : ∀ a, SystemIndex (n a) k → Prop)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ I : ∀ b, SystemIndex (n (r b)) k, ChartAccess d I →
        Fast d (fun b => [decide (F (r b) (I b))])) :
    Fast c (fun a => [decide (∃ I, F a I)]) := by
  let G := fun a (p : ↥(correctionPairs k)) => ∃ x, F a (ChartCode.index p x)
  refine (Fast.anyFixed G ?_).congr ?_
  · intro p
    refine (Fast.anyTuple hn ((p.val.1+p.val.2)*(k+1))
      (fun a x => F a (ChartCode.index p x)) ?_).congr ?_
    · intro β d r hr x hx
      exact body r hr _ (ChartCode.access (hn.pull hr) p hx)
    · intro a
      simp only [List.cons.injEq,decide_eq_decide, G, iff_self, and_self]
  intro a
  have he : (∃ p : ↥(correctionPairs k), ∃ x, F a (ChartCode.index p x)) ↔ ∃ I, F a I := by
    constructor
    · rintro ⟨p,x,ht⟩
      exact ⟨_,ht⟩
    · rintro ⟨I,ht⟩
      obtain ⟨x,hx⟩ := ChartCode.onto (hpos a) I
      exact ⟨I.1,x,by rw [hx]; exact ht⟩
  simp [G,he]

end FairPCA.Machine.Uniform
