-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformCode.lean.
import FairPCA.Machine.Tape
import FairPCA.Machine.DenseCode

/-! Self-delimiting arrays with explicit indices. -/
namespace FairPCA.Machine.Uniform
open Tape

theorem split_frame {x y s t : W} (h : pair x s = pair y t) : x = y ∧ s = t := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,List.append_cancel_left h⟩
    | cons => simp [pair,frame] at h
  | cons a x ih =>
    cases y with
    | nil => simp [pair,frame] at h
    | cons b y =>
      simp only [pair,frame,List.cons_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg₂ List.cons h.1 (ih h.2).1,(ih h.2).2⟩

theorem pack_inj : Function.Injective pack := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons x xs => cases x <;> simp [pack, frame] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [pack, frame] at h
    | cons y ys =>
      obtain ⟨he,hp⟩ := split_frame (x := x) (y := y) (s := pack xs) (t := pack ys) h
      exact congrArg₂ List.cons he (ih hp)

class Code (ι : Type) where
  word : ι → W
  inj : Function.Injective word
  elems : List ι
  nodup : elems.Nodup
  mem : ∀ i, i ∈ elems

export Code (word)
abbrev elems (ι : Type) [Code ι] := Code.elems (ι := ι)

variable {ι κ : Type} [Code ι] [Code κ]

instance (n : ℕ) : Code (Fin n) where
  word i := Binary.unary i.val
  inj := by
    intro i j h
    have he := congrArg List.length h
    apply Fin.ext
    simpa [Binary.unary] using he
  elems := List.finRange n
  nodup := List.nodup_finRange n
  mem i := List.mem_finRange i

instance : Code Bool where
  word b := [b]
  inj := by intro i j; simp
  elems := [false,true]
  nodup := by decide
  mem := by decide

instance : Code (ι × κ) where
  word p := pair (word p.1) (word p.2)
  inj := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := split_frame h
    exact Prod.ext (Code.inj h₁) (Code.inj h₂)
  elems := (elems ι).product (elems κ)
  nodup := Code.nodup.product Code.nodup
  mem i := List.mem_product.mpr ⟨Code.mem _,Code.mem _⟩

instance : Code (Option ι) where
  word x := x.elim [false] fun i => true :: word i
  inj := by
    rintro (_|i) (_|j) h
    · rfl
    · cases h
    · cases h
    · exact congrArg some (Code.inj (List.cons.inj h).2)
  elems := none :: (elems ι).map some
  nodup := List.nodup_cons.mpr ⟨by simp, Code.nodup.map (fun _ _ h => Option.some.inj h)⟩
  mem := by
    rintro (_|i)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,Code.mem _,rfl⟩)

instance : Code (ι ⊕ κ) where
  word := Sum.elim (fun i => false :: word i) (fun j => true :: word j)
  inj := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Code.inj (List.cons.inj h).2)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Code.inj (List.cons.inj h).2)
  elems := (elems ι).map Sum.inl ++ (elems κ).map Sum.inr
  nodup := List.nodup_append.mpr ⟨Code.nodup.map (fun _ _ h => Sum.inl.inj h),
    Code.nodup.map (fun _ _ h => Sum.inr.inj h), by
      intro x hx y hy heq
      subst y
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,_,he⟩ := List.mem_map.mp hy
      cases he⟩
  mem := by
    rintro (i|j)
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨i,Code.mem _,rfl⟩))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨j,Code.mem _,rfl⟩))

def table (f : ι → W) := pack ((elems ι).map fun i => pair (word i) (f i))
def mat (A : Matrix ι ι ℚ) := table fun i => table fun j => Binary.rational (A i j)

theorem table_inj : Function.Injective (table (ι := ι)) := by
  intro f g h
  have he := List.map_inj_left.mp (pack_inj h)
  exact funext fun i => (split_frame (he i (Code.mem i))).2

end FairPCA.Machine.Uniform
