-- Adapted from SmoothedSDPLean, SmoothedSDP/DetEncoding.lean.
import FairPCA.Machine.UniformSliceMatrix
import FairPCA.Machine.WordAggregate

/-!
# Reading arbitrary indexed rational matrices

Recover the ordered keys and the order of the matrix from the word alone.
All length estimates also apply to the empty matrix and to long index keys.
-/
namespace FairPCA.Machine.Uniform
open Tape

namespace Grid
theorem pack_bound {α : Type} (xs : List α) (f : α → W) {b : ℕ}
    (h : ∀ x, (f x).length ≤ b) :
    (pack (xs.map f)).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [List.map_cons, pack_cons, pair_length, List.length_cons, Nat.succ_mul xs.length]
    have := h u
    omega

end Grid
namespace Dense
variable {I : Type} [Code I]

theorem elems_length (I : Type) [Code I] [Fintype I] : (elems I).length = Fintype.card I := by
  have he := congrArg Finset.card (elems_univ I)
  rw [Finset.card_univ] at he
  exact he

theorem table_pair_le (f : I → W) (i : I) :
    2 * (word i).length + 1 + (f i).length ≤ (table f).length := by
  rw [← pair_length]
  exact member_length (xs := (elems I).map (fun i => pair (word i) (f i)))
    (List.mem_map.mpr ⟨i, Code.mem i,rfl⟩)

theorem table_entry_le (f : I → W) (i : I) : (f i).length ≤ (table f).length :=
  (Nat.le_add_left _ _).trans (table_pair_le f i)

theorem matrix_entry_le (A : Matrix I I ℚ) (i j : I) :
    ratBinarySize (A i j) ≤ (mat A).length := by
  rw [← Binary.rational_length]
  exact (table_entry_le (fun j => Binary.rational (A i j)) j).trans
    (table_entry_le (fun i => table fun j => Binary.rational (A i j)) i)

theorem key_le (A : Matrix I I ℚ) (i : I) : (word i).length ≤ (mat A).length := by
  have h := table_pair_le (fun i => table fun j => Binary.rational (A i j)) i
  unfold mat
  omega

theorem order_le [Fintype I] (A : Matrix I I ℚ) : Fintype.card I ≤ (mat A).length := by
  unfold mat table
  refine le_trans ?_ (pack_length_le _)
  rw [List.length_map, elems_length]

def allowance (N b : ℕ) := N * (2 * (2 * N + 1 + b) + 1)

theorem allowance_poly {α : Type} {c : Ctx α} {N b : α → ℕ} (hN : Poly c N) (hb : Poly c b) :
    Poly c (fun a => allowance (N a) (b a)) :=
  hN.mul (((Poly.const c 2).mul
    ((((Poly.const c 2).mul hN).add (Poly.const c 1)).add hb)).add (Poly.const c 1))

theorem table_le [Fintype I] (f : I → W) {N b : ℕ} (hn : Fintype.card I ≤ N)
    (hk : ∀ i : I, (word i).length ≤ N) (hf : ∀ i, (f i).length ≤ b) :
    (table f).length ≤ allowance N b := by
  refine le_trans (Grid.pack_bound _ _ (b := 2 * N + 1 + b) ?_) ?_
  · intro i
    rw [pair_length]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hk i)) _) (hf i)
  · rw [elems_length]
    exact Nat.mul_le_mul_right _ hn

theorem matrix_le [Fintype I] (A : Matrix I I ℚ) {N b : ℕ} (hn : Fintype.card I ≤ N)
    (hk : ∀ i : I, (word i).length ≤ N) (ha : ∀ i j, ratBinarySize (A i j) ≤ b) :
    (mat A).length ≤ allowance N (allowance N b) := by
  refine table_le _ hn hk fun i => table_le _ hn hk fun j => ?_
  rw [Binary.rational_length]
  exact ha i j

end Dense

variable {α : Type} {c : Ctx α} {I : α → Type} [∀ a, Code (I a)] [Closure]

theorem Fast.keys {f : ∀ a, I a → W} (hf : Fast c (fun a => table (f a))) : Enum c I := by
  let xs (a : α) := (elems (I a)).map fun i => (word i, f a i)
  have h : unaryRel (fun p : W × W => Tape.pair p.1 p.2) Prod.fst := by
    obtain ⟨M,k,hM⟩ := Words.first
    refine ⟨M,k,?_⟩
    rintro _ _ ⟨p,rfl,rfl⟩
    exact hM _ _ ⟨p.1,p.2,rfl,rfl⟩
  have hi : Fast c (fun a => pack ((xs a).map (fun p => Tape.pair p.1 p.2))) := by
    simp only [xs,List.map_map,Function.comp_def]
    exact hf
  exact (Words.mapWords h xs hi).congr fun a => by simp only [xs,List.map_map,Function.comp_def]

theorem ReadyMatrix.keys {A : ∀ a, Matrix (I a) (I a) ℚ} (hA : ReadyMatrix c A) :
    Enum c I :=
  Fast.keys (f := fun a i => table fun j => Binary.rational (A a i j)) hA

variable [∀ a, Fintype (I a)]

theorem Enum.count (he : Enum c I) : N c (fun a => Fintype.card (I a)) := by
  have h := Fast.unary (v := fun a => (elems (I a)).map word) Words.Fold.count he
  exact h.congr fun a => by simp only [List.length_map,Dense.elems_length]

variable [Basic] {A B : ∀ a, Matrix (I a) (I a) ℚ}

theorem ReadyMatrix.product (hA : ReadyMatrix c A) (hB : ReadyMatrix c B) :
    ReadyMatrix c (fun a => A a * B a) := by
  have hi := hA.keys
  refine assembleMatrix hi _ ?_
  intro β d r hr i j hj hk
  simp only [Matrix.mul_apply]
  refine Q.sum (hi.pull hr) _ ?_
  intro γ e s hs u hu
  exact ((hA.pull (hr.trans hs)).get (hj.pull hs) hu).mul
    ((hB.pull (hr.trans hs)).get hu (hk.pull hs))

theorem ReadyMatrix.trace (hA : ReadyMatrix c A) : Q c (fun a => (A a).trace) := by
  refine Q.sum hA.keys (fun a i => A a i i) ?_
  intro β d r hr i hi
  exact (hA.pull hr).get hi hi

end FairPCA.Machine.Uniform
