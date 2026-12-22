-- Adapted from SmoothedSDPLean, SmoothedSDP/WordScalar.lean.
import FairPCA.Machine.WordLibrary

/-!
# Scalar arithmetic by fixed rational determinants

Addition, subtraction and multiplication are special cases of a determinant
of order two. Division additionally uses the reciprocal, including at zero.
Unary conversion uses the enumerator and a sum of ones.
-/

namespace FairPCA.Machine.Uniform
open Tape

def RationalDet : Prop := PolyRel fun x y =>
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Code ι)
    (A : Matrix ι ι ℚ), x = mat A ∧ y = Binary.rational A.det

namespace Scalar

variable [Closure] {α ι : Type} {c : Ctx α}

private theorem constant (c : Ctx α) (w : W) : Fast c (fun _ => w) :=
  Fast.apply (Words.const w) (Fast.input c) fun _ => rfl

/-- A fixed list of entries can be assembled without any arithmetic. -/
theorem fixed_table [Code ι] {f : α → ι → W} (h : ∀ i, Fast c (fun a => f a i)) :
    Fast c (fun a => table (f a)) := by
  unfold table
  induction elems ι with
  | nil => exact constant _ []
  | cons i xs ih =>
    simp only [List.map_cons, pack_cons]
    exact ((constant _ (word i)).pair (h i)).pair ih

theorem fixed_mat [Code ι] {A : α → Matrix ι ι ℚ}
    (h : ∀ i j, Q c (fun a => A a i j)) : Fast c (fun a => mat (A a)) :=
  fixed_table fun i => fixed_table fun j => h i j

theorem det2 (det : RationalDet) {a b u v : α → ℚ} (ha : Q c a) (hb : Q c b)
    (hu : Q c u) (hv : Q c v) : Q c (fun i => a i * v i - b i * u i) := by
  let A : α → Matrix (Fin 2) (Fin 2) ℚ := fun i => !![a i, b i; u i, v i]
  have hA : Fast c (fun i => mat (A i)) := by
    apply fixed_mat
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hu
    · exact hv
  apply Fast.apply det hA
  intro i
  exact ⟨Fin 2,inferInstance,inferInstance,inferInstance,A i,rfl,
    congrArg Binary.rational (Matrix.det_fin_two_of _ _ _ _).symm⟩

private def args (p : ℚ × ℚ) := pair (Binary.rational p.1) (Binary.rational p.2)

private theorem left : Q (Words.context args) Prod.fst :=
  Fast.apply Words.first (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩

private theorem right : Q (Words.context args) Prod.snd :=
  Fast.apply Words.second (Fast.input _) fun _ => ⟨_,_,rfl,rfl⟩

private theorem literal (q : ℚ) : Q (Words.context args) (fun _ => q) :=
  constant _ (Binary.rational q)

omit [Closure] in
private theorem binary {f : ℚ → ℚ → ℚ} (h : Q (Words.context args) (fun p => f p.1 p.2)) :
    calcRel f := by
  apply Words.reduce (Words.certify _ _ h)
  rintro _ _ ⟨a,b,rfl,rfl⟩
  exact ⟨(a,b),rfl,rfl⟩

theorem add (det : RationalDet) : calcRel (· + ·) := by
  apply binary
  exact (det2 det left right (literal (-1)) (literal 1)).congr (by intro p; simp)

theorem sub (det : RationalDet) : calcRel (· - ·) := by
  apply binary
  exact (det2 det left right (literal 1) (literal 1)).congr (by intro p; simp)

theorem mul (det : RationalDet) : calcRel (· * ·) := by
  apply binary
  exact (det2 det left (literal 0) (literal 0) right).congr (by intro p; simp)

theorem div (det : RationalDet)
    (hinv : unaryRel Binary.rational (fun q => Binary.rational q⁻¹)) : calcRel (· / ·) := by
  apply binary
  have hr : Q (Words.context args) (fun p => p.2⁻¹) :=
    Fast.unary (v := Prod.snd) hinv right
  exact (det2 det left (literal 0) (literal 0) hr).congr (by intro p; simp [div_eq_mul_inv])

theorem rat (hsum : aggregate List.sum) :
    unaryRel Binary.unary (fun n => Binary.rational n) := by
  apply Words.certify
  let xs (n : ℕ) := (elems (Fin n)).map word
  have hh : Fast (Words.context Binary.unary) (fun n => pack (xs n)) :=
    Fast.unary (v := id) Words.range (Fast.input _)
  have ho : unaryRel (id : W → W) (fun _ => Binary.rational 1) := by
    obtain ⟨M,k,hM⟩ := Words.const (Binary.rational 1)
    refine ⟨M,k,?_⟩
    rintro a _ ⟨_,rfl,rfl⟩
    exact hM _ _ rfl
  have hl (n : ℕ) : (xs n).length = n := by
    rw [show xs n = (List.finRange n).map word from rfl]
    simp
  have hm := Words.mapWords ho xs (c := Words.context Binary.unary) (by simpa using hh)
  apply Fast.apply hsum hm
  intro n
  refine ⟨List.replicate n (1 : ℚ),?_,?_⟩
  · simp only [List.map_const', hl, List.map_replicate]
  · simp [List.sum_replicate]

end Scalar
end FairPCA.Machine.Uniform
