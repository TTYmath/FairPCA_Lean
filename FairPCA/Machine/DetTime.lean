-- Adapted from SmoothedSDPLean, SmoothedSDP/DetTime.lean.
import FairPCA.Machine.DetProgram
import FairPCA.Machine.FLSize
import FairPCA.Machine.WordScalar

/-!
# A polynomial bound for the entire determinant computation

The size parameter covers every row and column name. The common denominator
estimate controls the new coefficients and matrices for every iteration.
-/

namespace FairPCA.Machine.Uniform.Det
open Tape FL

def budget (N : ℕ) :=
  2*N+1+(2*(N+1)+1+(2*Dense.allowance N (Dense.allowance N (N^boundExp))+1+N^boundExp))

variable {α : Type} {c : Ctx α}

theorem budget_poly {N : α → ℕ} (h : Poly c N) : Poly c (fun a => budget (N a)) := by
  have hp := h.pow boundExp
  have ha := Dense.allowance_poly h (Dense.allowance_poly h hp)
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  exact ((h₂.mul h).add h₁).add (((h₂.mul (h.add h₁)).add h₁).add
    (((h₂.mul ha).add h₁).add hp))

theorem state_bound {I : Type} [Fintype I] [DecidableEq I] [Code I]
    (A : Matrix I I ℚ) {k N : ℕ} (hk : k ≤ Fintype.card I)
    (hl : (mat A).length ≤ N) (ht : 2 ≤ N) : (state A k).length ≤ budget N := by
  have hn := (Dense.order_le A).trans hl
  have ha (i j : I) := (Dense.matrix_entry_le A i j).trans hl
  have he := bits_poly _ _ hn ht
  have hq := (coef_bits A ha hk).trans he
  have hB := Dense.matrix_le (B A k) hn (fun i => (Dense.key_le A i).trans hl)
    (fun i j => (B_bits A ha hk i j).trans he)
  simp only [state, pair_length, Binary.rational_length, Binary.unary, List.length_append,
    List.length_replicate, List.length_cons, List.length_nil, budget]
  omega

variable [Closure] [Basic]

theorem compute {I : α → Type} [∀ a, Code (I a)] [∀ a, Fintype (I a)]
    [∀ a, DecidableEq (I a)] {A : ∀ a, Matrix (I a) (I a) ℚ}
    (hA : ReadyMatrix c A) : Q c (fun a => (A a).det) := by
  have hl := hA.length.add (Poly.const c 2)
  have h := Fast.iterate (fun a => state (A a)) hA.keys.count (start hA) (step A)
    (budget_poly hl) (fun a i hi => state_bound _ hi (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  exact result (A := A) h

/-- The set of legal input-output pairs is small, even though the family
of all possible index types lives in a higher universe. A representative
labels each proof of correctness. The machine is given only the first word. -/
theorem universal : RationalDet := by
  let Valid (p : W × W) := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (_ : Code I) (A : Matrix I I ℚ), p.1 = mat A ∧ p.2 = Binary.rational A.det
  let Jobs := Subtype Valid
  have hh : ∀ a : Jobs, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (_ : Code I) (A : Matrix I I ℚ),
      a.val.1 = mat A ∧ a.val.2 = Binary.rational A.det := fun a => a.property
  choose I fi de co A ha using hh
  letI : ∀ a, Fintype (I a) := fi
  letI : ∀ a, DecidableEq (I a) := de
  letI : ∀ a, Code (I a) := co
  obtain ⟨M,k,hM⟩ := compute (A := A)
    (c := Words.context (fun a => mat (A a))) (Fast.input _)
  refine ⟨M,k,?_⟩
  intro x y hxy
  let a : Jobs := ⟨(x,y),hxy⟩
  have hx : x = mat (A a) := (ha a).1
  have hy : y = Binary.rational (A a).det := (ha a).2
  rw [hx,hy]
  exact hM a

end FairPCA.Machine.Uniform.Det
