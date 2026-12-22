import FairPCA.SignStrategy

/-!
# Polynomial arguments of the sign queries

Every row is a Tarski query of one product of the original polynomials.
Its degree is at most twice the sum of their degrees. Each reply is an
integer between the negative and positive sample cardinalities.
-/

noncomputable section
namespace FairPCA.SignQueries
open Polynomial
variable {m D : ℕ}

theorem val_code_pos {x : ℝ} (h : 0 < x) : val (code x) = 1 := by
  simp [code, h, val]

theorem val_code_neg {x : ℝ} (h : x < 0) : val (code x) = -1 := by
  simp only [code, if_neg (not_lt_of_ge h.le), if_pos h]
  decide

theorem val_code_zero : val (code 0) = 0 := by
  simp only [code, if_neg (lt_irrefl (0 : ℝ))]
  decide

theorem val_code_mul (x y : ℝ) : val (code (x*y)) = val (code x) * val (code y) := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy
  · rw [val_code_pos (mul_pos_of_neg_of_neg hx hy), val_code_neg hx, val_code_neg hy]
    norm_num
  · simp [val_code_zero]
  · rw [val_code_neg (mul_neg_of_neg_of_pos hx hy), val_code_neg hx, val_code_pos hy, mul_one]
  · simp [val_code_zero]
  · simp [val_code_zero]
  · simp [val_code_zero]
  · rw [val_code_neg (mul_neg_of_pos_of_neg hx hy), val_code_pos hx, val_code_neg hy, one_mul]
  · simp [val_code_zero]
  · rw [val_code_pos (mul_pos hx hy), val_code_pos hx, val_code_pos hy, one_mul]

def signHom : ℝ →* ℚ where
  toFun x := val (code x)
  map_one' := val_code_pos zero_lt_one
  map_mul' := val_code_mul

def queryPoly {K : Type} [CommSemiring K] (f : Fin m → K[X]) (e : Pattern m) : K[X] :=
  ∏ i, f i ^ (e i).val

theorem map_queryPoly {K L : Type} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    (f : Fin m → K[X]) (e : Pattern m) :
    (queryPoly f e).map φ = queryPoly (fun i => (f i).map φ) e := by
  simp only [queryPoly, Polynomial.map_prod, Polynomial.map_pow]

theorem queryPoly_degree_sum {K : Type} [CommSemiring K] (f : Fin m → K[X]) (e : Pattern m) :
    (queryPoly f e).natDegree ≤ 2 * ∑ i, (f i).natDegree := by
  rw [Finset.mul_sum]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
    natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (e i).isLt)))

theorem queryPoly_degree {K : Type} [CommSemiring K] {f : Fin m → K[X]}
    (hf : ∀ i, (f i).natDegree ≤ D) (e : Pattern m) :
    (queryPoly f e).natDegree ≤ 2 * (m*D) := by
  apply (queryPoly_degree_sum f e).trans
  apply Nat.mul_le_mul_left
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (f i).natDegree) D (fun i _ => hf i)

theorem row_eval (f : Fin m → ℝ[X]) (x : ℝ) (e : Pattern m) :
    row e (fun i => code ((f i).eval x)) = val (code ((queryPoly f e).eval x)) := by
  change _ = signHom _
  simp only [queryPoly, eval_prod, eval_pow, map_prod, _root_.map_pow]
  rfl

def tarski (X : Finset ℝ) (p : ℝ[X]) : ℤ :=
  ∑ x ∈ X, (if 0 < p.eval x then 1 else if p.eval x < 0 then -1 else 0 : ℤ)

theorem tarski_abs (X : Finset ℝ) (p : ℝ[X]) : |tarski X p| ≤ X.card := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ X, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs <;> norm_num
    _ = _ := by simp

theorem moment_queryPoly (X : Finset ℝ) (f : Fin m → ℝ[X]) (e : Pattern m) :
    moment X (fun x i => code ((f i).eval x)) e =
      (tarski X (queryPoly f e) : ℚ) := by
  rw [moment, tarski, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [row_eval]
  generalize (queryPoly f e).eval x = y
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · simp [val_code_neg hy, hy, not_lt_of_ge hy.le]
  · simp [val_code_zero]
  · simp [val_code_pos hy, hy]

theorem test_tarski (X : Finset ℝ) (hX : X.card ≤ D) (f : Fin m → ℝ[X])
    (accept : Pattern m → Bool) :
    (test D accept).run (fun e => (tarski X (queryPoly f e) : ℚ)) = true ↔
      ∃ x ∈ X, accept (fun i => code ((f i).eval x)) = true := by
  have he : (fun e => (tarski X (queryPoly f e) : ℚ)) =
      moment X (fun x i => code ((f i).eval x)) :=
    funext fun e => (moment_queryPoly X f e).symm
  rw [he]
  exact test_correct X _ hX accept

theorem test_roots (p : ℝ[X]) (f : Fin m → ℝ[X]) (accept : Pattern m → Bool) :
    (test p.natDegree accept).run
      (fun e => (tarski p.roots.toFinset (queryPoly f e) : ℚ)) = true ↔
      ∃ x ∈ p.roots.toFinset, accept (fun i => code ((f i).eval x)) = true :=
  test_tarski _ (p.roots.toFinset_card_le.trans p.card_roots') f accept

end FairPCA.SignQueries
