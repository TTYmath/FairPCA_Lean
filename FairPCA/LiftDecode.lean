import FairPCA.LiftAlgebra
import FairPCA.SignWords

/-! # Recovering a signature from one list of polynomial signs

Replace each characteristic coefficient by its sign in ℚ. The resulting
polynomial need not be real-rooted. Both of its sign variation counts,
however, agree with those of the original characteristic polynomial. -/
noncomputable section
namespace FairPCA.Lift
open Polynomial Projection SignQueries
variable {r n l : ℕ}

def signPoly (v : Fin (n+1) → Fin 3) : ℚ[X] :=
  ∑ i : Fin (n+1), C (val (v i)) * X^i.val

theorem signPoly_coeff (v : Fin (n+1) → Fin 3) (i : Fin (n+1)) :
    (signPoly v).coeff i.val = val (v i) := by
  simp only [signPoly,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]

theorem signPoly_degree (v : Fin (n+1) → Fin 3) : (signPoly v).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [signPoly,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow,if_neg (by omega)]

def decode (n : ℕ) (v : Fin (n+1) → Fin 3) : ℚ :=
  ((signPoly v).signVariations : ℚ) - ((signPoly v).comp (-X)).signVariations

private theorem same_variations {p q : ℝ[X]}
    (h : ∀ i, SignType.sign (p.coeff i) = SignType.sign (q.coeff i)) :
    p.signVariations = q.signVariations := by
  have hs : p.support = q.support := by
    ext i
    rw [mem_support_iff,mem_support_iff,Ne,Ne,← sign_eq_zero_iff,
      ← sign_eq_zero_iff (a := q.coeff i),h]
  have hd : p.degree = q.degree := congrArg Finset.max hs
  have he : SignType.sign ∘ p.coeff = SignType.sign ∘ q.coeff := funext h
  simp only [signVariations,coeffList,List.map_map,hd,he]

private theorem real_alt (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1)^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,coeff_add,hp,hq,mul_add]
  | monomial n a =>
    rw [monomial_comp, neg_eq_neg_one_mul (X : ℝ[X]), mul_pow, ← map_one C,
      ← map_neg C, ← map_pow C, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = k
    · simp [h,mul_comm]
    · simp [h,Ne.symm h]

private theorem val_sign (x : ℝ) :
    SignType.sign ((Rat.castHom ℝ) (val (code x))) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [val_code_neg hx,sign_neg hx]
    norm_num
  · simp [val_code_zero]
  · rw [val_code_pos hx,sign_pos hx]
    norm_num

theorem decode_matrix {A : Sq ℝ n} (ha : A.IsSymm) :
    decode n (fun i => code (A.charpoly.coeff i.val)) = (Hermite.signature A : ℚ) := by
  let v := fun i : Fin (n+1) => code (A.charpoly.coeff i.val)
  let p := (signPoly v).map (Rat.castHom ℝ)
  have he (i : ℕ) : SignType.sign (p.coeff i) = SignType.sign (A.charpoly.coeff i) := by
    unfold p
    rw [coeff_map]
    by_cases hi : i ≤ n
    · rw [signPoly_coeff v ⟨i,Nat.lt_succ_of_le hi⟩]
      exact val_sign _
    · have hn : A.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
      simp only [coeff_eq_zero_of_natDegree_lt ((signPoly_degree v).trans_lt (lt_of_not_ge hi)),
        coeff_eq_zero_of_natDegree_lt (hn.trans_lt (lt_of_not_ge hi)),map_zero]
  have he' : (p.comp (-X)).signVariations = (A.charpoly.comp (-X)).signVariations :=
    same_variations fun i => by simp only [real_alt,sign_mul,he]
  have hw : ((signPoly v).comp (-X)).signVariations = (p.comp (-X)).signVariations := by
    rw [← Sample.variations_rat,Polynomial.map_comp,Polynomial.map_neg,Polynomial.map_X]
  change ((signPoly v).signVariations : ℚ) - ((signPoly v).comp (-X)).signVariations = _
  rw [hw, he',← Sample.variations_rat, same_variations he,Sample.signature_eq_variations ha]
  push_cast
  rfl

theorem decode_spec {f q : (Poly r)[X]} {x : Point r}
    (hn : (f.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x)).natDegree = n)
    (hne : f.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x) ≠ 0)
    (hl : Cramer.bound (f.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x))
      (q.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x)) ≤ l) :
    decode n (fun i => code (value (tests f q n l i.val) x)) =
      (Hermite.signature (Hermite.matrix (f.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x))
        (q.map (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x))) : ℚ) := by
  obtain ⟨ha,hs⟩ := mat_spec _ _ hn hne hl
  simp only [value,map_tests]
  unfold tests
  rw [decode_matrix ha,hs]

open Machine.Uniform
variable {α : Type} {c : Ctx α} {k : α → ℕ} {v : ∀ a, Fin (k a + 1) → Fin 3}

theorem signPoly_fast (hn : N c k) (hv : Signs.Vec c v) :
    CoeffAccess c (fun a => signPoly (v a)) := by
  constructor
  intro β d r hr i hi
  simp only [signPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  refine Q.sum (hn.pull hr).succ.fin _ ?_
  intro γ u s hs j hj
  have h := (hv.pull (hr.trans hs)).get hj
  have hw : Q u (fun z => val (v (r (s z)) (j z))) :=
    Q.chooseEq h (j := fun _ => 1) (Fast.const _ _) (Q.const _ 1)
      (Q.chooseEq h (j := fun _ => 2) (Fast.const _ _) (Q.const _ (-1)) (Q.const _ 0))
  refine (((hi.pull hs).eq hj.val).cond hw (Q.const _ 0)).congr fun a => ?_
  simp only [decide_eq_true_eq]
  split <;> rfl

theorem decode_fast (hn : N c k) (hv : Signs.Vec c v) :
    Q c (fun a => decode (k a) (v a)) := by
  have h := signPoly_fast hn hv
  exact (h.variations hn (fun _ => signPoly_degree _)).sub
    (h.alt.variations hn (fun a => by
      simpa only [natDegree,degree_comp_neg_X] using signPoly_degree (v a)))

end FairPCA.Lift
