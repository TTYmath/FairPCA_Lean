import FairPCA.Theorem

/-! # Explicit list-of-monomials input as in the paper
Each coefficient is rational and each exponent vector has k entries.
Neither syntax conversion nor the search requires a real oracle. -/
namespace FairPCA
variable {k n s d : ℕ}

structure Term (k : ℕ) where
  coeff : ℚ
  powers : Fin k → ℕ

abbrev Sparse (k : ℕ) := List (Term k)

def varPower (i : Fin k) : ℕ → PolyCode k
  | 0 => .const 1
  | m+1 => .mul (varPower i m) (.var i)

theorem varPower_poly (i : Fin k) (m : ℕ) :
    (varPower i m).poly = MvPolynomial.X i ^ m := by
  induction m <;> simp_all [varPower, PolyCode.poly, pow_succ]

def factors (p : Term k) : List (Fin k) → PolyCode k
  | [] => .const 1
  | i :: l => .mul (varPower i (p.powers i)) (factors p l)

theorem factors_poly (p : Term k) (l : List (Fin k)) :
    (factors p l).poly =
      (l.map (fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ p.powers i)).prod := by
  induction l <;> simp_all [factors,PolyCode.poly,varPower_poly]

def encodeSparse : Sparse k → PolyCode k
  | [] => .const 0
  | p :: l => .add (.mul (.const p.coeff) (factors p (List.finRange k))) (encodeSparse l)

noncomputable def sparsePoly (l : Sparse k) : MvPolynomial (Fin k) ℚ :=
  (l.map fun p => MvPolynomial.C p.coeff * ∏ i, (MvPolynomial.X i) ^ p.powers i).sum

theorem encodeSparse_correct (l : Sparse k) : (encodeSparse l).poly = sparsePoly l := by
  induction l with
  | nil => simp [encodeSparse,PolyCode.poly,sparsePoly]
  | cons p l ih =>
    rw [encodeSparse, PolyCode.poly, PolyCode.poly, PolyCode.poly, factors_poly, ih]
    simp [sparsePoly, ← List.ofFn_eq_map, List.prod_ofFn]

def optimizeSparse (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → Sparse k)
    (hd : d ≤ n) (t : ℕ) : Sq ℚ n :=
  optimize C B (fun j => encodeSparse (g j)) hd t

theorem optimizeSparse_correct (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → Sparse k) (hd : d ≤ n) (t : ℕ) :
    OutputSpec d t (objective C B (fun j => sparsePoly (g j))) (optimizeSparse C B g hd t) := by
  simpa only [encodeSparse_correct,optimizeSparse] using
    optimize_correct C B (fun j => encodeSparse (g j)) hd t

end FairPCA
