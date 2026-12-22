import FairPCA.Header

/-! A closed formula for the executable radius. Each occurrence of a trace
has identical doubled bound and Lipschitz number. The product rule therefore
multiplies a monomial's bound by its total degree, even at zero. -/
namespace FairPCA.RadiusFormula
open Finset
variable {n m k : ℕ}

def mass (B : Sq ℚ n) : ℚ := ∑ i, ∑ j, |B i j| * (1+1)

def termVal (B : Fin k → Sq ℚ n) (p : Term k) : ℚ :=
  |p.coeff| * ∏ i, mass (B i) ^ p.powers i

def weight (b : Bool) (B : Fin k → Sq ℚ n) (p : Term k) :=
  if b then termVal B p * (∑ i, (p.powers i : ℚ)) else termVal B p

def piece (b : Bool) (B : Fin k → Sq ℚ n) (g : Sparse k) :=
  ∑ i : Fin g.length, weight b B (g.get i)

def total (b : Bool) (B : Fin k → Sq ℚ n) (g : Fin (m+1) → Sparse k) :=
  univ.sup' univ_nonempty (fun i => piece b B (g i))

def measure (b : Bool) (x : Expr n) := if b then x.doubled.lip else x.doubled.bound

theorem sum_formula (b : Bool) (x : Fin m → Expr n) :
    measure b (Expr.sumFin x) = ∑ i, measure b (x i) := by
  induction m with
  | zero => cases b <;> simp [Expr.sumFin,measure,Expr.doubled,Expr.lip,Expr.bound]
  | succ m ih =>
    rw [Fin.sum_univ_succ, Expr.sumFin, ← ih]
    cases b <;> rfl

theorem score_formula (b : Bool) (B : Sq ℚ n) :
    measure b (score B) = mass B := by
  simp only [score,mass,sum_formula]
  cases b <;> simp [measure,Expr.doubled,Expr.lip,Expr.bound]

variable (B : Fin k → Sq ℚ n)

def expr (p : PolyCode k) := (p.compile fun i => score (B i)).doubled

theorem var_formula (i : Fin k) (a : ℕ) :
    (expr B (varPower i a)).bound = mass (B i)^a ∧
    (expr B (varPower i a)).lip = mass (B i)^a * a := by
  have hb : (score (B i)).doubled.bound = mass (B i) := score_formula false _
  have hl : (score (B i)).doubled.lip = mass (B i) := score_formula true _
  induction a with
  | zero => simp [expr,varPower,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip]
  | succ a ih =>
    unfold expr at *
    simp only [varPower,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip,hb,hl,ih.1,ih.2,
      pow_succ,Nat.cast_succ]
    exact ⟨trivial,by ring⟩

theorem factors_formula (p : Term k) (l : List (Fin k)) :
    let v := (l.map fun i => mass (B i)^p.powers i).prod
    (expr B (factors p l)).bound = v ∧
    (expr B (factors p l)).lip = v * (l.map fun i => (p.powers i : ℚ)).sum := by
  induction l with
  | nil => simp [expr,factors,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip]
  | cons i l ih =>
    have hi := var_formula B i (p.powers i)
    unfold expr at *
    simp only [factors,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip,hi.1,hi.2,ih.1,ih.2,
      List.map_cons,List.prod_cons,List.sum_cons]
    exact ⟨trivial,by ring⟩

theorem piece_formula (b : Bool) (g : Sparse k) :
    measure b ((encodeSparse g).compile (fun i => score (B i))) = piece b B g := by
  have h (l : Sparse k) : piece b B l = (l.map (weight b B)).sum := by
    unfold piece
    rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]
  rw [h]
  induction g with
  | nil => cases b <;> simp [measure,encodeSparse,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip]
  | cons p l ih =>
    have hf := factors_formula B p (List.finRange k)
    simp only [expr,← List.ofFn_eq_map,List.sum_ofFn,List.prod_ofFn] at hf
    cases b <;>
      simp [measure,encodeSparse,PolyCode.compile,Expr.doubled,Expr.bound,Expr.lip,weight,termVal,
        hf.1,hf.2,mul_assoc] at ih ⊢ <;> rw [ih]

theorem least_formula (b : Bool) (x : Fin (m+1) → Expr n) :
    measure b (least x) = univ.sup' univ_nonempty (fun i => measure b (x i)) := by
  have he (r : ℚ) : measure b (least x) ≤ r ↔ ∀ i, measure b (x i) ≤ r := by
    induction m with
    | zero => simp [least,Fin.forall_fin_one]
    | succ m ih =>
      rw [least, Fin.forall_fin_succ,← ih, ← max_le_iff]
      cases b <;> rfl
  exact le_antisymm ((he _).mpr fun i => le_sup' (fun j => measure b (x j)) (mem_univ i))
    (sup'_le _ _ fun i _ => (he _).mp le_rfl i)

theorem radius_formula (C : Sq ℚ n) (g : Fin (m+1) → Sparse k) :
    (objectiveCode C B (fun j => encodeSparse (g j))).radius =
      1 + (mass C + total false B g) + (mass C + total true B g) := by
  have h (b : Bool) : measure b (objectiveCode C B (fun j => encodeSparse (g j))) =
      mass C + total b B g := by
    unfold objectiveCode total
    rw [← score_formula b C]
    simp_rw [← piece_formula,← least_formula]
    cases b <;> rfl
  exact congrArg₂ (· + ·) (congrArg (1 + ·) (h false)) (h true)

end FairPCA.RadiusFormula

