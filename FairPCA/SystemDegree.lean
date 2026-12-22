import FairPCA.BlockDegree
import FairPCA.Compile
import FairPCA.Monomials

/-! # Degree and support of every polynomial in every chart -/
namespace FairPCA.Systems
open Small Degree Matrix MvPolynomial
variable {σ : Type} {n k a b m h : ℕ}
local notation "P" => MvPolynomial σ ℚ

theorem pencil_degree (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (e : ℕ)
    {w : Fin k → P} {θ : P} (hw : ∀ i, (w i).totalDegree ≤ 1)
    (ht : θ.totalDegree ≤ 1) : Mat (pencilPoly C B e w θ) 1 := by
  have hC (U : Sq ℚ n) : Mat (rationalMatrix (σ := σ) U) 0 := by
    intro i j
    simp [rationalMatrix,lit]
  have hd : Mat (nodal σ n) 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [nodal,diagonal_apply_eq]
      exact (totalDegree_add _ _).trans (by rw [← map_natCast (MvPolynomial.C : ℚ →+* P) i.val]; simp only [totalDegree_C,totalDegree_one,max_self,le_refl])
    · simp [nodal,diagonal_apply_ne _ h]
  have hu : (lit ((1/2:ℚ)^e) : P).totalDegree ≤ 0 := by simp [lit]
  unfold pencilPoly
  dsimp only
  refine (((hC C).add (hd.scale hu)).mono (by decide : 0 ≤ 1) |>.add ?_).sub (Mat.one.scale ht)
  intro i j
  rw [Matrix.sum_apply]
  refine totalDegree_finsetSum_le fun l _ => ?_
  have hd' : Mat (nodal σ n ^ (l.val+2)) 0 := by simpa using hd.pow (l.val+2)
  exact (((hC (B l)).add (hd'.scale hu)).scale (hw l)) i j

def matCap (n k F : ℕ) := (n+1)*F + 4*((k+1)*(n*2)+1) + n*2 + 1

theorem num_den_degree (X : PolyColumns σ n k a) (Y : PolyColumns σ n k b)
    {A : Sq P n} (R : ℚ) (hA : Mat A 1)
    (hx : ∀ i, (X.μ i).totalDegree ≤ 1) (hxz : ∀ i j, (X.z i j).totalDegree ≤ 1)
    (hy : ∀ i, (Y.μ i).totalDegree ≤ 1) (hyz : ∀ i j, (Y.z i j).totalDegree ≤ 1)
    (hf : a+b ≤ k+1) {F : ℕ} (hF : 2*h*(m+1) ≤ F) :
    (clearedDen X Y A R m h).totalDegree ≤ matCap n k F ∧
    Mat (clearedNum X Y A R m h) (matCap n k F) := by
  have hx' := (totalDegree_pow (X.den A) 2).trans (Nat.mul_le_mul_left 2 (X.den_degree hA hx))
  have hy' := (totalDegree_pow (Y.den A) 2).trans (Nat.mul_le_mul_left 2 (Y.den_degree hA hy))
  have hc := (totalDegree_mul _ _).trans (Nat.add_le_add hx' hy')
  have hX := X.num_degree_sharp hA hx hxz
  have hY := Y.num_degree_sharp hA hy hyz
  have hdet := filterDetPoly_degree R m h hA
  have hnum := filterNumPoly_degree R m h hA
  have hnf := Nat.mul_le_mul_left (n+1) hF
  have hnf' : n*(2*h*(m+1)) ≤ (n+1)*F := Nat.mul_le_mul (Nat.le_succ n) hF
  have hxy := Nat.mul_le_mul_right (n*2) hf
  rw [Nat.add_mul a b] at hxy
  simp only [Nat.mul_one] at hdet hnum
  unfold matCap
  refine ⟨(totalDegree_mul _ _).trans ((Nat.add_le_add hdet hc).trans (by omega)),?_⟩
  apply Mat.add
  · exact (hnum.scale hc).mono (by omega)
  · have hr : Mat (-(Y.den A ^ 2 • (X.num A * (X.num A)ᵀ)) +
        X.den A ^ 2 • (Y.num A * (Y.num A)ᵀ)) (4*((k+1)*(n*2)+1)) := by
      exact (((hX.mul hX.transpose).scale hy').neg.mono (by omega)).add
        (((hY.mul hY.transpose).scale hx').mono (by omega))
    exact (hr.scale hdet).mono (by omega)

end FairPCA.Systems

namespace FairPCA.Complexity
open Systems Small Degree ChartData MvPolynomial

def degreeCap (k : ℕ) (x : Size) :=
  (k*x.degree+1) * matCap x.n k (filterDegree k x)

theorem degreeCap_poly (k : ℕ) : Poly (degreeCap k) := by
  have hu := Poly.const 1
  have hv := Poly.n.mul (Poly.const 2)
  have hw := (Poly.const 4).mul (((Poly.const (k+1)).mul hv).add hu)
  have hF := (Poly.n.add hu).mul (filterDegree_poly k)
  exact (((Poly.const k).mul Poly.degree).add hu).mul (((hF.add hw).add hv).add hu)

namespace Problem
variable {k : ℕ} (p : Problem k)

set_option maxHeartbeats 700000 in
theorem restrictions_degree (q : Bisection.Thresholds p.size.n) (I : SystemIndex p.size.n k) :
    (p.restrictions q I).Bounded (degreeCap k p.size) := by
  let X := leftColumns I
  let Y := rightColumns I
  let n := p.size.n
  let F := filterDegree k p.size
  have hw (i) : (w I i).totalDegree ≤ 1 := by simp [w]
  have ht : (θ I).totalDegree ≤ 1 := by simp [θ]
  have hx (i) : (X.μ i).totalDegree ≤ 1 := by simp [X,leftColumns,dropμ]
  have hxz (i j) : (X.z i j).totalDegree ≤ 1 := by simp [X,leftColumns,dropZ]
  have hy (i) : (Y.μ i).totalDegree ≤ 1 := by simp [Y,rightColumns,takeμ]
  have hyz (i j) : (Y.z i j).totalDegree ≤ 1 := by simp [Y,rightColumns,takeZ]
  have hA := pencil_degree p.C p.B p.exponent hw ht
  have hf : I.1.val.1 + I.1.val.2 ≤ k+1 := mem_correctionPairs.mp I.1.property
  have hF : 2*p.accuracyIndex*(p.scaleIndex+1) ≤ F := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ p.filter_bounds.2.1)
      (Nat.add_le_add_right p.filter_bounds.1 1)
  obtain ⟨hD,hN⟩ := num_den_degree X Y p.range hA hx hxz hy hyz hf hF
  have hcap : matCap n k F ≤ degreeCap k p.size := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hz : (0 : MvPolynomial (Fin (chartVars I)) ℚ).totalDegree ≤ 1 := by simp
  have hxy := Nat.mul_le_mul_right (n*2) hf
  rw [Nat.add_mul] at hxy
  have hb : 1+n*2 ≤ degreeCap k p.size := le_trans (by unfold matCap; omega) hcap
  have ha : 2*(I.1.val.1*(n*2)+1)+n*2 ≤ degreeCap k p.size :=
    le_trans (by unfold matCap; omega) hcap
  have hc : 2*(I.1.val.2*(n*2)+1)+n*2 ≤ degreeCap k p.size :=
    le_trans (by unfold matCap; omega) hcap
  have h₁ : 1 ≤ degreeCap k p.size := by omega
  unfold restrictions build
  dsimp only
  apply Block.Bounded.join ((boxTests_degree _ _ _ hw ht hA).mono hb)
  apply Block.Bounded.join ((frame_degree X hA hx hxz).mono ha)
  apply Block.Bounded.join ((frame_degree Y hA hy hyz).mono hc)
  apply Block.Bounded.join
  · exact Block.Bounded.each fun i => (Block.Bounded.strict hz (hx i)).mono h₁
  apply Block.Bounded.join
  · exact Block.Bounded.each fun i => (Block.Bounded.strict (hy i) hz).mono h₁
  exact postTests_degree _ _ _ _ _ hD hN (sparsePoly_degree p)

theorem polynomial_systems (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (q : Bisection.Thresholds p.size.n) (I : SystemIndex p.size.n k),
      chartVars I ≤ (k+1)*(k+3) ∧
      p.branchCount * Fintype.card (SystemIndex p.size.n k) *
        (p.restrictions q I).atoms.length ≤ p.size.total^j ∧
      ∀ r ∈ (p.restrictions q I).atoms,
        r.2.totalDegree ≤ p.size.total^j ∧ r.2.support.card ≤ p.size.total^j := by
  have hd := degreeCap_poly k
  have hs := (hd.add (Poly.const 1)).pow ((k+1)*(k+3))
  have hc := ((calls_poly k).mul (systems_poly k)).mul (scalarCap_poly k)
  obtain ⟨j,hj⟩ := hc.add (hd.add hs)
  refine ⟨j,fun p q I => ⟨chartVars_le I,?_,?_⟩⟩
  · rw [p.restrictions_count]
    have h := scalarCount_le (chartParams I 0) p.size.s
    exact (Nat.mul_le_mul (Nat.mul_le_mul p.count_bound (systemIndex_card_le k le_rfl)) h).trans
      ((Nat.le_add_right _ _).trans (hj p.size))
  · intro r hr
    have h := p.restrictions_degree q I r hr
    have hh := (Nat.le_add_left _ _).trans (hj p.size)
    exact ⟨h.trans ((Nat.le_add_right _ _).trans hh),
      (chart_monomial_count I r.2 h).trans ((Nat.le_add_left _ _).trans hh)⟩

end Problem
end FairPCA.Complexity
