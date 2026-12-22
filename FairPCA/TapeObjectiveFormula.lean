import FairPCA.ClearPoly
import FairPCA.Sparse

/-!
# Sparse formulas for the objective

The header has distinct exponent vectors but permits zero coefficients.
The degree is the maximum of the degrees of nonzero terms, with default
zero. In the homogenized expression the zero terms can be left in the sum.
These formulas also work at a zero homogenizing variable.
-/
noncomputable section
namespace FairPCA.Machine.Uniform.SparseFormula
open Finset MvPolynomial
variable {k n : ℕ} {σ : Type}
local notation "P" => MvPolynomial σ ℚ

def deg (q : Term k) : ℕ := ∑ i, q.powers i
def active (q : Term k) : ℕ := if q.coeff = 0 then 0 else deg q
def degree (g : Sparse k) : ℕ := univ.sup fun i => active (g.get i)
def index (g : Sparse k) (i : Fin g.length) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (g.get i).powers

theorem index_injective {g : Sparse k} (h : (g.map Term.powers).Nodup) :
    Function.Injective (index g) := by
  intro i j he
  have hp : (g.get i).powers = (g.get j).powers :=
    Finsupp.equivFunOnFinite.symm.injective he
  apply Fin.ext
  apply h.getElem_inj_iff (hi := by simp) (hj := by simp) |>.mp
  simpa only [List.getElem_map, List.get_eq_getElem] using hp

theorem index_deg (g : Sparse k) (i : Fin g.length) :
    (index g i).sum (fun _ e => e) = deg (g.get i) := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [index,deg]

theorem index_prod (g : Sparse k) (i : Fin g.length) (v : Fin k → ℚ) :
    (∏ j ∈ (index g i).support, v j ^ (index g i) j) = ∏ j, v j ^ (g.get i).powers j := by
  change (index g i).prod (fun j e => v j ^ e) = _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [index]

theorem sparse_eq (g : Sparse k) :
    sparsePoly g = ∑ i, monomial (index g i) (g.get i).coeff := by
  unfold sparsePoly
  conv_lhs => rw [← List.ofFn_get g, List.map_ofFn, List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp [index]

theorem sparse_coeff {g : Sparse k} (h : (g.map Term.powers).Nodup) (i : Fin g.length) :
    (sparsePoly g).coeff (index g i) = (g.get i).coeff := by
  rw [sparse_eq, coeff_sum, sum_eq_single i]
  · simp
  · intro j _ hji
    rw [coeff_monomial,if_neg (fun hji' => hji (index_injective h hji'))]
  · simp

theorem support_sub (g : Sparse k) :
    (sparsePoly g).support ⊆ univ.image (index g) := by
  intro x hx
  by_contra hn
  apply mem_support_iff.mp hx
  rw [sparse_eq, coeff_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_monomial,if_neg (fun h => hn (mem_image.mpr ⟨i,hi,h⟩))]

theorem degree_eq {g : Sparse k} (h : (g.map Term.powers).Nodup) :
    (sparsePoly g).totalDegree = degree g := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (support_sub g hx)
    have hc := mem_support_iff.mp hx
    rw [sparse_coeff h] at hc
    refine le_trans ?_ (le_sup (f := fun j => active (g.get j)) hi)
    rw [active,if_neg hc,index_deg]
  · apply Finset.sup_le_iff.mpr
    intro i _
    rw [active]
    split
    · exact Nat.zero_le _
    · next hn =>
      rw [← index_deg]
      apply le_totalDegree
      rw [mem_support_iff, sparse_coeff h]
      exact hn

theorem deg_le {q : Term k} {d : ℕ} (h : ∀ i, q.powers i ≤ d) : deg q ≤ k*d := by
  simpa [deg] using sum_le_sum (s := univ) fun i _ => h i

theorem degree_le {g : Sparse k} {d : ℕ} (h : ∀ q ∈ g, ∀ i, q.powers i ≤ d) :
    degree g ≤ k*d := by
  refine Finset.sup_le_iff.mpr fun i _ => ?_
  rw [active]
  split
  · exact Nat.zero_le _
  · exact deg_le (h _ (List.get_mem _ i))

theorem lit (φ : P →+* ℚ) (c : ℚ) : φ (C c) = c :=
  DFunLike.congr_fun (show φ.comp C = RingHom.id ℚ from Subsingleton.elim _ _) c

theorem trace (φ : P →+* ℚ) (B : Sq ℚ n) (Y : Sq P n) :
    φ (Small.tracePoly B Y) = (B * Y.map φ).trace := by
  have hb : (B.map C).map φ = B := by
    ext i j
    exact lit φ (B i j)
  rw [Small.tracePoly,AddMonoidHom.map_trace,Matrix.map_mul,hb]

def scaledTerm (q : Term k) (d : ℕ) (D : ℚ) (v : Fin k → ℚ) : ℚ :=
  q.coeff * D ^ (d - deg q) * ∏ i, v i ^ q.powers i

def scaled (g : Sparse k) (D : ℚ) (v : Fin k → ℚ) : ℚ :=
  ∑ i, scaledTerm (g.get i) (degree g) D v

theorem scaled_eq {g : Sparse k} (h : (g.map Term.powers).Nodup)
    (φ : P →+* ℚ) (D : P) (v : Fin k → P) :
    φ (Small.scaledPiecePoly (sparsePoly g) D v) =
      scaled g (φ D) (fun i => φ (v i)) := by
  simp only [Small.scaledPiecePoly,map_sum,map_mul,map_pow,map_prod,lit]
  rw [sum_subset (support_sub g) (by
    intro x _ hx
    rw [mem_support_iff, not_not] at hx
    rw [hx,zero_mul,zero_mul]), sum_image (index_injective h).injOn]
  apply sum_congr rfl
  intro i _
  rw [sparse_coeff h, degree_eq h, index_prod]
  change (g.get i).coeff * φ D ^ (degree g - (index g i).sum (fun _ e => e)) * _ = _
  rw [index_deg]
  rfl

theorem objective_eq (φ : P →+* ℚ) (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    {g : Sparse k} (h : (g.map Term.powers).Nodup) (D : P) (Y : Sq P n) (c : ℚ) :
    φ (Small.objectivePoly C B (sparsePoly g) D Y c) =
      φ D ^ degree g * (C * Y.map φ).trace +
      φ D * scaled g (φ D) (fun i => (B i * Y.map φ).trace) -
      φ D ^ (degree g + 1) * c := by
  simp only [Small.objectivePoly,Small.piecePoly,map_add,map_sub,map_mul,map_pow,lit,
    degree_eq h,scaled_eq h,trace]

end FairPCA.Machine.Uniform.SparseFormula
