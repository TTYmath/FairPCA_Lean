import FairPCA.CriticalPoint
import FairPCA.CriticalCount
import FairPCA.SignRows

/-! A common polynomial-sized sample of all strict sign patterns.
A product vanishing on the walls forces a positive maximum into the
interior. One small deformation works for all chosen witnesses at once. -/
noncomputable section
namespace FairPCA.Critical
open MvPolynomial Finset Filter Topology
variable {r m d D : ℕ}
local notation "Pt" => Fin r → ℝ
local notation "Pol" => MvPolynomial (Fin r) ℝ


variable {ι J : Type} [Fintype ι] [Fintype J] (f : ι → MvPolynomial (Fin r) ℝ)

def wall (R : ℝ) : Pol :=
  ((∏ i, f i) * ∏ i : Fin r, (C R - X i) * (C R + X i)) ^ 2

theorem wall_degree (R : ℝ) (hd : ∀ i, (f i).totalDegree ≤ d) :
    (wall f R).totalDegree ≤ 2 * (Fintype.card ι * d + r * 2) := by
  apply (totalDegree_pow _ _).trans
  apply Nat.mul_le_mul_left
  apply (totalDegree_mul _ _).trans
  apply Nat.add_le_add
  · apply (totalDegree_finsetProd _ _).trans
    exact (sum_le_sum (fun i _ => hd i)).trans (by simp)
  · apply (totalDegree_finsetProd _ _).trans
    have hh (i : Fin r) :
        (((C R - X i) * (C R + X i)) : Pol).totalDegree ≤ 2 := by
      refine (totalDegree_mul _ _).trans ?_
      refine Nat.add_le_add (show ((C R - X i) : Pol).totalDegree ≤ 1 from ?_)
        (show ((C R + X i) : Pol).totalDegree ≤ 1 from ?_)
      · apply (totalDegree_sub _ _).trans; simp
      · apply (totalDegree_add _ _).trans; simp
    exact (sum_le_sum (fun i _ => hh i)).trans (by simp)

def Inside (R : ℝ) (x : Pt) : Prop :=
  (∀ j, eval x (f j) ≠ 0) ∧ ∀ i, -R < x i ∧ x i < R

theorem positive_wall {R : ℝ} {x : Pt} (h : Inside f R x) :
    0 < eval x (wall f R) := by
  simp only [wall, map_pow,map_mul,map_prod,map_add,map_sub,eval_C,eval_X]
  apply sq_pos_of_ne_zero
  apply mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => h.1 i))
  exact prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero
    (sub_pos.mpr (h.2 i).2).ne' (by linarith [(h.2 i).1]))

def cell (R : ℝ) (x : Pt) : Set (Pt) :=
  Set.Icc (fun _ => -R) (fun _ => R) ∩
    ⋂ j, {y | 0 ≤ eval x (f j) * eval y (f j)}

omit [Fintype ι] in
theorem cell_compact (R : ℝ) (x : Pt) : IsCompact (cell f R x) := by
  apply isCompact_Icc.inter_right
  exact isClosed_iInter fun j =>
    isClosed_le continuous_const (continuous_const.mul (continuous_eval _))

omit [Fintype ι] in
theorem cell_mem {R : ℝ} {x : Pt} (hx : Inside f R x) : x ∈ cell f R x :=
  ⟨⟨fun i => (hx.2 i).1.le,fun i => (hx.2 i).2.le⟩,
    Set.mem_iInter.mpr fun j => mul_self_nonneg (eval x (f j))⟩

theorem wall_interior {R : ℝ} {x y : Pt} (hy : y ∈ cell f R x)
    (hp : 0 < eval y (wall f R)) (hx : Inside f R x) :
    cell f R x ∈ 𝓝 y ∧ ∀ j, 0 < eval x (f j) * eval y (f j) := by
  have hn := hp.ne'
  simp only [wall, map_pow,map_mul,map_prod,map_add,map_sub,eval_C,eval_X,
    ne_eq, sq_eq_zero_iff] at hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  have he (j : ι) : 0 < eval x (f j) * eval y (f j) :=
    lt_of_le_of_ne (Set.mem_iInter.mp hy.2 j)
      (mul_ne_zero (hx.1 j) (prod_ne_zero_iff.mp h₁ j (mem_univ j))).symm
  have hi (i : Fin r) : -R < y i ∧ y i < R := by
    obtain ⟨h₃,h₄⟩ := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp h₂ i (mem_univ i))
    have hlo : -R ≤ y i := hy.1.1 i
    have hhi : y i ≤ R := hy.1.2 i
    constructor <;> by_contra! hh <;> first | apply h₃; linarith | apply h₄; linarith
  have hi' : ∀ᶠ z : Pt in 𝓝 y, ∀ i, -R < z i ∧ z i < R :=
    eventually_all.mpr fun i =>
      (continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hi i).1).and
        ((continuous_apply i).continuousAt.eventually_lt continuousAt_const (hi i).2)
  have he' : ∀ᶠ z : Pt in 𝓝 y, ∀ j, 0 < eval x (f j) * eval z (f j) :=
    eventually_all.mpr fun j =>
      continuousAt_const.eventually_lt (continuousAt_const.mul (continuous_eval _).continuousAt)
        (he j)
  exact ⟨(hi'.and he').mono (fun _ hz =>
    ⟨⟨fun i => (hz.1 i).1.le,fun i => (hz.1 i).2.le⟩,
      Set.mem_iInter.mpr fun j => (hz.2 j).le⟩),he⟩

theorem critical_witness {R ε : ℝ} (T : ℕ) {x : Pt} (hx : Inside f R x)
    (hε : 0 < ε) (hp : 0 < eval x (deform (wall f R) (2*T+1) ε)) :
    ∃ y : Pt, (∀ i, y i ^ (2*T+1) = eval y (rhs (wall f R) (2*T+1) ε i)) ∧
      ∀ j, SignQueries.code (eval y (f j)) = SignQueries.code (eval x (f j)) := by
  let P := deform (wall f R) (2*T+1) ε
  obtain ⟨y,hy,hm⟩ := (cell_compact f R x).exists_isMaxOn ⟨x,cell_mem f hx⟩
    (continuous_eval P).continuousOn
  have hp' : 0 < eval y (wall f R) :=
    (hp.trans_le (hm (cell_mem f hx))).trans_le (deform_le _ _ hε y)
  obtain ⟨hv,hg⟩ := wall_interior f hy hp' hx
  refine ⟨y,critical_eq hε _ _ (hm.isLocalMax hv),fun j => ?_⟩
  rcases mul_pos_iff.mp (hg j) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [SignQueries.code,h₁,h₂]
  · simp [SignQueries.code,h₁,h₂,h₁.not_gt,h₂.not_gt]

/-- No regularity of the original sign hypersurfaces is required. -/
theorem strict_count (x : J → Fin r → ℝ) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hn : ∀ j i, eval (x j) (f i) ≠ 0)
    (hx : Function.Injective (fun j i => SignQueries.code (eval (x j) (f i)))) :
    Fintype.card J ≤ (2 * (Fintype.card ι * d + r * 2) + 1)^r := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun z : J × Fin r => |x z.1 z.2|)).bddAbove
  have hi (j : J) : Inside f (b+1) (x j) := by
    refine ⟨hn j,fun i => abs_lt.mp ?_⟩
    exact (hb (Set.mem_range_self (f := fun z : J × Fin r => |x z.1 z.2|) (j,i))).trans_lt
      (lt_add_one b)
  let T := Fintype.card ι * d + r * 2
  let p := wall f (b+1)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ∀ j, 0 < eval (x j) (deform p (2*T+1) ε) := by
    refine eventually_all.mpr fun j => ?_
    simp only [eval_deform]
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact continuousAt_const.eventually_lt
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      (by simpa [p] using positive_wall f (hi j))
  obtain ⟨ε,hg,hε⟩ := (he.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  choose y hy hpat using fun j => critical_witness f T (hi j) hε (hg j)
  have hyi : Function.Injective y := by
    intro a b e
    apply hx
    funext i
    exact (hpat a i).symm.trans (by rw [e,hpat])
  exact count y hyi (rhs p (2*T+1) ε)
    (fun i => rhs_degree _ _ _ (Nat.lt_succ_of_le (wall_degree f _ hd))) hy

end FairPCA.Critical

