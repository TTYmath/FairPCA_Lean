import FairPCA.MarkedFormula
import FairPCA.SignGlobalTape

/-! # Selecting the correct specialization from the coefficient signs

Read candidate products in increasing index order, but within each row
read from the highest coefficient down. The first nonzero sign gives
both the number of vanished factors and the degree after skipping them. -/
noncomputable section
namespace FairPCA.Projection.Marked
open Sample Polynomial SignQueries
variable {m d r : ℕ}

def earlier (w z : Branch m d) : Prop :=
  w.1.val < z.1.val ∨ (w.1.val = z.1.val ∧ z.2.val < w.2.val)

open scoped Classical
def pick (v : Branch m d → Fin 3) (z : Branch m d) : Bool :=
  decide (v z ≠ 0 ∧ ∀ w, earlier w z → v w = 0)

theorem branch_unique {B : Family (r+1) m} {x : Point r} {z w : Branch m d}
    (hz : x ∈ branchSet B z) (hw : x ∈ branchSet B w) : z = w :=
  Prod.ext (Fin.ext (hz.1.symm.trans hw.1)) (Fin.ext (hz.2.symm.trans hw.2))

theorem pick_unique {v : Branch m d → Fin 3} {z w : Branch m d}
    (hz : pick v z = true) (hw : pick v w = true) : z = w := by
  simp only [pick,decide_eq_true_eq] at hz hw
  have hn : ¬ earlier w z := fun h => hw.1 (hz.2 w h)
  have hm : ¬ earlier z w := fun h => hz.1 (hw.2 z h)
  unfold earlier at hn hm
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private theorem test_zero (B : Family (r+1) m) (x : Point r) (z : Branch m d) :
    code (value (test B z) x) = 0 ↔
      ((candidate B z.1.val).map (ev x)).coeff z.2.val = 0 := by
  rw [coeff_map]
  change code (value (test B z) x) = 0 ↔ value (test B z) x = 0
  rcases lt_trichotomy (value (test B z) x) 0 with h | h | h
  · simp [code,h,h.not_gt,h.ne]
  · simp [h,code]
  · simp [code,h,h.ne']

theorem pick_correct (B : Family (r+1) m) {x : Point r} {z : Branch m d}
    (hx : x ∈ branchSet B z) : pick (fun i => code (value (test B i) x)) z = true := by
  rw [pick,decide_eq_true_eq]
  constructor
  · rw [Ne,test_zero,candidate_map _ _ hx,← hx.2,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (product_ne_zero _)
  · intro w hw
    rw [test_zero]
    rcases hw with he | ⟨he,hl⟩
    · change (slice (Rat.castHom ℝ) x ((marked B.atoms).coeff w.1.val)).coeff w.2.val = 0
      rw [marked_slice,auxiliary_lower _ (he.trans_eq hx.1.symm),coeff_zero]
    · rw [he,candidate_map _ _ hx]
      exact coeff_eq_zero_of_natDegree_lt (hx.2.trans_lt hl)

theorem pick_iff {B : Family (r+1) m} (hd : B.Bounded d) (x : Point r) (z : Branch m d) :
    pick (fun i => code (value (test B i) x)) z = true ↔ x ∈ branchSet B z := by
  obtain ⟨w,hw⟩ := branch_cover hd x
  exact ⟨fun h => (pick_unique h (pick_correct B hw)).symm ▸ hw, pick_correct B⟩

def factor (w z : Branch m d) (u : Fin 3) : ℚ :=
  let δ : ℚ := if u = 0 then 1 else 0
  if w.1.val < z.1.val then δ
  else if w.1.val = z.1.val then (if z.2.val < w.2.val then δ else 1)
  else 1

theorem pick_prod (v : Branch m d → Fin 3) (z : Branch m d) :
    (if v z = 0 then 0 else (1 : ℚ)) * ∏ w, factor w z (v w) =
      if pick v z then 1 else 0 := by
  by_cases h : pick v z = true
  · rw [if_pos h]
    rw [pick,decide_eq_true_eq] at h
    rw [if_neg h.1,one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases h1 : i.1.val < z.1.val
    · simp [factor,h1,h.2 i (Or.inl h1)]
    by_cases h2 : i.1.val = z.1.val
    · by_cases h3 : z.2.val < i.2.val
      · simp [factor,h2,h3,h.2 i (Or.inr ⟨h2,h3⟩)]
      · simp [factor,h2,h3]
    simp [factor,h1,h2]
  · rw [if_neg h]
    simp only [pick,decide_eq_true_eq] at h
    by_cases hz : v z = 0
    · rw [if_pos hz,zero_mul]
    obtain ⟨i,hi⟩ := not_forall.mp (fun ht => h ⟨hz,ht⟩)
    obtain ⟨he,hi⟩ := Classical.not_imp.mp hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show factor i z (v i) = 0 from ?_),mul_zero]
    rcases he with hl | ⟨he,hl⟩
    · simp [factor,hl,hi]
    · simp [factor,he,hl,hi]

end FairPCA.Projection.Marked

namespace FairPCA.Machine.Uniform.Marked
open Projection Projection.Marked Tape
variable {α : Type} {c : Ctx α} {m d : α → ℕ} {z : ∀ a, Branch (m a) (d a)}

private theorem factor_fast {w : ∀ a, Branch (m a) (d a)} {v : α → Fin 3}
    (hw : Key c w) (hz : Key c z) (hv : Key c v) :
    Q c (fun a => factor (w a) (z a) (v a)) := by
  have h0 : Key c (fun _ => (0 : Fin 3)) := Fast.const _ _
  have hu := Q.chooseEq hv h0 (Q.const c 1) (Q.const c 0)
  have h1 := hw.fst.val.lt hz.fst.val
  have h2 := hw.fst.val.eq hz.fst.val
  have h3 := hz.snd.val.lt hw.snd.val
  have ho := Q.const c 1
  refine (h1.cond hu (h2.cond (h3.cond hu ho) ho)).congr fun a => ?_
  simp only [factor,decide_eq_true_eq]
  split_ifs <;> rfl

local instance : ListOps := listOps

theorem pick_fast (hm : N c m) (hd : N c d) (hz : Key c z)
    {v : ∀ a, Branch (m a) (d a) → Fin 3}
    (h : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ i : ∀ b, Branch (m (s b)) (d (s b)), Key u i → Key u (fun b => v (s b) (i b))) :
    Fast c (fun a => [pick (v a) (z a)]) := by
  have h0 : Key c (fun _ => (0 : Fin 3)) := Fast.const _ _
  have hp := Q.prod (hm.succ.fin.prod (hm.mul hd).succ.fin)
    (fun a i => factor i (z a) (v a i)) (fun s hs i hi =>
      factor_fast hi (hz.pull hs) (h s hs i hi))
  have hu := Q.chooseEq (h id ⟨Fast.input _,fun _ => rfl⟩ z hz) h0 (Q.const c 0) (Q.const c 1)
  have hq : Q c (fun a => if pick (v a) (z a) then 1 else 0) :=
    (hu.mul hp).congr (fun a => congrArg Binary.rational (pick_prod (v a) (z a)))
  refine ((Q.const c 0).lt hq).congr fun a => ?_
  cases pick (v a) (z a) <;> norm_num

end FairPCA.Machine.Uniform.Marked
