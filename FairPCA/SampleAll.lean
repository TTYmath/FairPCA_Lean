import FairPCA.SampleSigns

/-!
# A simultaneous representative of all signs

At the target point, replace each test by the equality or strict
inequality specifying its sign. A sign reversal can negate the boundary
product. Both factors in the sampling polynomial then change sign, so
the same samples work for the whole sign pattern.
-/
noncomputable section
namespace FairPCA.Sample
open Polynomial Systems SignQueries

private def specify (t : ℝ) (a : Relation × ℝ[X]) : Relation × ℝ[X] :=
  if 0 < a.2.eval t then (.pos,a.2)
  else if a.2.eval t < 0 then (.pos,-a.2)
  else (.eq,a.2)

private theorem specify_holds (t : ℝ) (a : Relation × ℝ[X]) :
    (specify t a).1.holds ((specify t a).2.eval t) := by
  unfold specify
  split_ifs <;> simp only [Relation.holds,eval_neg] <;> linarith

private theorem specify_code {t u : ℝ} {a : Relation × ℝ[X]}
    (h : (specify t a).1.holds ((specify t a).2.eval u)) :
    code (a.2.eval u) = code (a.2.eval t) := by
  unfold specify at h
  split_ifs at h
  · next ht => simp [code,show 0 < a.2.eval u from h,ht]
  · next ht hn =>
    have hu : a.2.eval u < 0 := by simpa [Relation.holds] using h
    simp [code,ht,hn,hu,hu.not_gt]
  · next ht hn =>
    have ht' := le_antisymm (not_lt.mp ht) (not_lt.mp hn)
    rw [ht',show a.2.eval u = 0 from h]

private theorem product_specify (s : Tests ℝ) (t : ℝ) :
    product (s.map (specify t)) = product s ∨
      product (s.map (specify t)) = -product s := by
  induction s with
  | nil => left; rfl
  | cons a s ih =>
    rw [List.map_cons,product,product]
    by_cases hz : a.2 = 0
    · simpa [specify,hz] using ih
    rcases ih with ih|ih <;> rw [ih] <;> unfold specify <;>
      split_ifs <;> simp_all

theorem match_tests (s : Tests ℝ) (t : ℝ) :
    ∃ u ∈ (sample s).roots, ∀ a ∈ s, code (a.2.eval u) = code (a.2.eval t) := by
  let R := radius (product s)
  have he := product_specify s t
  have hR (x : ℝ) (hx : (product (s.map (specify t))).eval x = 0) : |x| < R := by
    apply root_lt_radius (product_ne_zero s)
    rcases he with h|h <;> simpa [h] using hx
  have hm : sampleAt (s.map (specify t)) R = sample s := by
    change _ = sampleAt s R
    rcases he with h|h
    · simp only [sampleAt,boundary,h]
    · simp only [sampleAt,boundary,h,neg_mul,map_neg,mul_neg,neg_neg]
  have hh : holds (s.map (specify t)) t := by
    simp only [holds,List.forall_mem_map]
    exact fun a _ => specify_holds t a
  obtain ⟨u,hu,hs⟩ := (feasible_iff_rootsAt _ R hR).mp ⟨t,hh⟩
  rw [hm] at hu
  exact ⟨u,hu,fun a ha => specify_code (hs _ (List.mem_map_of_mem ha))⟩

theorem match_signs {m r : ℕ} (B : Block (Fin (r+1)) m) (x : Fin r → ℝ) (t : ℝ) :
    ∃ u ∈ points B x, signs B x u = signs B x t := by
  obtain ⟨u,hu,hs⟩ := match_tests (fiber (Rat.castHom ℝ) x B) t
  refine ⟨u,Multiset.mem_toFinset.mpr hu,funext fun i => ?_⟩
  exact hs ((atomAt B i).1, family B x i)
    (List.mem_map.mpr ⟨atomAt B i,List.get_mem _ _,rfl⟩)

end FairPCA.Sample
