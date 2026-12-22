import FairPCA.SignRows

/-! # Separation of zero signs by two strict signs

One positive shift works simultaneously for all the sampled points
and all the input polynomials. Equal shifted codes retain their common
sign, and different shifted codes identify an original zero.
-/

namespace FairPCA.Critical
open MvPolynomial SignQueries

theorem margin {α : Type} [Fintype α] (v : α → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, v i ≠ 0 → δ < |v i| := by
  classical
  let S := Finset.univ.filter fun i => v i ≠ 0
  have hs (i) : i ∈ S ↔ v i ≠ 0 := by simp [S]
  by_cases h : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i => |v i|) h
    have hp := abs_pos.mpr ((hs i).mp hi)
    exact ⟨|v i| / 2,half_pos hp,fun j hj =>
      lt_of_lt_of_le (half_lt_self hp) (hm j ((hs j).mpr hj))⟩
  · exact ⟨1,one_pos,fun i hi => (h ⟨i,(hs i).mpr hi⟩).elim⟩

def recoverCode (s t : Fin 3) := if s = t then s else 0

theorem recoverCode_shift {δ x : ℝ} (hδ : 0 < δ) (hx : x ≠ 0 → δ < |x|) :
    x - δ ≠ 0 ∧ x - -δ ≠ 0 ∧ recoverCode (code (x-δ)) (code (x - -δ)) = code x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have hs := hx hn.ne
    rw [abs_of_neg hn] at hs
    have hl : x - δ < 0 := by linarith
    have hr : x - -δ < 0 := by linarith
    exact ⟨hl.ne,hr.ne,by simp only [code, recoverCode, if_neg (not_lt.mpr hn.le),
      if_neg (not_lt.mpr hl.le),if_neg (not_lt.mpr hr.le), if_pos hn, if_pos hl, if_pos hr,
      if_true]⟩
  · have hl : 0 - δ < 0 := by linarith
    have hr : 0 < 0 - -δ := by linarith
    exact ⟨hl.ne,hr.ne',by norm_num [code,recoverCode,hδ,not_lt.mpr hδ.le]; decide⟩
  · have hs := hx hp.ne'
    rw [abs_of_pos hp] at hs
    have hl : 0 < x - δ := by linarith
    have hr : 0 < x - -δ := by linarith
    exact ⟨hl.ne',hr.ne',by simp only [code,recoverCode,if_pos hp,if_pos hl,if_pos hr,if_true]⟩

theorem shift_patterns {r m d : ℕ} {ι : Type} [Fintype ι] (x : ι → Fin r → ℝ)
    (f : Fin m → MvPolynomial (Fin r) ℝ) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hx : Function.Injective (fun j i => code (eval (x j) (f i)))) :
    ∃ g : (Fin m × Bool) → MvPolynomial (Fin r) ℝ,
      (∀ i, (g i).totalDegree ≤ d) ∧ (∀ j i, eval (x j) (g i) ≠ 0) ∧
        Function.Injective (fun j i => code (eval (x j) (g i))) := by
  obtain ⟨δ,hδ,hv⟩ := margin fun p : ι × Fin m => eval (x p.1) (f p.2)
  let g := fun p : Fin m × Bool => f p.1 - C (if p.2 then δ else -δ)
  have h (j : ι) (i : Fin m) := recoverCode_shift hδ (hv (j,i))
  refine ⟨g,fun i => (totalDegree_sub_C_le _ _).trans (hd i.1),?_,?_⟩
  · rintro j ⟨i,b⟩
    cases b
    · simpa [g] using (h j i).2.1
    · simpa [g] using (h j i).1
  · have he (j : ι) (i : Fin m) :
        recoverCode (code (eval (x j) (g (i,true)))) (code (eval (x j) (g (i,false)))) =
          code (eval (x j) (f i)) := by
      simpa [g] using (h j i).2.2
    intro j l hjl
    apply hx
    funext i
    exact (he j i).symm.trans ((congrArg₂ recoverCode (congrFun hjl (i,true))
      (congrFun hjl (i,false))).trans (he l i))

end FairPCA.Critical
