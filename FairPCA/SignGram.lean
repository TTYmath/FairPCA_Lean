import FairPCA.SignWords

/-! Integer rank tests implemented by rational tape determinants. -/
namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries Matrix
variable {α : Type} {c : Ctx α} {m n : α → ℕ}

theorem rank_fast (hm : N c m) (hn : N c n) (v : ∀ a, Fin (m a) → Fin (n a) → ℤ)
    (hv : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ (i : ∀ z, Fin (m (r z))) (j : ∀ z, Fin (n (r z))), Key d i → Key d j →
        Q d (fun z => (v (r z) (i z) (j z) : ℚ))) :
    Fast c (fun a => [independent (v a)]) := by
  let G := fun a => Matrix.of (v a) * (Matrix.of (v a))ᵀ
  have hG : ReadyMatrix c (fun a => (G a).map (Int.castRingHom ℚ)) := by
    refine assembleMatrix hm.fin _ ?_
    intro β d r hr i j hi hj
    simp only [G,Matrix.map_apply,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,
      Int.cast_sum,Int.cast_mul,Int.coe_castRingHom]
    refine Q.sum (hn.pull hr).fin _ ?_
    intro γ e s hs l hl
    exact (hv _ (hr.trans hs) _ l (hi.pull hs) hl).mul (hv _ (hr.trans hs) _ l (hj.pull hs) hl)
  refine ((Q.const c 0).lt (Det.compute hG).abs).congr ?_
  intro a
  have hd : ((G a).det : ℚ) = ((G a).map (Int.castRingHom ℚ)).det := Int.cast_det _
  simp only [← hd,abs_pos,Int.cast_ne_zero, independent,VolumeSearch.FL.det_correct,G]

theorem row_fast (hm : N c m) {e x : ∀ a, Pattern (m a)} (he : Vec c e) (hx : Vec c x) :
    Q c (fun a => (rowZ (e a) (x a) : ℚ)) := by
  simp only [rowZ_cast,SignQueries.row]
  refine Q.prod hm.fin _ ?_
  intro β d r hr i hi
  have h := (hx.pull hr).get hi
  have hv : Q d (fun z => val (x (r z) (i z))) :=
    Q.chooseEq h (j := fun _ => 1) (Fast.const _ _) (Q.const _ 1)
      (Q.chooseEq h (j := fun _ => 2) (Fast.const _ _) (Q.const _ (-1)) (Q.const _ 0))
  exact hv.powN ((he.pull hr).get hi).val

variable {S L : ∀ a, List (Pattern (m a))}

theorem test_fast (hm : N c m) (hS : DB c S) (hL : DB c L) :
    Fast c (fun a => [independent (fun i => values (S a) ((L a).get i))]) := by
  refine rank_fast hL.size hS.size (fun a i => values (S a) ((L a).get i)) ?_
  exact fun _ hr _ _ hi hj => row_fast (hm.pull hr) ((hL.pull hr).get hi) ((hS.pull hr).get hj)

theorem occurs_fast (hm : N c m) (hS : DB c S) (hL : DB c L)
    {q : ∀ a, Fin (L a).length → ℤ} (hq : ReadyVector c (fun a i => (q a i : ℚ)))
    {x : ∀ a, Pattern (m a)} (hx : Vec c x) :
    Fast c (fun a => [occurs (S a) (L a).get (q a) (x a)]) := by
  let v := fun a => Fin.cons (α := fun _ => Fin ((S a).length+1) → ℤ)
    (probe (S a) (x a)) (augmented (S a) (L a).get (q a))
  refine rank_fast hL.size.succ hS.size.succ v ?_
  intro β d r hr i j hi hj
  refine fin_cases hi (fun z l => Binary.rational (v (r z) l (j z))) ?_ ?_
  · refine fin_cases hj (fun z l => Binary.rational (v (r z) 0 l)) ?_ ?_
    · simp only [v,Fin.cons_zero,probe,Int.cast_zero]
      exact Q.const _ _
    · intro γ e s hs t ht
      have h₁ := (hS.pull (hr.trans hs)).get ht
      have h₂ := hx.pull (hr.trans hs)
      refine (Fast.apply Basic.eq (h₁.pair h₂) (y := fun z =>
        [decide (vec ((S (r (s z))).get (t z)) = vec (x (r (s z))))])
        (fun _ => ⟨_,_,rfl,rfl⟩) |>.cond (Q.const _ 1) (Q.const _ 0)).congr ?_
      intro z
      have inj {l : ℕ} : Function.Injective (vec (m := l)) := by
        intro a b he
        exact funext fun i => Code.inj (congrFun (table_inj he) i)
      simp only [v, Fin.cons_zero, probe, Fin.cons_succ, inj.eq_iff,
        decide_eq_true_eq,Int.cast_ite,Int.cast_one,Int.cast_zero]
      split <;> rfl
  · intro γ e s hs t ht
    refine fin_cases (hj.pull hs)
      (fun z l => Binary.rational (v (r (s z)) (t z).succ l)) ?_ ?_
    · simp only [v,Fin.cons_succ,augmented,Fin.cons_zero]
      exact (hq.pull (hr.trans hs)).get ht
    · intro δ b u hu l hl
      simp only [v,Fin.cons_succ,augmented]
      have h := (hr.trans hs).trans hu
      exact row_fast (hm.pull h) ((hL.pull h).get (ht.pull hu)) ((hS.pull h).get hl)

end FairPCA.Machine.Uniform.Signs
