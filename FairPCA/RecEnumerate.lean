import FairPCA.RecBase
import FairPCA.RecSlice

/-! # Sign enumeration at each fixed dimension

The zero-dimensional case reads the constants once. For positive dimension
the loop runs for the original number of tests. An extension routine
works on every reachable suffix and every exact ordering of its patterns.
The polynomial count on sign patterns bounds the space carried between
successive iterations of the loop.
-/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Tape SignQueries Sample Projection

variable {α : Type} {c : Ctx α} {r : ℕ} {m d : α → ℕ}

private theorem code_fast {x : α → ℚ} (hx : Q c x) :
    Key c (fun a => code (x a : ℝ)) := by
  have hp := (Q.const c 0).lt hx
  have hn := hx.negative
  have hv (k : Fin 3) := Fast.const c (word k)
  refine (hp.cond (hv 1) (hn.cond (hv 2) (hv 0))).congr fun a => ?_
  simp only [code,Rat.cast_pos,Rat.cast_lt_zero,decide_eq_true_eq]
  split_ifs <;> rfl

private theorem constant_eq {n : ℕ} (B : Family 0 n) (i : Fin n) :
    code ((MvPolynomial.eval (0 : Fin 0 → ℚ) (atomAt B i).2 : ℚ) : ℝ) = signAt B 0 i := by
  have he : (Rat.castHom ℝ).comp (MvPolynomial.eval (0 : Fin 0 → ℚ)) =
      MvPolynomial.eval₂Hom (Rat.castHom ℝ) (0 : Fin 0 → ℝ) := by
    ext j
    · simp
    exact Fin.elim0 j
  simp only [signAt,lifted,MvPolynomial.eval_map]
  exact congrArg code (DFunLike.congr_fun he _)

theorem enumerate_zero : Enumerate 0 := by
  intro α c m d B _ hm _ _ hB
  let L (a : α) := [signAt (B a) 0]
  refine ⟨L,?_,?_⟩
  · have hv : Signs.Vec c (fun a => signAt (B a) 0) := by
      refine Fast.tabulate hm.fin (fun a i => word (signAt (B a) 0 i)) ?_
      intro β u s hs i hi
      have he := (hB.get s hs i hi).atPoint (x := fun _ => 0) (fun j => Fin.elim0 j)
      exact (code_fast he).congr fun z => congrArg word (constant_eq _ _)
    have hnil : Signs.DB c (fun a => ([] : List (Pattern (m a)))) := Fast.const c []
    exact hnil.cons hv
  · intro a
    refine ⟨fun v => ?_,by simp [L]⟩
    rw [show L a = [signAt (B a) 0] from rfl,List.mem_singleton]
    exact ⟨fun he => ⟨0,he.symm⟩,fun ⟨x,he⟩ => he.symm.trans
      (congrArg (signAt (B a)) (Subsingleton.elim _ _))⟩

theorem Access.tailBlock {B : ∀ a, Family r (m a)} {j : α → ℕ}
    (h : Access c B) (hm : N c m) (hj : N c j) (hl : ∀ a, j a ≤ m a) :
    Access c (fun a => RecSigns.tailBlock (B a) (j a) (hl a)) := by
  constructor
  intro β u s hs i hi
  let t := fun z => offset (hl (s z)) (i z)
  have ht : Key u t := ((hm.sub hj).pull hs).add hi.val
  exact (h.get s hs t ht).congr fun z => congrArg Prod.snd (tail_atom _ _ _).symm

theorem enumerate_succ (h : Step r) : Enumerate (r+1) := by
  intro α c m d B hc hm hd hb hB
  have hloop : ∃ w, Fast c w ∧ ∀ a, stateAt (B a) (m a) (w a) := by
    refine Fast.loopRelation (fun a => stateAt (B a)) hm
      ⟨_,Fast.const c (Signs.db [blank]),fun _ => state_initial _⟩ ?_
      (state_poly hm hd (r+1)) (fun a _ hj _ hw => state_bound (hb a) hj hw)
    intro β u s hs j hj hl w hw hvalid
    choose L he hex hn using fun z => hvalid z (hl z).le
    let C := fun z => tailBlock (B (s z)) (j z+1) (hl z)
    have hshort (z) : Exact (shorter (C z)) (L z) ∧ (L z).Nodup := by
      rw [show shorter (C z) = _ from tail_step _ (hl z)]
      exact ⟨hex z,hn z⟩
    have hsize : N u u.size := (hc.pull hs).congr (fun z => congrArg Binary.unary (hs.2 z))
    have hL : Signs.DB u L := hw.congr he
    obtain ⟨T,hT,ht⟩ := h (B := C) hsize hj (hd.pull hs)
      (fun z => tail_degree (hb _) (hl z)) ((hB.pull hs).tailBlock (hm.pull hs) hj.succ hl)
      hL hshort
    exact ⟨_,hT,fun z _ => ⟨T z,rfl,ht z⟩⟩
  obtain ⟨w,hw,hv⟩ := hloop
  choose L he hex hn using fun a => hv a le_rfl
  refine ⟨L,hw.congr he,fun a => ⟨?_,hn a⟩⟩
  simpa only [tail_full] using hex a

theorem enumerate (step : ∀ r, Enumerate r → Step r) (r : ℕ) : Enumerate r := by
  induction r with
  | zero => exact enumerate_zero
  | succ r ih => exact enumerate_succ (step r ih)

end FairPCA.Machine.Uniform.RecSigns
