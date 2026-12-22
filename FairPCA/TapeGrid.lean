import FairPCA.TapeFinish
import FairPCA.TapeExponentTuple

/-! A second, exact input format for fixed-dimensional feasibility.
For degree at most d the (d+1)-by-...-by-(d+1) evaluation table
determines every atom. Only the dimension bound is fixed. -/
noncomputable section
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}
open Systems


theorem Fast.appendWords {x y : α → W} (hx : Fast c x) (hy : Fast c y) :
    Fast c (fun a => x a ++ y a) :=
  Fast.binary (u := x) (v := y) Words.append hx hy

namespace Grid
variable {σ : Type} {m r R d : ℕ}

def point (φ : MvPolynomial σ ℚ →+* ℚ) (B : Block σ m) : W :=
  pack (B.atoms.map (fun a => pair (Block.tag a.1) (Header.rational (φ a.2))))

def cube {n : ℕ} : (l : ℕ) → ((Fin l → Fin n) → W) → W
  | 0, f => f Fin.elim0
  | l+1, f => table (fun j : Fin n => cube l fun t => f (Fin.cons j t))

theorem cube_inj {n : ℕ} (l : ℕ) : Function.Injective (cube (n := n) l) := by
  induction l with
  | zero =>
    intro f g h
    funext x
    rw [show x = Fin.elim0 from Subsingleton.elim _ _]
    exact h
  | succ l ih =>
    intro f g h
    rw [cube,cube] at h
    funext x
    have e := congrFun (ih (congrFun (table_inj h) (x 0))) (Fin.tail x)
    simpa using e

def samples (hr : r ≤ R) (d : ℕ) (B : Block (Fin r) m) :=
  cube (n := d+1) R fun t =>
    point (MvPolynomial.eval fun i => ((t (i.castLE hr)).val : ℚ)) B

def input (hr : r ≤ R) (d : ℕ) (B : Block (Fin r) m) :=
  Binary.unary r ++ (Binary.unary m ++ (Binary.unary d ++ samples hr d B))

theorem eval_unique {f g : MvPolynomial (Fin r) ℚ}
    (hf : f.totalDegree ≤ d) (hg : g.totalDegree ≤ d)
    (h : ∀ t : Fin r → Fin (d+1), MvPolynomial.eval (fun i => ((t i).val : ℚ)) f =
      MvPolynomial.eval (fun i => ((t i).val : ℚ)) g) : f = g := by
  let S : Finset ℚ := Finset.univ.image fun i : Fin (d+1) => (i.val : ℚ)
  have hc : S.card = d+1 := by
    unfold S
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j e
      change (i.val : ℚ) = j.val at e
      exact Fin.ext (by exact_mod_cast e)
  by_contra he
  have hh := MvPolynomial.schwartz_zippel_totalDegree (sub_ne_zero.mpr he) S
  have hz (x : Fin r → ℚ) (hx : x ∈ Fintype.piFinset (fun _ => S)) :
      MvPolynomial.eval x (f-g) = 0 := by
    have hm : ∀ i, ∃ j : Fin (d+1), (j.val : ℚ) = x i := by
      simpa [S] using (Fintype.mem_piFinset.mp hx)
    choose t ht using hm
    rw [← show (fun i => ((t i).val : ℚ)) = x from funext ht,map_sub,h,sub_self]
  rw [Finset.filter_true_of_mem hz,Fintype.card_piFinset] at hh
  simp only [hc, Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_pow] at hh
  rw [div_self (by positivity), le_div_iff₀ (by positivity), one_mul] at hh
  have hd := (MvPolynomial.totalDegree_sub f g).trans (max_le hf hg)
  exact Nat.not_succ_le_self d ((show d+1 ≤ (f-g).totalDegree from by exact_mod_cast hh).trans hd)

theorem point_eq {B C : Block σ m} {φ : MvPolynomial σ ℚ →+* ℚ}
    (h : point φ B = point φ C) :
    B.atoms.map (fun a => (a.1,φ a.2)) = C.atoms.map (fun a => (a.1,φ a.2)) := by
  let enc : Relation × ℚ → W := fun a => pair (Block.tag a.1) (Header.rational a.2)
  have hi : Function.Injective enc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain ⟨h₁,h₂⟩ := split_frame (x := Block.tag i) (y := Block.tag j) he
    have hx : x = y := (Header.rational_unique (s := []) (t := []) (by rw [h₂])).1
    cases i <;> cases j <;> simp_all [Block.tag]
  apply List.map_injective_iff.mpr hi
  simpa only [List.map_map, Function.comp_def, enc] using pack_inj h

theorem samples_inj (hr : r ≤ R) {B C : Block (Fin r) m}
    (hb : B.Bounded d) (hc : C.Bounded d) (h : samples hr d B = samples hr d C) :
    B = C := by
  have ht := cube_inj (n := d+1) R h
  have he (t : Fin r → Fin (d+1)) :
      let φ := MvPolynomial.eval (fun i => ((t i).val : ℚ))
      B.atoms.map (fun a => (a.1,φ a.2)) = C.atoms.map (fun a => (a.1,φ a.2)) := by
    let z (i : Fin R) : Fin (d+1) := if hi : i.val < r then t ⟨i.val,hi⟩ else 0
    simpa [z] using point_eq (B := B) (C := C) (congrFun ht z)
  have ea : B.atoms = C.atoms := by
    apply List.ext_getElem (B.count.trans C.count.symm)
    intro i hi hj
    have e (t : Fin r → Fin (d+1)) :=
      List.getElem_of_eq (he t) (show i < (B.atoms.map
        (fun a => (a.1,MvPolynomial.eval (fun j => ((t j).val : ℚ)) a.2))).length by simpa)
    simp only [List.getElem_map, Prod.mk.injEq] at e
    exact Prod.ext (e 0).1 (eval_unique (hb _ (List.getElem_mem hi))
      (hc _ (List.getElem_mem hj)) fun t => (e t).2)
  cases B; cases C; congr


section FastGrid

theorem writeCube {n : α → ℕ} (hn : N c n) (l : ℕ) (f : ∀ a, (Fin l → Fin (n a)) → W)
    (body : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ t : ∀ b, Fin l → Fin (n (r b)), TupleAccess.Read u t →
        Fast u (fun b => f (r b) (t b))) :
    Fast c (fun a => cube l (f a)) := by
  induction l generalizing α with
  | zero =>
    exact body id ⟨Fast.input c,fun _ => rfl⟩ (fun _ => Fin.elim0) (fun i => i.elim0)
  | succ l ih =>
    simp only [cube]
    refine Fast.tabulate hn.fin _ ?_
    intro β u r hr j hj
    refine ih (hn.pull hr) (fun b t => f (r b) (Fin.cons (j b) t)) ?_
    intro γ v s hs t ht
    refine body _ (hr.trans hs) (fun z => Fin.cons (j (s z)) (t z)) ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa using hj.pull hs
    | succ i => simpa using ht i

theorem tupleRat {n : α → ℕ} {t : ∀ a, Fin R → Fin (n a)}
    (ht : TupleAccess.Read c t) {i : α → Fin R} (hi : Key c i) :
    Q c (fun a => ((t a (i a)).val : ℚ)) := by
  have gen (l : List (Fin R)) : Q c (fun a =>
      (l.map fun j => if i a = j then ((t a j).val : ℚ) else 0).sum) := by
    induction l with
    | nil => simpa using Q.const c 0
    | cons j l ih =>
      simp only [List.map_cons,List.sum_cons]
      refine Q.add ?_ ih
      exact TupleAccess.choose (hi.eq (i := i) (j := fun _ => j) (Fast.const _ _))
        (ht j).val.rat (Q.const c 0)
  simpa [← List.ofFn_eq_map,List.sum_ofFn] using gen (List.finRange R)

end FastGrid

end Grid

end FairPCA.Machine.Uniform

