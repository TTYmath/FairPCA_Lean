import FairPCA.SampleGridAccept

/-!
# Dimension-zero tests and dispatch for a one-variable cap

Every point of the padded grid gives the same constant values in
dimension zero. Only its first row is needed for that branch.
-/

noncomputable section
namespace FairPCA.Machine.Uniform.Grid
open Tape Systems Sample SignQueries
open scoped Classical
variable {α : Type} {c : Ctx α} {m d : α → ℕ}

private theorem code_fast {x : α → ℚ} (hx : Q c x) :
    Key c (fun a => code (x a : ℝ)) := by
  have hp := (Q.const c 0).lt hx
  have hn := hx.negative
  have hv (k : Fin 3) := Fast.const c (word k)
  refine (hp.cond (hv 1) (hn.cond (hv 2) (hv 0))).congr fun a => ?_
  simp only [code,Rat.cast_pos,Rat.cast_lt_zero,decide_eq_true_eq]
  split_ifs <;> rfl

private def constants {m : ℕ} (B : Block (Fin 0) m) : Pattern m := fun i =>
  code ((MvPolynomial.eval (0 : Fin 0 → ℚ) (atomAt B i).2 : ℚ) : ℝ)

private theorem constants_correct {m : ℕ} (B : Block (Fin 0) m) :
    accept B (constants B) = true ↔ B.sat := by
  have he : (Rat.castHom ℝ).comp (MvPolynomial.eval (0 : Fin 0 → ℚ)) =
      MvPolynomial.eval₂Hom (Rat.castHom ℝ) (0 : Fin 0 → ℝ) := by
    ext i
    · simp
    exact Fin.elim0 i
  have hh (f : MvPolynomial (Fin 0) ℚ) :
      ((MvPolynomial.eval 0 f : ℚ) : ℝ) = MvPolynomial.eval₂Hom (Rat.castHom ℝ) 0 f :=
    DFunLike.congr_fun he f
  have hs : B.sat ↔ B.Holds (MvPolynomial.eval₂Hom (Rat.castHom ℝ) 0) := by
    exact ⟨fun ⟨x,hx⟩ => by rwa [Subsingleton.elim x 0] at hx, fun h => ⟨0,h⟩⟩
  simp only [hs,accept,decide_eq_true_eq,constants,acceptSign_iff,hh,holds_iff_index]

theorem constant_fast {B : ∀ a, Block (Fin 0) (m a)}
    (h : Fast c (fun a => input (R := 1) (Nat.zero_le _) (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) := by
  obtain ⟨hm,_,hs⟩ := inputParts h
  have hp : Fast c (fun a => point (MvPolynomial.eval (0 : Fin 0 → ℚ)) (B a)) := by
    simp only [samples,cube] at hs
    have ht : Key c (fun a => (0 : Fin (d a+1))) := N.fixed _ 0
    refine (hs.lookup ht).congr fun a => ?_
    apply congrArg (fun f : Fin 0 → ℚ => point (MvPolynomial.eval f) (B a))
    exact Subsingleton.elim _ _
  have ha := accept_fast (B := B) (s := fun a => constants (B a)) hm (by
    intro β u r hr i hi
    have hv := readPoint (hp.pull hr) hi
    exact ⟨hv.first,code_fast hv.second⟩)
  refine ((Q.const c 0).lt ha).congr fun a => ?_
  rw [List.cons.injEq]
  refine ⟨?_,rfl⟩
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,← constants_correct]
  split <;> simp_all

def OneProgram : Prop :=
  ∀ {α : Type} {c : Ctx α} {m d : α → ℕ} {B : ∀ a, Block (Fin 1) (m a)},
    (∀ a, (B a).Bounded (d a)) →
    Fast c (fun a => input (R := 1) le_rfl (d a) (B a)) →
    Fast c (fun a => [decide (B a).sat])

private theorem solve_zero {n : α → ℕ} {B : ∀ a, Block (Fin (n a)) (m a)}
    {hr : ∀ a, n a ≤ 1} (hz : ∀ a, n a = 0)
    (h : Fast c (fun a => input (hr a) (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) := by
  have he : n = fun _ => 0 := funext hz
  subst n
  exact constant_fast h

private theorem solve_one (one : OneProgram) {n : α → ℕ}
    {B : ∀ a, Block (Fin (n a)) (m a)}
    {hr : ∀ a, n a ≤ 1} (hz : ∀ a, n a ≠ 0)
    (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (hr a) (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) := by
  have he : n = fun _ => 1 := funext fun a => by have := hr a; have := hz a; omega
  subst n
  exact one hd h

theorem solve_dispatch (one : OneProgram) {n : α → ℕ}
    {B : ∀ a, Block (Fin (n a)) (m a)} {hr : ∀ a, n a ≤ 1}
    (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (hr a) (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) := by
  have hn : N c n := (splitUnary (n := n) h).1
  have hb := hn.eq (N.fixed c 0)
  have hs : Fast c (fun a => if decide (n a = 0) then [decide (B a).sat]
      else [decide (B a).sat]) := by
    apply hb.cases
    · have hp := Pull.restrict c (fun a => decide (n a = 0) = true)
      exact solve_zero (fun z => of_decide_eq_true z.property) (h.pull hp)
    · have hp := Pull.restrict c (fun a => decide (n a = 0) = false)
      exact solve_one one (fun z => of_decide_eq_false z.property)
        (fun _ => hd _) (h.pull hp)
  simpa only [ite_self] using hs

theorem solver_of_one (one : OneProgram) : Nonempty (Solver 1) := by
  let J := Σ r : ℕ, Σ m : ℕ, Σ d : ℕ, {B : Block (Fin r) m // r ≤ 1 ∧ B.Bounded d}
  let B : ∀ a : J, Block (Fin a.1) a.2.1 := fun a => a.2.2.2.val
  let hr : ∀ a : J, a.1 ≤ 1 := fun a => a.2.2.2.property.1
  let c := Words.context (fun a : J => input (hr a) a.2.2.1 (B a))
  obtain ⟨M,k,hk⟩ := solve_dispatch one (B := B) (hr := hr) (d := fun a => a.2.2.1)
    (fun a => a.2.2.2.property.2) (Fast.input c)
  exact ⟨⟨M,k,fun {_ _ _} h B hd => hk ⟨_,_,_,⟨B,h,hd⟩⟩⟩⟩

end FairPCA.Machine.Uniform.Grid
