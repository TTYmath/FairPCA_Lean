import FairPCA.TapeRead

/-!
# Rational projection on binary tapes

Each adjugate entry is the determinant of a matrix with one row replaced by
a coordinate vector. Rational division is total, so a singular Gram matrix
produces zero, exactly as in the recovery procedure. The final word contains
the rational entries in row-major order with all intermediate tags removed.
-/
namespace FairPCA.Machine.Uniform
open Tape Matrix FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

section Inverse
variable {J : α → Type} [∀ a, Code (J a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
  {A : ∀ a, Matrix (J a) (J a) ℚ}

theorem ReadyMatrix.adjugate (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => (A a).adjugate) := by
  refine assembleMatrix hA.keys _ ?_
  intro β u r hr i j hi hj
  simp only [Matrix.adjugate_apply]
  apply Det.compute
  refine assembleMatrix (hA.keys.pull hr) _ ?_
  intro γ t s hs l k hl hk
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  exact Q.chooseEq hl (hj.pull hs)
    (Q.chooseEq hk (hi.pull hs) (Q.const _ 1) (Q.const _ 0))
    ((hA.pull (hr.trans hs)).get hl hk)

/-- This implements the ordinary totalized matrix inverse, including order zero. -/
theorem ReadyMatrix.inverse (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => (A a)⁻¹) := by
  have hc := hA.adjugate
  have hd := Det.compute hA
  refine assembleMatrix hA.keys _ ?_
  intro β u r hr i j hi hj
  refine (((hc.pull hr).get hi hj).div (hd.pull hr)).congr ?_
  intro b
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
  rw [mul_comm]

end Inverse

section Output
variable {n : α → ℕ}

theorem array_flatten {A : Type} {k : ℕ} (f : A → W) (x : Fin k → A) :
    ((List.finRange k).map (fun i => f (x i))).flatten = Header.array f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ, List.map_cons, List.flatten_cons, Header.array, List.map_map]
    exact congrArg (List.append (f (x 0))) (ih (fun i => x i.succ))

/-- Tabulate a dependent array and remove the temporary length tags and keys. -/
theorem writeArray {A : α → Type} (hn : N c n) (f : ∀ a, A a → W)
    (x : ∀ a, Fin (n a) → A a)
    (body : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ i : ∀ b, Fin (n (r b)), Key u i → Fast u (fun b => f (r b) (x (r b) (i b)))) :
    Fast c (fun a => Header.array (f a) (x a)) := by
  have ht := Fast.tabulate hn.fin (fun a i => f a (x a i)) body
  have hv := Fast.values (f := fun a i => f a (x a i)) ht
  exact (Fast.unary (v := fun a => (elems (Fin (n a))).map (fun i => f a (x a i)))
    Words.flatten hv).congr fun a => array_flatten (f a) (x a)

theorem ReadyMatrix.header {A : ∀ a, Sq ℚ (n a)} (hA : ReadyMatrix c A) (hn : N c n) :
    Fast c (fun a => Header.matrix (A a)) := by
  refine writeArray (A := fun a => Fin (n a) → ℚ) hn
    (fun _ => Header.array Header.rational) (fun a i j => A a i j) ?_
  intro β u r hr i hi
  refine writeArray (A := fun _ => ℚ) (hn.pull hr) (fun _ => Header.rational)
    (fun b j => A (r b) (i b) j) ?_
  intro γ t s hs j hj
  rw [rational_eq]
  exact (hA.pull (hr.trans hs)).get (hi.pull hs) hj

end Output

variable {n d : α → ℕ}

/-- Entrywise access for rectangular input matrices. The two indices are
available as unary words in any extended computation context. -/
def Entries (c : Ctx α) (V : ∀ a, Matrix (Fin (n a)) (Fin (d a)) ℚ) :=
  ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
    ∀ (i : ∀ b, Fin (n (r b))) (j : ∀ b, Fin (d (r b))), Key u i → Key u j →
      Q u (fun b => V (r b) (i b) (j b))

theorem gramMatrix (hn : N c n) (hd : N c d)
    (V : ∀ a, Matrix (Fin (n a)) (Fin (d a)) ℚ) (entry : Entries c V) :
    ReadyMatrix c (fun a => (V a)ᵀ * V a) := by
  refine assembleMatrix hd.fin _ ?_
  intro β u r hr i j hi hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Q.sum (hn.fin.pull hr) _ ?_
  intro γ t s hs l hl
  exact (entry _ (hr.trans hs) _ _ hl (hi.pull hs)).mul
    (entry _ (hr.trans hs) _ _ hl (hj.pull hs))

theorem projectorMatrix (hn : N c n) (hd : N c d)
    (V : ∀ a, Matrix (Fin (n a)) (Fin (d a)) ℚ) (entry : Entries c V) :
    ReadyMatrix c (fun a => frameProjector (V a)) := by
  have hinv := (gramMatrix hn hd V entry).inverse
  refine assembleMatrix hn.fin _ ?_
  intro β u r hr i j hi hj
  simp only [frameProjector, Matrix.mul_apply, Matrix.transpose_apply]
  refine Q.sum (hd.fin.pull hr) _ ?_
  intro γ t s hs l hl
  refine (entry _ (hr.trans hs) _ _ (hi.pull hs) hl).mul ?_
  refine Q.sum (hd.fin.pull (hr.trans hs)) _ ?_
  intro δ v z hz k hk
  have h := (hr.trans hs).trans hz
  exact ((hinv.pull h).get (hl.pull hz) hk).mul
    (entry _ h _ _ (hj.pull (hs.trans hz)) hk)

theorem projector (hn : N c n) (hd : N c d)
    (V : ∀ a, Matrix (Fin (n a)) (Fin (d a)) ℚ) (entry : Entries c V) :
    Fast c (fun a => Header.matrix (frameProjector (V a))) :=
  (projectorMatrix hn hd V entry).header hn

theorem finishProjector (hn : N c n) (hd : N c d)
    (V : ∀ a, Matrix (Fin (n a)) (Fin (d a)) ℤ)
    (entry : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ (i : ∀ b, Fin (n (r b))) (j : ∀ b, Fin (d (r b))), Key u i → Key u j →
      Q u (fun b => (V (r b) (i b) (j b) : ℚ))) :
    Fast c (fun a => Header.matrix (VolumeSearch.finish (V a))) := by
  simp only [VolumeSearch.finish_eq]
  exact projector hn hd (fun a => (V a).map (Int.castRingHom ℚ)) entry

end FairPCA.Machine.Uniform
