import FairPCA.TapeNat
import FairPCA.SignRows

/-! Leading zeros embed suffix queries in the full vector of exponents. -/
namespace FairPCA.SignQueries

def pad {m : ℕ} (j : ℕ) (e : Pattern j) : Pattern m := fun i =>
  if h : m-j ≤ i.val then e ⟨i.val-(m-j),by omega⟩ else 0

theorem pad_self {m : ℕ} (e : Pattern m) : pad m e = e := by
  funext i
  simp [pad]

theorem pad_step {m j : ℕ} (h : j < m) (e : Pattern j) :
    pad (m := m) (j+1) (prepend 0 e) = pad j e := by
  funext i
  by_cases hi : m-j ≤ i.val
  · have hl : m-(j+1) ≤ i.val := by omega
    rw [pad,pad,dif_pos hl,dif_pos hi]
    have he : (⟨i.val-(m-(j+1)),by omega⟩ : Fin (j+1)) =
        (⟨i.val-(m-j),by omega⟩ : Fin j).succ := Fin.ext (by simp; omega)
    rw [he,prepend,Fin.cons_succ]
  · rw [pad,pad,dif_neg hi]
    split
    · next hl =>
      have he : (⟨i.val-(m-(j+1)),by omega⟩ : Fin (j+1)) = 0 := Fin.ext (by simp; omega)
      rw [he,prepend,Fin.cons_zero]
    · rfl

end FairPCA.SignQueries

namespace FairPCA.Machine.Uniform.Signs
open Tape SignQueries

theorem pad_fast {α : Type} {c : Ctx α} {m j : α → ℕ} {e : ∀ a, Pattern (j a)}
    (hm : N c m) (hj : N c j) (hle : ∀ a, j a ≤ m a)
    (he : Fast c (fun a => table (fun i => word (e a i)))) :
    Fast c (fun a => table (fun i => word (pad (m := m a) (j a) (e a) i))) := by
  refine Fast.tabulate hm.fin _ ?_
  intro β d r hr i hi
  let b (z : β) := decide (m (r z)-j (r z) ≤ (i z).val)
  have hb : Fast d (fun z => [b z]) := ((hm.sub hj).pull hr).le hi.val
  let f (z : β) := word (pad (m := m (r z)) (j (r z)) (e (r z)) (i z))
  have hf : Fast d (fun z => if b z then f z else f z) := by
    apply hb.cases
    · have hp := Pull.restrict d (fun z => b z = true)
      have hz (z : {z // b z = true}) : m (r z.val)-j (r z.val) ≤ (i z.val).val :=
        of_decide_eq_true z.property
      let t (z : {z // b z = true}) : Fin (j (r z.val)) :=
        ⟨(i z.val).val - (m (r z.val)-j (r z.val)), by
          have := hz z
          have := hle (r z.val)
          omega⟩
      have ht : Key (d.restrict (fun z => b z = true)) t :=
        (hi.val.sub ((hm.sub hj).pull hr)).pull hp
      refine ((he.pull (hr.trans hp)).lookup ht).congr fun z => ?_
      exact (congrArg word (dif_pos (hz z) : pad (m := m (r z.val)) _ (e (r z.val))
        (i z.val) = _)).symm
    · refine (Fast.const _ (word (0 : Fin 3))).congr fun z => ?_
      have hz : ¬ m (r z.val)-j (r z.val) ≤ (i z.val).val := of_decide_eq_false z.property
      simp only [f, pad,dif_neg hz]
  simpa only [ite_self] using hf

end FairPCA.Machine.Uniform.Signs
