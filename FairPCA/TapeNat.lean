import FairPCA.TapeMax

/-! # Comparisons and truncated subtraction of unary indices

An existing unary bound makes it possible to read a binary natural
back into unary without introducing an exponential expansion.
-/

namespace FairPCA.Machine.Uniform
open Tape

variable {α : Type} {c : Ctx α} {n m : α → ℕ}

theorem N.binary (hn : N c n) : BN c n := by
  simpa using (SignedParts.numerator hn.rat).abs

theorem BN.unary_of_le (hn : BN c n) (hm : N c m) (h : ∀ a, n a ≤ m a) : N c n := by
  have hw : Fast c (fun a => Binary.natural (n a) ++ Binary.unary (m a)) :=
    Fast.binary (u := fun a => Binary.natural (n a)) (v := fun a => Binary.unary (m a))
      Words.append hn hm
  refine Fast.apply ReadOps.read hw (fun a => ⟨n a, Binary.unary (m a), rfl, ?_, rfl⟩)
  simpa [Binary.unary] using (h a).trans (Nat.le_succ _)

theorem N.sub (hn : N c n) (hm : N c m) : N c (fun a => n a - m a) :=
  (hn.binary.sub hm.binary).unary_of_le hn (fun _ => Nat.sub_le _ _)

theorem N.le (hn : N c n) (hm : N c m) :
    Fast c (fun a => [decide (n a ≤ m a)]) :=
  hn.binary.le hm.binary

theorem N.lt (hn : N c n) (hm : N c m) :
    Fast c (fun a => [decide (n a < m a)]) :=
  hn.succ.le hm

theorem N.eq (hn : N c n) (hm : N c m) :
    Fast c (fun a => [decide (n a = m a)]) := by
  refine (Fast.apply Basic.eq (hn.pair hm) (y := fun a =>
      [decide (Binary.unary (n a) = Binary.unary (m a))])
      (fun _ => ⟨_,_,rfl,rfl⟩)).congr ?_
  intro a
  have he : Binary.unary (n a) = Binary.unary (m a) ↔ n a = m a := by
    refine ⟨fun h => ?_, fun h => congrArg _ h⟩
    simpa [Binary.unary] using congrArg List.length h
  simp [he]

end FairPCA.Machine.Uniform
