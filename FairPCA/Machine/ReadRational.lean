-- Adapted from SmoothedSDPLean, SmoothedSDP/ReadRational.lean.
import FairPCA.Machine.ReadEntry
import FairPCA.Machine.WordLibrary

/-!
# Denominator extraction and inversion on canonical rational words

The denominator is already in the required natural format. For a nonzero
number, its reciprocal exchanges the two natural words and keeps the sign.
-/

namespace FairPCA.Machine.Uniform.Words
open Tape Binary

namespace Entry

abbrev firstN : T := { machine with start := Phase.size true false }

private theorem retarget {q v t u} (h : Exec machine q v t u) : Exec firstN q v t u := by
  induction h with
  | halt h => exact .halt h
  | step h _ ih => exact .step h ih

theorem firstNatural : PolyRel fun x y => ∃ (n : ℕ) (s : W), x = natural n ++ s ∧
    y = natural n := by
  refine ⟨firstN,3,?_⟩
  rintro _ _ ⟨n,s,rfl,rfl⟩
  have hd : E .discard s [] (record true (natural n) [])
      ((natural n).length + 1 + s.length + 1) (natural n) := by
    simpa [record] using discard s (natural n).reverse
  have hh := retarget (naturalPart true false n s [] hd)
  have hi : BitMachine.initial firstN (natural n ++ s) =
      Natural.triple (natural n ++ s) [] [] := by
    funext i
    rcases i with (_ | (_ | _)) <;> rfl
  rw [Runs, hi]
  exact hh.mono (by rw [List.length_append]; ring_nf; omega)

end Entry

private theorem inverse_word {q : ℚ} (hq : q ≠ 0) :
    rational q⁻¹ = decide (q.num < 0) :: (natural q.den ++ natural q.num.natAbs) := by
  have hn : q.num ≠ 0 := mt Rat.num_eq_zero.mp hq
  have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  rw [rational, Rat.den_inv, if_neg hn, Rat.num_inv]
  rcases lt_or_gt_of_ne hn with h | h
  · simp [Int.sign_eq_neg_one_of_neg h, h, q.den_pos]
  · simp [Int.sign_eq_one_of_pos h, h.not_gt, hd.not_gt]

private theorem nat_word (k : ℕ) :
    rational (k : ℚ) = false :: (natural k ++ natural 1) := by
  simp [rational]

variable [Closure]

private theorem parts :
    Fast (context rational) (fun q => natural q.num.natAbs ++ natural q.den) :=
  Fast.apply tail (Fast.input _) fun q => ⟨decide (q.num < 0),_,rfl,rfl⟩

theorem numeratorWord : Fast (context rational) (fun q => natural q.num.natAbs) :=
  Fast.apply Entry.firstNatural parts fun q => ⟨q.num.natAbs,natural q.den,rfl,rfl⟩

theorem denominatorWord : Fast (context rational) (fun q => natural q.den) :=
  Fast.apply Natural.skip parts fun q => ⟨q.num.natAbs,rfl⟩

theorem castNatural {α : Type} {c : Ctx α} {n : α → ℕ}
    (hn : Fast c (fun a => natural (n a))) : Q c (fun a => (n a : ℚ)) := by
  have h : Fast c (fun _ => natural 1) :=
    Fast.apply (const (natural 1)) (Fast.input c) fun _ => rfl
  have hp : Fast c (fun a => natural (n a) ++ natural 1) :=
    Fast.apply append (hn.pair h) fun a => ⟨natural (n a), natural 1, rfl, rfl⟩
  have hg : Fast c (fun a => false :: (natural (n a) ++ natural 1)) :=
    Fast.apply (prepend false) hp fun a => ⟨natural (n a) ++ natural 1, rfl, rfl⟩
  exact hg.congr fun a => (nat_word (n a)).symm

theorem denominator : PolyRel fun x y => ∃ q : ℚ, x = rational q ∧ y = rational (q.den : ℚ) :=
  certify rational (fun q => rational (q.den : ℚ))
    (castNatural (n := Rat.den) denominatorWord)

theorem inverse : unaryRel rational (fun q => rational q⁻¹) := by
  have hb : Fast (context rational) (fun q => [decide (q.num < 0)]) :=
    Fast.apply head (Fast.input _) fun q => ⟨_,natural q.num.natAbs ++ natural q.den,rfl,rfl⟩
  have hp : Fast (context rational) (fun q => natural q.den ++ natural q.num.natAbs) :=
    Fast.apply append (denominatorWord.pair numeratorWord)
      fun q => ⟨natural q.den,natural q.num.natAbs,rfl,rfl⟩
  let swap (q : ℚ) := decide (q.num < 0) :: (natural q.den ++ natural q.num.natAbs)
  have hs : Fast (context rational) swap := Fast.apply cons (hb.pair hp)
    fun q => ⟨decide (q.num < 0),_,rfl,rfl⟩
  have h0 : Fast (context rational) (fun _ => rational 0) :=
    Fast.apply (const _) (Fast.input _) fun _ => rfl
  have hz : Fast (context rational) (fun q => [decide (q = 0)]) := by
    apply Fast.apply eq ((Fast.input _).pair h0)
    intro q
    have he : rational q = rational 0 ↔ q = 0 := by
      refine ⟨fun h => (rational_unique (congrArg (· ++ []) h)).1, ?_⟩
      rintro rfl; rfl
    exact ⟨rational q,rational 0,rfl,by simp [he]⟩
  apply certify
  apply Fast.apply choose (hz.pair (h0.pair hs))
  intro q
  refine ⟨decide (q = 0),rational 0,swap q,rfl,?_⟩
  by_cases hq : q = 0
  · simp [hq]
  · simpa only [decide_eq_true_eq, if_neg hq] using inverse_word hq

end FairPCA.Machine.Uniform.Words
