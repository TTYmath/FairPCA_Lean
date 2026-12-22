import FairPCA.TapeProjectKey

/-!
# Choosing the first passing minor on a tape

Test every candidate in parallel lists using exact determinants and the
same strict threshold as the search. A failing candidate contributes no
bits. A passing candidate contributes a single framed success word. A
final framed failure word makes the first projection total.
-/

namespace FairPCA.Machine.Uniform.Pivots
open Tape Matrix
local notation "Choice" => VolumeSearch.Key
local instance : ListOps := listOps

def emit {n d : ℕ} (F : VolumeSearch.Evaluator) (T : Sq ℤ n) (lo : ℕ)
    (p : Choice n d) : W :=
  if lo < VolumeSearch.score F T p then pair (result (some p)) [] else []

theorem emit_first {n d : ℕ} (F : VolumeSearch.Evaluator) (T : Sq ℤ n) (lo : ℕ)
    (l : List (Choice n d)) :
    ∃ t, (l.map (emit F T lo)).flatten ++ pair [false] [] =
      pair (result (VolumeSearch.scan F T lo l).key) t := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons p l ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, emit, VolumeSearch.scan]
    split
    · exact ⟨(l.map (emit F T lo)).flatten ++ pair [false] [],by simp [pair]⟩
    · exact ih

variable {α : Type} {c : Ctx α} {n d : α → ℕ}
variable {T : ∀ a, Sq ℤ (n a)} {p : ∀ a, Choice (n a) (d a)}

abbrev Input (c : Ctx α) (T : ∀ a, Sq ℤ (n a)) :=
  ReadyMatrix c (fun a => (T a).map (Int.castRingHom ℚ))

theorem Known.score (hp : Known c p) (F : VolumeSearch.Evaluator)
    (hT : Input c T) (hd : N c d) :
    Q c (fun a => (VolumeSearch.score F (T a) (p a) : ℚ)) := by
  have hM : ReadyMatrix c (fun a => ((T a).submatrix (p a).1 (p a).2).map
      (Int.castRingHom ℚ)) := by
    refine assembleMatrix hd.fin _ ?_
    intro β u r hr i j hi hj
    exact (hT.pull hr).get ((hp.pull hr).row hi) ((hp.pull hr).col hj)
  refine (Det.compute hM).abs.congr ?_
  intro a
  simp only [VolumeSearch.score, F.correct]
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,
    Int.cast_det]
  rfl

theorem scanKeys (F : VolumeSearch.Evaluator) (hT : Input c T) (hd : N c d)
    {lo : α → ℕ} (hl : Q c (fun a => (lo a : ℚ)))
    {I : α → Type} [∀ a, Code (I a)] (hi : Enum c I)
    (f : ∀ a, I a → Choice (n a) (d a))
    (body : ∀ {β : Type} {u : Ctx β} (r : β → α), Pull u c r →
      ∀ i : ∀ b, I (r b), Key u i → Known u (fun b => f (r b) (i b))) :
    Found c (fun a => (VolumeSearch.scan F (T a) (lo a) ((elems (I a)).map (f a))).key) := by
  let w := fun a i => emit F (T a) (lo a) (f a i)
  have ht : Fast c (fun a => table (w a)) := by
    refine Fast.tabulate hi w ?_
    intro β u r hr i hkey
    have hp := body r hr i hkey
    have hs := hp.score F (hT.pull hr) (hd.pull hr)
    have hlt := (hl.pull hr).lt hs
    refine (hlt.cond (hp.some.pair (Fast.const _ [])) (Fast.const _ [])).congr ?_
    intro b
    simp only [w, emit, decide_eq_true_eq, Nat.cast_lt]
  have hw := Fast.unary (v := fun a => (elems (I a)).map (w a)) Words.flatten
    (Fast.values (f := w) ht)
  have hu := Fast.binary (u := fun a => ((elems (I a)).map (w a)).flatten)
    (v := fun _ => Tape.pair [false] []) Words.append hw (Fast.const _ _)
  apply Fast.apply Basic.first hu
  intro a
  obtain ⟨t,he⟩ := emit_first F (T a) (lo a) ((elems (I a)).map (f a))
  rw [List.map_map] at he
  exact ⟨_,t,he,rfl⟩

theorem Known.grow (hp : Known c p) (F : VolumeSearch.Evaluator) (hT : Input c T)
    (hn : N c n) (hd : N c d) :
    Found c (fun a => (VolumeSearch.scan F (T a) 0 (VolumeSearch.extensions (p a))).key) := by
  have hl : Q c (fun _ => ((0:ℕ) : ℚ)) := Q.const c _
  exact scanKeys F hT hd.succ (lo := fun _ => 0) hl (hn.fin.prod hn.fin)
    (fun a => VolumeSearch.extend (p a)) (fun _ hr _ hi => (hp.pull hr).extend (hd.pull hr) hi)

theorem Known.pivot (hp : Known c p) (F : VolumeSearch.Evaluator) (hT : Input c T)
    (hn : N c n) (hd : N c d) :
    Found c (fun a => (VolumeSearch.pivot F (T a) (p a)).key) := by
  let lo := fun a => 2 * VolumeSearch.score F (T a) (p a)
  have hl : Q c (fun a => (lo a : ℚ)) := by
    simpa only [lo, Nat.cast_mul, Nat.cast_ofNat] using
      (Q.const c 2).mul (hp.score F hT hd)
  exact scanKeys F hT hd (lo := lo) hl
    ((hn.fin.prod hn.fin).prod (hd.succ.fin.prod hd.succ.fin))
    (fun a => VolumeSearch.exchange (p a))
    (fun _ hr _ hi => (hp.pull hr).exchange (hd.pull hr) hi)

end FairPCA.Machine.Uniform.Pivots
