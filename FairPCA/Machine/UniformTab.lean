-- Adapted from SmoothedSDPLean, SmoothedSDP/UniformTab.lean.
import FairPCA.Machine.UniformBase

/-! Tabulation by a single machine working at every index. The body can
access the original input through a projection. Its time exponent must be
uniform across the entire dependent family. -/
namespace FairPCA.Machine.Uniform
open Tape

variable {α : Type} {c : Ctx α} {ι : α → Type} [∀ a, Code (ι a)]

private def extended (hi : Enum c ι) : Ctx (Σ a, ι a) where
  input p := pair (c.input p.1) (word p.2)
  size p := c.size p.1
  two p := c.two _
  bound := by
    have h : Poly c (fun a => (c.input a).length) := c.bound
    obtain ⟨k,hk⟩ := ((((Poly.const c 2).mul h).add (Poly.const c 1)).add hi.length)
    refine ⟨k,fun p => le_trans ?_ (hk p.1)⟩
    rw [pair_length]
    exact Nat.add_le_add_left (member_length (List.mem_map.mpr ⟨p.2,Code.mem _,rfl⟩)) _

variable [Basic] [Closure]

theorem Fast.tabulate (hi : Enum c ι) (f : ∀ a, ι a → W)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, ι (r b), Key d i → Fast d (fun b => f (r b) (i b))) :
    Fast c (fun a => table (f a)) := by
  let d := extended hi
  have hx : Fast d (fun p => Tape.pair (c.input p.1) (word p.2)) := Fast.input d
  have hp : Pull d c Sigma.fst := ⟨hx.first,fun _ => rfl⟩
  have hy := body Sigma.fst hp Sigma.snd hx.second
  obtain ⟨M,k,hM⟩ := hx.second.pair hy
  have hs : Fast c (fun a => pack ((elems (ι a)).map
      (fun i => Tape.pair (c.input a) (word i)))) := by
    apply Fast.apply Basic.distribute ((Fast.input c).pair hi)
    exact fun a => ⟨c.input a,(elems (ι a)).map word,rfl,
      by simp only [List.map_map, Function.comp_def]⟩
  unfold table
  apply hs.batch (M := M) (k := k)
  intro a
  generalize elems (ι a) = xs
  induction xs with
  | nil => exact .nil
  | cons i xs ih => exact .cons (hM ⟨a,i⟩) ih

theorem Fast.values {f : ∀ a, ι a → W} (h : Fast c (fun a => table (f a))) :
    Fast c (fun a => pack ((elems (ι a)).map (f a))) := by
  apply Fast.apply Basic.values h
  intro a
  refine ⟨(elems (ι a)).map fun i => (word i,f a i), ?_,?_⟩
  · unfold table; simp only [List.map_map, Function.comp_def]
  · simp only [List.map_map, Function.comp_def]

omit [Basic] [Closure] in
theorem elems_univ (I : Type) [Code I] [Fintype I] :
    (⟨(elems I : Multiset I),Code.nodup⟩ : Finset I) = Finset.univ := by
  ext i
  simp only [Finset.mem_univ, iff_true]
  exact Multiset.mem_coe.mpr (Code.mem _)

variable [∀ a, Fintype (ι a)]

theorem Q.sum (hi : Enum c ι) (f : ∀ a, ι a → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, ι (r b), Key d i → Q d (fun b => f (r b) (i b))) :
    Q c (fun a => ∑ i, f a i) := by
  have ht := Fast.tabulate hi (fun a i => Binary.rational (f a i)) body
  apply Fast.apply Basic.sum (Fast.values (f := fun a i => Binary.rational (f a i)) ht)
  intro a
  refine ⟨(elems (ι a)).map (f a),?_,?_⟩
  · simp only [List.map_map, Function.comp_def]
  · dsimp only
    rw [← elems_univ (ι a)]
    rfl

theorem Q.prod (hi : Enum c ι) (f : ∀ a, ι a → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, ι (r b), Key d i → Q d (fun b => f (r b) (i b))) :
    Q c (fun a => ∏ i, f a i) := by
  have ht := Fast.tabulate hi (fun a i => Binary.rational (f a i)) body
  apply Fast.apply Basic.prod (Fast.values (f := fun a i => Binary.rational (f a i)) ht)
  intro a
  refine ⟨(elems (ι a)).map (f a),?_,?_⟩
  · simp only [List.map_map, Function.comp_def]
  · dsimp only
    rw [← elems_univ (ι a)]
    rfl

end FairPCA.Machine.Uniform
