import FairPCA.RecSolver
import FairPCA.RecMerge
import FairPCA.RapidIndex

/-! # A single extension step from polynomial projection

The projection computes rational tests, all of them evaluated in one fewer
variable. Access.bound makes a numerical degree bound available on tape.
The lower-dimensional enumeration is called once, then its list of signs
is decoded and all fiber lists are merged.
-/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Projection SignQueries Sample

def ProjectorTime (r : ℕ) : Prop :=
  ∀ {α : Type} {c : Ctx α} {m d : α → ℕ} {B : ∀ a, Family (r+1) (m a)}
    {S : ∀ a, List (Pattern (m a))},
    N c c.size → N c m → N c d → (∀ a, (B a).Bounded (d a)) →
    Access c B → Signs.DB c S →
    ∃ P : ∀ a, Data (B a) (S a),
      N c (fun a => (P a).width) ∧ Access c (fun a => (P a).tests) ∧
      (∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
        ∀ v : ∀ b, Pattern (P (s b)).width, Signs.Vec u v →
          ReadyVector u (fun b => (P (s b)).read (v b)))

variable {r : ℕ} {α : Type} {c : Ctx α} {m : α → ℕ} {B : ∀ a, Family (r+1) (m a)}
  {S : ∀ a, List (Pattern (m a))}

theorem decode_fibers (P : ∀ a, Data (B a) (S a)) (hm : N c m) (hS : Signs.DB c S)
    {T : ∀ a, List (Pattern (P a).width)} (hT : Signs.DB c T)
    (read : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
      ∀ v : ∀ b, Pattern (P (s b)).width, Signs.Vec u v →
        ReadyVector u (fun b => (P (s b)).read (v b))) :
    Signs.DB c (fun a => liftStep (P a) (T a)) := by
  let dec := fun a v => decodeGlobal (S a) ((P a).read v)
  have h := Signs.DB.merge (f := fun a i => dec a ((T a).get i)) hT.size hm (by
    intro β u s hs i hi
    have hr := read s hs _ ((hT.pull hs).get hi)
    exact Signs.DB.decode_fast (hm.pull hs) (hS.pull hs) hr)
  refine h.congr fun a => ?_
  dsimp only
  rw [← List.flatMap_map (T a).get (dec a),List.map_get_finRange]
  rfl

theorem step_of_projector (h : ProjectorTime r) (he : Enumerate r) : Step r := by
  intro α c m d B L hc hm hd hb ha hL hl
  let S := fun a => SignQueries.expand (L a)
  have hS : Signs.DB c S := Signs.DB.expand hm hL
  obtain ⟨P,hw,ht,hr⟩ := h hc hm.succ hd hb ha hS
  obtain ⟨d',hd',hb'⟩ := ht.bound hc hw
  obtain ⟨T,hT,ht'⟩ := he hc hw hd' hb' ht
  exact ⟨_,decode_fibers P hm.succ hS hT hr, fun a =>
    ⟨lift_correct (cover (hl a).1) (P a) (ht' a).1,List.nodup_dedup _⟩⟩

theorem solver_of_projection (R : ℕ) (h : Reads R) (proj : ∀ r, ProjectorTime r) :
    Nonempty (Grid.Solver R) :=
  solver R h (enumerate fun r => step_of_projector (proj r))

end FairPCA.Machine.Uniform.RecSigns
