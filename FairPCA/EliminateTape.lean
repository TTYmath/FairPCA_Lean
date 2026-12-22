import FairPCA.Eliminate

/-! # Uniform bit-time construction and decoding of the elimination tests

A test is addressed by a branch and optionally a query row and a
characteristic coefficient. The same table of indices is used when
projecting the family and when reading the returned signs. -/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Projection SignQueries Tape
local instance : ListOps := listOps
variable {α : Type} {c : Ctx α} {m d w : α → ℕ} {r : ℕ}
variable {B : ∀ a, Family (r+1) (m a)} {S : ∀ a, List (Pattern (m a))}

theorem ceiling_fast (hm : N c m) (hd : N c d) : N c (fun a => ceiling (m a) (d a)) :=
  ((N.fixed c 2).mul (hm.mul hd)).add (N.fixed c 3)

theorem span_fast (hm : N c m) (hd : N c d) : N c (fun a => spanBound (m a) (d a)) :=
  (((N.fixed c 2).mul (hm.mul hd)).add ((N.fixed c 3).mul (ceiling_fast hm hd))).succ

theorem order_fast {z : ∀ a, Branch (m a) (d a)} (hz : Key c z) :
    N c (fun a => order (z a)) :=
  ((N.fixed c 2).mul hz.snd.val).add (N.fixed c 3)

theorem enum_index (hm : N c m) (hd : N c d) (hw : N c w) :
    Enum c (fun a => Index (m a) (d a) (w a)) :=
  (hm.succ.fin.prod (hm.mul hd).succ.fin).prod
    ((hw.fin.prod (ceiling_fast hm hd).succ.fin).option)

theorem entries_fast (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : Access c B) (hE : Signs.DB c S)
    {p : ∀ a, Index (m a) (d a) (S a).length} (hp : Key c p) :
    Rapid c (fun a => entries (d a) (B a) (S a).get (p a)) := by
  have hz := hp.fst
  have hs := Marked.sam_fast hm hd hb ha hz
  refine Rapid.optionElim hp.snd (fun a j => entries (d a) (B a) (S a).get ((p a).1,j))
    (Marked.test_fast hm hd hb ha hz) ?_
  intro β u s ht j hj
  have he := (hE.pull ht).get hj.fst
  have hq := Marked.qry_fast (hm.pull ht) (hd.pull ht) (fun b => hb (s b)) (ha.pull ht) he
  exact Lift.tests_rapid (hs.pull ht) hq ((order_fast hz).pull ht) ((span_fast hm hd).pull ht)
    hj.snd.val (fun b => len_sam (hb _) _) (fun b => len_query (hb _) _)

theorem build_access (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : Access c B) (hS : Signs.DB c S) :
    N c (fun a => (build (hb a) (S a)).width) ∧
    Access c (fun a => (build (hb a) (S a)).tests) := by
  have hE := Signs.DB.rows_fast hm hS
  have hI := enum_index hm hd hE.size
  refine ⟨hI.lengthN,indexed_access hI (fun a => entries (d a) (B a) (globalRows (S a)).get) ?_⟩
  exact fun s hs p hp => entries_fast (hm.pull hs) (hd.pull hs)
    (fun b => hb (s b)) (ha.pull hs) (hE.pull hs) hp

variable {v : ∀ a, Pattern (elems (Index (m a) (d a) (w a))).length}

def unpack {m d w : ℕ} (v : Pattern (elems (Index m d w)).length) (j : Index m d w) :=
  v ((slots (Index m d w)).symm j)

theorem read_fast (hm : N c m) (hd : N c d) (hw : N c w) (hv : Signs.Vec c v)
    {z : ∀ a, Branch (m a) (d a)} (hz : Key c z)
    {i : ∀ a, Fin (w a)} (hi : Key c i) :
    Q c (fun a => readSignature (unpack (v a)) (z a) (i a)) := by
  let g := fun a (j : Fin (order (z a)+1)) => unpack (v a) (z a,some (i a,pad (z a) j))
  have hI := enum_index hm hd hw
  have hn := order_fast hz
  refine Lift.decode_fast (v := g) hn ?_
  refine Fast.tabulate hn.succ.fin (fun a j => word (g a j)) ?_
  intro β u s hs j hj
  have hj' : Key u (fun b => pad (z (s b)) (j b)) := hj
  exact (hv.pull hs).get ((hI.pull hs).position
    ((hz.pull hs).prod ((hi.pull hs).prod hj').some))

theorem chosen_fast (hm : N c m) (hd : N c d) (hw : N c w) (hv : Signs.Vec c v)
    {z : ∀ a, Branch (m a) (d a)} (hz : Key c z) :
    Fast c (fun a => [Projection.Marked.pick (fun y => unpack (v a) (y,none)) (z a)]) := by
  have hI := enum_index hm hd hw
  refine Marked.pick_fast hm hd hz (v := fun a y => unpack (v a) (y,none)) ?_
  intro β u s hs j hj
  exact (hv.pull hs).get ((hI.pull hs).position (hj.prod
    (Key.none u (fun b => TailIdx (m (s b)) (d (s b)) (w (s b))))))

theorem answers_fast (hm : N c m) (hd : N c d) (hw : N c w) (hv : Signs.Vec c v) :
    ReadyVector c (fun a => answers (unpack (v a))) := by
  refine assembleVector hw.fin _ ?_
  intro β u s hs i hi
  refine Q.sum ((hm.succ.fin.prod (hm.mul hd).succ.fin).pull hs)
    (fun b z => if Projection.Marked.pick (fun y => unpack (v (s b)) (y,none)) z
      then readSignature (unpack (v (s b))) z (i b) else 0) ?_
  intro γ t l hl z hz
  have hu := hs.trans hl
  have hp := chosen_fast (hm.pull hu) (hd.pull hu) (hw.pull hu) (hv.pull hu) hz
  have hq := read_fast (hm.pull hu) (hd.pull hu) (hw.pull hu) (hv.pull hu) hz (hi.pull hl)
  refine (hp.cond hq (Q.const _ 0)).congr ?_
  intro a; dsimp only; split <;> rfl

end FairPCA.Machine.Uniform.RecSigns
