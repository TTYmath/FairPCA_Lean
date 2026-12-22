import FairPCA.MarkedInterpolation
import FairPCA.RapidPoly

/-! # Tape construction of the cleared branch sampler

Only the marked coefficient and the chosen degree are needed to compute
the sampler. No zero test or division is performed at a grid point. -/
noncomputable section
namespace FairPCA.Machine.Uniform.Marked
open Projection Projection.Marked Polynomial
variable {α : Type} {c : Ctx α} {r : ℕ} {m d : α → ℕ}

theorem border_fast {f : α → Polynomial (Projection.Poly r)}
    (hf : DenseRapid c f) {j : α → ℕ} (hj : N c j) :
    DenseRapid c (fun a => border (f a) (j a)) := by
  have hl : Rapid c (fun a => (f a).coeff (j a) ^ 2) :=
    (hf.get id ⟨Fast.input _,fun _ => rfl⟩ j hj).powN (N.fixed c 2)
  have hr : Rapid c (fun a => guardNum (f a) (j a)) := by
    refine Rapid.add (Rapid.sum hj
      (fun a i => (f a).coeff (j a) ^ 2 + (f a).coeff i.val ^ 2) ?_) hl
    intro β u s hs i hi
    exact (hl.pull hs).add ((hf.get s hs _ hi.val).powN (N.fixed u 2))
  have ht := (DenseRapid.C hl).mul DenseRapid.X
  have hu := DenseRapid.C hr
  exact (hf.mul (ht.sub hu)).mul (ht.add hu)

theorem sam_fast {B : ∀ a, Family (r+1) (m a)} {z : ∀ a, Branch (m a) (d a)}
    (hm : N c m) (hd : N c d) (hb : ∀ a, (B a).Bounded (d a))
    (ha : RecSigns.Access c B) (hz : Key c z) :
    DenseRapid c (fun a => sam (B a) (z a)) := by
  have ht := border_fast (candidate_fast hm hd hb ha hz.fst.val) hz.snd.val
  exact ht.mul ht.derivative

end FairPCA.Machine.Uniform.Marked
