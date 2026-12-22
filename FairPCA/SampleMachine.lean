import FairPCA.SampleMoments

/-!
# One moment transducer for all univariate rational blocks

The input contains unary count and degree bound, the dense rational
polynomials in atom order, and the exponent vector. Relation tags are
unnecessary for a moment and are used separately by the acceptance test.
-/
noncomputable section
namespace FairPCA.Machine.Uniform
open Sample Systems SignQueries Tape

variable {m d : ℕ}

def momentInput (d : ℕ) (B : Block (Fin 1) m) (e : Pattern m) : W :=
  pair (pair (Binary.unary m) (Binary.unary d))
    (pair (table (fun i => Hermite.dense (familyQ B 0 i))) (table (fun i => word (e i))))

theorem moments_machine :
    ∃ (M : T) (k : ℕ), ∀ (m d : ℕ) (B : Block (Fin 1) m) (e : Pattern m),
      B.Bounded d → Runs M (momentInput d B e) (((momentInput d B e).length + 2)^k)
        (Binary.rational (moments B 0 e)) := by
  let J := Σ m : ℕ, Σ d : ℕ, {B : Block (Fin 1) m // B.Bounded d} × Pattern m
  let B : ∀ a : J, Block (Fin 1) a.1 := fun a => a.2.2.1.val
  let e : ∀ a : J, Pattern a.1 := fun a => a.2.2.2
  let c := Words.context (fun a : J => momentInput a.2.1 (B a) (e a))
  have h : Fast c (fun a => momentInput a.2.1 (B a) (e a)) := Fast.input _
  unfold momentInput at h
  have hf : FamilyAccess c (fun a => familyQ (B a) 0) := by
    constructor
    intro β t r hr i hi
    exact (dense_access ((h.second.first.pull hr).lookup hi)).2
  obtain ⟨M,k,hk⟩ := moments_fast (B := B) (e := e) (x := fun _ => 0)
    (fun a => a.2.2.1.property) h.first.first h.first.second hf h.second.second
  refine ⟨M,k,fun m d B e hd => ?_⟩
  have he : castPoint (0 : Fin 0 → ℚ) = 0 := Subsingleton.elim _ _
  rw [← he]
  exact hk ⟨m,d,⟨B,hd⟩,e⟩

end FairPCA.Machine.Uniform
