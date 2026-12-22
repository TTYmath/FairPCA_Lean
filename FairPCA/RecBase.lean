import FairPCA.Rapid

/-! # Sign enumeration with arbitrary output order

A successful call writes a duplicate-free list of all realized sign vectors.
A fixed-dimensional enumeration is reduced to a single extension step
that can use sign enumeration in one fewer variable.
-/
namespace FairPCA.Machine.Uniform.RecSigns
open Projection SignQueries

def Enumerate (r : ℕ) : Prop :=
  ∀ {α : Type} {c : Ctx α} {m d : α → ℕ} {B : ∀ a, Family r (m a)},
    N c c.size → N c m → N c d → (∀ a, (B a).Bounded (d a)) → Access c B →
    ∃ L : ∀ a, List (Pattern (m a)), Signs.DB c L ∧
      ∀ a, Exact (B a) (L a) ∧ (L a).Nodup

def Step (r : ℕ) : Prop :=
  ∀ {α : Type} {c : Ctx α} {m d : α → ℕ} {B : ∀ a, Family (r+1) (m a+1)}
    {L : ∀ a, List (Pattern (m a))},
    N c c.size → N c m → N c d → (∀ a, (B a).Bounded (d a)) → Access c B →
    Signs.DB c L → (∀ a, Exact (shorter (B a)) (L a) ∧ (L a).Nodup) →
    ∃ T : ∀ a, List (Pattern (m a+1)), Signs.DB c T ∧
      ∀ a, Exact (B a) (T a) ∧ (T a).Nodup

end FairPCA.Machine.Uniform.RecSigns
