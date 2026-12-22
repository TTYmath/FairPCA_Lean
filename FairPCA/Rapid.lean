import FairPCA.ProjectionComplete
import FairPCA.SignGlobalTape

/-! Polynomial degree and uniform bit-time evaluation. The evaluation
algorithm is required at every rational argument, including those outside
the region on which a projected sign has its intended meaning. -/
noncomputable section
namespace FairPCA.Machine.Uniform
variable {α β : Type} {c : Ctx α} {u : Ctx β} {r : ℕ} {s : β → α}

structure Rapid (c : Ctx α) (f : α → Projection.Poly r) : Prop where
  degree : Poly c (fun a => (f a).totalDegree)
  eval : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
    ∀ x : β → Fin r → ℚ, (∀ i, Q u (fun b => x b i)) →
      Q u (fun b => MvPolynomial.eval (x b) (f (s b)))

structure DenseRapid (c : Ctx α) (f : α → Polynomial (Projection.Poly r)) : Prop where
  get : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
    ∀ i : β → ℕ, N u i → Rapid u (fun b => (f (s b)).coeff (i b))

theorem DenseRapid.pull {f : α → Polynomial (Projection.Poly r)}
    (h : DenseRapid c f) (hs : Pull u c s) : DenseRapid u (fun b => f (s b)) :=
  ⟨fun _ ht => h.get _ (hs.trans ht)⟩

namespace RecSigns
variable {m : α → ℕ} {B : ∀ a, Projection.Family r (m a)}
structure Access (c : Ctx α) (B : ∀ a, Projection.Family r (m a)) : Prop where
  get : ∀ {β : Type} {u : Ctx β} (s : β → α), Pull u c s →
    ∀ i : ∀ b, Fin (m (s b)), Key u i → Rapid u (fun b => (Sample.atomAt (B (s b)) (i b)).2)

theorem Access.pull (h : Access c B) (hs : Pull u c s) :
    Access u (fun b => B (s b)) := ⟨fun _ ht => h.get _ (hs.trans ht)⟩
end RecSigns

namespace Rapid
open MvPolynomial
variable {f g : α → Projection.Poly r}

theorem pull (h : Rapid c f) (hs : Pull u c s) : Rapid u (fun b => f (s b)) := by
  obtain ⟨k,hk⟩ := h.degree
  exact ⟨⟨k,fun b => by rw [← hs.2]; exact hk _⟩,fun _ ht => h.eval _ (hs.trans ht)⟩

theorem congr (h : Rapid c f) (he : ∀ a, f a = g a) : Rapid c g := (funext he) ▸ h

theorem atPoint (h : Rapid c f) {x : α → Fin r → ℚ} (hx : ∀ i, Q c (fun a => x a i)) :
    Q c (fun a => MvPolynomial.eval (x a) (f a)) :=
  h.eval id ⟨Fast.input _,fun _ => rfl⟩ x hx

theorem zero : Rapid c (fun _ => (0 : Projection.Poly r)) := by
  constructor
  · simpa using Poly.const c 0
  · intro β u s hs x hx; simpa using Q.const u 0

theorem one : Rapid c (fun _ => (1 : Projection.Poly r)) := by
  constructor
  · simpa using Poly.const c 0
  · intro β u s hs x hx; simpa using Q.const u 1

theorem rat {a : α → ℚ} (ha : Q c a) : Rapid c (fun i => (C (a i) : Projection.Poly r)) := by
  constructor
  · simpa using Poly.const c 0
  · intro β u s hs x hx; simpa using ha.pull hs

theorem add (hf : Rapid c f) (hg : Rapid c g) : Rapid c (fun a => f a + g a) := by
  refine ⟨(hf.degree.add hg.degree).mono (fun a =>
    (totalDegree_add _ _).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))),?_⟩
  intro β u s hs x hx
  simp only [map_add]
  exact (hf.eval s hs x hx).add (hg.eval s hs x hx)

theorem neg (hf : Rapid c f) : Rapid c (fun a => -f a) := by
  constructor
  · simpa using hf.degree
  · intro β u s hs x hx; simp only [map_neg]; exact (hf.eval s hs x hx).neg

theorem sub (hf : Rapid c f) (hg : Rapid c g) : Rapid c (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem mul (hf : Rapid c f) (hg : Rapid c g) : Rapid c (fun a => f a * g a) := by
  refine ⟨(hf.degree.add hg.degree).mono (fun _ => totalDegree_mul _ _),?_⟩
  intro β u s hs x hx
  simp only [map_mul]
  exact (hf.eval s hs x hx).mul (hg.eval s hs x hx)

theorem powN (hf : Rapid c f) {n : α → ℕ} (hn : N c n) :
    Rapid c (fun a => f a ^ n a) := by
  refine ⟨(hn.poly.mul hf.degree).mono (fun a => ?_),?_⟩
  · simpa [Nat.mul_comm] using totalDegree_pow (f a) (n a)
  intro β u s hs x hx
  simp only [map_pow]
  exact (hf.eval s hs x hx).powN (hn.pull hs)

end Rapid
end FairPCA.Machine.Uniform
