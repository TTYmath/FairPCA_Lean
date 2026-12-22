import FairPCA.RapidFamily

/-! A uniform procedure for each coefficient. Indices above the actual
degree always return zero. -/
noncomputable section
namespace FairPCA.Machine.Uniform.DenseRapid
open Polynomial
variable {α : Type} {c : Ctx α} {r : ℕ} {f g : α → Polynomial (Projection.Poly r)}

theorem degree (hf : DenseRapid c f) {l : α → ℕ} (hl : N c l)
    (hb : ∀ a, (f a).natDegree ≤ l a) :
    ∃ b : α → ℕ, Poly c b ∧ ∀ a i, ((f a).coeff i).totalDegree ≤ b a := by
  obtain ⟨k,hk⟩ := Rapid.uniform hl.succ.fin (fun a i => (f a).coeff i.val)
    (fun s hs i hi => hf.get _ hs _ hi.val)
  refine ⟨_,(Poly.size c).pow k,fun a i => ?_⟩
  by_cases hi : i ≤ l a
  · exact hk a ⟨i,Nat.lt_succ_of_le hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt ((hb a).trans_lt (Nat.lt_of_not_ge hi))]
    simp

theorem C {p : α → Projection.Poly r} (hp : Rapid c p) :
    DenseRapid c (fun a => Polynomial.C (p a)) := by
  refine ⟨?_⟩
  intro β u s hs i hi
  refine (Rapid.cond (hi.eq (N.fixed u 0)) (hp.pull hs) Rapid.zero).congr ?_
  intro b
  simp [coeff_C,eq_comm]

theorem X : DenseRapid c (fun _ => (Polynomial.X : Polynomial (Projection.Poly r))) := by
  refine ⟨?_⟩
  intro β u s hs i hi
  refine (Rapid.cond ((N.fixed u 1).eq hi) Rapid.one Rapid.zero).congr ?_
  intro b
  simp [coeff_X]

theorem one : DenseRapid c (fun _ => (1 : Polynomial (Projection.Poly r))) := by
  simpa using C (Rapid.one (r := r) (c := c))

theorem add (hf : DenseRapid c f) (hg : DenseRapid c g) : DenseRapid c (fun a => f a + g a) := by
  refine ⟨fun s hs i hi => ?_⟩
  simp only [coeff_add]
  exact (hf.get _ hs i hi).add (hg.get _ hs i hi)

theorem sub (hf : DenseRapid c f) (hg : DenseRapid c g) : DenseRapid c (fun a => f a - g a) := by
  refine ⟨fun s hs i hi => ?_⟩
  simp only [coeff_sub]
  exact (hf.get _ hs i hi).sub (hg.get _ hs i hi)

theorem mul (hf : DenseRapid c f) (hg : DenseRapid c g) : DenseRapid c (fun a => f a * g a) := by
  refine ⟨?_⟩
  intro β u s hs i hi
  refine (Rapid.sum hi.succ (fun b j =>
    (f (s b)).coeff j.val * (g (s b)).coeff (i b-j.val)) ?_).congr ?_
  · intro γ v t ht j hj
    exact (hf.get _ (hs.trans ht) _ hj.val).mul
      (hg.get _ (hs.trans ht) _ ((hi.pull ht).sub hj.val))
  · intro b
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]

theorem derivative (hf : DenseRapid c f) : DenseRapid c (fun a => Polynomial.derivative (f a)) := by
  refine ⟨fun s hs i hi => ?_⟩
  simp only [coeff_derivative]
  exact (hf.get _ hs _ hi.succ).mul ((Rapid.natCast hi).add Rapid.one)

theorem pow (hf : DenseRapid c f) (k : ℕ) : DenseRapid c (fun a => f a ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

end FairPCA.Machine.Uniform.DenseRapid
