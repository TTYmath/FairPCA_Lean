import FairPCA.SignProjection
import FairPCA.SampleSignature

/-! # Rational expressions on a fixed set of parameters

Keeping the zero and degree data fixed makes it possible to use a
single quotient on the entire set. One polynomial sign then suffices
to read the sign of the quotient, even if the denominator changes sign. -/
noncomputable section
namespace FairPCA.Projection
abbrev Point (r : ℕ) := Fin r → ℝ
abbrev Poly (r : ℕ) := MvPolynomial (Fin r) ℚ

def value {r : ℕ} (p : Poly r) (x : Point r) := MvPolynomial.eval₂Hom (Rat.castHom ℝ) x p

variable {r : ℕ} {s : Set (Point r)} {ι : Type}

def LocalRat (s : Set (Point r)) (f : Point r → ℝ) : Prop :=
  ∃ p q : Poly r, ∀ x ∈ s, value q x ≠ 0 ∧ f x = value p x / value q x

namespace LocalRat
variable {f g : Point r → ℝ}

theorem congr (hf : LocalRat s f) (he : ∀ x ∈ s, f x = g x) : LocalRat s g := by
  obtain ⟨p,q,h⟩ := hf
  exact ⟨p,q,fun x hx => (he x hx) ▸ h x hx⟩

theorem value (p : Poly r) : LocalRat s (Projection.value p) :=
  ⟨p,1,fun _ _ => by simp [Projection.value]⟩

theorem zero : LocalRat s (fun _ => (0 : ℝ)) :=
  (value 0).congr (fun _ _ => by simp [Projection.value])

theorem one : LocalRat s (fun _ => (1 : ℝ)) :=
  (value 1).congr (fun _ _ => by simp [Projection.value])

theorem natCast (n : ℕ) : LocalRat s (fun _ => (n : ℝ)) :=
  (value n).congr (fun _ _ => by simp [Projection.value])

theorem add (hf : LocalRat s f) (hg : LocalRat s g) : LocalRat s (fun x => f x + g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨u,v,k⟩ := hg
  refine ⟨p*v+u*q,q*v,fun x hx => ?_⟩
  dsimp only
  rw [(h x hx).2,(k x hx).2,div_add_div _ _ (h x hx).1 (k x hx).1]
  simp only [Projection.value,map_add,map_mul]
  exact ⟨mul_ne_zero (h x hx).1 (k x hx).1,by ring⟩

theorem mul (hf : LocalRat s f) (hg : LocalRat s g) : LocalRat s (fun x => f x * g x) := by
  obtain ⟨p,q,h⟩ := hf
  obtain ⟨u,v,k⟩ := hg
  refine ⟨p*u,q*v,fun x hx => ?_⟩
  dsimp only
  rw [(h x hx).2,(k x hx).2,div_mul_div_comm]
  simp only [Projection.value,map_mul]
  exact ⟨mul_ne_zero (h x hx).1 (k x hx).1,trivial⟩

theorem neg (hf : LocalRat s f) : LocalRat s (fun x => -f x) := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨-p,q,fun x hx => ⟨(h x hx).1,?_⟩⟩
  dsimp only
  rw [(h x hx).2,← neg_div]
  simp [Projection.value]

theorem sub (hf : LocalRat s f) (hg : LocalRat s g) : LocalRat s (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem pow (hf : LocalRat s f) (n : ℕ) : LocalRat s (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem inv (hf : LocalRat s f) (hne : ∀ x ∈ s, f x ≠ 0) :
    LocalRat s (fun x => (f x)⁻¹) := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨q,p,fun x hx => ⟨fun he => hne x hx ?_,?_⟩⟩
  · rw [(h x hx).2,he,zero_div]
  · dsimp only
    rw [(h x hx).2,inv_div]

theorem div (hf : LocalRat s f) (hg : LocalRat s g) (hne : ∀ x ∈ s, g x ≠ 0) :
    LocalRat s (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

theorem sum (t : Finset ι) {f : Point r → ι → ℝ} (h : ∀ i ∈ t, LocalRat s (fun x => f x i)) :
    LocalRat s (fun x => ∑ i ∈ t, f x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem test (hf : LocalRat s f) :
    ∃ p : Poly r, ∀ x ∈ s, SignType.sign (f x) = SignType.sign (Projection.value p x) := by
  obtain ⟨p,q,h⟩ := hf
  refine ⟨p*q,fun x hx => ?_⟩
  rw [(h x hx).2,div_eq_mul_inv,sign_mul,show Projection.value (p*q) x =
    Projection.value p x * Projection.value q x by simp [Projection.value],sign_mul]
  congr 1
  rcases (h x hx).1.lt_or_gt with hn | hn
  · rw [sign_neg hn,sign_neg (inv_lt_zero.mpr hn)]
  · rw [sign_pos hn,sign_pos (inv_pos.mpr hn)]

end LocalRat
end FairPCA.Projection
