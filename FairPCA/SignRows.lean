import Mathlib

/-!
# Separating sign patterns by Tarski queries

Patterns use the codes 0, 1, 2 for zero, positive, negative. Query exponents
use the same finite type with their ordinary natural values. The sample can
contain many points with the same pattern. A separating family of rows
recovers the multiplicity of every possible pattern.
-/

namespace FairPCA.SignQueries
variable {m D : ℕ} {α I : Type}

abbrev Pattern (m : ℕ) := Fin m → Fin 3

noncomputable def code (x : ℝ) : Fin 3 :=
  if 0 < x then 1 else if x < 0 then 2 else 0

def val (s : Fin 3) : ℚ := if s = 1 then 1 else if s = 2 then -1 else 0

def row (e x : Pattern m) : ℚ := ∏ i, (val (x i)) ^ (e i).val

def moment (X : Finset α) (σ : α → Pattern m) (e : Pattern m) : ℚ :=
  ∑ x ∈ X, row e (σ x)

def prepend (a : Fin 3) (x : Pattern m) : Pattern (m+1) :=
  Fin.cons (α := fun _ => Fin 3) a x

def drop (x : Pattern (m+1)) : Pattern m := fun i => x i.succ

theorem prepend_drop (x : Pattern (m+1)) : prepend (x 0) (drop x) = x :=
  Fin.cons_self_tail x

theorem prepend_inj {a b : Fin 3} {x y : Pattern m} :
    prepend a x = prepend b y ↔ a = b ∧ x = y := Fin.cons_inj

theorem row_prepend (a b : Fin 3) (e x : Pattern m) :
    row (prepend a e) (prepend b x) = val b ^ a.val * row e x := by
  simp only [row, Fin.prod_univ_succ, prepend, Fin.cons_zero, Fin.cons_succ]

theorem moment_drop (X : Finset α) (σ : α → Pattern (m+1)) (e : Pattern m) :
    moment X σ (prepend 0 e) = moment X (fun x => drop (σ x)) e := by
  apply Finset.sum_congr rfl
  intro x _
  conv_lhs => rw [← prepend_drop (σ x), row_prepend]
  simp

/-- Coefficients of the three Lagrange indicator polynomials
1 − t², (t² + t)/2, and (t² − t)/2, respectively. -/
def coeff (s : Fin 3) : Fin 3 → ℚ :=
  if s = 0 then ![1, 0, -1] else if s = 1 then ![0, 1/2, 1/2] else ![0, -1/2, 1/2]

theorem indicator (s x : Fin 3) :
    ∑ j : Fin 3, coeff s j * val x ^ j.val = if x = s then 1 else 0 := by
  fin_cases s <;> fin_cases x <;> norm_num [Fin.sum_univ_succ, coeff, val] <;> decide

def candidates (S : Finset (Pattern m)) : Finset (Pattern (m+1)) :=
  (Finset.univ ×ˢ S).image (fun p => prepend p.1 p.2)

theorem candidates_card (S : Finset (Pattern m)) :
    (candidates S).card ≤ 3*S.card :=
  Finset.card_image_le.trans (by simp)

theorem mem_candidates {x : Pattern (m+1)} {S : Finset (Pattern m)} :
    x ∈ candidates S ↔ drop x ∈ S := by
  constructor
  · intro hx
    obtain ⟨⟨a,y⟩,h,he⟩ := Finset.mem_image.mp hx
    rw [← he]
    have hd : drop (prepend a y) = y := by funext i; simp [drop, prepend]
    rw [hd]
    exact (Finset.mem_product.mp h).2
  · intro hx
    exact Finset.mem_image.mpr ⟨(x 0,drop x), Finset.mem_product.mpr
      ⟨Finset.mem_univ _,hx⟩, prepend_drop x⟩

def liftRows (R : I → Pattern m) (p : Fin 3 × I) := prepend p.1 (R p.2)

variable [Fintype I]

/-- Every single-pattern indicator on S is a rational combination of these rows. -/
def Separates (S : Finset (Pattern m)) (R : I → Pattern m) : Prop :=
  ∀ t ∈ S, ∃ c : I → ℚ, ∀ x ∈ S,
    ∑ i, c i * row (R i) x = if x = t then 1 else 0

variable {S : Finset (Pattern m)} {R : I → Pattern m}

theorem Separates.mono (h : Separates S R) {T : Finset (Pattern m)} (ht : T ⊆ S) :
    Separates T R := by
  intro t hmem
  obtain ⟨c,hc⟩ := h t (ht hmem)
  exact ⟨c,fun x hx => hc x (ht hx)⟩

theorem Separates.lift (h : Separates S R) : Separates (candidates S) (liftRows R) := by
  intro t ht
  obtain ⟨⟨b,y⟩,hb,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨c,hc⟩ := h y (Finset.mem_product.mp hb).2
  refine ⟨fun p => coeff b p.1 * c p.2, ?_⟩
  intro x hx
  obtain ⟨⟨a,z⟩,ha,rfl⟩ := Finset.mem_image.mp hx
  have he := hc z (Finset.mem_product.mp ha).2
  simp only [Fintype.sum_prod_type, liftRows, row_prepend, prepend_inj]
  calc
    _ = (∑ j : Fin 3, coeff b j * val a ^ j.val) *
        (∑ i, c i * row (R i) z) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [indicator, he]
      by_cases h₁ : a = b <;> by_cases h₂ : z = y <;> simp [h₁,h₂]

end FairPCA.SignQueries
