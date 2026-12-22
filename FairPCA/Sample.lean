import FairPCA.Relations

/-!
# Sampling a conjunction of univariate sign conditions

Zero polynomial constraints stay in the tests and are skipped only in the
boundary product. Two linear factors place a sample in each unbounded tail.
Between consecutive boundary roots, Rolle's theorem supplies a sample and
the intermediate value theorem preserves all signs. Repeated roots, constant
constraints and empty lists require no squarefree or genericity assumption.
-/
noncomputable section
namespace FairPCA.Sample
open Polynomial Systems
open scoped Classical

abbrev Tests (K : Type) [CommRing K] := List (Relation × K[X])

section Algebra
variable {K : Type} [Field K]

/-- Product of the nonzero constraint polynomials. -/
def product : Tests K → K[X]
  | [] => 1
  | a :: s => (if a.2 = 0 then 1 else a.2) * product s

theorem product_ne_zero (s : Tests K) : product s ≠ 0 := by
  induction s with
  | nil => simp [product]
  | cons a s ih =>
    rw [product]
    apply mul_ne_zero _ ih
    split <;> simp_all

theorem product_degree {d : ℕ} (s : Tests K) (hd : ∀ a ∈ s, a.2.natDegree ≤ d) :
    (product s).natDegree ≤ s.length * d := by
  induction s with
  | nil => simp [product]
  | cons a s ih =>
    rw [product, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine natDegree_mul_le.trans (Nat.add_le_add ?_
      (ih (fun b hb => hd b (List.mem_cons_of_mem _ hb))))
    split
    · simp
    · exact hd _ (List.mem_cons_self ..)

theorem eval_ne_zero_of_product {s : Tests K} {t : K} (h : eval t (product s) ≠ 0)
    (a : Relation × K[X]) (ha : a ∈ s) (hn : a.2 ≠ 0) : a.2.eval t ≠ 0 := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    rw [product, eval_mul, mul_ne_zero_iff] at h
    rcases List.mem_cons.mp ha with rfl | hm
    · simpa [hn] using h.1
    · exact ih h.2 hm

/-- Any R strictly larger than the absolute values of all roots can be used. -/
def boundary (s : Tests K) (R : K) :=
  product s * (X - C R) * (X - C (-R))

def sampleAt (s : Tests K) (R : K) := boundary s R * derivative (boundary s R)

theorem boundary_ne_zero (s : Tests K) (R : K) : boundary s R ≠ 0 :=
  mul_ne_zero (mul_ne_zero (product_ne_zero s) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)

theorem boundary_degree (s : Tests K) (R : K) :
    (boundary s R).natDegree = (product s).natDegree + 2 := by
  rw [boundary, natDegree_mul (mul_ne_zero (product_ne_zero s) (X_sub_C_ne_zero _))
     (X_sub_C_ne_zero _), natDegree_mul (product_ne_zero s) (X_sub_C_ne_zero _),
     natDegree_X_sub_C, natDegree_X_sub_C]

theorem critical_ne_zero [CharZero K] (s : Tests K) (R : K) :
    derivative (boundary s R) ≠ 0 := by
  intro he
  have hh := natDegree_derivative (boundary s R)
  rw [he, natDegree_zero, boundary_degree] at hh
  omega

theorem sampleAt_ne_zero [CharZero K] (s : Tests K) (R : K) : sampleAt s R ≠ 0 :=
  mul_ne_zero (boundary_ne_zero s R) (critical_ne_zero s R)

theorem sampleAt_degree [CharZero K] (s : Tests K) (R : K) :
    (sampleAt s R).natDegree = 2 * (product s).natDegree + 3 := by
  rw [sampleAt, natDegree_mul (boundary_ne_zero s R) (critical_ne_zero s R),
    natDegree_derivative, boundary_degree]
  omega

/-- An algebraic upper bound on the root radius. This formula also makes
sense over the rationals and uses no real square root or order test. -/
def radius (f : K[X]) : K :=
  (∑ i ∈ Finset.range f.natDegree, (1 + (f.coeff i / f.leadingCoeff)^2)) + 1

def sample (s : Tests K) := sampleAt s (radius (product s))

theorem sample_ne_zero [CharZero K] (s : Tests K) : sample s ≠ 0 :=
  sampleAt_ne_zero _ _

theorem sample_degree [CharZero K] {d : ℕ} (s : Tests K)
    (hd : ∀ a ∈ s, a.2.natDegree ≤ d) :
    (sample s).natDegree ≤ 2 * (s.length*d) + 3 := by
  rw [sample, sampleAt_degree]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (product_degree s hd)) _

theorem sample_count [CharZero K] {d : ℕ} (s : Tests K) (hd : ∀ a ∈ s, a.2.natDegree ≤ d) :
    (sample s).roots.card ≤ 2 * (s.length*d) + 3 :=
  (card_roots' _).trans (sample_degree s hd)
end Algebra

def holds (s : Tests ℝ) (t : ℝ) : Prop := ∀ a ∈ s, a.1.holds (a.2.eval t)

theorem holds_of_connected {s : Tests ℝ} {x y : ℝ} {U : Set ℝ}
    (hU : IsPreconnected U) (hx : x ∈ U) (hy : y ∈ U)
    (hn : ∀ t ∈ U, eval t (product s) ≠ 0) (h : holds s x) :
    holds s y := by
  rintro ⟨r,p⟩ ha
  have ht : r.holds (p.eval x) := h _ ha
  change r.holds (p.eval y)
  by_cases hp : p = 0
  · simpa [hp] using ht
  have hne (t : ℝ) (ht : t ∈ U) : p.eval t ≠ 0 :=
    eval_ne_zero_of_product (hn t ht) _ ha hp
  have hpos (hpx : 0 ≤ p.eval x) : 0 < p.eval y := by
    by_contra! hpy
    obtain ⟨z,hz,h0⟩ := hU.intermediate_value hy hx p.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (p.eval y) (p.eval x) from ⟨hpy,hpx⟩)
    exact hne z hz h0
  cases r with
  | eq => exact (hne x hx ht).elim
  | pos => exact hpos (le_of_lt ht)
  | nonneg => exact (hpos ht).le

/-- Every root of a nonzero real polynomial is strictly inside the chosen radius. -/
theorem root_lt_radius {p : ℝ[X]} (hp : p ≠ 0) {x : ℝ} (hx : p.eval x = 0) :
    |x| < radius p := by
  have hroot : p.IsRoot x := hx
  have h0 : |x| < (cauchyBound p : ℝ) := by
    simpa only [coe_nnnorm, Real.norm_eq_abs] using
      NNReal.coe_lt_coe.mpr (hroot.norm_lt_cauchyBound hp)
  refine h0.trans_le ?_
  rw [cauchyBound, radius, NNReal.coe_add, NNReal.coe_one]
  apply add_le_add_left
  by_cases hn : (Finset.range p.natDegree).Nonempty
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup _ hn (fun j => ‖p.coeff j‖₊)
    rw [he, NNReal.coe_div, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs,
      ← abs_div]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      1 + (p.coeff j / p.leadingCoeff)^2) (fun _ _ => by positivity) hi)
    generalize p.coeff i / p.leadingCoeff = y
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (y+1)], by nlinarith [sq_nonneg (y-1)]⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- In a bounded region between two zeros, take the closest root on either
side of x. The entire interval between them has no further zeros. -/
private theorem neighbors (f : ℝ[X]) (hf : f ≠ 0) {x l r : ℝ}
    (hl : l < x) (hr : x < r) (hfl : f.eval l = 0) (hfr : f.eval r = 0)
    (hfx : f.eval x ≠ 0) :
    ∃ a b : ℝ, a < x ∧ x < b ∧ f.eval a = 0 ∧ f.eval b = 0 ∧
      ∀ t ∈ Set.Ioo a b, f.eval t ≠ 0 := by
  let L := f.roots.toFinset.filter (· < x)
  let U := f.roots.toFinset.filter (x < ·)
  have mem (t : ℝ) : t ∈ f.roots.toFinset ↔ f.eval t = 0 := by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
  have hl' : l ∈ L := Finset.mem_filter.mpr ⟨(mem l).mpr hfl,hl⟩
  have hr' : r ∈ U := Finset.mem_filter.mpr ⟨(mem r).mpr hfr,hr⟩
  obtain ⟨a,ha,ham⟩ := L.exists_max_image id ⟨l,hl'⟩
  obtain ⟨b,hb,hbm⟩ := U.exists_min_image id ⟨r,hr'⟩
  obtain ⟨ha',hax⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hxb⟩ := Finset.mem_filter.mp hb
  refine ⟨a,b,hax,hxb,(mem a).mp ha',(mem b).mp hb',?_⟩
  intro t ht he
  have htr := (mem t).mpr he
  rcases lt_trichotomy t x with h | rfl | h
  · exact (not_le.mpr ht.1) (ham t (Finset.mem_filter.mpr ⟨htr,h⟩))
  · exact hfx he
  · exact (not_le.mpr ht.2) (hbm t (Finset.mem_filter.mpr ⟨htr,h⟩))

/-- The sampling argument works with any strict upper bound on root moduli. -/
theorem feasible_iff_rootsAt (s : Tests ℝ) (R : ℝ)
    (hR : ∀ t, eval t (product s) = 0 → |t| < R) :
    (∃ t, holds s t) ↔ ∃ t ∈ (sampleAt s R).roots, holds s t := by
  refine ⟨?_, fun ⟨t,_,ht⟩ => ⟨t,ht⟩⟩
  rintro ⟨x,hx⟩
  let f := boundary s R
  have hfl : f.eval (-R) = 0 := by simp [f,boundary]
  have hfr : f.eval R = 0 := by simp [f,boundary]
  have hroot (t : ℝ) (h : f.eval t = 0) : t ∈ (sampleAt s R).roots := by
    rw [mem_roots (sampleAt_ne_zero _ _), IsRoot]
    change eval t (f * derivative f) = 0
    rw [eval_mul, h, zero_mul]
  rcases le_or_gt x (-R) with hl | hl
  · refine ⟨-R,hroot _ hfl,holds_of_connected (U := Set.Icc x (-R))
      isPreconnected_Icc ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩ ?_ hx⟩
    intro t ht he
    exact (not_lt.mpr ht.2) (abs_lt.mp (hR t he)).1
  rcases le_or_gt R x with hr | hr
  · refine ⟨R,hroot _ hfr,holds_of_connected (U := Set.Icc R x)
      isPreconnected_Icc ⟨hr,le_rfl⟩ ⟨le_rfl,hr⟩ ?_ hx⟩
    intro t ht he
    exact (not_lt.mpr ht.1) (abs_lt.mp (hR t he)).2
  by_cases he : f.eval x = 0
  · exact ⟨x,hroot _ he,hx⟩
  obtain ⟨a,b,ha,hb,hfa,hfb,hne⟩ :=
    neighbors f (boundary_ne_zero _ _) hl hr hfl hfr he
  obtain ⟨t,ht,hdt⟩ := exists_hasDerivAt_eq_zero (ha.trans hb) f.continuousOn
    (hfa.trans hfb.symm) (f' := fun t => (derivative f).eval t) (fun t _ => f.hasDerivAt t)
  refine ⟨t,?_,holds_of_connected (U := Set.Ioo a b) isPreconnected_Ioo ⟨ha,hb⟩ ht ?_ hx⟩
  · rw [mem_roots (sampleAt_ne_zero _ _), IsRoot]
    change eval t (f * derivative f) = 0
    rw [eval_mul, hdt, mul_zero]
  · intro y hy h0
    exact hne y hy (by simp [f,boundary,h0])

theorem feasible_iff_roots (s : Tests ℝ) :
    (∃ t, holds s t) ↔ ∃ t ∈ (sample s).roots, holds s t :=
  feasible_iff_rootsAt s _ fun _ => root_lt_radius (product_ne_zero _)

end FairPCA.Sample
