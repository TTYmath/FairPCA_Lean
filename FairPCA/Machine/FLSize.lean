-- Adapted from SmoothedSDPLean, SmoothedSDP/FLSize.lean.
import FairPCA.Machine.FLRecurrence
import FairPCA.Machine.SlackCostField

/-!
# Common denominators in the Faddeev–LeVerrier recurrence

At each step all matrix entries and the current scalar coefficient have
one denominator. Forming a matrix product therefore adds bit lengths of
the two denominators only once. Division by k + 1 enlarges the denominator
by that factor. No division by a matrix-dependent pivot is required.
-/

namespace FairPCA.Machine.FL
open Matrix Finset

def bits (n N : ℕ) := 3 + 4 * (n * (N * (n * n) + N + 4 * n + 1) + 1)

def boundExp : ℕ := 16

theorem bits_poly (n N : ℕ) (hn : n ≤ N) (hN : 2 ≤ N) : bits n N ≤ N ^ boundExp := by
  have h₁ : n ≤ N ^ 3 :=
    hn.trans ((pow_one N).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₂ : N ≤ N ^ 3 :=
    (pow_one N).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ : N * (n * n) ≤ N ^ 3 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)).trans (by rw [pow_succ', pow_two])
  have h₄ : N * (n * n) + N + 4 * n + 1 ≤ 7 * N ^ 3 := by omega
  have h₅ : n * (N * (n * n) + N + 4 * n + 1) ≤ 7 * N ^ 4 := by
    exact (Nat.mul_le_mul hn h₄).trans (by rw [mul_left_comm N 7, ← pow_succ'])
  have h₆ := Nat.pow_le_pow_left hN 12
  have h₇ : 1 ≤ N ^ 4 := one_le_pow₀ (by omega)
  unfold bits boundExp
  rw [show (16 : ℕ) = 12 + 4 by rfl, pow_add]
  exact le_trans (by omega) (Nat.mul_le_mul_right (N ^ 4) h₆)

private def Small (D b : ℕ) := 0 < D ∧ D ≤ 2 ^ b
private def Rep (D b : ℕ) (q : ℚ) :=
  ∃ z : ℤ, (D : ℝ) * (q : ℝ) = z ∧ |z| ≤ (2 : ℤ) ^ b

variable {D E b d : ℕ} {q r : ℚ}

private theorem Small.mul (h : Small D b) (g : Small E d) : Small (D * E) (b + d) :=
  ⟨Nat.mul_pos h.1 g.1, by rw [pow_add]; exact Nat.mul_le_mul h.2 g.2⟩

private theorem Small.mono (h : Small D b) (h' : b ≤ d) : Small D d :=
  ⟨h.1, h.2.trans (Nat.pow_le_pow_right (by decide) h')⟩

private theorem Rep.mono (h : Rep D b q) (h' : b ≤ d) : Rep D d q := by
  obtain ⟨z, he, hz⟩ := h
  exact ⟨z, he, hz.trans (pow_le_pow_right₀ (by decide) h')⟩

private theorem Rep.bits (h : Rep D b q) (g : Small D b) :
    ratBinarySize q ≤ 3 + 4 * (b + 1) := by
  obtain ⟨z, he, hz⟩ := h
  exact BoundedRational.bits (q := q) (N := b) ⟨z, D, g.1, g.2, hz, he⟩

private theorem Rep.zero (D b : ℕ) : Rep D b 0 :=
  ⟨0, by simp, by rw [abs_zero]; positivity⟩

private theorem Rep.one (g : Small D b) : Rep D b 1 :=
  ⟨D, by simp, by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast g.2⟩

private theorem Rep.sub (h : Rep D b q) (g : Rep D b r) : Rep D (b + 1) (q - r) := by
  obtain ⟨z, he, hz⟩ := h
  obtain ⟨w, hf, hw⟩ := g
  refine ⟨z - w, by rw [Rat.cast_sub, mul_sub, he, hf, Int.cast_sub], ?_⟩
  rw [pow_succ, mul_two]
  exact (abs_sub _ _).trans (add_le_add hz hw)

private theorem Rep.mul (h : Rep D b q) (g : Rep E d r) : Rep (D * E) (b + d) (q * r) := by
  obtain ⟨z, he, hz⟩ := h
  obtain ⟨w, hf, hw⟩ := g
  refine ⟨z * w, ?_, ?_⟩
  · rw [Rat.cast_mul, Nat.cast_mul, Int.cast_mul, ← he, ← hf]
    ring
  · rw [pow_add, abs_mul]
    exact mul_le_mul hz hw (abs_nonneg _) (by positivity)

private theorem Rep.raise (h : Rep D b q) (g : Small E d) : Rep (D * E) (b + d) q := by
  simpa only [mul_one] using h.mul (Rep.one g)

private theorem Rep.div (h : Rep D b q) (g : 0 < E) : Rep (D * E) b (q / E) := by
  obtain ⟨z, he, hz⟩ := h
  refine ⟨z, ?_, hz⟩
  rw [Rat.cast_div, Rat.cast_natCast, Nat.cast_mul, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr g.ne'), he]

variable {I : Type*} [Fintype I]

private theorem Rep.sum {x : I → ℚ} (h : ∀ i, Rep D b (x i)) :
    Rep D (b + Fintype.card I) (∑ i, x i) := by
  unfold Rep at h
  choose z he hz using h
  refine ⟨∑ i, z i, ?_, ?_⟩
  · rw [Rat.cast_sum, Int.cast_sum, Finset.mul_sum]
    exact sum_congr rfl fun i _ => he i
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hz i).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, pow_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.lt_two_pow_self.le) (by positivity)

private theorem input_rep (A : Matrix I I ℚ) {N : ℕ}
    (h : ∀ i j, ratBinarySize (A i j) ≤ N) :
    ∃ D, Small D (N * (Fintype.card I * Fintype.card I) + N) ∧
      ∀ i j, Rep D (N * (Fintype.card I * Fintype.card I) + N) (A i j) := by
  have hb (i j : I) : BoundedRational N (A i j : ℝ) :=
    BoundedRational.of_size (h i j)
  obtain ⟨D, hd, hD, he⟩ := BoundedRational.common_denominator
    (f := fun p : I × I => (A p.1 p.2 : ℝ)) (fun p => hb p.1 p.2)
  rw [Fintype.card_prod] at hD
  refine ⟨D, Small.mono ⟨hd, hD⟩ (Nat.le_add_right _ _), ?_⟩
  intro i j
  obtain ⟨z, hz⟩ := he (i, j)
  refine ⟨z, hz, ?_⟩
  have ha := (hb i j).abs_le
  have hD' : (D : ℝ) ≤ 2 ^ (N * (Fintype.card I * Fintype.card I)) := by exact_mod_cast hD
  have hZ : |(z : ℝ)| ≤ 2 ^ (N * (Fintype.card I * Fintype.card I) + N) := by
    rw [← hz, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_add]
    exact mul_le_mul hD' ha (abs_nonneg _) (by positivity)
  exact_mod_cast hZ


variable [DecidableEq I]

private theorem step_rep (A : Matrix I I ℚ) (k : ℕ)
    (hD : Small D b) (hA : ∀ i j, Rep D b (A i j))
    (hE : Small E d) (hB : ∀ i j, Rep E d (B A k i j)) (hk : k + 1 ≤ Fintype.card I) :
    let s := b + d + 4 * Fintype.card I + 1
    ∃ F, Small F s ∧ Rep F s (coef A (k + 1)) ∧ ∀ i j, Rep F s (B A (k + 1) i j) := by
  let n := Fintype.card I
  have hp : Small (k + 1) n := ⟨Nat.succ_pos _, hk.trans Nat.lt_two_pow_self.le⟩
  have hm (i j : I) : Rep (D * E) (b + d + n) ((A * B A k) i j) := by
    rw [mul_apply]
    exact Rep.sum fun u => (hA i u).mul (hB u j)
  have ht : Rep (D * E) (b + d + n + n) (A * B A k).trace :=
    Rep.sum (x := fun i => (A * B A k) i i) fun i => hm i i
  have hc : Rep (D * E * (k + 1)) (b + d + n + n) (coef A (k + 1)) := by
    rw [coef_succ]
    simpa only [Nat.cast_add, Nat.cast_one] using ht.div hp.1
  change ∃ F, Small F (b + d + 4 * n + 1) ∧ Rep F (b + d + 4 * n + 1) _ ∧
    ∀ i j, Rep F (b + d + 4 * n + 1) _
  refine ⟨D * E * (k + 1), ((hD.mul hE).mul hp).mono (by omega), hc.mono (by omega), ?_⟩
  intro i j
  rw [B_succ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have hz : Rep (D * E * (k + 1)) (b + d + n + n)
      (coef A (k + 1) * (if i = j then 1 else 0)) := by
    split
    · rw [mul_one]; exact hc
    · rw [mul_zero]; exact Rep.zero _ _
  exact (hz.sub ((hm i j).raise hp)).mono (by omega)

private theorem represent (A : Matrix I I ℚ) {N k : ℕ}
    (h : ∀ i j, ratBinarySize (A i j) ≤ N) (hk : k ≤ Fintype.card I) :
    let n := Fintype.card I
    let s := k * (N * (n * n) + N + 4 * n + 1)
    ∃ E, Small E s ∧ Rep E s (coef A k) ∧ ∀ i j, Rep E s (B A k i j) := by
  obtain ⟨D, hD, hA⟩ := input_rep A h
  induction k with
  | zero =>
    simp only [zero_mul, coef_zero, B_zero]
    have h1 : Small 1 0 := ⟨by decide, by decide⟩
    refine ⟨1, h1, Rep.one h1, fun i j => ?_⟩
    rw [Matrix.one_apply]
    split
    · exact Rep.one h1
    · exact Rep.zero _ _
  | succ k ih =>
    obtain ⟨E, hE, _, hB⟩ := ih (by omega)
    have ew (n : ℕ) : (k + 1) * (N * (n * n) + N + 4 * n + 1) =
        N * (n * n) + N + k * (N * (n * n) + N + 4 * n + 1) + 4 * n + 1 := by
      rw [Nat.succ_mul]
      omega
    dsimp only
    rw [ew]
    exact step_rep A k hD hA hE hB hk

theorem coef_bits (A : Matrix I I ℚ) {N k : ℕ}
    (h : ∀ i j, ratBinarySize (A i j) ≤ N) (hk : k ≤ Fintype.card I) :
    ratBinarySize (coef A k) ≤ bits (Fintype.card I) N := by
  obtain ⟨E, hE, hc, _⟩ := represent A h hk
  exact (hc.bits hE).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)) _)

theorem B_bits (A : Matrix I I ℚ) {N k : ℕ}
    (h : ∀ i j, ratBinarySize (A i j) ≤ N) (hk : k ≤ Fintype.card I) (i j : I) :
    ratBinarySize (B A k i j) ≤ bits (Fintype.card I) N := by
  obtain ⟨E, hE, _, hB⟩ := represent A h hk
  exact ((hB i j).bits hE).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)) _)

end FairPCA.Machine.FL
