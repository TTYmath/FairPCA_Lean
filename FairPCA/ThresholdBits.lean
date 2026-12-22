import FairPCA.BitTheorem

/-! Binary length of the threshold word for every reachable question. -/
namespace FairPCA
open Perturb Bisection

theorem Bisection.GridVal.bits {R a : ℚ} {m L : ℕ} (h : GridVal R m a)
    (hr : RatBits L R) : RatBits (m+1+L+1) a := by
  obtain ⟨z,hz,he⟩ := h
  have hp : 0 < 2^m * R.den := Nat.mul_pos (by positivity) R.den_pos
  have ha : a = ((z * R.num : ℤ) : ℚ) / ((2^m * R.den : ℕ) : ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    push_cast
    rw [← mul_assoc, mul_comm a, he, mul_assoc, Rat.mul_den_eq_num]
  rw [ha]
  have hu : (z * R.num).natAbs < 2^(m+1+L+1) := by
    rw [Int.natAbs_mul,pow_add _ (m+1+L),pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul hz (Nat.size_le.mp hr.1).le)
      (by rw [pow_one,mul_two]; exact Nat.lt_add_of_pos_right (by positivity))
  have hv : 2^m * R.den < 2^(m+1+L+1) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hr.2) (by positivity : 0 < 2^m))
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hy : ((2^m * R.den : ℕ) : ℤ) ≠ 0 := by positivity
  obtain ⟨c,h₁,h₂⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (z*R.num) hy
  have hc : 0 < c.natAbs := by
    apply Int.natAbs_pos.mpr
    intro h
    rw [h,zero_mul] at h₂
    exact hy h₂
  have hn := congrArg Int.natAbs h₁
  have hd := congrArg Int.natAbs h₂
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.cast_natCast] at hn hd
  rw [Int.natAbs_mul] at hu
  exact ⟨Nat.size_le.mpr (((Nat.le_mul_of_pos_left _ hc).trans_eq hn.symm).trans_lt hu),
    Nat.size_le.mpr (((Nat.le_mul_of_pos_left _ hc).trans_eq hd.symm).trans_lt hv)⟩

namespace Complexity
open Fast

def thresholdCap (k : ℕ) (x : Size) :=
  (4 * (value k x + 1 + radius k x + 1) + 3) +
  x.n * (x.n * (4 * (entry k x + 1 + 1 + 1) + 3))

theorem thresholdCap_poly (k : ℕ) : Poly (thresholdCap k) := by
  have h₁ := Poly.const 1
  have h₃ := Poly.const 3
  have h₄ := Poly.const 4
  have hv := (((value_poly k).add h₁).add (radius_poly k)).add h₁
  have he := (((entry_poly k).add h₁).add h₁).add h₁
  exact ((h₄.mul hv).add h₃).add (Poly.n.mul (Poly.n.mul ((h₄.mul he).add h₃)))

namespace Problem
open Header
variable {k : ℕ} (p : Problem k)

def encodeThresholds {n : ℕ} (q : Thresholds n) : List Bool :=
  rational (q none) ++ matrix (readMatrix q)

theorem encodeThresholds_unique {n : ℕ} : Delimited (encodeThresholds (n := n)) := by
  intro a b s t h
  simp only [encodeThresholds,List.append_assoc] at h
  obtain ⟨h₁,h⟩ := rational_unique h
  obtain ⟨h₂,rfl⟩ := matrix_unique h
  refine ⟨funext ?_,rfl⟩
  rintro (_|⟨i,j⟩)
  · exact h₁
  · exact congrArg (fun A : Sq ℚ n => A i j) h₂

theorem question_bound {bs : List Bool} {q : Thresholds p.size.n}
    (h : Plan.question p.tree bs = some q) :
    (encodeThresholds q).length ≤ thresholdCap k p.size := by
  obtain ⟨hv,he⟩ := (p.safe.question h).2
  have h₁ := rational_bound (hv.bits p.radius_bound)
  have h₂ := matrix_bound (X := readMatrix q)
    (fun i j => (he i j).bits (show RatBits 1 1 from by unfold RatBits; decide))
  have hv' : valueSteps p.code.radius p.size.t ≤ value k p.size :=
    Nat.add_le_add_right (Nat.add_le_add_left p.radius_bound.1 _) _
  have he' := p.entry_bound
  rw [encodeThresholds,List.length_append]
  refine (Nat.add_le_add h₁ h₂).trans ?_
  unfold thresholdCap
  gcongr

/-- Even the sum of the lengths of the expanded threshold words, charging
the maximum per question on any branch, is polynomial. This is a number
of bits, not a time bound for producing the words. -/
theorem all_questions_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q →
      p.branchCount * (encodeThresholds q).length ≤ p.size.total^j := by
  obtain ⟨j,hj⟩ := (calls_poly k).mul (thresholdCap_poly k)
  exact ⟨j, fun p _ _ h => (Nat.mul_le_mul p.count_bound (p.question_bound h)).trans (hj p.size)⟩

theorem total_le_length : p.size.total ≤ p.header.length := by
  simp only [Size.total,header,dimensions,unary,List.length_cons,List.length_append,
    List.length_replicate,List.length_nil]
  omega

end Problem

/-- Same machine statement in terms of the actual number of input bits.
The numerical precision and degree are part of the unary metadata. -/
theorem polynomial_time_of_programs_length (k : ℕ) (B : Programs k) :
    ∃ (M : Machine.Multitape.Machine Unit) (j : ℕ), ∀ p : Problem k, p.Symmetric →
      ∃ Q : Sq ℚ p.size.n, OutputSpec p.size.d p.size.t p.objectiveR Q ∧
        Machine.Multitape.Writes M p.header (p.header.length^j) (Problem.Header.matrix Q) := by
  obtain ⟨M,j,hj⟩ := polynomial_time_of_programs k B
  refine ⟨M,j,fun p hp => ?_⟩
  obtain ⟨Q,hQ,w,hw,hy⟩ := hj p hp
  exact ⟨Q,hQ,w,hw.mono (Nat.pow_le_pow_left p.total_le_length _),hy⟩

end Complexity
end FairPCA
