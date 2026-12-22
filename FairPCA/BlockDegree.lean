import FairPCA.FilterDegree
import FairPCA.ColumnDegree
import FairPCA.PolyTests

/-!
Uniform degree bounds for conjunctions of scalar tests. The bounds apply to
the actual polynomials stored in a block, including the difference polynomial
used to compare two expressions.
-/

namespace FairPCA.Systems
open Matrix Small Degree MvPolynomial
variable {σ : Type} {n m k s a d e l : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

namespace Block

def Bounded (B : Block σ m) (d : ℕ) : Prop :=
  ∀ r ∈ B.atoms, r.2.totalDegree ≤ d

namespace Bounded
variable {u : Block σ m} {v : Block σ l} {x y : P(σ)}

theorem mono (hu : u.Bounded d) (hde : d ≤ e) : u.Bounded e :=
  fun r hr => (hu r hr).trans hde

theorem join (hu : u.Bounded d) (hv : v.Bounded d) : (Block.join u v).Bounded d := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hu r) (hv r)

theorem each {f : Fin n → Block σ m} (hf : ∀ i, (f i).Bounded d) :
    (Block.each f).Bounded d := by
  intro r hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  exact hf i r hi

theorem eqn (hx : x.totalDegree ≤ d) (hy : y.totalDegree ≤ d) :
    (Block.eqn x y).Bounded d := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact (totalDegree_sub _ _).trans (max_le hx hy)

theorem strict (hx : x.totalDegree ≤ d) (hy : y.totalDegree ≤ d) :
    (Block.strict x y).Bounded d := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact (totalDegree_sub _ _).trans (max_le hy hx)

theorem weak (hx : x.totalDegree ≤ d) (hy : y.totalDegree ≤ d) :
    (Block.weak x y).Bounded d := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact (totalDegree_sub _ _).trans (max_le hy hx)

end Bounded
end Block

open Block

variable {A : Sq P(σ) n}

theorem frame_degree (v : PolyColumns σ n k a) (hA : Mat A 1)
    (hμ : ∀ i, (v.μ i).totalDegree ≤ 1) (hz : ∀ i j, (v.z i j).totalDegree ≤ 1) :
    (frame v A).Bounded (2*(a*(n*2)+1)+n*2) := by
  have hd := v.den_degree hA hμ
  have hn := v.num_degree_sharp hA hμ hz
  have hm : Mat (diagonal v.μ) 1 := by
    intro i j
    rw [Matrix.diagonal_apply]
    split
    · exact hμ i
    · simp
  unfold frame
  apply Bounded.join
  · apply Bounded.each
    intro i
    apply Bounded.each
    intro j
    apply Bounded.strict (by simp)
    exact (signCoeffPoly_degree (v.gram_degree hA hμ i) j.val).trans (by omega)
  apply Bounded.join
  · apply Bounded.each
    intro i
    apply Bounded.each
    intro j
    apply Bounded.eqn
    · exact (hn.transpose.mul hn i j).trans (by omega)
    · have hc := Mat.one (σ := σ) i j
      apply (totalDegree_mul _ _).trans
      exact (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hd)) hc).trans
        (by omega)
  · apply Bounded.each
    intro i
    apply Bounded.each
    intro j
    exact Bounded.eqn ((hA.mul hn i j).trans (by omega)) ((hn.mul hm i j).trans (by omega))

theorem boxTests_degree {w : Fin k → P(σ)} {θ : P(σ)} (W R δ : ℚ)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (hθ : θ.totalDegree ≤ 1) (hA : Mat A 1) :
    (boxTests w θ W R δ A).Bounded (1+n*2) := by
  have hc (r : ℚ) : Mat ((lit r : P(σ)) ^ 2 • (1 : Sq P(σ) n)) 2 := by
    have hr : ((lit r : P(σ)) ^ 2).totalDegree ≤ 0 :=
      (totalDegree_pow _ _).trans (by simp [lit])
    exact (Mat.one.scale hr).mono (by decide)
  have hle : 1 ≤ 1 + n*2 := Nat.le_add_right _ _
  have hsq : Mat (A ^ 2) 2 := hA.pow 2
  unfold boxTests
  apply Bounded.join
  · apply Bounded.each
    intro i
    exact Bounded.join
        (Bounded.weak (by simp [lit]) ((hw i).trans hle))
        (Bounded.weak ((hw i).trans hle) (by simp [lit]))
  apply Bounded.join (Bounded.weak (by simp [lit]) (hθ.trans hle))
  apply Bounded.join (Bounded.weak (hθ.trans hle) (by simp [lit]))
  apply Bounded.join
  · apply Bounded.each
    intro i
    apply Bounded.each
    intro j
    exact Bounded.eqn ((hA j i).trans hle) ((hA i j).trans hle)
  apply Bounded.join
  · apply Bounded.each
    intro j
    exact Bounded.strict (by simp)
      ((signCoeffPoly_degree (hsq.sub (hc δ)) j.val).trans (by omega))
  · apply Bounded.each
    intro j
    exact Bounded.weak (by simp)
      ((signCoeffPoly_degree ((hc R).sub hsq) j.val).trans (by omega))

theorem postTests_degree (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (d : ℕ) (q : Bisection.Thresholds n)
    {D : P(σ)} {N : Sq P(σ) n} {b ℓ : ℕ} (hD : D.totalDegree ≤ b)
    (hN : Mat N b) (hg : ∀ i, (g i).totalDegree ≤ ℓ) :
    (postTests C B g d q D N).Bounded ((ℓ+1)*b) := by
  have hle : b ≤ (ℓ+1)*b := by rw [Nat.add_mul, one_mul]; omega
  have hmul {u : P(σ)} (hu : u.totalDegree = 0) : (D*u).totalDegree ≤ (ℓ+1)*b :=
    (totalDegree_mul _ _).trans (by rw [hu, add_zero]; exact hD.trans hle)
  have hd : (d : P(σ)).totalDegree = 0 := by
    rw [show (d : P(σ)) = MvPolynomial.C (d : ℚ) by simp, totalDegree_C]
  have ht := (totalDegree_sub _ _).trans (max_le (hN.trace.trans hle) (hmul hd))
  unfold postTests
  apply Bounded.join (Bounded.strict (hmul (by simp [lit])) ht)
  apply Bounded.join (Bounded.strict ht (hmul (by simp [lit])))
  apply Bounded.join
  · apply Bounded.each
    intro j
    exact Bounded.strict (by simp) ((objectivePoly_degree C B (g j) (q none) hD hN).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hg j) _)))
  · apply Bounded.each
    intro i
    apply Bounded.each
    intro j
    exact Bounded.strict (hmul (by simp [lit])) ((hN i j).trans hle)

end FairPCA.Systems
