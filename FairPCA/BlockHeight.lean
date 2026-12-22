import FairPCA.FilterHeight
import FairPCA.ColumnHeight
import FairPCA.PencilHeight

/-!
Coefficient and denominator bounds for the individual polynomials of a
conjunction. Testing a difference costs one extra unit of weight. Joining
two lists of tests does not change any polynomial.
-/

namespace FairPCA.Systems
open Matrix Small Height
variable {σ : Type} {n m k s a w v l D u : ℕ}
local notation "P(" τ ")" => MvPolynomial τ ℚ

namespace Block

def Light (D : ℕ) (B : Block σ m) (w : ℕ) : Prop :=
  ∀ r ∈ B.atoms, Good D r.2 w

namespace Light
variable {p : Block σ m} {q : Block σ l} {x y : P(σ)}

theorem mono (hp : Light D p w) (hwv : w ≤ v) : Light D p v :=
  fun r hr => (hp r hr).mono hwv

theorem join (hp : Light D p w) (hq : Light D q w) : Light D (Block.join p q) w := by
  intro r hr
  exact (List.mem_append.mp hr).elim (hp r) (hq r)

theorem each {f : Fin n → Block σ m} (hf : ∀ i, Light D (f i) w) :
    Light D (Block.each f) w := by
  intro r hr
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hr
  exact hf i r hi

theorem eqn (hx : Good D x w) (hy : Good D y w) :
    Light D (Block.eqn x y) (w+1) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hx.sub hy

theorem strict (hx : Good D x w) (hy : Good D y w) :
    Light D (Block.strict x y) (w+1) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hy.sub hx

theorem weak (hx : Good D x w) (hy : Good D y w) :
    Light D (Block.weak x y) (w+1) := by
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  exact hy.sub hx

end Light
end Block

open Block
variable {A : Sq P(σ) n}

def frameWeight (n a w : ℕ) :=
  PolyColumns.detHeight n w + n + 2*PolyColumns.denHeight n a w +
    2*PolyColumns.numHeight n a w + w+n+a+1

theorem frameWeight_mono {r c z : ℕ} (hn : n ≤ r) (ha : a ≤ c) (hw : w ≤ z) :
    frameWeight n a w ≤ frameWeight r c z := by
  unfold frameWeight
  have hd := PolyColumns.detHeight_mono hn hw
  have he := PolyColumns.denHeight_mono hn ha hw
  have hu := PolyColumns.numHeight_mono hn ha hw
  omega

theorem frame_height (v : PolyColumns σ n k a) (hA : Mat D A w)
    (hμ : ∀ i, Good D (v.μ i) 0) (hz : ∀ i j, Good D (v.z i j) 0) :
    Light D (frame v A) (frameWeight n a w) := by
  have hd := v.den_height hA hμ
  have hn := v.num_height hA hμ hz
  have hm := Mat.diagonal hμ
  unfold frame frameWeight
  apply Light.join
  · apply Light.each
    intro i
    apply Light.each
    intro j
    apply Light.strict ((Good.zero D).mono (Nat.zero_le _))
    apply (signCoeffPoly_height (v.gram_height hA hμ i) j.val).mono
    unfold PolyColumns.detHeight
    omega
  apply Light.join
  · apply Light.each
    intro i
    apply Light.each
    intro j
    apply Light.eqn
    · exact (hn.transpose.mul hn i j).mono (by omega)
    · exact ((hd.pow 2).mul (Mat.one i j)).mono (by omega)
  · apply Light.each
    intro i
    apply Light.each
    intro j
    apply Light.eqn
    · exact (hA.mul hn i j).mono (by omega)
    · exact (hn.mul hm i j).mono (by omega)

def boxWeight (n w u : ℕ) := n*(2*(w+n)+2*u+1)+n*n+n+w+u+1

theorem boxTests_height {x : Fin k → P(σ)} {θ : P(σ)} (W R δ : ℚ)
    (hx : ∀ i, Good D (x i) w) (hθ : Good D θ w) (hA : Mat D A w)
    (hW : Good D (lit W : P(σ)) u) (hR : Good D (lit R : P(σ)) u)
    (hr : Good D (lit (R/2) : P(σ)) u) (hδ : Good D (lit δ : P(σ)) u) :
    Light D (boxTests x θ W R δ A) (boxWeight n w u) := by
  have hc {r : ℚ} (h : Good D (lit r : P(σ)) u) :
      Mat D ((lit r : P(σ)) ^ 2 • (1 : Sq P(σ) n)) (2*(w+n)+2*u) :=
    (Mat.one.scale (h.pow 2)).mono (by omega)
  have hsq : Mat D (A ^ 2) (2*(w+n)+2*u) := (hA.pow 2).mono (by omega)
  let b := n*(2*(w+n)+2*u+1)+n*n+n+w+u
  have hw : w ≤ b := by unfold b; omega
  have hu : u ≤ b := by unfold b; omega
  unfold boxTests boxWeight
  apply Light.join
  · apply Light.each
    intro i
    exact Light.join (Light.weak (hW.neg.mono hu) ((hx i).mono hw))
      (Light.weak ((hx i).mono hw) (hW.mono hu))
  apply Light.join (Light.weak (hr.neg.mono hu) (hθ.mono hw))
  apply Light.join (Light.weak (hθ.mono hw) (hr.mono hu))
  apply Light.join
  · apply Light.each
    intro i
    apply Light.each
    intro j
    exact Light.eqn ((hA j i).mono hw) ((hA i j).mono hw)
  apply Light.join
  · apply Light.each
    intro j
    apply Light.strict ((Good.zero D).mono (Nat.zero_le _))
    exact (signCoeffPoly_height (hsq.sub (hc hδ)) j.val).mono (by omega)
  · apply Light.each
    intro j
    apply Light.weak ((Good.zero D).mono (Nat.zero_le _))
    exact (signCoeffPoly_height ((hc hR).sub hsq) j.val).mono (by omega)

def postWeight (n b u ℓ s : ℕ) :=
  objectiveWeight n b u ℓ s + b+n+u+2

theorem postTests_height (C : Sq ℚ n) (B : Fin k → Sq ℚ n)
    (g : Fin (s+1) → MvPolynomial (Fin k) ℚ) (d : ℕ) (q : Bisection.Thresholds n)
    {F : P(σ)} {N : Sq P(σ) n} {b ℓ t : ℕ} (hF : Good D F b) (hN : Mat D N b)
    (hC : Mat D (rationalMatrix C : Sq P(σ) n) u)
    (hB : ∀ i, Mat D (rationalMatrix (B i) : Sq P(σ) n) u)
    (hq : ∀ i, Good D (lit (q i) : P(σ)) u)
    (hhalf : Good D (lit (1/2) : P(σ)) u)
    (hg : ∀ i j, Good D (lit ((g i).coeff j) : P(σ)) u)
    (hℓ : ∀ i, (g i).totalDegree ≤ ℓ) (hs : ∀ i, (g i).support.card ≤ 2^t)
    (hd : d ≤ u) :
    Light D (postTests C B g d q F N) (postWeight n b u ℓ t) := by
  let U := objectiveWeight n b u ℓ t + b+n+u
  have hraw : b+n ≤ U := by unfold U; omega
  have hmul : b+u ≤ U+1 := by unfold U; omega
  have ht : Good D (N.trace - F*(d:P(σ))) (U+1) :=
    (hN.trace.mono hraw).sub ((hF.mul (nat_height D d)).mono (by unfold U; omega))
  have hobj : objectiveWeight n b u ℓ t ≤ U+1 := by unfold U; omega
  unfold postTests postWeight
  apply Light.join (Light.strict ((hF.mul hhalf.neg).mono hmul) ht)
  apply Light.join (Light.strict ht ((hF.mul hhalf).mono hmul))
  apply Light.join
  · apply Light.each
    intro j
    exact Light.strict ((Good.zero D).mono (Nat.zero_le (U+1)))
      ((objectivePoly_height hN hF hC hB (hq none) (hg j) (hℓ j) (hs j)).mono hobj)
  · apply Light.each
    intro i
    apply Light.each
    intro j
    exact Light.strict ((hF.mul (hq (some (i,j)))).mono hmul)
      ((hN i j).mono (by omega))

end FairPCA.Systems
