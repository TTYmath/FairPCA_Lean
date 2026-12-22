import FairPCA.Literals
import FairPCA.NumHeight
import FairPCA.BlockHeight

/-! # Bit lengths of the coefficients after expansion

A single denominator works for all chart choices of a given query.
All rational inputs to this bound are supplied by the instance itself
and the preceding transcript. The exponent is uniform over all instances
and all answer histories, including histories of incorrect replies. -/
namespace FairPCA.Complexity
open Systems Small ChartData Height Bisection Perturb

def systemWeight (k i : ℕ) (x : Size) :=
  let u := x.total^i
  let w := pencilWeight x.n k u
  let b := clearedWeight x.n k (filterDegree k x) w u
  boxWeight x.n w u + frameWeight x.n (k+1) w + 1 +
    postWeight x.n b u (k*x.degree) ((k*x.degree+1)^k)

theorem systemWeight_poly (k i : ℕ) : Poly (systemWeight k i) := by
  have hu := Poly.total.pow i
  have hw : Poly (fun x => pencilWeight x.n k (x.total^i)) := by
    unfold pencilWeight
    repeat' first | exact hu | exact Poly.n | apply Poly.const | apply Poly.add | apply Poly.mul
  have hF := filterDegree_poly k
  have hn := Poly.n
  have ha := Poly.const (k+1)
  have h₁ := Poly.const 1
  have h₂ := Poly.const 2
  have hnn := hn.mul hn
  have gram := (h₂.mul ((hw.add h₁).add hn)).add h₁
  have det := (hn.mul gram).add hnn
  have den := ha.mul det
  have num := den.add ((det.add hn).add hn)
  have t := ((hu.add (hF.mul (hw.add hn))).add (hF.add h₁)).add h₁
  have hb := (((((t.add ((hn.mul t).add hnn)).add (h₂.mul den)).add
    ((Poly.const 4).mul hn)).add ha).add h₁).add h₁
  have hl := ((Poly.const k).mul Poly.degree).add h₁
  have ho := ((((hl.mul hb).add (hl.mul (((hu.add hb).add hn).add hn))).add hu).add
    (hl.pow k)).add h₂
  have post := (((ho.add hb).add hn).add hu).add h₂
  have frame := ((((((det.add hn).add (h₂.mul den)).add (h₂.mul num)).add hw).add hn).add ha).add h₁
  have box := (((((hn.mul (((h₂.mul (hw.add hn)).add (h₂.mul hu)).add h₁)).add hnn).add hn).add
    hw).add hu).add h₁
  exact ((box.add frame).add h₁).add post

namespace Problem
variable {k : ℕ} (p : Problem k)

set_option maxHeartbeats 800000 in
theorem restrictions_weight (q : Thresholds p.size.n) (I : SystemIndex p.size.n k)
    {D i : ℕ} (hs : p.Literals q D (p.size.total^i)) :
    Block.Light D (p.restrictions q I) (systemWeight k i p.size) := by
  let V := Fin (chartVars I)
  let X := leftColumns I
  let Y := rightColumns I
  let u := p.size.total^i
  let n := p.size.n
  let F := filterDegree k p.size
  let W := pencilWeight p.size.n k u
  have hw (j) : Good D (w I j) 0 := Good.var _ _
  have ht : Good D (θ I) 0 := Good.var _ _
  have hx (j) : Good D (X.μ j) 0 := Good.var _ _
  have hxz (j l) : Good D (X.z j l) 0 := Good.var _ _
  have hy (j) : Good D (Y.μ j) 0 := Good.var _ _
  have hyz (j l) : Good D (Y.z j l) 0 := Good.var _ _
  have hc (j) : Good D (lit (σ := V) (p.constants j)) u := hs.extra V (.inl j)
  have hA := pencil_height (e := p.exponent) (hs.lin V) (hs.data V) (hc 5) hw ht
  have hf : I.1.val.1 + I.1.val.2 ≤ k+1 := mem_correctionPairs.mp I.1.property
  have hF : 2*p.accuracyIndex*(p.scaleIndex+1) ≤ F :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ p.filter_bounds.2.1)
      (Nat.add_le_add_right p.filter_bounds.1 1)
  have hp (j) : Good D (MvPolynomial.C
      ((filterPoly (p.range:ℚ) p.scaleIndex p.accuracyIndex).coeff j) : MvPolynomial V ℚ) u := by
    have heq : (p.range:ℚ) = 4*(2:ℚ)^spectrum k p.size := by
      simp [range,Perturb.spectralRadius,spectrum]
    rw [heq]
    exact hs.filter_coeff V j
  obtain ⟨hD,hN⟩ := num_den_height X Y p.range hA hx hxz hy hyz hf hF hp
  have hbox := boxTests_height (p.scale:ℚ) (p.range:ℚ) (cutoffRat k p.width)
    (fun j => (hw j).mono (Nat.zero_le W)) (ht.mono (Nat.zero_le W)) hA
    (hc 0) (hc 1) (hc 2) (hc 3)
  have hsup (j) : (sparsePoly (p.g j)).support.card ≤ 2^((k*p.size.degree+1)^k) :=
    (monomial_count _ (sparsePoly_degree p j)).trans Nat.lt_two_pow_self.le
  have ht' := postTests_height p.C p.B (fun j => sparsePoly (p.g j)) p.size.d q hD hN
    (hs.lin V) (hs.data V) (fun j => hs.extra V (.inr (.inl j))) (hc 4)
    (hs.pieces V) (sparsePoly_degree p) hsup hs.rank
  have hl : frameWeight n (k+1) W ≤ systemWeight k i p.size :=
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)).trans (Nat.le_add_right _ _)
  have hlx : I.1.val.1 ≤ k+1 := by omega
  have hly : I.1.val.2 ≤ k+1 := by omega
  have hu : 1 ≤ systemWeight k i p.size :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  unfold restrictions build
  dsimp only
  apply Block.Light.join (hbox.mono (((Nat.le_add_right _ _).trans
    (Nat.le_add_right _ 1)).trans (Nat.le_add_right _ _)))
  apply Block.Light.join ((frame_height X hA hx hxz).mono
    ((frameWeight_mono le_rfl hlx le_rfl).trans hl))
  apply Block.Light.join ((frame_height Y hA hy hyz).mono
    ((frameWeight_mono le_rfl hly le_rfl).trans hl))
  apply Block.Light.join
  · exact Block.Light.each fun j => (Block.Light.strict (Good.zero D) (hx j)).mono hu
  apply Block.Light.join
  · exact Block.Light.each fun j => (Block.Light.strict (hy j) (Good.zero D)).mono hu
  exact ht'.mono (Nat.le_add_left _ _)

theorem coefficient_bits_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q →
      ∀ I : SystemIndex p.size.n k, ∀ r ∈ (p.restrictions q I).atoms,
        ∀ m, RatBits (p.size.total^j) (r.2.coeff m) := by
  obtain ⟨i,hi⟩ := literals_poly k
  obtain ⟨j,hj⟩ := (((Poly.total.pow i).add (Poly.const 1)).mul (systemWeight_poly k i)).add
    (Poly.const 1)
  refine ⟨j,fun p bs q h I r hr m => ?_⟩
  obtain ⟨D,hd⟩ := hi p bs q h
  have hb := (p.restrictions_weight q I hd r hr).bits hd.pos hd.den m
  exact ⟨hb.1.trans (hj p.size),hb.2.trans (hj p.size)⟩

end Problem
end FairPCA.Complexity
