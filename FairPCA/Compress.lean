import FairPCA.SmallSystems
import FairPCA.Frames

/-! # Completeness of the compressed decision problem -/
noncomputable section
namespace FairPCA.Small
open Matrix Bisection
variable {n k a d t : ℕ} {W R δ η γ : ℝ} {M : (Fin k → ℝ) → Sq ℝ n}

theorem compress {A : Sq ℝ n} (hs : A.IsHermitian)
    (hr : ∀ μ : ℝ, n-k-1 ≤ (A - μ • (1 : Sq ℝ n)).rank)
    (X : Matrix (Fin n) (Fin a) ℝ) (μ : Fin a → ℝ) (hx : A * X = X * diagonal μ) :
    ∃ v : Columns n k a, v.μ = μ ∧ (∀ i, (v.gram A i).PosDef) ∧ v.matrix A = X := by
  obtain ⟨e,z,h⟩ := frame_coordinates_of_rank (isHermitian_iff_isSymm.mp hs) hr X μ hx
  refine ⟨⟨μ,e,z⟩,rfl,fun i => (h i).1,?_⟩
  ext i j
  exact congrFun (h j).2.symm i

theorem complete (x : Witness M W R δ) (hR : 0 < R) (hδ : 0 < δ)
    (hr : ∀ w (μ : ℝ), n-k-1 ≤ (M w - μ • (1 : Sq ℝ n)).rank)
    (hx : x.Accepted d η) :
    ∃ y : Point M W R δ η d, exactP y = x.exactP ∧ approxP y = x.surrogate η := by
  obtain ⟨hs,hgap,hn⟩ := shifted_spectral_bounds x.β x.θ x.orth x.diagonalizes
    hR hδ x.spectral x.threshold x.gap
  have hr' (μ : ℝ) : n-k-1 ≤ (x.shift - μ • (1 : Sq ℝ n)).rank := by
    rw [Witness.shift,sub_sub,← add_smul]
    exact hr _ _
  obtain ⟨a,b,hf,X,Y,μ,ν,hX,hY,hm,hv,hx',hy',he⟩ := x.frames hδ
  obtain ⟨u,hu,hcx,hux⟩ := compress (A := x.shift) hs hr' X μ hx'
  obtain ⟨v,hv',hcy,hvy⟩ := compress (A := x.shift) hs hr' Y ν hy'
  let p : Params n k := ⟨x.w,x.θ,a,b,hf,u,v⟩
  have hedit : p.edit (p.shifted M) = x.correction := by
    change -(u.matrix x.shift * (u.matrix x.shift).transpose) +
      v.matrix x.shift * (v.matrix x.shift).transpose = _
    rw [hux,hvy,he]
  have happrox : p.approx M R δ η = x.surrogate η := by
    unfold Params.approx
    rw [hedit]; rfl
  have hp : Valid M W R δ η d p := by
    refine ⟨x.box,x.threshold,hs,hgap,hn,hcx,hcy,?_,?_,?_,?_,?_,?_,?_⟩
    · change (u.matrix x.shift).transpose * u.matrix x.shift = _
      rwa [hux]
    · change (v.matrix x.shift).transpose * v.matrix x.shift = _
      rwa [hvy]
    · change ∀ i, 0 < u.μ i
      rwa [hu]
    · change ∀ i, v.μ i < 0
      rwa [hv']
    · change x.shift * u.matrix x.shift = u.matrix x.shift * diagonal u.μ
      rwa [hux,hu]
    · change x.shift * v.matrix x.shift = v.matrix x.shift * diagonal v.μ
      rwa [hvy,hv']
    · rw [happrox]; exact hx
  refine ⟨⟨p,hp⟩,?_,happrox⟩
  change positiveProjector hp.symm + p.edit (p.shifted M) = _
  rw [hedit]
  exact (x.exactP_eq hp.symm).symm

theorem compressed_systems {f g : Sq ℝ n → ℝ} (hd : 0 < d)
    (hm : OptimalMultiplier M W g d) (hγ : 0 < γ) (hR : γ ≤ R / 4)
    (hbox : SpectralBox M W R γ)
    (hr : ∀ w (μ : ℝ), n-k-1 ≤ (M w - μ • (1 : Sq ℝ n)).rank)
    (hη : 0 < η) (hsmall : n * η < (1:ℝ)/2)
    (hloss : ∀ Z, IsProjector d Z → |g Z - f Z| ≤ (1 / (2 : ℝ)^t) / 8) :
    Systems d t (exactP (M := M) (W := W) (R := R)
      (δ := cutoffRadius γ k) (η := η) (d := d)) approxP f g η := by
  have hrpos : 0 < R := by linarith
  have hv := fun y : Point M W R (cutoffRadius γ k) η d =>
    sound y hrpos (cutoffRadius_pos hγ k) hη hsmall
  refine ⟨fun y => (hv y).1,fun y => (hv y).2,hloss,?_⟩
  obtain ⟨x,hx⟩ := (filtered_systems hd hm hγ hR hbox hη hsmall hloss).represents
  obtain ⟨y,he,_⟩ := complete x.val hrpos (cutoffRadius_pos hγ k) hr x.property
  exact ⟨y, fun Z hZ => by rw [he]; exact hx Z hZ⟩

end FairPCA.Small
