import FairPCA.PatternBound
import FairPCA.SampleAll

/-! # Recursive sign determination, conditional on a projection construction

At an extension step only the patterns for the shorter family are known.
A projection must express the common Hermite signatures as a function of
signs of rational polynomials in one fewer variable. The recursion uses
no choices of real sample coordinates. ProjectionAuxWidth bounds the
number of tests. EliminateTape and RecStep implement a separate explicit
construction with degree and bit-time bounds. -/
noncomputable section
namespace FairPCA.Projection
open Systems SignQueries Sample Critical MvPolynomial
variable {m r d : ℕ}
abbrev Family (r m : ℕ) := Block (Fin r) m

def signAt (B : Family r m) (x : Fin r → ℝ) : Pattern m :=
  fun i => code (eval x (lifted B i))

def Exact (B : Family r m) (L : List (Pattern m)) : Prop :=
  ∀ v, v ∈ L ↔ ∃ x, signAt B x = v

theorem Exact.length {B : Family r m} {L : List (Pattern m)} (h : Exact B L)
    (hd : B.Bounded d) (hl : L.Nodup) : L.length ≤ cap r m d := by
  have he : L.toFinset = realized (lifted B) := by
    ext v
    rw [List.mem_toFinset, h, mem_realized]
    rfl
  rw [← List.toFinset_card_of_nodup hl,he]
  exact realized_card (lifted_degree hd)

def shorter (B : Family r (m+1)) : Family r m :=
  ⟨List.ofFn (fun i : Fin m => atomAt B i.succ), by simp⟩

theorem shorter_sign (B : Family r (m+1)) (x : Fin r → ℝ) :
    signAt (shorter B) x = drop (signAt B x) := by
  funext i
  have he : atomAt (shorter B) i = atomAt B i.succ := by
    unfold atomAt
    simp [shorter,atomAt]
    rfl
  simp only [signAt,lifted,drop,he]

theorem shorter_degree {B : Family r (m+1)} (hd : B.Bounded d) :
    (shorter B).Bounded d := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hd _ (List.get_mem _ _)

theorem cover {B : Family (r+1) (m+1)} {L : List (Pattern m)}
    (h : Exact (shorter B) L) (x : Fin r → ℝ) (t : ℝ) :
    signs B x t ∈ SignQueries.expand L := by
  have he : drop (signs B x t) ∈ L := (h _).mpr ⟨Fin.cons t x,by
    rw [shorter_sign,signs_eq]; rfl⟩
  exact List.mem_map.mpr ⟨((signs B x t) 0,drop (signs B x t)),
    List.mem_product.mpr ⟨List.mem_finRange _,he⟩, prepend_drop (signs B x t)⟩

/-- The algebraic projection has no feasibility oracle in its
specification. The identity must also hold on all degree-drop loci. -/
structure Data (B : Family (r+1) m) (S : List (Pattern m)) where
  width : ℕ
  tests : Family r width
  read : Pattern width → Fin (globalRows S).length → ℚ
  correct : ∀ x i, read (signAt tests x) i = signatures B x ((globalRows S).get i)

def liftStep {B : Family (r+1) m} {S : List (Pattern m)} (P : Data B S)
    (T : List (Pattern P.width)) : List (Pattern m) :=
  (T.flatMap fun v => decodeGlobal S (P.read v)).dedup

theorem lift_correct {B : Family (r+1) m} {S : List (Pattern m)}
    (hs : ∀ x t, signs B x t ∈ S) (P : Data B S)
    {T : List (Pattern P.width)} (ht : Exact P.tests T) :
    Exact B (liftStep P T) := by
  have he (x : Fin r → ℝ) :
      P.read (signAt P.tests x) = globalReplies B S x := by
    funext i
    rw [P.correct,signatures_eq]
    rfl
  have hm (x : Fin r → ℝ) (v : Pattern m) :
      v ∈ decodeGlobal S (P.read (signAt P.tests x)) ↔ ∃ t, signs B x t = v := by
    rw [he,← List.mem_toFinset,decodeGlobal_fiber B S x (fun t _ => hs x t),Finset.mem_image]
    exact ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩, fun ⟨t,h⟩ =>
      let ⟨u,hu,e⟩ := match_signs B x t
      ⟨u,hu,e.trans h⟩⟩
  intro v
  rw [liftStep,List.mem_dedup,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hv⟩
    obtain ⟨x,rfl⟩ := (ht w).mp hw
    obtain ⟨t,e⟩ := (hm x v).mp hv
    exact ⟨Fin.cons t x, (signs_eq B x t).symm.trans e⟩
  · rintro ⟨y,rfl⟩
    refine ⟨_,(ht _).mpr ⟨Fin.tail y,rfl⟩,(hm _ _).mpr ⟨y 0,?_⟩⟩
    rw [signs_eq,Fin.cons_self_tail]
    rfl

abbrev Build := ∀ {r m : ℕ} (B : Family (r+1) m) (S : List (Pattern m)), Data B S

def extend (P : Build) (base : ∀ {l}, Family r l → List (Pattern l)) :
    (m : ℕ) → Family (r+1) m → List (Pattern m)
  | 0, _ => [blank]
  | m+1, B =>
    let S := SignQueries.expand (extend P base m (shorter B))
    let D := P B S
    liftStep D (base D.tests)

def solve (P : Build) : (r m : ℕ) → Family r m → List (Pattern m)
  | 0, _, B => [signAt B 0]
  | r+1, m, B => extend P (fun {l} => solve P r l) m B

theorem solve_correct (P : Build) (B : Family r m) :
    Exact B (solve P r m B) ∧ (solve P r m B).Nodup := by
  induction r generalizing m with
  | zero =>
    rw [solve]
    refine ⟨fun v => ?_,by simp⟩
    rw [List.mem_singleton]
    exact ⟨fun he => ⟨0,he.symm⟩, fun ⟨x,he⟩ => he.symm.trans
      (congrArg (signAt B) (Subsingleton.elim _ _))⟩
  | succ r ih =>
    rw [solve]
    induction m with
    | zero =>
      rw [extend]
      exact ⟨fun v => ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,
        fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩,by simp⟩
    | succ m im =>
      rw [extend]
      refine ⟨lift_correct (cover (im (shorter B)).1) _ (ih _).1,List.nodup_dedup _⟩

theorem solve_bound (P : Build) {B : Family r m} (hd : B.Bounded d) :
    (solve P r m B).length ≤ cap r m d :=
  (solve_correct P B).1.length hd (solve_correct P B).2

theorem step_rows_bound (P : Build) {B : Family (r+1) (m+1)} (hd : B.Bounded d) :
    (globalRows (SignQueries.expand (solve P (r+1) m (shorter B)))).length ≤
      3 * cap (r+1) m d := by
  refine (globalRows_length _).trans ((List.toFinset_card_le _).trans ?_)
  rw [expand_length]
  exact Nat.mul_le_mul_left _ (solve_bound P (shorter_degree hd))

theorem sat_iff (P : Build) (B : Family r m) :
    B.sat ↔ (solve P r m B).any (accept B) = true := by
  have he (x : Fin r → ℝ) : accept B (signAt B x) = true ↔
      B.Holds (eval₂Hom (Rat.castHom ℝ) x) := by
    simp only [accept,decide_eq_true_eq,signAt,lifted,eval_map,acceptSign_iff,holds_iff_index]
    rfl
  rw [List.any_eq_true,Block.sat]
  simp_rw [(solve_correct P B).1 _]
  exact ⟨fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,(he x).mpr hx⟩,
    fun ⟨_,⟨x,e⟩,h⟩ => ⟨x,(he x).mp (e.symm ▸ h)⟩⟩

end FairPCA.Projection

