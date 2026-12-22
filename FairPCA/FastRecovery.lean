import FairPCA.QueryBits
import FairPCA.Filtered
import FairPCA.VolumeRecover

/-! # Replacing exhaustive recovery in the spectral reduction

Allow a smaller entry tolerance to absorb the polynomial approximation
factor of local determinant exchanges. The only input procedure is 'test'.
All matrix operations after the last test are executable. -/
namespace FairPCA.Fast
open Bisection VolumeSearch
open scoped Matrix.Norms.Frobenius
variable {n d t : ℕ}

def factor (n d : ℕ) := 1 + 2*n*(d+1)^2
def eta (n d : ℕ) (R : ℚ) (t : ℕ) := precision n R t / factor n d
def entryBits (n d : ℕ) (R : ℚ) (t : ℕ) := matrixSteps n R t + (factor n d).size
def count (n d : ℕ) (R : ℚ) (t : ℕ) := calls (entries n (entryBits n d R t)) + valueSteps R t

def decisionTree (n d : ℕ) (R : ℚ) (t : ℕ) :
    Plan (Thresholds n) (Thresholds n) (count n d R t) :=
  search n R (valueSteps R t) (entryBits n d R t)

def solveWith (n d : ℕ) (R : ℚ) (t : ℕ) (test : Thresholds n → Bool) :=
  recover d (entryBits n d R t) (readMatrix (Plan.run test (decisionTree n d R t)))

theorem count_eq (n d : ℕ) (R : ℚ) (t : ℕ) :
    count n d R t = n^2 * entryBits n d R t + valueSteps R t := by
  rw [count,entries_calls]

theorem factor_pos (n d : ℕ) : 0 < factor n d := by unfold factor; omega

theorem eta_cast (n d : ℕ) (R : ℚ) (t : ℕ) :
    (eta n d R t : ℝ) = (1/(2:ℝ)^t)/(32*n*R*(1+2*n*((d:ℝ)+1)^2)) := by
  rw [eta,Rat.cast_div,Rat.cast_natCast,precision_cast,div_div]
  simp [factor]

theorem eta_bounds (hn : 0 < n) (d : ℕ) {R : ℚ} (hR : 1 ≤ (R:ℝ)) (t : ℕ) :
    0 < (eta n d R t : ℝ) ∧ 2 * (eta n d R t : ℝ) < 1 ∧
    n * (eta n d R t : ℝ) < (1:ℝ)/2 ∧ R * (eta n d R t : ℝ) ≤ (1/(2:ℝ)^t)/8 := by
  have hf : (1:ℝ) ≤ factor n d := by exact_mod_cast factor_pos n d
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hp,hs,he⟩ := precision_bounds hn hR t
  have hu : (eta n d R t : ℝ) ≤ (precision n R t : ℝ) := by
    rw [eta,Rat.cast_div,Rat.cast_natCast]; exact div_le_self hp.le hf
  refine ⟨by rw [eta_cast]; positivity, by linarith,
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans_lt he,?_⟩
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ (R:ℝ) by positivity)).trans
  rw [precision_cast, ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left hn'
    (show 0 ≤ (1 / (2:ℝ)^t) * R by positivity)
  linarith only [h,show 0 ≤ (1/(2:ℝ)^t) * R by positivity]

theorem entry_width (hn : 0 < n) (d : ℕ) {R : ℚ} (hR : 1 ≤ (R:ℝ)) (t : ℕ) :
    4/(2:ℝ)^entryBits n d R t ≤ (eta n d R t : ℝ) / n := by
  have hf : (1:ℝ) ≤ factor n d := by exact_mod_cast factor_pos n d
  have hu : (factor n d : ℝ) ≤ 2^(factor n d).size :=
    by exact_mod_cast (Nat.lt_size_self (factor n d)).le
  rw [entryBits,pow_add, ← div_div,eta,Rat.cast_div,Rat.cast_natCast,div_right_comm _ (factor n d : ℝ)]
  exact div_le_div₀ (div_nonneg (precision_bounds hn hR t).1.le (by positivity))
    (matrixSteps_width hn (by positivity : 0 < (R:ℝ)) t) (by positivity) hu

theorem solveWith_correct {X : Type} {P A : X → Sq ℝ n} {g : Sq ℝ n → ℝ}
    {test : Thresholds n → Bool} (e : Expr n) (hd : d < n)
    (hs : Systems d t P A e.evalR g (eta n d e.radius t))
    (ht : oracleSpec (values A e.evalR) test) :
    OutputSpec d t e.evalR (solveWith n d e.radius t test) := by
  let R := e.radius
  let ε := 1/(2:ℝ)^t
  let m := valueSteps R t
  let l := entryBits n d R t
  let Y := approximate test R m l
  let f := e.evalR
  have hR : 1 ≤ (R:ℝ) := e.one_le_radius
  have hR' : 0 < (R:ℝ) := by positivity
  have he : 0 < ε := by unfold ε; positivity
  have hn := Nat.zero_lt_of_lt hd
  obtain ⟨hp,hsmall,_,heta⟩ := eta_bounds hn d hR t
  have hb (x : X) : ∀ i j, |A x i j| < 2 :=
    entries_lt_two (hs.projector x) ((hs.accuracy x).trans_lt (by change _ < (1:ℝ); linarith))
  have hi {Z : Sq ℝ n} (hz : IsProjector d Z) : ∀ i j, |Z i j| < 2 :=
    fun i j => lt_of_le_of_lt (hz.entry_le i j) (by norm_num)
  have evalErr (x : X) : |f (A x) - f (P x)| ≤ ε / 8 :=
    (e.op_lip (hb x) (hi (hs.projector x))).trans
      ((mul_le_mul_of_nonneg_left (hs.accuracy x) hR'.le).trans heta)
  obtain ⟨Z,hZ,hopt⟩ := attained hd.le e.continuous
  obtain ⟨z,hz⟩ := hs.represents
  obtain ⟨x,hvalue,hentries⟩ := search_spec m l ⟨z⟩ ht hb (fun x => e.abs_lt_radius (hb x))
  have hY : ∀ i j, |toReal Y i j - A x i j| ≤ (eta n d R t : ℝ) / n :=
    fun i j => (hentries i j).trans (entry_width hn d hR t)
  have hy := recovery_input hn hp.le hY (hs.accuracy x)
  have hrank := (recovery_input_rank hn hp.le hY (hs.accuracy x) hsmall (hs.projector x)).2
  obtain ⟨hQ,hfinal⟩ := recover_spec hn hrank (hs.projector x)
    (integer_matrix test R m l) he.le hR' (eta_cast n d R t).le hy
  have heval : |f (toReal (recover d l Y)) - f (P x)| ≤ ε / 4 := by
    refine (e.op_lip (hi hQ.real) (hi (hs.projector x))).trans ?_
    refine (mul_le_mul_of_nonneg_left ((operatorNorm_le_frobenius _).trans hfinal) hR'.le).trans ?_
    change (R:ℝ) * (ε / (4 * R)) ≤ ε / 4
    exact le_of_eq (by field_simp)
  refine ⟨hQ,hQ.rank_eq,hQ.real,hQ.real.rank_eq,Z,hZ,hopt,sub_nonneg.mpr (hopt _ hQ.real),?_⟩
  have hm : 2*(R:ℝ)/2^m ≤ ε/4 := valueSteps_width R t
  have h₁ : -(ε/8) ≤ g Z - f Z := (abs_le.mp (hs.perturb Z hZ)).1
  have h₂ : g (P z) - f (P z) ≤ ε/8 := (abs_le.mp (hs.perturb (P z) (hs.projector z))).2
  have hv : f (A z) ≤ f (A x) + 2*(R:ℝ)/2^m := hvalue z
  change f Z - f (toReal (recover d l Y)) ≤ ε
  linarith only [h₁,h₂,hz Z hZ,(abs_le.mp (evalErr z)).1,(abs_le.mp (evalErr x)).2,
    hv,hm,(abs_le.mp heval).1]

end FairPCA.Fast
