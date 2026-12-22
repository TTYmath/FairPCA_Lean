import FairPCA.SampleInterpolation
import FairPCA.TapeProject
import FairPCA.Filter

/-!
# Variable matrix powers and polynomial filters in polynomial tape time

The inverse of a block unit triangular matrix with subdiagonal blocks
-A contains powers of A. The proof reads its last block row and first
block column. The filter coefficients come from scalar interpolation.
-/

noncomputable section
namespace FairPCA.Machine.Uniform
open Polynomial Matrix Tape

namespace Power
variable {n k : ℕ}

def shift (A : Sq ℚ n) (k : ℕ) : Matrix (Fin (k+1) × Fin n) (Fin (k+1) × Fin n) ℚ :=
  Matrix.of fun i j => if i.1.val = j.1.val + 1 then A i.2 j.2 else 0

def forward (A : Sq ℚ n) (k : ℕ) : Matrix (Fin (k+1) × Fin n) (Fin (k+1) × Fin n) ℚ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then (A ^ (i.1.val - j.1.val)) i.2 j.2 else 0

theorem shift_mul (A : Sq ℚ n) (i j : Fin (k+1)) (u v : Fin n) :
    (shift A k * forward A k) (i,u) (j,v) =
      if j.val < i.val then (A ^ (i.val - j.val)) u v else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [shift, forward, Matrix.of_apply]
  split
  · next h =>
    let p : Fin (k+1) := ⟨i.val-1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hp : i.val = p.val+1 := by dsimp [p]; omega
      have hle : j.val ≤ p.val := by omega
      have hdiff : i.val - j.val = (p.val - j.val) + 1 := by omega
      simp only [if_pos hp,if_pos hle,hdiff,pow_succ',Matrix.mul_apply]
    · intro q _ hq
      have hn : i.val ≠ q.val+1 := by
        intro he
        apply hq
        exact Fin.ext (by dsimp [p]; omega)
      simp [hn]
    · simp
  · next h =>
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun t _ => ?_
    split
    · next he => rw [if_neg (show ¬ j.val ≤ q.val by omega), mul_zero]
    · rw [zero_mul]

theorem inverse (A : Sq ℚ n) (k : ℕ) : (1 - shift A k)⁻¹ = forward A k := by
  apply Matrix.inv_eq_right_inv
  rw [sub_mul,one_mul]
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.sub_apply, shift_mul]
  simp only [forward,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  rcases lt_trichotomy i.val j.val with h|h|h
  · simp [h.not_ge,h.not_gt,(Fin.ne_of_val_ne h.ne)]
  · obtain rfl := Fin.ext h
    simp [Matrix.one_apply]
  · simp [h,h.le,Fin.ne_of_val_ne h.ne']

theorem last (A : Sq ℚ n) (k : ℕ) (i j : Fin n) :
    (1 - shift A k)⁻¹ (Fin.last k,i) (0,j) = (A^k) i j := by
  rw [inverse]
  simp [forward]

end Power

variable {α : Type} {c : Ctx α} {n k m h : α → ℕ} {A : ∀ a, Sq ℚ (n a)}

theorem ReadyMatrix.power (hA : ReadyMatrix c A) (hk : N c k) :
    ReadyMatrix c (fun a => (A a) ^ (k a)) := by
  letI : ListOps := listOps
  have hT : ReadyMatrix c (fun a => 1 - Power.shift (A a) (k a)) := by
    refine assembleMatrix (hk.succ.fin.prod hA.keys) _ ?_
    intro β d r hr i j hi hj
    simp only [Matrix.sub_apply]
    refine (Q.eye hi hj).sub ?_
    have hc := hi.fst.val.eq hj.fst.val.succ
    refine (hc.cond ((hA.pull hr).get hi.snd hj.snd) (Q.const _ 0)).congr fun b => ?_
    simp only [Power.shift,Matrix.of_apply,decide_eq_true_eq]
    split <;> rfl
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  have hl : Key d (fun b => Fin.last (k (r b))) := hk.pull hr
  have hz : Key d (fun b => (0 : Fin (k (r b)+1))) := N.fixed d 0
  exact ((hT.inverse.pull hr).get (hl.prod hi) (hz.prod hj)).congr
    (fun _ => by simp only [Power.last])

theorem ReadyMatrix.aeval {f : α → ℚ[X]} (hA : ReadyMatrix c A)
    (hf : CoeffAccess c f) (hk : N c k) (hd : ∀ a, (f a).natDegree ≤ k a) :
    ReadyMatrix c (fun a => Polynomial.aeval (A a) (f a)) := by
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  have hdeg := hf.natDegree hk hd
  have hs := Q.sum (hdeg.succ.pull hr).fin
    (fun b l => (f (r b)).coeff l.val * (A (r b) ^ l.val) (i b) (j b)) (by
      intro γ u t ht l hl
      have hp := (hA.pull (hr.trans ht)).power hl.val
      exact (hf.read _ (hr.trans ht) _ hl.val).mul (hp.get (hi.pull ht) (hj.pull ht)))
  refine hs.congr fun b => ?_
  dsimp only
  rw [aeval_eq_sum_range, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.smul_apply,smul_eq_mul]

theorem filter_access {R : α → ℚ} (hR : Q c R) (hm : N c m) (hh : N c h) :
    CoeffAccess c (fun a => filterPoly (R a) (m a) (h a)) := by
  refine CoeffAccess.interpolate (((N.fixed _ 2).mul hh).mul hm.succ)
    (fun _ => (filterPoly_degree ..).le) ?_
  intro β d r hr x hx
  have hp := Q.prod (hm.succ.pull hr).fin
    (fun b j => (x b + R (r b) / 2 ^ j.val) ^ (2 * h (r b))) (by
      intro γ u t ht j hj
      have hs := (hR.pull (hr.trans ht)).div ((Q.const _ 2).powN hj.val)
      exact ((hx.pull ht).add hs).powN ((N.fixed _ 2).mul (hh.pull (hr.trans ht))))
  refine hp.congr fun b => ?_
  simp only [filterPoly, eval_prod,eval_pow,eval_add,eval_X,eval_C]
  rw [← Fin.prod_univ_eq_prod_range]

theorem ReadyMatrix.filter {R : α → ℚ} (hA : ReadyMatrix c A) (hR : Q c R)
    (hm : N c m) (hh : N c h) :
    ReadyMatrix c (fun a => Polynomial.aeval (A a) (filterPoly (R a) (m a) (h a))) :=
  hA.aeval (filter_access hR hm hh) (((N.fixed _ 2).mul hh).mul hm.succ)
    (fun _ => (filterPoly_degree ..).le)

end FairPCA.Machine.Uniform
