import FairPCA.ExprBits
import FairPCA.Sparse
import FairPCA.PerturbLoss

/-! # Encoding bounds in terms of the paper's size parameters

Each polynomial is a list without duplicate exponent vectors. A coordinate
degree bound suffices, so these estimates apply under a total degree bound. -/
namespace FairPCA
open Perturb Matrix
variable {k n s L ℓ m : ℕ}

structure InputBounds (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (g : Fin (s+1) → Sparse k)
    (L ℓ : ℕ) : Prop where
  lin : ∀ i j, RatBits L (C i j)
  data : ∀ t i j, RatBits L (B t i j)
  coeff : ∀ j q, q ∈ g j → RatBits L q.coeff
  powers : ∀ j q, q ∈ g j → ∀ i, q.powers i ≤ ℓ
  distinct : ∀ j, ((g j).map Term.powers).Nodup

theorem sparse_length (l : Sparse k) (h : ∀ q ∈ l, ∀ i, q.powers i ≤ ℓ)
    (hd : (l.map Term.powers).Nodup) : l.length ≤ (ℓ+1)^k := by
  let S := (l.map Term.powers).toFinset
  let encode : ↥S → Fin k → Fin (ℓ+1) := fun a i =>
    ⟨a.val i,by
      obtain ⟨q,hq,e⟩ := List.mem_map.mp (List.mem_toFinset.mp a.property)
      rw [← e]; exact Nat.lt_succ_of_le (h _ hq i)⟩
  have hi : Function.Injective encode := by
    intro a b hab
    exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun hab i))
  simpa [S,List.toFinset_card_of_nodup hd,Fintype.card_fun] using Fintype.card_le_of_injective _ hi

namespace Prices
def linear (n L : ℕ) := n*(n*(L+1+2)+2)+2
def shift (n k L : ℕ) := linear n L + (2 + linear n (n*(k+2)+1))
def piece (k ℓ L M : ℕ) := (ℓ+1)^k * (L+1 + (k*(2+ℓ*M)+2)) + 2
def full (n k s L ℓ : ℕ) :=
  shift n k L + (s+1)*piece k ℓ L (shift n k L)

theorem const_le {z : ℚ} (hz : RatBits L z) : (Expr.const (n := n) z).weight ≤ L+1 :=
  Nat.add_le_add_right (max_le hz.1 hz.2) _

theorem sum_le {f : Fin m → Expr n} {v : ℕ} (h : ∀ i, (f i).weight ≤ v) :
    (Expr.sumFin f).weight ≤ m*v+2 := by
  induction m with
  | zero => norm_num [Expr.sumFin,Expr.weight]
  | succ m ih =>
    rw [Expr.sumFin,Expr.weight,Nat.succ_mul]
    have hi := ih (f := fun i => f i.succ) (fun i => h _)
    have := h 0
    omega

theorem linear_le {A : Sq ℚ n} (h : ∀ i j, RatBits L (A i j)) :
    (score A).weight ≤ linear n L ∧ (scoreUp A).weight ≤ linear n L := by
  constructor
  · apply sum_le; intro i; apply sum_le; intro j
    exact Nat.add_le_add_right (const_le (h i j)) _
  · apply sum_le; intro i; apply sum_le; intro j
    exact Nat.add_le_add_right (const_le (h i j)) _

theorem diag_bits (t : ℕ) (ht : t ≤ k+2) (i j : Fin n) :
    RatBits (n*(k+2)+1) ((rationalD n ^ t) i j) := by
  rw [rationalD,diagonal_pow]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq, Pi.pow_apply]
    have hi : i.val+1 ≤ n := i.isLt
    have hp : (i.val+1)^t ≤ 2^(n*(k+2)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (hi.trans Nat.lt_two_pow_self.le) _).trans
        (Nat.pow_le_pow_right (by positivity) ht)
    rw [← Nat.cast_add_one, ← Nat.cast_pow]
    unfold RatBits
    rw [Rat.num_natCast,Rat.den_natCast, Int.natAbs_natCast]
    exact ⟨Nat.size_le.mpr (hp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))),by simp⟩
  · rw [diagonal_apply_ne _ h]
    simp [RatBits]

theorem shifted_le {A : Sq ℚ n} (h : ∀ i j, RatBits L (A i j)) {t : ℕ} (ht : t ≤ k+2) :
    (shiftedScore A t).weight ≤ shift n k L :=
  Nat.add_le_add (linear_le h).2
    (Nat.add_le_add_left (linear_le (diag_bits t ht)).2 _)

theorem least_le {f : Fin (s+1) → Expr n} (h : ∀ i, (f i).weight ≤ m) :
    (least f).weight ≤ (s+1)*m := by
  induction s with
  | zero => simpa only [least,zero_add,one_mul] using h 0
  | succ s ih =>
    rw [least,Expr.weight,Expr.weight,Expr.weight,Expr.weight,Nat.succ_mul,add_comm _ m]
    exact Nat.add_le_add (h 0) (ih (fun _ => h _))

theorem power_le {f : Fin k → Expr n} (h : ∀ i, (f i).weight ≤ m) (i : Fin k) (t : ℕ) :
    ((varPower i t).compile f).weight ≤ 2+t*m := by
  induction t with
  | zero => norm_num [varPower,PolyCode.compile,Expr.weight]
  | succ t ih =>
    rw [varPower,PolyCode.compile,Expr.weight,PolyCode.compile,Nat.succ_mul,← add_assoc]
    exact Nat.add_le_add ih (h i)

theorem factors_le {f : Fin k → Expr n} (h : ∀ i, (f i).weight ≤ m) (q : Term k)
    (hq : ∀ i, q.powers i ≤ ℓ) (l : List (Fin k)) :
    ((factors q l).compile f).weight ≤ l.length*(2+ℓ*m)+2 := by
  induction l with
  | nil => norm_num [factors,PolyCode.compile,Expr.weight]
  | cons i l ih =>
    rw [factors,PolyCode.compile,Expr.weight,List.length_cons,Nat.succ_mul]
    have hp := (power_le h i (q.powers i)).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right m (hq i)) 2)
    omega

theorem sparse_le {f : Fin k → Expr n} (h : ∀ i, (f i).weight ≤ m)
    (l : Sparse k) (hc : ∀ q ∈ l, RatBits L q.coeff)
    (hp : ∀ q ∈ l, ∀ i, q.powers i ≤ ℓ) :
    ((encodeSparse l).compile f).weight ≤ l.length*(L+1 + (k*(2+ℓ*m)+2)) + 2 := by
  induction l with
  | nil => norm_num [encodeSparse,PolyCode.compile,Expr.weight]
  | cons q l ih =>
    rw [encodeSparse,PolyCode.compile,Expr.weight,PolyCode.compile,Expr.weight,
      PolyCode.compile,List.length_cons,Nat.succ_mul]
    have hf := factors_le h q (hp q (by simp)) (List.finRange k)
    rw [List.length_finRange] at hf
    have hq := const_le (n := n) (hc q (by simp))
    have hi := ih (fun q hq => hc _ (List.mem_cons_of_mem _ hq))
      (fun q hq => hp _ (List.mem_cons_of_mem _ hq))
    omega

variable {C : Sq ℚ n} {B : Fin k → Sq ℚ n} {g : Fin (s+1) → Sparse k}

theorem codes_le (hb : InputBounds C B g L ℓ) {N : ℕ}
    {f : Fin k → Expr N} (h : ∀ i, (f i).weight ≤ shift n k L) :
    (least (fun j => (encodeSparse (g j)).compile f)).weight ≤
      (s+1)*piece k ℓ L (shift n k L) := by
  apply least_le; intro j
  exact (sparse_le h _ (hb.coeff j) (hb.powers j)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (sparse_length _ (hb.powers j) (hb.distinct j))) _)

theorem input_weights (hb : InputBounds C B g L ℓ) :
    (objectiveCode C B (fun j => encodeSparse (g j))).weight ≤ full n k s L ℓ ∧
    (perturbedCode C B (fun j => encodeSparse (g j))).weight ≤ full n k s L ℓ := by
  have hL : linear n L ≤ shift n k L := Nat.le_add_right _ _
  constructor
  · unfold objectiveCode full
    rw [Expr.weight]
    exact Nat.add_le_add ((linear_le hb.lin).1.trans hL)
      (codes_le hb (fun i => (linear_le (hb.data i)).1.trans hL))
  · unfold perturbedCode full
    rw [Expr.weight]
    exact Nat.add_le_add (shifted_le hb.lin (by omega))
      (codes_le hb (fun i => shifted_le (hb.data i) (by omega)))

theorem input_sizes (hb : InputBounds C B g L ℓ) (t : ℕ) :
    let p := fun j => encodeSparse (g j)
    RatBits (4*full n k s L ℓ+1) (objectiveCode C B p).radius ∧
    initialExponent t C B p ≤ t+3+full n k s L ℓ ∧
    queries n (objectiveCode C B p).radius t ≤
      (1+n^2)*(t+(4*full n k s L ℓ+1)+2*n+7) := by
  intro p
  have hw := input_weights hb
  have hh := (objectiveCode C B p).radius_bits
  have hle := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hw.1) 1
  have hr : RatBits (4*full n k s L ℓ+1) (objectiveCode C B p).radius :=
    ⟨hh.1.trans hle,hh.2.trans hle⟩
  exact ⟨hr,Nat.add_le_add_left ((Expr.lip_bits _).trans hw.2) _,
    (queries_le ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left hr.1 _) _) _))⟩

end Prices
end FairPCA
