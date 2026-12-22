-- Adapted from SmoothedSDPLean, SmoothedSDP/DenseCode.lean.
import Mathlib
import FairPCA.Machine.UniformDualLoop

namespace FairPCA.Machine
def ratBinarySize (q : ℚ) : ℕ := 3 + 2 * q.num.natAbs.size + 2 * q.den.size
end FairPCA.Machine
/-!
# A self-delimiting binary encoding of the realized rational instance

The parser uniqueness lemma allows arbitrary trailing bits. In particular
a short instance can be padded to any common length without collisions.
-/
namespace FairPCA.Machine.Binary

def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => decide (n % 2 = 1) :: digits k (n/2)

@[simp] theorem digits_length (k n) : (digits k n).length = k := by
  induction k generalizing n <;> simp_all [digits]

theorem digits_inj (k : ℕ) {a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : digits k a = digits k b) : a = b := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at ha hb; omega
  | succ k ih =>
    rw [pow_succ] at ha hb
    simp only [digits, List.cons.injEq, decide_eq_decide] at h
    have := ih (a := a/2) (b := b/2) (by omega) (by omega) h.2
    omega


theorem unary_unique {i j : ℕ} {s t : List Bool} (h : unary i ++ s = unary j ++ t) :
    i = j ∧ s = t := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl,List.append_cancel_left h⟩
    | succ j => simp [unary, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [unary, List.replicate_succ] at h
    | succ j =>
      have he : unary i ++ s = unary j ++ t :=
        List.cons.inj (show true :: (unary i ++ s) = true :: (unary j ++ t) by
          simpa only [unary, List.replicate_succ, List.cons_append] using h) |>.2
      exact ⟨congrArg Nat.succ (ih he).1, (ih he).2⟩

def natural (n : ℕ) := unary n.size ++ digits n.size n

@[simp] theorem natural_length (n) : (natural n).length = 2*n.size+1 := by
  simp [natural,unary]
  omega

theorem natural_unique {a b : ℕ} {s t : List Bool} (h : natural a ++ s = natural b ++ t) :
    a = b ∧ s = t := by
  rw [natural,natural,List.append_assoc,List.append_assoc] at h
  obtain ⟨hs,hd⟩ := unary_unique h
  rw [← hs] at hd
  obtain ⟨he,ht⟩ := List.append_inj hd (by simp)
  exact ⟨digits_inj _ (Nat.lt_size_self _) (hs.symm ▸ Nat.lt_size_self b) he, ht⟩

def rational (q : ℚ) :=
  decide (q.num < 0) :: (natural q.num.natAbs ++ natural q.den)

@[simp] theorem rational_length (q) : (rational q).length = ratBinarySize q := by
  simp [rational,ratBinarySize]
  omega

theorem rational_unique {x y : ℚ} {s t : List Bool}
    (h : rational x ++ s = rational y ++ t) : x = y ∧ s = t := by
  simp only [rational,List.cons_append,List.cons.injEq,decide_eq_decide,List.append_assoc] at h
  obtain ⟨hm,h'⟩ := natural_unique h.2
  obtain ⟨hd,ht⟩ := natural_unique h'
  exact ⟨Rat.ext (by omega) hd,ht⟩

def vector : {k : ℕ} → (Fin k → List Bool) → List Bool
  | 0, _ => []
  | _+1, x => x 0 ++ vector (fun i => x i.succ)

theorem vector_length {k} (x : Fin k → List Bool) :
    (vector x).length = ∑ i, (x i).length := by
  induction k with
  | zero => simp [vector]
  | succ k ih => rw [vector,List.length_append,Fin.sum_univ_succ,ih]

theorem vector_unique {k} {x y : Fin k → List Bool} {s t : List Bool}
    (h : vector x ++ s = vector y ++ t)
    (he : ∀ i, ∀ {u v}, x i ++ u = y i ++ v → x i = y i ∧ u = v) :
    x = y ∧ s = t := by
  induction k generalizing s t with
  | zero => exact ⟨Subsingleton.elim _ _,h⟩
  | succ k ih =>
    rw [vector,vector,List.append_assoc,List.append_assoc] at h
    obtain ⟨h₀,hs⟩ := he 0 h
    obtain ⟨hv,ht⟩ := ih hs (fun i => he i.succ)
    refine ⟨funext fun i => ?_, ht⟩
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact congrFun hv i

variable {n m : ℕ}

def mat (A : Matrix (Fin n) (Fin n) ℚ) :=
  vector fun i => vector fun j => rational (A i j)

theorem mat_unique {X Y : Matrix (Fin n) (Fin n) ℚ} {s t : List Bool}
    (h : mat X ++ s = mat Y ++ t) : X = Y ∧ s = t := by
  have row (i) {s t : List Bool} (h : (vector fun j => rational (X i j)) ++ s =
      (vector fun j => rational (Y i j)) ++ t) : X i = Y i ∧ s = t := by
    obtain ⟨he,ht⟩ := vector_unique h (fun j {_ _} h => ⟨congrArg rational (rational_unique h).1,
      (rational_unique h).2⟩)
    refine ⟨funext fun j => ?_, ht⟩
    exact (rational_unique (congrArg (· ++ []) (congrFun he j))).1
  unfold mat at h
  obtain ⟨he,ht⟩ := vector_unique h (fun i {_ _} h => ⟨congrArg (fun x => vector fun j =>
    rational (x j)) (row i h).1,(row i h).2⟩)
  exact ⟨Matrix.ext fun i j => congrFun (row i (congrArg (· ++ []) (congrFun he i))).1 j,ht⟩

end FairPCA.Machine.Binary
