import FairPCA.Quantitative

/-!
Self-delimiting input for the tape controller. The unary and binary primitives
are adapted from SmoothedSDP/DenseCode.lean. Matrix entries are row-major.
The structural sizes determine the lengths of all Fin-indexed arrays. Sparse
lists use one tag per term and a terminal zero, including for the empty list.
-/

namespace FairPCA.Complexity.Problem
open Perturb
namespace Header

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

def unary (k : ℕ) := List.replicate k true ++ [false]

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

@[simp] theorem rational_length (q) : (rational q).length = 2*q.num.natAbs.size + 2*q.den.size + 3 := by
  simp [rational]
  omega

theorem rational_unique {x y : ℚ} {s t : List Bool}
    (h : rational x ++ s = rational y ++ t) : x = y ∧ s = t := by
  simp only [rational,List.cons_append,List.cons.injEq,decide_eq_decide,List.append_assoc] at h
  obtain ⟨hm,h'⟩ := natural_unique h.2
  obtain ⟨hd,ht⟩ := natural_unique h'
  exact ⟨Rat.ext (by omega) hd,ht⟩

variable {n k L e : ℕ} {α : Type}

/-- An encoding is unambiguous even in front of arbitrary additional bits. -/
def Delimited (f : α → List Bool) : Prop :=
  ∀ {x y : α} {s t : List Bool}, f x ++ s = f y ++ t → x = y ∧ s = t

def array (f : α → List Bool) : {n : ℕ} → (Fin n → α) → List Bool
  | 0, _ => []
  | _+1, x => f (x 0) ++ array f (fun i => x i.succ)

theorem array_unique {f : α → List Bool} (h : Delimited f) :
    Delimited (array f (n := n)) := by
  induction n with
  | zero => exact fun {x y s t} he => ⟨Subsingleton.elim _ _, he⟩
  | succ n ih =>
    intro x y s t hs
    rw [array, array, List.append_assoc, List.append_assoc] at hs
    obtain ⟨h₀, ht⟩ := h hs
    obtain ⟨hh, hf⟩ := ih ht
    refine ⟨funext fun i => ?_, hf⟩
    cases i using Fin.cases with
    | zero => exact h₀
    | succ i => exact congrFun hh i

def matrix (X : Sq ℚ n) := array (array rational) (fun i j => X i j)

theorem matrix_unique : Delimited (matrix (n := n)) := by
  intro x y s t h
  obtain ⟨he, hf⟩ := array_unique (array_unique (f := rational) rational_unique) h
  exact ⟨Matrix.ext fun i j => congrFun (congrFun he i) j, hf⟩

def monomial (z : Term k) := rational z.coeff ++ array unary z.powers

theorem monomial_unique : Delimited (monomial (k := k)) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ s t h
  rw [monomial, monomial, List.append_assoc, List.append_assoc] at h
  obtain ⟨ha, he⟩ := rational_unique h
  obtain ⟨hp, ht⟩ := array_unique (f := unary) unary_unique he
  exact ⟨by congr, ht⟩

def sparse : Sparse k → List Bool
  | [] => [false]
  | z :: l => true :: (monomial z ++ sparse l)

theorem sparse_unique : Delimited (sparse (k := k)) := by
  intro x
  induction x with
  | nil =>
    intro y s t h
    cases y <;> simp [sparse] at h ⊢
    exact h
  | cons z l ih =>
    intro y s t h
    cases y with
    | nil => simp [sparse] at h
    | cons w r =>
      simp only [sparse, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, he⟩ := monomial_unique h
      obtain ⟨rfl, ht⟩ := ih he
      exact ⟨rfl, ht⟩

def dimensions (x : Size) :=
  unary x.n ++ unary x.s ++ unary x.d ++ unary x.degree ++ unary x.t ++ unary x.L

theorem dimensions_unique : Delimited dimensions := by
  rintro ⟨n,s,d,L,e,t,hd⟩ ⟨n',s',d',L',e',t',hd'⟩ u v h
  simp only [dimensions, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := unary_unique h
  obtain ⟨rfl, h2⟩ := unary_unique h1
  obtain ⟨rfl, h3⟩ := unary_unique h2
  obtain ⟨rfl, h4⟩ := unary_unique h3
  obtain ⟨rfl, h5⟩ := unary_unique h4
  obtain ⟨rfl, h6⟩ := unary_unique h5
  exact ⟨rfl, h6⟩

theorem array_bound {f : α → List Bool} {b : ℕ} (x : Fin n → α)
    (h : ∀ i, (f (x i)).length ≤ b) : (array f x).length ≤ n*b := by
  induction n with
  | zero => simp [array]
  | succ n ih =>
    rw [array, List.length_append, Nat.succ_mul, Nat.add_comm (n*b)]
    exact Nat.add_le_add (h 0) (ih _ (fun i => h i.succ))

theorem rational_bound {z : ℚ} (h : RatBits L z) : (rational z).length ≤ 4*L+3 := by
  rw [rational_length]
  exact le_trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 2 h.1) (Nat.mul_le_mul_left 2 h.2)) 3) (by omega)

theorem matrix_bound {X : Sq ℚ n} (h : ∀ i j, RatBits L (X i j)) :
    (matrix X).length ≤ n * (n * (4*L+3)) := by
  exact array_bound _ fun i => array_bound _ fun j => rational_bound (h i j)

theorem sparse_bound (g : Sparse k) (hc : ∀ z ∈ g, RatBits L z.coeff)
    (he : ∀ z ∈ g, ∀ i, z.powers i ≤ e) :
    (sparse g).length ≤ g.length * (1 + (4*L+3) + k*(e+1)) + 1 := by
  induction g with
  | nil => simp [sparse]
  | cons z l ih =>
    have hh := ih (fun y h => hc y (List.mem_cons_of_mem _ h))
      (fun y h => he y (List.mem_cons_of_mem _ h))
    have ha : (array unary z.powers).length ≤ k*(e+1) := by
      apply array_bound
      intro i
      simpa [unary] using he z (by simp) i
    have hr := rational_bound (hc z (by simp))
    rw [sparse, monomial, List.length_cons, List.length_append, List.length_append,
      List.length_cons, Nat.succ_mul]
    omega

def cap (k : ℕ) (x : Size) :=
  1 + (x.n + x.s + x.d + x.degree + x.t + x.L + 6) +
    x.n * (x.n * (4*x.L+3)) + k * (x.n * (x.n * (4*x.L+3))) +
    (x.s+1) * ((x.degree+1)^k * (1 + (4*x.L+3) + k*(x.degree+1)) + 1)

theorem cap_poly (k : ℕ) : Poly (cap k) := by
  unfold cap
  repeat' first | exact Poly.n | exact Poly.d | exact Poly.s | exact Poly.L |
    exact Poly.degree | exact Poly.t | apply Poly.const | apply Poly.add | apply Poly.mul |
    apply Poly.pow

end Header

open Header
variable {k : ℕ}

/-- The initial false distinguishes an instance header from a true record marker. -/
def header (p : Problem k) : List Bool :=
  false :: (dimensions p.size ++ matrix p.C ++ array matrix p.B ++ array sparse p.g)

theorem header_unique : Delimited (header (k := k)) := by
  rintro ⟨x,C,B,g,hb,hp,hl⟩ ⟨y,C',B',g',hb',hp',hl'⟩ s t h
  simp only [header, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := dimensions_unique h
  obtain ⟨rfl, h2⟩ := matrix_unique h1
  obtain ⟨rfl, h3⟩ := array_unique matrix_unique h2
  obtain ⟨rfl, h4⟩ := array_unique sparse_unique h3
  exact ⟨rfl, h4⟩

theorem header_bound (p : Problem k) : p.header.length ≤ cap k p.size := by
  have hd : (dimensions p.size).length =
      p.size.n + p.size.s + p.size.d + p.size.degree + p.size.t + p.size.L + 6 := by
    simp [dimensions, unary]
    omega
  have hc := matrix_bound p.hb.lin
  have hb := array_bound (f := matrix) p.B fun i => matrix_bound (p.hb.data i)
  have hg : (array sparse p.g).length ≤ (p.size.s+1) * ((p.size.degree+1)^k *
      (1 + (4*p.size.L+3) + k*(p.size.degree+1)) + 1) := by
    apply array_bound
    intro j
    exact (sparse_bound _ (p.hb.coeff j) (p.hb.powers j)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _
        (sparse_length _ (p.hb.powers j) (p.hb.distinct j))) _)
  simp only [header, List.length_cons, List.length_append, hd, cap]
  omega

theorem header_poly (k : ℕ) : ∃ j : ℕ, ∀ p : Problem k, p.header.length ≤ p.size.total^j := by
  obtain ⟨j, hj⟩ := cap_poly k
  exact ⟨j, fun p => p.header_bound.trans (hj p.size)⟩

end FairPCA.Complexity.Problem
