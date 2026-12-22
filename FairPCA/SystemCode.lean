import FairPCA.SystemDegree

/-!
# A binary representation of fixed-size sign systems

The number of variables r and number of tests m are fixed by the chart.
Each atom has a two-bit relation tag followed by a self-delimiting list
of monomials in lexicographic order. The proofs give unique readability
and word length. They do not assign a running time to polynomial expansion.
-/
noncomputable section
namespace FairPCA.Systems.Block
open Complexity.Problem Perturb MvPolynomial
variable {r m B d L : ℕ}

private def earlier (a b : Fin r →₀ ℕ) : Prop := toLex a ≤ toLex b

private instance : DecidableRel (earlier (r := r)) :=
  fun a b => inferInstanceAs (Decidable (toLex a ≤ toLex b))

private instance : IsTrans _ (earlier (r := r)) :=
  ⟨fun _ _ _ h k => le_trans (α := Lex (Fin r →₀ ℕ)) h k⟩

private instance : Std.Antisymm (earlier (r := r)) :=
  ⟨fun _ _ h k => toLex.injective (le_antisymm h k)⟩

private instance : Std.Total (earlier (r := r)) :=
  ⟨fun a b => le_total (toLex a) (toLex b)⟩

def terms (f : MvPolynomial (Fin r) ℚ) : Sparse r :=
  (f.support.sort earlier).map fun e => ⟨f.coeff e, e⟩

theorem terms_length (f : MvPolynomial (Fin r) ℚ) :
    (terms f).length = f.support.card := by simp [terms, Finset.length_sort]

/-- Reassembling the listed coefficients and exponents recovers the polynomial. -/
theorem terms_correct (f : MvPolynomial (Fin r) ℚ) : sparsePoly (terms f) = f := by
  unfold sparsePoly terms
  simp only [List.map_map, Function.comp_def]
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]

theorem terms_mem {f : MvPolynomial (Fin r) ℚ} {z : Term r} (hz : z ∈ terms f) :
    ∃ e ∈ f.support, z = ⟨f.coeff e, e⟩ := by
  obtain ⟨e,he,heq⟩ := List.mem_map.mp hz
  exact ⟨e, (Finset.mem_sort _).mp he, heq.symm⟩

def tag : Relation → List Bool
  | .eq => [false,false]
  | .pos => [false,true]
  | .nonneg => [true,false]

theorem tag_unique : Header.Delimited tag := by
  intro x y s t h
  cases x <;> cases y <;> simp [tag] at h ⊢ <;> exact h

def atomCode (a : Relation × MvPolynomial (Fin r) ℚ) :=
  tag a.1 ++ Header.sparse (terms a.2)

theorem atom_unique : Header.Delimited (atomCode (r := r)) := by
  rintro ⟨t,f⟩ ⟨u,g⟩ s v h
  simp only [atomCode, List.append_assoc] at h
  obtain ⟨rfl,h'⟩ := tag_unique h
  obtain ⟨he,ht⟩ := Header.sparse_unique h'
  have hfg : f = g := by simpa only [terms_correct] using congrArg sparsePoly he
  exact ⟨by rw [hfg], ht⟩

def encode (u : Block (Fin r) m) : List Bool := u.atoms.flatMap atomCode

private theorem atoms_unique {x y : List (Relation × MvPolynomial (Fin r) ℚ)}
    {s t : List Bool} (hl : x.length = y.length)
    (h : x.flatMap atomCode ++ s = y.flatMap atomCode ++ t) :
    x = y ∧ s = t := by
  induction x generalizing y s t with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,h⟩
    | cons => simp at hl
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl,h'⟩ := atom_unique h
      obtain ⟨rfl,ht⟩ := ih hl h'
      exact ⟨rfl,ht⟩

theorem encode_unique : Header.Delimited (encode (r := r) (m := m)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ s t h
  obtain ⟨rfl,ht⟩ := atoms_unique (hx.trans hy.symm) h
  exact ⟨rfl,ht⟩

theorem encode_injective : Function.Injective (encode (r := r) (m := m)) := by
  intro u v h
  exact (encode_unique (s := []) (t := []) (x := u) (y := v) (by rw [h])).1

theorem atom_length (a : Relation × MvPolynomial (Fin r) ℚ)
    (hd : a.2.totalDegree ≤ d) (hs : a.2.support.card ≤ B)
    (hc : ∀ e, RatBits L (a.2.coeff e)) :
    (atomCode a).length ≤ 3 + B * (1 + (4*L+3) + r*(d+1)) := by
  have hterms := Header.sparse_bound (L := L) (e := d) (terms a.2)
    (fun _ hz => by
      obtain ⟨e,_,rfl⟩ := terms_mem hz
      exact hc e)
    (fun _ hz i => by
      obtain ⟨e,he,rfl⟩ := terms_mem hz
      exact degreeOf_le_iff.mp ((degreeOf_le_totalDegree a.2 i).trans hd) e he)
  rw [terms_length] at hterms
  have htag : (tag a.1).length = 2 := by cases a.1 <;> rfl
  rw [atomCode, List.length_append, htag]
  have hh := Nat.mul_le_mul_right (1 + (4*L+3) + r*(d+1)) hs
  omega

private theorem list_length {α : Type} (l : List α) {f : α → List Bool} {b : ℕ}
    (h : ∀ a ∈ l, (f a).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

theorem encode_length (u : Block (Fin r) m) (hd : u.Bounded d)
    (hs : ∀ a ∈ u.atoms, a.2.support.card ≤ B)
    (hc : ∀ a ∈ u.atoms, ∀ e, RatBits L (a.2.coeff e)) :
    u.encode.length ≤ m * (3 + B * (1 + (4*L+3) + r*(d+1))) := by
  have h := list_length u.atoms (f := atomCode)
    (fun a ha => atom_length a (hd a ha) (hs a ha) (hc a ha))
  rw [u.count] at h
  exact h

end FairPCA.Systems.Block
