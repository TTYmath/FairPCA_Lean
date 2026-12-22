import FairPCA.MinorCost
import FairPCA.VolumeWork
import FairPCA.Quantitative

/-!
The determinant schedule for choosing u, and polynomial witnesses for the
arithmetic and bit bounds, in the same size measure as the main reduction.
-/

namespace FairPCA.Perturb
open Matrix
variable {n m q k : ℕ}

/-- The determinant charge agrees with the integer scalar arithmetic schedule
for every enumeration used in the implementation. -/
theorem finiteDet_schedule {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (e : Fin n ≃ ι) :
    let c := VolumeSearch.Arithmetic.recurrence (M.submatrix e e) n
    c.value.2 = finiteDet M ∧ c.ops = detOps n := by
  rw [finiteDet_correct]
  obtain ⟨h, ho⟩ := VolumeSearch.Arithmetic.determinant_spec (M.submatrix e e)
  rw [Matrix.det_submatrix_equiv_self] at h
  exact ⟨h, ho⟩

/-- The determinant charge for one candidate sums over the small complement
sets, with all the entries of each inner determinant charged separately. -/
theorem candidate_schedule (n m q a : ℕ) :
    (∑ _T : Samples n q, ∑ S : Samples n q,
      ((∑ _i : ↥(S.valᶜ), ∑ _j : ↥(S.valᶜ), entryOps n m q a) +
        detOps (Fintype.card ↥(S.valᶜ)))) + detOps (Fintype.card (Samples n q)) + 1 =
    candidateOps n m q a (n.choose q) (n - q) := by
  simp only [candidateOps, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, sample_size, Finset.card_powersetCard]
  ring

/-- Recursive scalar charges, stopping at precisely the same zero test as find?. -/
def scanOps (p : ℕ → Bool) (charge : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => charge a + if p a then 0 else scanOps p charge l

theorem scanOps_le (p : ℕ → Bool) (charge : ℕ → ℕ) (l : List ℕ) {b : ℕ}
    (h : ∀ a ∈ l, charge a ≤ b) : scanOps p charge l ≤ testsVisited p l * b := by
  induction l with
  | nil => simp [scanOps]
  | cons a l ih =>
    rw [scanOps, testsVisited]
    split
    · simpa using h a (by simp)
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (List.mem_cons_of_mem a hi)))

def searchSchedule (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) :=
  if k + 1 < n then
    scanOps (goodExponent C B)
      (fun a => candidateOps n (k+2) (k+1) a (n.choose (k+1)) (n-k-1))
      (exponentList n k a₀)
  else 0

theorem schedule_bound (C : Sq ℚ n) (B : Fin k → Sq ℚ n) (a₀ : ℕ) :
    searchSchedule C B a₀ ≤ searchBudget n k a₀ := by
  refine le_trans ?_ (searchOps_le C B a₀)
  unfold searchSchedule searchOps
  rw [samples_card]
  split
  · apply scanOps_le
    intro a ha
    have := (mem_exponentList.mp ha).2
    unfold candidateOps entryOps
    gcongr
  · exact le_rfl

end FairPCA.Perturb

namespace FairPCA.Complexity
open Perturb

theorem searchBudget_poly (k : ℕ) :
    Poly (fun x => searchBudget x.n k (initial k x)) := by
  unfold searchBudget candidateOps entryOps detOps
  have hi := initial_poly k
  repeat' first | exact hi | exact Poly.n | apply Poly.const | apply Poly.add |
    apply Poly.mul | apply Poly.pow

theorem certificateBits_poly (k : ℕ) :
    Poly (fun x => certificateBits x.n k x.L (initial k x)) := by
  unfold certificateBits integerTestBits integerPencilBits integerFamilyBits
  dsimp only
  have hi := initial_poly k
  repeat' first | exact hi | exact Poly.n | exact Poly.L | apply Poly.const |
    apply Poly.add | apply Poly.mul | apply Poly.pow

/-- One exponent, independent of the instance, bounds both the scalar
arithmetic schedule and the binary length of every certificate value. -/
theorem Problem.exponent_cost_poly (k : ℕ) :
    ∃ j : ℕ, ∀ p : Problem k,
      searchSchedule p.C p.B (initial k p.size) ≤ p.size.total^j ∧
      ∀ a ∈ exponentList p.size.n k (initial k p.size),
        (certificateDet (rationalFamily p.C p.B) (k+1) a).natAbs.size ≤ p.size.total^j := by
  obtain ⟨j, hj⟩ := (searchBudget_poly k).add ((certificateBits_poly k).add (Poly.const 1))
  refine ⟨j, fun p => ?_⟩
  have h := hj p.size
  refine ⟨(schedule_bound _ _ _).trans ((Nat.le_add_right _ _).trans h), ?_⟩
  intro a ha
  have hc := certificateDet_bound p.C p.B p.hb.lin p.hb.data ha
  rw [Int.abs_eq_natAbs] at hc
  refine le_trans ?_ ((Nat.le_add_left _ _).trans h)
  apply Nat.size_le.mpr
  exact lt_of_le_of_lt (by exact_mod_cast hc) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end FairPCA.Complexity
