import FairPCA.ArithmeticBits

/-! # Integer bit-cell charges for the recovery schedule

The scalar count provides slots for integer additions, subtractions,
products and exact divisions. A charge of one worst-case integer price
per slot conservatively includes unused slots. This model gives no
implementation of rational reduction, memory management or control flow.
-/

namespace FairPCA.BinaryCells

/-- An integer instruction with a proven magnitude width. -/
inductive Instruction (w : ℕ) where
  | plus (x y : ℤ) (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w)
  | minus (x y : ℤ) (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w)
  | times (x y : ℤ) (hx : x.natAbs.size ≤ w) (hy : y.natAbs.size ≤ w)
  | exactDiv (x : ℤ) (d : ℕ) (hx : x.natAbs.size ≤ w) (hd : d.size ≤ w)
      (hp : 0 < d) (he : (d:ℤ) ∣ x)

namespace Instruction
variable {w : ℕ}

def run : Instruction w → Run ℤ
  | plus x y .. => zadd w x y
  | minus x y .. => zsub w x y
  | times x y .. => zmul w x y
  | exactDiv x d .. => zdiv w x d

def expected : Instruction w → ℤ
  | plus x y .. => x+y
  | minus x y .. => x-y
  | times x y .. => x*y
  | exactDiv x d .. => x/d

theorem spec (i : Instruction w) : i.run.val = i.expected ∧ i.run.cost ≤ price w := by
  cases i with
  | plus x y hx hy =>
    obtain ⟨he,hc⟩ := zadd_spec hx hy
    exact ⟨he, hc.le.trans (by unfold price; omega)⟩
  | minus x y hx hy => exact zsub_spec hx hy
  | times x y hx hy => exact zmul_spec hx hy
  | exactDiv x d hx hd hp he => exact zdiv_spec hx hd hp (Int.ediv_mul_cancel he)

theorem trace_bound (l : List (Instruction w)) :
    l.map (fun i => i.run.val) = l.map expected ∧
      (l.map (fun i => i.run.cost)).sum ≤ l.length * price w := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      i.spec.1, ih.1, true_and]
    exact (Nat.add_le_add i.spec.2 ih.2).trans (Nat.add_comm _ _).le
end Instruction

open VolumeSearch

/-- Every actual determinant trace division meets the exact-division
precondition and returns precisely the next coefficient. -/
theorem division_round {m w r : ℕ} {A : Sq ℤ m} (h : RecurrenceBudget A w)
    (hr : r < m) :
    let p := A * (FL.compute A r).1
    (zdiv w p.trace (r+1)).val = (FL.compute A (r+1)).2 ∧
    (zdiv w p.trace (r+1)).cost ≤ price w := by
  obtain ⟨_,ht,hd,he⟩ := h.round r hr
  apply zdiv_spec _ hd (Nat.succ_pos _)
  · simpa only [Nat.cast_add, Nat.cast_one] using he
  · exact ht Finset.univ

end FairPCA.BinaryCells

namespace FairPCA.Complexity
open BinaryCells Fast VolumeSearch VolumeSearch.Arithmetic

theorem price_poly {f : Size → ℕ} (hf : Poly f) :
    Poly (fun x => price (f x)) :=
  ((((Poly.const 3).mul hf).mul hf).add ((Poly.const 8).mul hf)).add (Poly.const 10)

/-- Fixed k admits a uniform exponent for word width and a second
uniform exponent for integer bit-cell charges. Every list of valid
integer instructions fitting the schedule has the same bound. -/
theorem Problem.recovery_bit_charge_poly (k : ℕ) :
    ∃ i j : ℕ, ∀ p : Problem k,
      let w := p.size.total^i
      let b := entryBits p.size.n p.size.d p.code.radius p.size.t + 1
      ∀ (T : Sq ℤ p.size.n) (V : Matrix (Fin p.size.n) (Fin p.size.d) ℤ),
      let slots := searchOps T p.size.d b + (output V).ops
      (Height T b → Height V b → RecoveryOperands T V w) ∧
      slots * price w ≤ p.size.total^j ∧
      ∀ l : List (Instruction w), l.length ≤ slots →
        (l.map (fun a => a.run.cost)).sum ≤ p.size.total^j := by
  obtain ⟨i, hi⟩ := Problem.recovery_budget_poly k
  obtain ⟨j, hj⟩ := (Poly.total.pow i).mul (price_poly (Poly.total.pow i))
  refine ⟨i, j, fun p => ?_⟩
  intro w b T V slots
  obtain ⟨hc, hh⟩ := hi p T V
  have hb : slots * price w ≤ p.size.total^j :=
    (Nat.mul_le_mul_right _ hc).trans (hj p.size)
  exact ⟨hh, hb, fun l hl => (Instruction.trace_bound l).2.trans
    ((Nat.mul_le_mul_right _ hl).trans hb)⟩

end FairPCA.Complexity
