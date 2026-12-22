import FairPCA.RapidIndex
import FairPCA.LiftRapid
import FairPCA.MarkedTime

/-! # One explicit elimination step

There is one block for every possible number of vanished polynomials
and degree of the remaining product. The first entry of each block
tests a coefficient of the marked product. The other entries are
characteristic coefficients for all query rows. Padding the rows to
a common length makes the indices independent of the selected branch.
The decoder uses just signs, never a point realizing them. -/
noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open Projection Projection.Marked SignQueries Sample
variable {r m d w : ℕ}

def ceiling (m d : ℕ) := 2*(m*d)+3
def spanBound (m d : ℕ) := 2*(m*d)+3*ceiling m d+1
def order (z : Branch m d) := 2*z.2.val+3

theorem order_le (z : Branch m d) : order z ≤ ceiling m d := by
  have := z.2.isLt
  unfold order ceiling
  omega

def pad (z : Branch m d) (i : Fin (order z+1)) : Fin (ceiling m d+1) :=
  i.castLE (Nat.add_le_add_right (order_le z) _)

abbrev TailIdx (m d w : ℕ) := Fin w × Fin (ceiling m d+1)
abbrev Index (m d w : ℕ) := Branch m d × Option (TailIdx m d w)

def entries (d : ℕ) (B : Family (r+1) m) (E : Fin w → Pattern m)
    (p : Index m d w) : Projection.Poly r :=
  p.2.elim (test B p.1) (fun j =>
    Lift.tests (sam B p.1) (qry B (E j.1)) (order p.1) (spanBound m d) j.2.val)

def readSignature (v : Index m d w → Fin 3) (z : Branch m d) (i : Fin w) : ℚ :=
  Lift.decode (order z) (fun j => v (z,some (i,pad z j)))

def answers (v : Index m d w → Fin 3) (i : Fin w) : ℚ :=
  ∑ z : Branch m d, if pick (fun y => v (y,none)) z then readSignature v z i else 0

theorem len_sam {B : Family (r+1) m} (hb : B.Bounded d) (z : Branch m d) :
    (sam B z).natDegree ≤ spanBound m d := by
  have h := sam_bound hb z
  unfold spanBound ceiling
  omega

theorem len_query {B : Family (r+1) m} (hb : B.Bounded d) (e : Pattern m) :
    (qry B e).natDegree ≤ spanBound m d :=
  (qry_degree hb e).trans (by unfold spanBound; omega)

theorem row_spec {B : Family (r+1) m} (hb : B.Bounded d) (E : Fin w → Pattern m)
    {x : Point r} {z : Branch m d} (hx : x ∈ branchSet B z) (i : Fin w) :
    readSignature (fun p => code (value (entries d B E p) x)) z i = signatures B x (E i) := by
  have hn : ((sam B z).map (ev x)).natDegree = order z := sam_degree B z hx
  have hne : (sam B z).map (ev x) ≠ 0 := by
    intro he
    rw [he,Polynomial.natDegree_zero] at hn
    unfold order at hn
    omega
  have hl : Cramer.bound ((sam B z).map (ev x)) ((qry B (E i)).map (ev x)) ≤ spanBound m d := by
    have hq := (Polynomial.natDegree_map_le (p := qry B (E i)) (f := ev x)).trans (qry_degree hb (E i))
    unfold Cramer.bound spanBound
    rw [hn]
    exact Nat.add_le_add_right (Nat.add_le_add hq (Nat.mul_le_mul_left 3 (order_le z))) 1
  exact (Lift.decode_spec (x := x) (f := sam B z) (q := qry B (E i)) hn hne hl).trans
    (Projection.Marked.signature B z (E i) hx)

theorem answers_spec {B : Family (r+1) m} (hb : B.Bounded d) (E : Fin w → Pattern m)
    (x : Point r) (i : Fin w) :
    answers (fun p => code (value (entries d B E p) x)) i = signatures B x (E i) := by
  obtain ⟨z,hz⟩ := branch_cover hb x
  rw [answers,Finset.sum_eq_single z]
  · exact (if_pos (pick_correct B hz)).trans (row_spec hb E hz i)
  · intro y _ hy
    exact if_neg (fun h => hy (branch_unique ((pick_iff hb x y).mp h) hz))
  · simp

def build {B : Family (r+1) m} (hb : B.Bounded d) (S : List (Pattern m)) : Data B S where
  width := (elems (Index m d (globalRows S).length)).length
  tests := indexed (entries d B (globalRows S).get)
  read v := answers (fun p => v ((slots (Index m d (globalRows S).length)).symm p))
  correct := by
    intro x i
    simp only [indexed_sign]
    exact answers_spec hb _ x i

end FairPCA.Machine.Uniform.RecSigns
