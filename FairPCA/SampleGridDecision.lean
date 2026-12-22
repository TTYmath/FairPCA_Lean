import FairPCA.SampleGridDispatch
import FairPCA.SignTape

/-!
# Polynomial-time feasibility of every one-variable sign conjunction

One binary transducer covers dimensions zero and one, arbitrary numbers
of atoms, arbitrary unary degree bounds and arbitrary rational grid data
arising from the encoded polynomials. Its only input is the grid word.
-/
namespace FairPCA.Machine.Uniform.Grid
open Sample Systems SignQueries
open scoped Classical
variable {α : Type} {c : Ctx α} {m d : α → ℕ} {B : ∀ a, Block (Fin 1) (m a)}

theorem one_fast (hd : ∀ a, (B a).Bounded (d a))
    (h : Fast c (fun a => input (R := 1) le_rfl (d a) (B a))) :
    Fast c (fun a => [decide (B a).sat]) := by
  obtain ⟨hm,hn,_⟩ := inputParts h
  have hx : Poly c (fun a => (points (B a) 0).card) :=
    (((Poly.const c 2).mul (hm.poly.mul hn.poly)).add (Poly.const c 3)).mono
      (fun a => points_card (hd a) _)
  obtain ⟨hl,ht⟩ := Signs.compute_fast hm (fun a => points (B a) 0)
    (fun a => signs (B a) 0) (fun a => oracle (B a))
    (fun a => oracle_eq (B a)) hx (oracle_fast hd h)
  exact one_of_found h hl ht

theorem nonempty_solver_one : Nonempty (Solver 1) :=
  solver_of_one (fun hd h => one_fast hd h)

end FairPCA.Machine.Uniform.Grid
