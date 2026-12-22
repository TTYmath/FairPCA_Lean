import FairPCA.ProjectionComplete
import FairPCA.SignGlobalTape
import FairPCA.RecLoop

/-! # Suffixes of a sign family

The loop grows the list of active tests from right to left. At stage j,
only the realized sign patterns of the final j tests are kept. Their
binary length is bounded uniformly in j by the sign pattern count.
-/

noncomputable section
namespace FairPCA.Machine.Uniform.RecSigns
open SignQueries Sample Projection Tape

variable {r m d j : ℕ}

def offset (h : j ≤ m) (i : Fin j) : Fin m := ⟨m-j+i.val,by omega⟩

def tailBlock (B : Family r m) (j : ℕ) (h : j ≤ m) : Family r j :=
  ⟨List.ofFn (fun i => atomAt B (offset h i)),by simp⟩

theorem tail_atom (B : Family r m) (h : j ≤ m) (i : Fin j) :
    atomAt (tailBlock B j h) i = atomAt B (offset h i) := by
  simp only [tailBlock,atomAt,List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]

theorem tail_degree {B : Family r m} (hd : B.Bounded d) (h : j ≤ m) :
    (tailBlock B j h).Bounded d := by
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact hd _ (List.get_mem _ _)

private theorem family_ext {B C : Family r m} (h : ∀ i, atomAt B i = atomAt C i) : B = C := by
  have he : B.atoms = C.atoms := by
    apply List.ext_getElem (B.count.trans C.count.symm)
    intro i hi _
    simpa [atomAt] using h ⟨i,hi.trans_eq B.count⟩
  cases B; cases C; congr

theorem tail_full (B : Family r m) : tailBlock B m le_rfl = B := by
  apply family_ext
  intro i
  rw [tail_atom]
  congr
  exact Fin.ext (by simp [offset])

theorem tail_step (B : Family r m) (h : j < m) :
    shorter (tailBlock B (j+1) h) = tailBlock B j h.le := by
  apply family_ext
  intro i
  have e : atomAt (shorter (tailBlock B (j+1) h)) i = atomAt (tailBlock B (j+1) h) i.succ := by
    simp only [shorter,atomAt,List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]
  rw [e,tail_atom,tail_atom]
  congr 1
  exact Fin.ext (by simp only [offset,Fin.val_succ]; omega)

def stateAt (B : Family r m) (j : ℕ) (w : W) : Prop :=
  ∀ h : j ≤ m, ∃ L : List (Pattern j), w = Signs.db L ∧ Exact (tailBlock B j h) L ∧ L.Nodup

theorem state_initial (B : Family r m) : stateAt B 0 (Signs.db [blank]) :=
  fun _ => ⟨[blank],rfl,fun _ => ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,
    fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩,by simp⟩

def stateCap (r m d : ℕ) := Signs.cap m (Critical.cap r m d)

theorem state_bound {B : Family r m} (hd : B.Bounded d) (h : j ≤ m)
    {w : W} (hw : stateAt B j w) : w.length ≤ stateCap r m d := by
  obtain ⟨L,rfl,he,hl⟩ := hw h
  refine Signs.db_bound h ((he.length (tail_degree hd h) hl).trans ?_)
  unfold Critical.cap
  gcongr

theorem state_poly {α : Type} {c : Ctx α} {m d : α → ℕ}
    (hm : N c m) (hd : N c d) (r : ℕ) :
    Uniform.Poly c (fun a => stateCap r (m a) (d a)) := by
  have h₂ := Uniform.Poly.const c 2
  exact Signs.cap_poly hm.poly
    (((h₂.mul (((hm.poly.mul h₂).mul hd.poly).add
      (Uniform.Poly.const c (r*2)))).add (Uniform.Poly.const c 1)).pow r)

end FairPCA.Machine.Uniform.RecSigns
