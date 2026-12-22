import FairPCA.TapeProjectScan

/-!
# Both bounded loops in local volume search

A state consists of the rational embedding of the integer input, the two
dimensions, and the result of the most recent search. The failed state
persists in the growing phase. A stationary pivot repeats its current key
through the unused improvement rounds.
-/

namespace FairPCA.Machine.Uniform.Pivots
open Tape
local notation "Choice" => VolumeSearch.Key

def state {n d : ℕ} (T : Sq ℤ n) (p : Option (Choice n d)) : W :=
  pair (mat (T.map (Int.castRingHom ℚ)))
    (pair (Binary.unary n) (pair (Binary.unary d) (result p)))

def limit (N n d : ℕ) :=
  2*N+1+(2*(n+1)+1+(2*(d+1)+1+keyBound n d))

theorem state_limit {n d : ℕ} (T : Sq ℤ n) (p : Option (Choice n d)) {l : ℕ} (hl : d ≤ l) :
    (state T p).length ≤ limit (mat (T.map (Int.castRingHom ℚ))).length n l := by
  have hk : keyBound n d ≤ keyBound n l := by
    unfold keyBound Dense.allowance
    gcongr
  have h := (result_bound p).trans hk
  simp only [state,pair_length,Binary.unary,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil,limit]
  omega

variable {α : Type} {c : Ctx α} {n d b : α → ℕ} {T : ∀ a, Sq ℤ (n a)}

theorem limit_poly (hT : Input c T) (hn : N c n) (hd : N c d) :
    Poly c (fun a => limit (mat ((T a).map (Int.castRingHom ℚ))).length (n a) (d a)) := by
  have h₁ := Poly.const c 1
  have h₂ := Poly.const c 2
  have h₃ := Poly.const c 3
  have hx := hn.poly.add h₁
  have hy := hd.poly.add h₁
  have hk := (h₃.mul (Dense.allowance_poly hy hx)).add h₂
  exact ((h₂.mul hT.length).add h₁).add (((h₂.mul hx).add h₁).add
    (((h₂.mul hy).add h₁).add hk))

def grow (F : VolumeSearch.Evaluator) {n d : ℕ} (T : Sq ℤ n) :
    Option (Choice n d) → Option (Choice n (d+1))
  | none => none
  | some p => (VolumeSearch.scan F T 0 (VolumeSearch.extensions p)).key

theorem seed_step (F : VolumeSearch.Evaluator) {n : ℕ} (T : Sq ℤ n) (d : ℕ) :
    (VolumeSearch.seed F T (d+1)).key = grow F T (VolumeSearch.seed F T d).key := by
  simp only [VolumeSearch.seed]
  cases (VolumeSearch.seed F T d).key <;> rfl

theorem grow_fast (F : VolumeSearch.Evaluator) {p : ∀ a, Option (Choice (n a) (d a))}
    (hT : Input c T) (hn : N c n) (hd : N c d) (hp : Found c p) :
    Found c (fun a => grow F (T a) (p a)) := by
  refine foundElim hp (fun a x => result (grow F (T a) x)) (Fast.const _ [false]) ?_
  intro β u r hr j hj
  exact hj.grow F (hT.pull hr) (hn.pull hr) (hd.pull hr)

theorem grow_state (F : VolumeSearch.Evaluator) {p : ∀ a, Option (Choice (n a) (d a))}
    (h : Fast c (fun a => state (T a) (p a))) :
    Fast c (fun a => state (T a) (grow F (T a) (p a))) := by
  unfold state at h ⊢
  have hn : N c n := h.second.first
  have hd : N c d := h.second.second.first
  exact h.first.pair (hn.pair (hd.succ.pair
    (grow_fast F (p := p) (T := T) h.first hn hd h.second.second.second)))

theorem seed_fast (F : VolumeSearch.Evaluator) (hT : Input c T) (hn : N c n) (hd : N c d) :
    Found c (fun a => (VolumeSearch.seed F (T a) (d a)).key) := by
  let f := fun a i => state (T a) (VolumeSearch.seed F (T a) i).key
  have h : Fast c (fun a => f a (d a)) := by
    refine Fast.iterate f hd ?_ ?_ (limit_poly hT hn hd) (fun a i hi => state_limit _ _ hi)
    · exact hT.pair (hn.pair ((N.fixed c 0).pair (Fast.const c (true :: pair [] []))))
    · simp only [f,seed_step]
      exact grow_state F (T := fun z : α × ℕ => T z.1)
        (p := fun z => (VolumeSearch.seed F (T z.1) z.2).key) (Fast.input _)
  unfold f state at h
  exact h.second.second.second

def advance (F : VolumeSearch.Evaluator) {n d : ℕ} (T : Sq ℤ n) :
    Option (Choice n d) → Option (Choice n d)
  | none => none
  | some p => (VolumeSearch.pivot F T p).key.or (some p)

theorem advance_none (F : VolumeSearch.Evaluator) {n d : ℕ} (T : Sq ℤ n) (b : ℕ) :
    (advance F T)^[b] (none : Option (Choice n d)) = none := by
  exact Function.iterate_fixed (by rfl) _

theorem advance_improve (F : VolumeSearch.Evaluator) {n d : ℕ} (T : Sq ℤ n) (b : ℕ)
    (p : Choice n d) :
    (advance F T)^[b] (some p) = (VolumeSearch.improve F T b p).key := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, VolumeSearch.improve]
    dsimp only
    cases he : (VolumeSearch.pivot F T p).key with
    | none =>
      have hf : advance F T (some p) = some p := by rw [advance,he]; rfl
      rw [hf]
      exact Function.iterate_fixed hf _
    | some q =>
      have hf : advance F T (some p) = some q := by rw [advance,he]; rfl
      rw [hf]
      exact ih _

theorem advance_fast (F : VolumeSearch.Evaluator) {p : ∀ a, Option (Choice (n a) (d a))}
    (hT : Input c T) (hn : N c n) (hd : N c d) (hp : Found c p) :
    Found c (fun a => advance F (T a) (p a)) := by
  refine foundElim hp (fun a x => result (advance F (T a) x)) (Fast.const _ [false]) ?_
  intro β u r hr j hj
  have hv := hj.pivot F (hT.pull hr) (hn.pull hr) (hd.pull hr)
  exact foundElim hv (fun a x => result (x.or (some (j a)))) hj.some
    (fun _ _ _ h => h.some)

theorem advance_state (F : VolumeSearch.Evaluator) {p : ∀ a, Option (Choice (n a) (d a))}
    (h : Fast c (fun a => state (T a) (p a))) :
    Fast c (fun a => state (T a) (advance F (T a) (p a))) := by
  unfold state at h ⊢
  have hn : N c n := h.second.first
  have hd : N c d := h.second.second.first
  exact h.first.pair (hn.pair (hd.pair
    (advance_fast F (p := p) (T := T) h.first hn hd h.second.second.second)))

theorem loop_fast (F : VolumeSearch.Evaluator) {p : ∀ a, Option (Choice (n a) (d a))}
    (hT : Input c T) (hn : N c n) (hd : N c d) (hb : N c b) (hp : Found c p) :
    Found c (fun a => (advance F (T a))^[b a] (p a)) := by
  let f := fun a i => state (T a) ((advance F (T a))^[i] (p a))
  have h : Fast c (fun a => f a (b a)) := by
    refine Fast.iterate f hb (hT.pair (hn.pair (hd.pair hp))) ?_
      (limit_poly hT hn hd) (fun a i _ => state_limit _ _ le_rfl)
    simp only [f, Function.iterate_succ_apply']
    exact advance_state F (T := fun z : α × ℕ => T z.1)
      (p := fun z => (advance F (T z.1))^[z.2] (p z.1)) (Fast.input _)
  unfold f state at h
  exact h.second.second.second

theorem run_eq (F : VolumeSearch.Evaluator) {n : ℕ} (T : Sq ℤ n) (d b : ℕ) :
    (VolumeSearch.run F T d b).key =
      (advance F T)^[VolumeSearch.rounds d b] (VolumeSearch.seed F T d).key := by
  simp only [VolumeSearch.run]
  cases (VolumeSearch.seed F T d).key with
  | none => exact (advance_none ..).symm
  | some p => exact (advance_improve ..).symm

theorem run_fast (F : VolumeSearch.Evaluator) (hT : Input c T) (hn : N c n)
    (hd : N c d) (hb : N c b) :
    Found c (fun a => (VolumeSearch.run F (T a) (d a) (b a)).key) := by
  simp only [run_eq]
  exact loop_fast F hT hn hd (((hd.add hb).mul hd).succ) (seed_fast F hT hn hd)

end FairPCA.Machine.Uniform.Pivots
