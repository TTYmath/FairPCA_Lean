import FairPCA.SignBasis

/-!
# Adaptive sign determination

A query node sees only the rational replies at its listed exponent vectors.
The budget bounds the total number of replies along every path, even if the
replies are inconsistent. Choosing rational row bases is mathematical here.
The budget counts oracle calls and makes no assertion about bit time.
-/
noncomputable section
namespace FairPCA.SignQueries
universe u v

inductive Strategy (Q : Type) (Y : Type u) : ℕ → Type (max 1 u) where
  | done (y : Y) : Strategy Q Y 0
  | ask {n t : ℕ} (I : Type) [finite : Fintype I] (cost : Fintype.card I + t ≤ n)
      (queries : I → Q) (next : (I → ℚ) → Strategy Q Y t) : Strategy Q Y n

namespace Strategy
variable {Q R : Type} {Y : Type u} {Z : Type v} {n t : ℕ}

def run {n : ℕ} (p : Strategy Q Y n) (oracle : Q → ℚ) : Y :=
  match p with
  | .done y => y
  | @Strategy.ask _ _ _ _ _ _ _ queries next => (next (fun i => oracle (queries i))).run oracle

def map {n : ℕ} (p : Strategy Q Y n) (f : Y → Z) : Strategy Q Z n :=
  match p with
  | .done y => .done (f y)
  | @Strategy.ask _ _ _ _ I inst h queries next => .ask (finite := inst) I h queries (fun q => (next q).map f)

theorem run_map (p : Strategy Q Y n) (f : Y → Z) (oracle : Q → ℚ) :
    (p.map f).run oracle = f (p.run oracle) := by
  induction p with
  | done => rfl
  | ask I h queries next ih => exact ih (fun i => oracle (queries i))

/-- Lift the existing queries into a new space and then choose the next
strategy using only the result of the first one. -/
def extend {n : ℕ} (p : Strategy Q Y n) (lift : Q → R) (f : Y → Strategy R Z t) :
    Strategy R Z (t+n) :=
  match p with
  | .done y => f y
  | @Strategy.ask _ _ _ l I inst h queries next => .ask (finite := inst) I (t := t + l) (by omega)
      (fun i => lift (queries i)) (fun q => (next q).extend lift f)

theorem run_extend (p : Strategy Q Y n) (lift : Q → R) (f : Y → Strategy R Z t)
    (oracle : R → ℚ) :
    (p.extend lift f).run oracle = (f (p.run (fun q => oracle (lift q)))).run oracle := by
  induction p with
  | done => rfl
  | ask I h queries next ih => exact ih (fun i => oracle (lift (queries i)))

theorem run_cast {n' : ℕ} (p : Strategy Q Y n) (e : n = n') (oracle : Q → ℚ) :
    (e ▸ p : Strategy Q Y n').run oracle = p.run oracle := by subst n'; rfl

end Strategy

variable {m D : ℕ} {α : Type}

def blank : Pattern 0 := Fin.elim0

theorem base_separates : Separates {blank} (fun _ : Unit => blank) := by
  intro t ht
  refine ⟨fun _ => 1, ?_⟩
  intro x hx
  simp only [Finset.mem_singleton] at ht hx
  simp [ht,hx,row]

def budget (D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => 3*D + budget D i

theorem budget_eq (D m : ℕ) : budget D m = 1 + 3*D*m := by
  induction m with
  | zero => simp [budget]
  | succ m ih => rw [budget, ih, Nat.mul_succ]; omega

def first (D : ℕ) : Strategy (Pattern 0) (State 0 D) 1 :=
  .ask (t := 0) Unit (by simp) (fun _ => blank)
    (fun q => .done (base_separates.update D q))

def step (p : State m D) : Strategy (Pattern (m+1)) (State (m+1) D) (3*D) :=
  .ask (t := 0) (Fin 3 × p.index)
    (by rw [Fintype.card_prod, Fintype.card_fin, Nat.add_zero]
        exact Nat.mul_le_mul_left _ (p.small.trans p.size))
    (liftRows p.rows) (fun q => .done (p.separates.lift.update D q))

def recover (D : ℕ) : (m : ℕ) → Strategy (Pattern m) (State m D) (budget D m)
  | 0 => first D
  | m+1 => (recover D m).extend (prepend 0) step

theorem recover_correct (X : Finset α) (σ : α → Pattern m) (hX : X.card ≤ D) :
    ((recover D m).run (moment X σ)).support = X.image σ := by
  induction m with
  | zero =>
    have hσ : ∀ x ∈ X, σ x ∈ ({blank} : Finset (Pattern 0)) :=
      fun x _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)
    exact base_separates.update_correct X σ hX hσ
  | succ m ih =>
    change (((recover D m).extend (prepend 0) step).run (moment X σ)).support = _
    rw [Strategy.run_extend]
    let p := (recover D m).run (fun e => moment X σ (prepend 0 e))
    have hp : p.support = X.image (fun x => drop (σ x)) := by
      unfold p
      simp only [moment_drop]
      exact ih _
    have hσ : ∀ x ∈ X, σ x ∈ candidates p.support := by
      intro x hx
      rw [mem_candidates, hp]
      exact Finset.mem_image_of_mem _ hx
    exact p.separates.lift.update_correct X σ hX hσ

/-- Recover all signs occurring at the sample. Exponents never exceed two. -/
def determine (m D : ℕ) : Strategy (Pattern m) (Finset (Pattern m)) (1 + 3*D*m) :=
  budget_eq D m ▸ ((recover D m).map State.support)

theorem determine_correct (X : Finset α) (σ : α → Pattern m) (hX : X.card ≤ D) :
    (determine m D).run (moment X σ) = X.image σ := by
  rw [determine, Strategy.run_cast, Strategy.run_map, recover_correct X σ hX]

/-- A single final Boolean is enough for any specified joint sign predicate. -/
def test (D : ℕ) (accept : Pattern m → Bool) : Strategy (Pattern m) Bool (1 + 3*D*m) :=
  (determine m D).map (fun s => decide (∃ x ∈ s, accept x = true))

theorem test_correct (X : Finset α) (σ : α → Pattern m) (hX : X.card ≤ D)
    (accept : Pattern m → Bool) :
    (test D accept).run (moment X σ) = true ↔ ∃ x ∈ X, accept (σ x) = true := by
  simp only [test, Strategy.run_map, determine_correct X σ hX, decide_eq_true_eq]
  simp

end FairPCA.SignQueries
