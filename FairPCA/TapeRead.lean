import FairPCA.Machine.DeterminantMachine
import FairPCA.Machine.ReadEntry
import FairPCA.Header

/-! Certified stream parsers for the actual PCA header. A suffix is
arbitrary, so each parser can be used inside another one. -/
namespace FairPCA.Machine.Uniform
open Tape
open FairPCA.Complexity.Problem
variable {α : Type} {c : Ctx α}

instance : Closure := closure
instance : NatOps := natOps
instance : Arithmetic := arithmetic
instance : Basic := basicOfArithmetic
instance : ReadOps := readOps

theorem Fast.bounded (F : α → ℕ → W) {n b : α → ℕ} (hn : N c n)
    (init : Fast c (fun a => F a 0))
    (step : Fast (Words.context (fun p : {p : α × ℕ // p.2 < n p.1} => F p.val.1 p.val.2))
      (fun p => F p.val.1 (p.val.2 + 1)))
    (hb : Poly c b) (length : ∀ a i, i ≤ n a → (F a i).length ≤ b a) :
    Fast c (fun a => F a (n a)) := by
  obtain ⟨M,k,hk⟩ := step
  have h₂ := Poly.const c 2
  have ht := (hb.add h₂).pow k
  have hl := hn.poly
  have hp := (((hl.mul ((h₂.mul ht).add h₂)).add
    (Poly.const c 1)).add (h₂.mul hl)).add (Poly.const c 3)
  refine (hn.pair init).thenRun (M := loopMachine M) hp fun a => ?_
  apply loop_runs (A := M) (F a) (n a) ((b a + 2)^k)
  intro i hi
  exact (hk ⟨(a,i),hi⟩).mono (Nat.pow_le_pow_left (Nat.add_le_add_right (length a i hi.le) 2) _)

theorem rational_eq : Header.rational = Binary.rational := by
  have h : Header.digits = Binary.digits := by
    funext i n
    induction i generalizing n <;> simp_all [Header.digits, Binary.digits]
  funext q
  simp only [Header.rational, Header.natural, Binary.rational, Binary.natural, h]
  rfl

def Skips {A : Type} (f : A → W) : Prop :=
  ∀ {β : Type} {d : Ctx β} {x : β → A} {t : β → W},
    Fast d (fun i => f (x i) ++ t i) → Fast d t

theorem skipRat : Skips Header.rational := by
  rw [rational_eq]
  intro β d x t h
  simp only [Binary.rational, List.cons_append,List.append_assoc] at h
  have g : Fast d (fun a => Binary.natural (x a).den ++ t a) :=
    Fast.apply ReadOps.skip h.tail fun a => ⟨_,rfl⟩
  exact Fast.apply ReadOps.skip g fun a => ⟨_,rfl⟩

theorem getRat {x : α → ℚ} {t : α → W}
    (h : Fast c (fun a => Header.rational (x a) ++ t a)) : Q c x := by
  rw [rational_eq] at h
  exact h.entry (n := fun _ => 0) (Fast.const _ _) fun a => (Layout.At.self _).after _

variable {A : Type} {f : A → W}

def marked (f : A → W) : List A → W
  | [] => [false]
  | a::l => true :: (f a ++ marked f l)

theorem marked_length (f : A → W) (l : List A) :
    l.length + 1 ≤ (marked f l).length := by
  induction l <;> simp only [marked,List.length_cons,List.length_append,List.length_nil] <;> omega

theorem marked_drop (f : A → W) (l : List A) (i : ℕ) :
    (marked f (l.drop i)).length ≤ (marked f l).length := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp
    | cons a l =>
      simp only [List.drop_succ_cons, marked,List.length_cons,List.length_append]
      have := ih l
      omega

def scan (f : A → W) (l : List A) (t : W) (i : ℕ) :=
  pair (Binary.unary (min i l.length)) (marked f (l.drop i) ++ t)

theorem scan_next (hf : Skips f) {l : α → List A} {t : α → W} {i : α → ℕ}
    (h : Fast c (fun a => scan f (l a) (t a) (i a))) :
    Fast c (fun a => scan f (l a) (t a) (i a+1)) := by
  let b (a : α) := decide (i a < (l a).length)
  let v (a : α) := marked f ((l a).drop (i a)) ++ t a
  have hv : Fast c (fun a => b a :: (v a).tail) := by
    refine h.second.congr fun a => ?_
    by_cases ha : i a < (l a).length
    · simp only [v,b]
      rw [List.drop_eq_getElem_cons ha]
      simp [ha,marked]
    · simp [v,b,ha,List.drop_eq_nil_of_le (le_of_not_gt ha),marked]
  have g : Fast c (fun a => if b a then scan f (l a) (t a) (i a+1)
      else scan f (l a) (t a) (i a)) := by
    apply hv.head.cases
    · have hr := Pull.restrict c (fun a => b a = true)
      have hl (a : {a // b a = true}) : i a.val < (l a.val).length :=
        of_decide_eq_true a.property
      have h₀ : N c (fun a => min (i a) (l a).length) := h.first
      have hh := (h₀.pull hr).succ
      have hs : Fast (c.restrict (fun a => b a = true))
          (fun a => marked f ((l a.val).drop (i a.val+1)) ++ t a.val) := by
        refine hf (x := fun a => (l a.val).get ⟨_, hl a⟩) ((hv.tail.pull hr).congr ?_)
        intro a
        simp only [v]
        rw [List.drop_eq_getElem_cons (hl a)]
        simp [marked]
      refine (hh.pair hs).congr fun a => ?_
      simp only [scan,min_eq_left (hl a).le,min_eq_left (show i a.val + 1 ≤ _ from hl a)]
    · exact h.pull (Pull.restrict _ _)
  refine g.congr fun a => ?_
  by_cases ha : i a < (l a).length
  · simp [b,ha]
  · have he := le_of_not_gt ha
    simp [b, ha, scan, min_eq_right he, min_eq_right (le_trans he (Nat.le_succ _)),
      List.drop_eq_nil_of_le he, List.drop_eq_nil_of_le (le_trans he (Nat.le_succ _))]

theorem readMarked (hf : Skips f) {l : α → List A} {t : α → W}
    (h : Fast c (fun a => marked f (l a) ++ t a)) {n : α → ℕ} (hn : N c n) :
    Fast c (fun a => scan f (l a) (t a) (n a)) := by
  refine Fast.iterate (fun a i => scan f (l a) (t a) i) hn ?_ ?_
    ((h.length.add (Poly.const c 2)).mul (Poly.const c 3)) ?_
  · simpa only [scan,zero_min,List.drop_zero] using (Fast.const c (Binary.unary 0)).pair h
  · exact scan_next hf (l := fun a : α × ℕ => l a.1) (t := fun a => t a.1)
      (i := Prod.snd) (Fast.input _)
  · intro a i _
    have := marked_length f (l a)
    have := marked_drop f (l a) i
    simp only [scan, pair_length, Binary.unary, List.length_append,
      List.length_replicate,List.length_cons,List.length_nil]
    omega

theorem splitMarked (hf : Skips f) {l : α → List A} {t : α → W}
    (h : Fast c (fun a => marked f (l a) ++ t a)) :
    N c (fun a => (l a).length) ∧ Fast c t := by
  have he : Fast c (fun a => pair (Binary.unary (l a).length) (false :: t a)) := by
    refine (readMarked hf h h.count).congr fun a => ?_
    have hl : (l a).length ≤ (marked f (l a) ++ t a).length := by
      rw [List.length_append]
      have := marked_length f (l a)
      omega
    simp only [scan, min_eq_right hl,List.drop_eq_nil_of_le hl,marked]
    rfl
  exact ⟨he.first,he.second.tail⟩

theorem splitUnary {n : α → ℕ} {t : α → W}
    (h : Fast c (fun a => Binary.unary (n a) ++ t a)) :
    N c n ∧ Fast c t := by
  let f (_ : Unit) : W := []
  have hf : Skips f := fun {_ _ _ _} h => h
  have he (m : ℕ) : marked f (List.replicate m ()) = Binary.unary m := by
    induction m <;> simp_all [marked,f,Binary.unary,List.replicate_succ]
  have hh := splitMarked hf (l := fun a => List.replicate (n a) ()) (t := t)
    (h.congr fun a => by rw [he])
  simpa using hh

theorem skipUnary : Skips Header.unary := by
  intro β d x t h
  exact (splitUnary (n := x) h).2

theorem Q.numSize {q : α → ℚ} (h : Q c q) : N c (fun a => (q a).num.natAbs.size) := by
  unfold Q Binary.rational Binary.natural at h
  simp only [List.append_assoc] at h
  exact (splitUnary h.tail).1

theorem N.size {n : α → ℕ} (h : N c n) : N c (fun a => (n a).size) := by
  simpa using h.rat.numSize

end FairPCA.Machine.Uniform

