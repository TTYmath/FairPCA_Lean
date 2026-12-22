import FairPCA.SystemHeight
import FairPCA.SystemCode

/-! # Binary size of the entire disjunction sent to a real solver

Each system records its own number of variables and number of atoms.
A terminating tag separates successive disjunctions. The representation
has unique parsing. These statements concern lengths and semantics. -/
noncomputable section
namespace FairPCA.Systems
open Complexity.Problem

structure Instance where
  r : ℕ
  m : ℕ
  tests : Block (Fin r) m

namespace Instance

def code (z : Instance) := Header.unary z.r ++ Header.unary z.m ++ z.tests.encode

theorem code_unique : Header.Delimited code := by
  rintro ⟨r,m,P⟩ ⟨r',m',Q⟩ s t h
  simp only [code,List.append_assoc] at h
  obtain ⟨rfl,h⟩ := Header.unary_unique h
  obtain ⟨rfl,h⟩ := Header.unary_unique h
  obtain ⟨rfl,rfl⟩ := Block.encode_unique h
  exact ⟨rfl,rfl⟩

def bits (r m B d L : ℕ) := r + 1 + (m + 1) + m * (3 + B * (1 + (4*L+3) + r*(d+1)))

theorem bound {r m R M B d L : ℕ} (u : Block (Fin r) m)
    (hr : r ≤ R) (hm : u.atoms.length ≤ M)
    (hd : u.Bounded d) (hs : ∀ a ∈ u.atoms, a.2.support.card ≤ B)
    (hc : ∀ a ∈ u.atoms, ∀ e, Perturb.RatBits L (a.2.coeff e)) :
    (code ⟨r,m,u⟩).length ≤ bits R M B d L := by
  rw [u.count] at hm
  have hu := u.encode_length hd hs hc
  simp only [code,List.length_append,Header.unary,List.length_replicate,
    List.length_cons,List.length_nil,zero_add,bits]
  refine (Nat.add_le_add (le_refl _) hu).trans ?_
  gcongr
end Instance

abbrev Batch := List Instance
namespace Batch

def word : Batch → List Bool
  | [] => [false]
  | z::zs => true :: (z.code ++ word zs)

theorem unique : Header.Delimited word := by
  intro x
  induction x with
  | nil =>
    rintro (_|⟨y,ys⟩) s t h
    · exact ⟨rfl,List.append_cancel_left h⟩
    · simp [word] at h
  | cons z zs ih =>
    rintro (_|⟨y,ys⟩) s t h
    · simp [word] at h
    simp only [word,List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
    obtain ⟨rfl,hrest⟩ := Instance.code_unique h
    obtain ⟨rfl,rfl⟩ := ih hrest
    exact ⟨rfl,rfl⟩

def feasible (b : Batch) : Prop := ∃ z ∈ b, z.tests.sat

def accepts (b : Batch) : Bool := by
  classical
  exact decide (feasible b)

theorem accepts_iff (b : Batch) : accepts b = true ↔ feasible b := by
  classical
  simp [accepts]

theorem length_le (b : Batch) {M : ℕ} (h : ∀ z ∈ b, z.code.length ≤ M) :
    (word b).length ≤ b.length*(M+1)+1 := by
  induction b with
  | nil => simp [word]
  | cons z zs ih =>
    have hz := h z (by simp)
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [word,List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

end Batch
end FairPCA.Systems

namespace FairPCA.Complexity
open Systems Small Bisection
def variableCap (k : ℕ) := (k+1)*(k+3)

def wordCap (k a : ℕ) (x : Size) :=
  systems k x * (Instance.bits (variableCap k) (scalarCap k x)
    ((degreeCap k x + 1)^variableCap k) (degreeCap k x) (x.total^a) + 1) + 1

theorem wordCap_poly (k a : ℕ) : Poly (wordCap k a) := by
  have h₁ := Poly.const 1
  have h₃ := Poly.const 3
  have hr := Poly.const (variableCap k)
  have hm := scalarCap_poly k
  have hd := (degreeCap_poly k).add h₁
  have hs := hd.pow (variableCap k)
  have hl := ((Poly.const 4).mul (Poly.total.pow a)).add h₃
  have hb := h₃.add (hs.mul ((h₁.add hl).add (hr.mul hd)))
  have hc := ((hr.add h₁).add (hm.add h₁)).add (hm.mul hb)
  exact ((systems_poly k).mul (hc.add h₁)).add h₁

namespace Problem
variable {k : ℕ} (p : Problem k)

def systemAt (q : Thresholds p.size.n) (I : SystemIndex p.size.n k) : Instance :=
  ⟨chartVars I,_,p.restrictions q I⟩

def batch (q : Thresholds p.size.n) : Batch :=
  (Finset.univ : Finset (SystemIndex p.size.n k)).toList.map (p.systemAt q)

theorem batch_vars (q : Thresholds p.size.n) : ∀ z ∈ p.batch q, z.r ≤ variableCap k := by
  intro z hz
  obtain ⟨I,_,rfl⟩ := List.mem_map.mp hz
  exact chartVars_le I

theorem batch_decides : p.Decision (fun q => Batch.accepts (p.batch q)) := by
  rw [decision_iff_systems]
  intro q
  simp [Batch.accepts_iff,Batch.feasible,batch,systemAt]

theorem batch_length (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q → (Batch.word (p.batch q)).length ≤ p.size.total^j := by
  obtain ⟨a,ha⟩ := coefficient_bits_poly k
  obtain ⟨j,hj⟩ := wordCap_poly k a
  refine ⟨j,fun p bs q h => ?_⟩
  have hb : (p.batch q).length ≤ systems k p.size := by
    rw [batch,List.length_map,Finset.length_toList,Finset.card_univ]
    exact systemIndex_card_le k le_rfl
  refine (Batch.length_le (p.batch q) (M := Instance.bits (variableCap k) (scalarCap k p.size)
    ((degreeCap k p.size + 1)^variableCap k) (degreeCap k p.size) (p.size.total^a)) ?_).trans
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hb) 1).trans (hj p.size))
  intro z hz
  obtain ⟨I,_,rfl⟩ := List.mem_map.mp hz
  have hd := p.restrictions_degree q I
  have hm : (p.restrictions q I).atoms.length ≤ scalarCap k p.size := by
    rw [p.restrictions_count]
    exact scalarCount_le (chartParams I 0) _
  exact Instance.bound _ (chartVars_le I) hm hd
    (fun r hr => chart_monomial_count I _ (hd r hr)) (ha p bs q h I)

theorem all_batches_poly (k : ℕ) :
    ∃ j : ℕ, ∀ (p : Problem k) (bs : List Bool) (q : Thresholds p.size.n),
      Plan.question p.tree bs = some q →
        p.branchCount * (Batch.word (p.batch q)).length ≤ p.size.total^j := by
  obtain ⟨a,ha⟩ := batch_length k
  obtain ⟨j,hj⟩ := (calls_poly k).mul (Poly.total.pow a)
  exact ⟨j,fun p bs q h => (Nat.mul_le_mul p.count_bound (ha p bs q h)).trans (hj p.size)⟩

end Problem
end FairPCA.Complexity
