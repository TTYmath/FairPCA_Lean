import FairPCA.TapeExponentMin
import FairPCA.Resources

/-! # Perturbation and filter parameter preparation

The input is the original self-delimiting PCA header. The dyadic exponents
are computed in unary and the large scales themselves in binary rational
encoding. The rational ceiling logarithms use bounded comparisons.
-/

namespace FairPCA.Machine.Uniform
open Perturb
open Complexity (Problem)

variable {α : Type} {c : Ctx α} {k : ℕ} {p : α → Problem k}

theorem ReadHeader.weight (h : ReadHeader c p) :
    N c (fun a => Complexity.weight k (p a).size) := by
  unfold Complexity.weight Prices.full Prices.piece Prices.shift Prices.linear
  repeat' first | exact h.n | exact h.s | exact h.L | exact h.degree | apply N.fixed | apply N.add | apply N.mul | apply N.pow

theorem ReadHeader.multiplier (h : ReadHeader c p) :
    N c (fun a => Complexity.multiplier k (p a).size) := by
  unfold Complexity.multiplier multiplierExponent Complexity.penalty Complexity.modulus
    Prices.piece Complexity.measurement measurementExponent
  repeat' first | exact h.n | exact h.s | exact h.L | exact h.degree | exact h.t | apply N.fixed | apply N.add | apply N.mul | apply N.pow

theorem ReadHeader.spectrum (h : ReadHeader c p) :
    N c (fun a => Complexity.spectrum k (p a).size) := by
  have hw := h.multiplier
  unfold Complexity.spectrum pencilSpectralExponent pencilEntryExponent
  dsimp only
  repeat' first | exact hw | exact h.n | exact h.L | apply N.fixed | apply N.add | apply N.mul

theorem ReadHeader.width (h : ReadHeader c p) : N c (fun a => (p a).width) := by
  have hn := h.n
  have ha := h.initial.add (hn.mul (hn.pow (k+1)))
  have he := h.spectrum
  change N c (fun a => gapExponent (p a).size.n (Complexity.spectrum k (p a).size)
    (minorBits (p a).size.n k (p a).size.L (Complexity.initial k (p a).size)))
  unfold gapExponent minorBits massBits testBits pencilBits
  dsimp only
  repeat' first | exact ha | exact he | exact hn | exact h.L | apply N.fixed | apply N.add | apply N.mul | apply N.pow

theorem ReadHeader.scale (h : ReadHeader c p) : Q c (fun a => ((p a).scale : ℚ)) := by
  simp only [Problem.scale, Nat.cast_pow, Nat.cast_ofNat]
  exact (Q.const c 2).powN h.multiplier

theorem ReadHeader.range (h : ReadHeader c p) : Q c (fun a => ((p a).range : ℚ)) := by
  simp only [Problem.range, Perturb.spectralRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact (Q.const c 4).mul ((Q.const c 2).powN h.spectrum)

theorem ReadHeader.cutoff (h : ReadHeader c p) : Q c (fun a => cutoffRat k (p a).width) :=
  ((Q.const c (1/2)).powN h.width).div (Q.const c _)

theorem ReadHeader.toleranceQ (h : ReadHeader c p) : Q c (fun a => (p a).toleranceQ) := by
  have hf := (N.fixed c 1).add (((N.fixed c 2).mul h.n).mul (h.d.succ.pow 2))
  exact (((Q.const c 1).div ((Q.const c 2).powN h.t)).div
    (((Q.const c 32).mul h.n.rat).mul h.radius)).div hf.rat

theorem ReadHeader.scaleIndex (h : ReadHeader c p) : N c (fun a => (p a).scaleIndex) := by
  have hb : N c (fun a => Complexity.scales k (p a).size) :=
    (((h.spectrum.add h.width).add (N.fixed c 4)).add (N.fixed c (k+2)))
  have hr := (Q.const c 4).mul ((Q.const c 2).powN h.spectrum)
  exact (hr.div h.cutoff).filterLog hb fun a => (p a).filter_bounds.1

theorem ReadHeader.accuracyIndex (h : ReadHeader c p) :
    N c (fun a => (p a).accuracyIndex) := by
  have hr := ((N.fixed c 4).mul h.weight).succ
  have hb : N c (fun a => Complexity.accuracy k (p a).size) := by
    unfold Complexity.accuracy accuracyCap Complexity.radius
    repeat' first | exact hr | exact h.n | exact h.d | exact h.t | apply N.fixed | apply N.add
  exact ((Q.const c 1).div h.toleranceQ).filterLog hb fun a => (p a).filter_bounds.2.1

end FairPCA.Machine.Uniform
