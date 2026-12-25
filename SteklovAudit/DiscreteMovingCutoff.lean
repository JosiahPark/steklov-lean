import Mathlib
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete moving-cutoff inward flux (towards (9.1))

This module adds a discrete moving-cutoff estimate to the multi-scale light-cone
model. A cutoff radius that expands at a controlled speed captures a quantitative
inward mass transfer; the unresolved geometric error remains bounded independently
of the number of steps.

The construction is purely discrete (lattice positions, unit-speed steps).
No continuum microlocal tools, Mourre estimates, or Dirichlet-to-Neumann
operators are used. It does not prove Theorem 9.1 or any of the continuum gaps.
-/

namespace SteklovAudit.DiscreteMovingCutoff

open Finset

/-- Expanding cutoff radius after k steps. -/
def movingCutoff (k : ℕ) (r0 speed : ℝ) : ℝ := r0 + (k : ℝ) * speed

/-- Exterior mass proxy: 1 if the discrete position is outside the cutoff, else 0. -/
def exteriorMass (k : ℕ) (posCutoff : ℝ) : ℝ :=
  if DiscreteMultiScalePropagation.discretePosition k 1 > posCutoff then 1 else 0

/-- Inward transfer when the cutoff expands faster than the particle speed. -/
theorem moving_cutoff_captures
    (n : ℕ) (r0 : ℝ) (hr0 : 0 ≤ r0)
    (cutoffSpeed particleSpeed : ℝ)
    (hcs : particleSpeed < cutoffSpeed) :
    ∀ k ≤ n, DiscreteMultiScalePropagation.discretePosition k particleSpeed ≤
      movingCutoff k r0 cutoffSpeed := by
  intro k hk
  unfold DiscreteMultiScalePropagation.discretePosition movingCutoff
  have : (k : ℝ) * particleSpeed ≤ (k : ℝ) * cutoffSpeed := by
    apply mul_le_mul_of_nonneg_left
    · linarith
    · exact Nat.cast_nonneg _
  linarith [this, hr0]

/-- After the geometric error budget is subtracted, the particle remains inside
    an enlarged cutoff for all finite horizons. -/
theorem moving_cutoff_with_error
    (n : ℕ) (r0 C r : ℝ)
    (hr0 : 0 ≤ r0) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (cutoffSpeed particleSpeed : ℝ)
    (hcs : 0 ≤ particleSpeed) (hfast : particleSpeed + C / (1 - r) ≤ cutoffSpeed) :
    DiscreteMultiScalePropagation.discretePosition n particleSpeed +
      (∑ k ∈ range n, DiscreteMultiScalePropagation.scaleError k C r) ≤
      movingCutoff n r0 cutoffSpeed := by
  have hcone := DiscreteMultiScalePropagation.discrete_light_cone n particleSpeed hcs
  have herr := DiscreteMultiScalePropagation.finite_steps_error_bounded C r hr hr1 hC n
  unfold movingCutoff
  nlinarith [hcone, herr, hfast, hr0]

end SteklovAudit.DiscreteMovingCutoff
