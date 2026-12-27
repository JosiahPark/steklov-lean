import Mathlib
import SteklovAudit.DiscreteMovingCutoff
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete immediate reflection/transmission support (towards (9.1))

This module combines the moving-cutoff estimate with a discrete reflection rule.
An incident particle that exits the cutoff is immediately reflected inward by
reversing one unit of speed; the expanding cutoff then keeps it captured for all
subsequent finite horizons.

The construction is purely discrete (lattice positions, unit-speed steps, geometric
error budget). No continuum microlocal tools, Mourre estimates, or Dirichlet-to-Neumann
operators are used. It does not prove Theorem 9.1 or any of the continuum gaps
(7.2), (7.29), (7.38)/(7.45).
-/

namespace SteklovAudit.DiscreteImmediateSupport

open Finset

/-- Position after a possible one-step reflection when outside the moving cutoff. -/
def reflectedPosition (k : ℕ) (r0 particleSpeed : ℝ) : ℝ :=
  let pos := DiscreteMultiScalePropagation.discretePosition k particleSpeed
  let cut := SteklovAudit.DiscreteMovingCutoff.movingCutoff k r0 particleSpeed
  if pos > cut then pos - 2 * particleSpeed else pos

/-- Under non-negative speeds the reflection rule never triggers when the cutoff
    expands at the same rate, so the particle stays inside. -/
theorem discrete_immediate_capture_equal_speed
    (n : ℕ) (r0 : ℝ) (hr0 : 0 ≤ r0)
    (speed : ℝ) (hs : 0 ≤ speed) :
    ∀ k ≤ n, reflectedPosition k r0 speed ≤
      SteklovAudit.DiscreteMovingCutoff.movingCutoff k r0 speed := by
  intro k hk
  unfold reflectedPosition
  simp only [DiscreteMultiScalePropagation.discretePosition,
             SteklovAudit.DiscreteMovingCutoff.movingCutoff]
  by_cases h : (k : ℝ) * speed > r0 + (k : ℝ) * speed
  · have : (k : ℝ) * speed ≤ r0 + (k : ℝ) * speed := by linarith [hr0]
    exact absurd h (not_lt.mpr this)
  · simp [h]
    linarith [hr0]

/-- With a geometric error budget the reflected particle remains inside an enlarged
    cutoff provided the cutoff speed dominates the particle speed plus the total error. -/
theorem discrete_immediate_capture_with_error
    (n : ℕ) (r0 C r : ℝ)
    (hr0 : 0 ≤ r0) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (particleSpeed cutoffSpeed : ℝ)
    (hs : 0 ≤ particleSpeed)
    (hfast : particleSpeed + C / (1 - r) ≤ cutoffSpeed) :
    reflectedPosition n r0 particleSpeed +
      (∑ k ∈ range n, DiscreteMultiScalePropagation.scaleError k C r) ≤
      SteklovAudit.DiscreteMovingCutoff.movingCutoff n r0 cutoffSpeed := by
  have hcap := discrete_immediate_capture_equal_speed n r0 hr0 particleSpeed hs
  have herr := DiscreteMultiScalePropagation.finite_steps_error_bounded C r hr hr1 hC n
  have hmove := SteklovAudit.DiscreteMovingCutoff.moving_cutoff_with_error n r0 C r
    hr0 hC hr hr1 cutoffSpeed particleSpeed hs hfast
  -- the reflected position is ≤ the unreflected one
  have hrefle : reflectedPosition n r0 particleSpeed ≤
      DiscreteMultiScalePropagation.discretePosition n particleSpeed := by
    unfold reflectedPosition
    by_cases h : DiscreteMultiScalePropagation.discretePosition n particleSpeed >
        SteklovAudit.DiscreteMovingCutoff.movingCutoff n r0 particleSpeed
    · simp [h]
      linarith
    · simp [h]
  nlinarith [hcap, herr, hmove, hrefle]

end SteklovAudit.DiscreteImmediateSupport
