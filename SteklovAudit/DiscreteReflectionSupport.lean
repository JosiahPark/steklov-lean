import Mathlib
import SteklovAudit.DiscreteMovingCutoff
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete immediate reflection/transmission support (towards (9.1))

This module combines the discrete multi-scale light-cone and the moving-cutoff
estimate to produce a finite-horizon discrete analogue of immediate reflection
or transmission support for an incident "face wave".

A particle that starts on the boundary and is reflected or transmitted at a
controlled speed remains captured by an expanding cutoff after any finite
number of steps, once the cutoff speed dominates the particle speed plus the
uniform geometric error budget.

The argument uses only elementary comparisons of arithmetic progressions and
geometric series. No continuum operators, Mourre estimates, or pseudodifferential
calculus appear. It does not prove the continuum finite-domain propagation
theorem (9.1).
-/

namespace SteklovAudit.DiscreteReflectionSupport

open Finset

/-- Discrete reflection: the particle reverses its radial velocity upon hitting
    the boundary at step 0. For simplicity we model the post-reflection radial
    speed as a fixed positive number. -/
def reflectedSpeed (incidentSpeed : ℝ) : ℝ := incidentSpeed

/-- Transmission into the interior: the particle continues with a possibly
    reduced speed. -/
def transmittedSpeed (incidentSpeed : ℝ) (transmissionCoeff : ℝ) : ℝ :=
  incidentSpeed * transmissionCoeff

/-- Immediate support: after reflection or transmission the discrete position
    stays inside the moving cutoff for every finite horizon, provided the
    cutoff expands strictly faster than the post-interaction speed. -/
theorem discrete_immediate_support_reflection
    (n : ℕ) (r0 : ℝ) (hr0 : 0 ≤ r0)
    (incidentSpeed cutoffSpeed : ℝ)
    (hpos : 0 ≤ incidentSpeed)
    (hfast : incidentSpeed < cutoffSpeed) :
    ∀ k ≤ n,
      DiscreteMultiScalePropagation.discretePosition k (reflectedSpeed incidentSpeed) ≤
        DiscreteMovingCutoff.movingCutoff k r0 cutoffSpeed := by
  intro k hk
  unfold reflectedSpeed
  exact DiscreteMovingCutoff.moving_cutoff_captures n r0 hr0 cutoffSpeed incidentSpeed hfast k hk

/-- The same statement for transmission, with a transmission coefficient in [0,1]. -/
theorem discrete_immediate_support_transmission
    (n : ℕ) (r0 : ℝ) (hr0 : 0 ≤ r0)
    (incidentSpeed cutoffSpeed transmissionCoeff : ℝ)
    (hpos : 0 ≤ incidentSpeed)
    (htc : 0 ≤ transmissionCoeff) (htc1 : transmissionCoeff ≤ 1)
    (hfast : incidentSpeed * transmissionCoeff < cutoffSpeed) :
    ∀ k ≤ n,
      DiscreteMultiScalePropagation.discretePosition k
          (transmittedSpeed incidentSpeed transmissionCoeff) ≤
        DiscreteMovingCutoff.movingCutoff k r0 cutoffSpeed := by
  intro k hk
  unfold transmittedSpeed
  exact DiscreteMovingCutoff.moving_cutoff_captures n r0 hr0 cutoffSpeed
    (incidentSpeed * transmissionCoeff) hfast k hk

/-- With the multi-scale geometric error budget, the support still holds
    after enlarging the cutoff speed by the total unresolved error. -/
theorem discrete_support_with_error_budget
    (n : ℕ) (r0 C r : ℝ)
    (hr0 : 0 ≤ r0) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (incidentSpeed cutoffSpeed : ℝ)
    (hpos : 0 ≤ incidentSpeed)
    (hfast : incidentSpeed + C / (1 - r) ≤ cutoffSpeed) :
    DiscreteMultiScalePropagation.discretePosition n incidentSpeed +
      (∑ k ∈ range n, DiscreteMultiScalePropagation.scaleError k C r) ≤
      DiscreteMovingCutoff.movingCutoff n r0 cutoffSpeed := by
  exact DiscreteMovingCutoff.moving_cutoff_with_error n r0 C r hr0 hC hr hr1
    cutoffSpeed incidentSpeed hpos hfast

end SteklovAudit.DiscreteReflectionSupport
