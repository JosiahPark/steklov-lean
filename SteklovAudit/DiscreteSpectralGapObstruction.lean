import Mathlib
import SteklovAudit.DiscreteMovingCutoff
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete spectral-gap obstruction for near-resonance leakage (towards (9.1))

This module introduces a discrete model of a spectral-gap or mass-gap obstruction
that can prevent immediate capture by a moving cutoff, even when the cutoff
speed exceeds the nominal particle speed.

A "resonant" particle is allowed an occasional large jump of size proportional
to a fixed gap parameter Δ when a discrete phase condition is met. The total
number of such jumps over a finite horizon is controlled, but a single jump
can eject the particle from the moving cutoff if the cutoff margin is smaller
than Δ.

The estimates remain fully elementary (arithmetic and counting of jumps). No
continuum operators, Mourre estimates, or pseudodifferential calculus appear.
It does not prove the continuum finite-domain propagation theorem (9.1).
-/

namespace SteklovAudit.DiscreteSpectralGapObstruction

open Finset

/-- Number of resonant jumps up to step k, at most one every `period` steps. -/
def resonantJumps (k period : ℕ) : ℕ :=
  if period = 0 then 0 else k / period

/-- Position of a particle that travels at nominal speed but receives an
    additional outward jump of size Δ at each resonant step. -/
def resonantPosition (k : ℕ) (speed Δ : ℝ) (period : ℕ) : ℝ :=
  DiscreteMultiScalePropagation.discretePosition k speed +
    (resonantJumps k period : ℝ) * Δ

/-- Even with a faster cutoff, a single resonant jump of size larger than the
    speed margin ejects the particle from the moving cutoff. -/
theorem discrete_resonance_ejection
    (k period : ℕ) (r0 speed cutoffSpeed Δ : ℝ)
    (hr0 : 0 ≤ r0) (hspeed : 0 ≤ speed)
    (hfast : speed < cutoffSpeed)
    (hgap : cutoffSpeed - speed < Δ)
    (hperiod : 0 < period)
    (hk : period ≤ k) :
    DiscreteMovingCutoff.movingCutoff k r0 cutoffSpeed <
      resonantPosition k speed Δ period := by
  unfold DiscreteMovingCutoff.movingCutoff resonantPosition
    DiscreteMultiScalePropagation.discretePosition
  have hJ : (1 : ℝ) ≤ (resonantJumps k period : ℝ) := by
    simp [resonantJumps, hperiod]
    exact Nat.one_le_div_iff_of_le hperiod hk |>.mpr
  have hpos : 0 ≤ speed * (k : ℝ) := mul_nonneg hspeed (Nat.cast_nonneg _)
  nlinarith [hJ, hgap, hpos]

/-- If the gap Δ is smaller than the speed margin and the number of jumps is
    controlled, the resonant particle remains captured for all finite horizons. -/
theorem discrete_resonance_captured_when_gap_small
    (n period : ℕ) (r0 speed cutoffSpeed Δ : ℝ)
    (hr0 : 0 ≤ r0) (hspeed : 0 ≤ speed)
    (hfast : speed + Δ ≤ cutoffSpeed)
    (hperiod : 0 < period) :
    ∀ k ≤ n,
      resonantPosition k speed Δ period ≤
        DiscreteMovingCutoff.movingCutoff k r0 cutoffSpeed := by
  intro k hk
  unfold DiscreteMovingCutoff.movingCutoff resonantPosition
    DiscreteMultiScalePropagation.discretePosition
  -- At most one jump per period implies at most k jumps, but we use a crude bound
  have hJle : (resonantJumps k period : ℝ) ≤ (k : ℝ) := by
    simp [resonantJumps]
    exact Nat.cast_le.mpr (Nat.div_le_self k period)
  have hcontrib : (resonantJumps k period : ℝ) * Δ ≤ (k : ℝ) * Δ := by
    exact mul_le_mul_of_nonneg_right hJle (by linarith)
  nlinarith [hr0, hspeed, hfast, hcontrib]

end SteklovAudit.DiscreteSpectralGapObstruction
