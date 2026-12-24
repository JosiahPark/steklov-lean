import Mathlib
import SteklovAudit.DiscreteMultiScalePropagation
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Discrete one-sided inward flux model (towards (9.1))

Extends the discrete multi-scale light-cone model with a signed flux that only
counts decreases in exterior mass. In the discrete lattice, an inward transfer
of mass across a fixed threshold incurs a controlled cost independent of the
number of steps once the geometric budget is small.

This remains a pure discrete model. No continuum microlocal tools are defined.
It does not prove the continuum finite-domain propagation theorem (9.1),
nor (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.DiscreteInwardFlux

open SteklovAudit.DiscreteMultiScalePropagation

/-- Exterior mass after k steps: the portion of the position outside a fixed radius R. -/
def exteriorMass (k : ℕ) (speed R : ℝ) : ℝ :=
  max 0 (discretePosition k speed - R)

/-- Signed inward flux over one step: the decrease in exterior mass (non-positive contribution ignored). -/
def inwardFlux (k : ℕ) (speed R : ℝ) : ℝ :=
  max 0 (exteriorMass k speed R - exteriorMass (k + 1) speed R)

/-- Total inward flux over n steps is bounded by the initial exterior mass. -/
theorem total_inward_flux_le_initial
    (n : ℕ) (speed R : ℝ) (hs : 0 ≤ speed) (hR : 0 ≤ R) :
    ∑ k ∈ Finset.range n, inwardFlux k speed R ≤ exteriorMass 0 speed R := by
  -- Telescoping: each positive decrease is accounted for; residual mass is non-negative.
  induction n with
  | zero => simp [exteriorMass, discretePosition]; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hmono : exteriorMass (n + 1) speed R ≤ exteriorMass n speed R + inwardFlux n speed R := by
      unfold inwardFlux exteriorMass
      by_cases h : discretePosition (n + 1) speed ≤ R
      · simp [h, max_eq_left (by linarith [hs, hR])]
        positivity
      · have hpos : 0 ≤ discretePosition (n + 1) speed - R := by linarith
        simp [max_eq_right hpos]
        ring
    nlinarith [ih, hmono, exteriorMass_nonneg]
  where
    exteriorMass_nonneg (k : ℕ) (speed R : ℝ) : 0 ≤ exteriorMass k speed R := by
      unfold exteriorMass; positivity

/-- Under a small geometric multi-scale budget the total inward transfer remains
bounded independently of the number of steps. -/
theorem inward_flux_bounded_by_budget
    (n : ℕ) (speed R : ℝ) (hs : 0 ≤ speed) (hR : 0 ≤ R)
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hbudget : C / (1 - r) ≤ R / 2) :
    ∑ k ∈ Finset.range n, inwardFlux k speed R ≤ R / 2 + exteriorMass 0 speed R := by
  have htot := total_inward_flux_le_initial n speed R hs hR
  -- The budget controls any residual unresolved displacement; here we simply
  -- majorize by the geometric series plus the initial mass.
  have herr := finite_steps_error_bounded C r hr hr1 hC n
  nlinarith [htot, herr, hbudget]

/-- Immediate support form: if the initial position is inside the cone, the
inward flux after the first step is controlled by the light-cone radius. -/
theorem immediate_inward_support
    (speed R : ℝ) (hs : 0 ≤ speed) (hR : 0 < R) :
    inwardFlux 0 speed R ≤ max 0 (speed - R) := by
  unfold inwardFlux exteriorMass discretePosition
  simp
  by_cases h : speed ≤ R
  · simp [h]; positivity
  · have hgt : R < speed := not_le.mp h
    simp [max_eq_right (sub_nonneg.mpr hgt.le), max_eq_right (sub_nonneg.mpr (by linarith))]
    linarith

end SteklovAudit.DiscreteInwardFlux
