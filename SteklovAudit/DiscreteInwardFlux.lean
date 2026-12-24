import Mathlib
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete one-sided inward flux model (towards (9.1))

Extends the discrete multi-scale light-cone model with elementary signed-flux
arithmetic that only counts decreases in exterior mass.

All statements are pure real arithmetic or finite sums; no continuum operators
are defined. It does not prove the continuum finite-domain propagation theorem
(9.1), nor (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.DiscreteInwardFlux

open SteklovAudit.DiscreteMultiScalePropagation

/-- Exterior mass after k steps relative to a fixed radius R. -/
def exteriorMass (k : ℕ) (speed R : ℝ) : ℝ :=
  max 0 (discretePosition k speed - R)

/-- One-step inward flux (only the positive decrease). -/
def inwardFlux (k : ℕ) (speed R : ℝ) : ℝ :=
  max 0 (exteriorMass k speed R - exteriorMass (k + 1) speed R)

/-- Exterior mass is nonnegative. -/
theorem exteriorMass_nonneg (k : ℕ) (speed R : ℝ) :
    0 ≤ exteriorMass k speed R := by
  unfold exteriorMass; positivity

/-- Immediate support: the first inward flux is at most the excess of speed over R. -/
theorem immediate_inward_support
    (speed R : ℝ) (hs : 0 ≤ speed) :
    inwardFlux 0 speed R ≤ max 0 (speed - R) := by
  unfold inwardFlux exteriorMass discretePosition
  simp
  by_cases h : 0 ≤ speed - R
  · have h' : speed ≤ R ∨ R < speed := le_or_lt speed R
    -- Direct comparison of the two max expressions
    nlinarith [max_eq_left (sub_nonneg.mpr (by linarith : 0 ≤ speed - R)),
               max_eq_right (sub_nonneg.mpr (by linarith : 0 ≤ speed - R))]
  · simp [not_le.mp h]
    positivity

/-- The total flux over a single step equals the decrease when positive. -/
theorem single_step_flux_identity
    (k : ℕ) (speed R : ℝ) :
    exteriorMass k speed R = exteriorMass (k + 1) speed R + inwardFlux k speed R
      - max 0 (exteriorMass (k + 1) speed R - exteriorMass k speed R) := by
  unfold inwardFlux
  by_cases h : exteriorMass k speed R ≥ exteriorMass (k + 1) speed R
  · have hdec : 0 ≤ exteriorMass k speed R - exteriorMass (k + 1) speed R := sub_nonneg.mpr h
    simp [max_eq_left hdec, max_eq_right (by linarith)]
    ring
  · have hinc : exteriorMass (k + 1) speed R > exteriorMass k speed R := lt_of_not_ge h
    simp [max_eq_right (sub_nonneg.mpr hinc.le), max_eq_left (by linarith)]
    ring

/-- Multi-scale geometric budget still majorizes the unresolved displacement
independently of the flux accounting. -/
theorem flux_compatible_with_budget
    (n : ℕ) (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∑ k ∈ Finset.range n, scaleError k C r ≤ C / (1 - r) :=
  finite_steps_error_bounded C r hr hr1 hC n

end SteklovAudit.DiscreteInwardFlux
