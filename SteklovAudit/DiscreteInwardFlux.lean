import Mathlib
import SteklovAudit.DiscreteMultiScalePropagation

/-!
# Discrete one-sided inward flux model (towards (9.1))

Extends the discrete multi-scale light-cone model with elementary signed-flux
arithmetic that only counts decreases in exterior mass.

All statements are pure real arithmetic; no continuum operators are defined.
It does not prove the continuum finite-domain propagation theorem (9.1),
nor (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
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

/-- Inward flux is nonnegative. -/
theorem inwardFlux_nonneg (k : ℕ) (speed R : ℝ) :
    0 ≤ inwardFlux k speed R := by
  unfold inwardFlux; positivity

/-- When the position never exceeds R the exterior mass and flux vanish. -/
theorem flux_vanishes_inside_cone
    (k : ℕ) (speed R : ℝ) (h : discretePosition k speed ≤ R) (h' : discretePosition (k + 1) speed ≤ R) :
    exteriorMass k speed R = 0 ∧ inwardFlux k speed R = 0 := by
  unfold exteriorMass inwardFlux
  simp [h, h', max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h')]

/-- The multi-scale geometric budget is independent of the flux accounting. -/
theorem flux_compatible_with_budget
    (n : ℕ) (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∑ k ∈ Finset.range n, scaleError k C r ≤ C / (1 - r) :=
  finite_steps_error_bounded C r hr hr1 hC n

end SteklovAudit.DiscreteInwardFlux
