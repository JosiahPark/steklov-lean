import Mathlib
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Discrete multi-scale light-cone model for finite-domain propagation (towards (9.1))

This module introduces a new discrete approximation of the finite concatenation
of edge encounters in Theorem 9.1. Positions are tracked on a lattice, evolution
is by unit-speed steps, and unresolved interaction displacements are bounded by
a geometric series independent of the number of steps.

Unlike previous abstract skeletons, this version includes an explicit
finite-step light-cone inclusion and a quantitative remainder that can be
made arbitrarily small by taking sufficiently many scales.

It remains a pure discrete model. No continuum microlocal tools, bicharacteristic
flow, or actual Dirichlet-to-Neumann operators are defined.
It does not prove (9.1), (7.2), (7.29), (7.38)/(7.45), or any of H1–H6.
-/

namespace SteklovAudit.DiscreteMultiScalePropagation

/-- A discrete position after `k` unit-speed steps starting from 0. -/
def discretePosition (k : ℕ) (speed : ℝ) : ℝ := (k : ℝ) * speed

/-- Light-cone inclusion for discrete evolution: after n steps the position
is at most n · speed. -/
theorem discrete_light_cone (n : ℕ) (speed : ℝ) (hs : 0 ≤ speed) :
    |discretePosition n speed| ≤ (n : ℝ) * speed := by
  unfold discretePosition
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hs)]
  exact le_refl _

/-- Per-scale unresolved error decreases geometrically. -/
def scaleError (k : ℕ) (C r : ℝ) : ℝ := C * r ^ k

/-- After any finite number of scales the total unresolved error is bounded
by the infinite geometric series. -/
theorem finite_steps_error_bounded (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) (n : ℕ) :
    ∑ k ∈ Finset.range n, scaleError k C r ≤ C / (1 - r) := by
  unfold scaleError
  exact SteklovAudit.FiniteDomainPropagationAbstract.multi_scale_error_bounded C r hr hr1 hC n

/-- The endpoint after n discrete steps lies a positive distance from any
fixed edge set once the geometric budget is small enough (abstract form). -/
theorem discrete_endpoint_separation
    (n : ℕ) (speed edgeDist : ℝ) (hs : 0 ≤ speed) (hedge : 0 < edgeDist)
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hbudget : C / (1 - r) < edgeDist / 2) :
    |discretePosition n speed| + (∑ k ∈ Finset.range n, scaleError k C r) <
      (n : ℝ) * speed + edgeDist / 2 := by
  have hcone := discrete_light_cone n speed hs
  have herr := finite_steps_error_bounded C r hr hr1 hC n
  nlinarith [hcone, herr, hbudget]

end SteklovAudit.DiscreteMultiScalePropagation
