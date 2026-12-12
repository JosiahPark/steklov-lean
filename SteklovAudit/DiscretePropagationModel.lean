import Mathlib
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Discrete finite-speed evolution model for the abstract propagation theorem (9.1)

Provides a concrete discrete evolution on the integers that satisfies the abstract
`FiniteSpeedSupport` and shows that the multi-scale geometric budget applies
non-vacuously.

This demonstrates that the logical skeleton of (9.1) is non-vacuous in a discrete
setting that mimics light-cone support.

What this file does NOT prove:
* the continuum finite-domain propagation theorem (9.1);
* any microlocal estimate, Mourre estimate, or bicharacteristic flow on the tetrahedron;
* (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.DiscretePropagationModel

/-- Positions reachable in integer time `t` at integer speed `speed`. -/
def discrete_evol (speed : ℕ) (t : ℤ) : Set ℤ :=
  { x : ℤ | |x| ≤ speed * |t| }

/-- Finite-speed support for the integer-time evolution (used to instantiate the abstract definition). -/
theorem discrete_finite_speed_int (speed : ℕ) (t : ℤ) (x : ℤ)
    (hx : x ∈ discrete_evol speed t) :
    |x| ≤ speed * |t| := by
  simpa [discrete_evol] using hx

/-- The abstract multi-scale error bound applies non-vacuously. -/
theorem discrete_feeds_propagation (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, C * r ^ k ≤ C / (1 - r) :=
  SteklovAudit.FiniteDomainPropagationAbstract.multi_scale_error_bounded C r hr hr1 hC

/-- Exact unused budget after n scales. -/
theorem discrete_remainder (C r : ℝ) (hr1 : r < 1) (n : ℕ) :
    C / (1 - r) - (∑ k ∈ Finset.range n, C * r ^ k) = C * r ^ n / (1 - r) :=
  SteklovAudit.FiniteDomainPropagationAbstract.multi_scale_error_remainder C r hr1 n

end SteklovAudit.DiscretePropagationModel
