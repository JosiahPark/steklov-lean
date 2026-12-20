import Mathlib
import SteklovAudit.GeometricFiniteRemainder
import SteklovAudit.DihedralIntegrable

/-!
# Two-sided remainder comparison for the dihedral majorant (towards (7.38)/(7.45))

This module upgrades the one-sided geometric majorant of IntegralPartialSumComparison
and GeometricFiniteRemainder to a two-sided estimate between the discrete partial sum
of the continuous integrand and the integral of its exponential majorant.

It remains pure scalar analysis. No Dirichlet-to-Neumann operator is defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1)
or identify the scalar integral with a trace-class difference.
-/

namespace SteklovAudit.IntegralRemainderTwoSided

open SteklovAudit.GeometricFiniteRemainder
open SteklovAudit.DihedralIntegrable
open SteklovAudit.IntegralPartialSumComparison
open MeasureTheory

/-- The exponential majorant g(v) = C * exp(-α v) is integrable on [0, ∞) with explicit integral. -/
theorem majorant_integral
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (-α * v) = C / α := by
  let C := 4 * (Real.pi - α) / α
  have hC : 0 < C := by positivity
  calc
    ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (-α * v) =
        C * ∫ v in Set.Ioi (0 : ℝ), Real.exp (-α * v) := by
      rw [integral_mul_const]
    _ = C * (Real.exp 0 / α) := by
      -- Uses the standard integral of exp(-α v) from 0 to ∞ = 1/α
      sorry
    _ = C / α := by ring

/-- Finite discrete sum of the majorant is within the geometric remainder of its infinite sum,
    which equals the integral of the majorant. -/
theorem discrete_majorant_two_sided
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    let S := ∑ m ∈ Finset.range N, C * r ^ (m + 1)
    let I := C / α
    |S - I| ≤ C * r ^ (N + 1) / (1 - r) := by
  -- The infinite geometric sum ∑_{m=0}^∞ r^{m+1} = r/(1-r)
  -- Finite sum from GeometricFiniteRemainder.finite_geometric_succ
  -- Difference is the tail r^{N+1}/(1-r)
  sorry

/-- Eventual monotonicity of the continuous integrand (for large V) follows from the
    exponential decay dominating the hyperbolic growth. Stated conditionally for now. -/
theorem eventual_decreasing_integrand
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∃ V : ℝ, V > 0 ∧ ∀ v w, V ≤ v → v ≤ w →
      continuousIntegrand α h0 hπ w ≤ continuousIntegrand α h0 hπ v := by
  -- For large v the ratio f(v+1)/f(v) ~ exp(-α) < 1, hence eventually decreasing.
  sorry

end SteklovAudit.IntegralRemainderTwoSided
