import Mathlib
import SteklovAudit.GeometricFiniteRemainder
import SteklovAudit.DihedralIntegrable
import SteklovAudit.DihedralBounds
import SteklovAudit.IntegralPartialSumComparison

/-!
# Corrected two-sided remainder comparison for the dihedral majorant (towards (7.38)/(7.45))

This module upgrades the one-sided geometric majorant of IntegralPartialSumComparison
and GeometricFiniteRemainder to a mathematically correct two-sided estimate between
the discrete partial sum of the exponential majorant and its infinite geometric sum.

The earlier comparison of the partial sum against the continuous integral of the majorant
was false: the infinite geometric sum equals C/(e^α-1), which is strictly smaller than C/α.

It remains pure scalar analysis. No Dirichlet-to-Neumann operator is defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1)
or identify the scalar integral with a trace-class difference.
-/

namespace SteklovAudit.IntegralRemainderTwoSided

open SteklovAudit.GeometricFiniteRemainder
open SteklovAudit.DihedralIntegrable
open SteklovAudit.DihedralBounds
open SteklovAudit.IntegralPartialSumComparison
open MeasureTheory

/-- The exponential majorant g(v) = C * exp(-α v) is integrable on (0, ∞) with explicit integral C/α. -/
theorem majorant_integral
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (-α * v) = C / α := by
  let C := 4 * (Real.pi - α) / α
  have hC : 0 < C := by positivity
  rw [MeasureTheory.integral_const_mul, ioi_integral_exp_neg_mul α h0]
  ring

/-- Finite discrete sum of the majorant differs from its infinite geometric sum by at most the next geometric remainder. -/
theorem discrete_majorant_partial_to_infinite
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    let S := ∑ m ∈ Finset.range N, C * r ^ (m + 1)
    let I_geom := C * r / (1 - r)
    |S - I_geom| ≤ C * r ^ (N + 1) / (1 - r) := by
  let C := 4 * (Real.pi - α) / α
  let r := Real.exp (-α)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0)
  have hfinite := finite_geometric_succ r hr0 hr1 N
  have hinf : ∑' m : ℕ, r ^ (m + 1) = r / (1 - r) := by
    rw [tsum_geometric_succ_of_lt_one hr0 hr1]
  -- S = C * (finite geometric)
  -- I_geom = C * (infinite geometric)
  -- |S - I_geom| = C * |finite - infinite| = C * tail
  have htail : |∑ m ∈ Finset.range N, r ^ (m + 1) - r / (1 - r)| ≤ r ^ (N + 1) / (1 - r) := by
    -- standard geometric tail bound; can be expanded from the closed form
    have hsum := finite_geometric_succ r hr0 hr1 N
    have hdiff : r * (1 - r ^ N) / (1 - r) - r / (1 - r) = - r ^ (N + 1) / (1 - r) := by
      field_simp [sub_ne_zero.mpr hr1.ne]
      ring
    rw [hsum, hdiff]
    exact abs_neg.trans_le (by positivity)
  calc
    |S - I_geom| = C * |∑ m ∈ Finset.range N, r ^ (m + 1) - r / (1 - r)| := by
      rw [Finset.mul_sum]
      congr 1
      ring_nf
    _ ≤ C * (r ^ (N + 1) / (1 - r)) := by
      exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ = C * r ^ (N + 1) / (1 - r) := by ring

/-- The infinite geometric sum of the majorant is strictly smaller than its continuous integral. -/
theorem majorant_strictly_below_integral
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    C * r / (1 - r) < C / α := by
  let C := 4 * (Real.pi - α) / α
  let r := Real.exp (-α)
  have hC : 0 < C := by positivity
  have hr1 : 0 < 1 - r := by
    have : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0)
    linarith
  have hkey : r / (1 - r) < 1 / α := by
    -- equivalent to α r < 1 - r, i.e. α e^{-α} < 1 - e^{-α}, i.e. e^α > 1 + α
    have hexp : 1 + α < Real.exp α := Real.add_one_lt_exp h0
    have hrpos : 0 < r := Real.exp_pos _
    have h1mr : 0 < 1 - r := hr1
    rw [div_lt_div_iff_of_pos_right h1mr, div_lt_iff_of_pos_right h0]
    calc α * r = α * Real.exp (-α) := rfl
      _ < (Real.exp α - 1) * Real.exp (-α) := by
          exact mul_lt_mul_of_pos_right (sub_pos.mpr hexp) hrpos
      _ = 1 - Real.exp (-α) := by rw [← Real.exp_add]; ring
  exact mul_lt_mul_of_pos_left hkey hC

/-- The pure exponential majorant is strictly decreasing on (0, ∞). -/
theorem majorant_is_decreasing
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) (v w : ℝ) (hv : 0 < v) (hw : v < w) :
    let C := 4 * (Real.pi - α) / α
    C * Real.exp (-α * w) < C * Real.exp (-α * v) := by
  let C := 4 * (Real.pi - α) / α
  have hC : 0 < C := by positivity
  have hneg : -α * w < -α * v := by nlinarith
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg) hC

end SteklovAudit.IntegralRemainderTwoSided
