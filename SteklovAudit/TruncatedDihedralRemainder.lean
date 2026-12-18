import Mathlib
import SteklovAudit.DihedralSanity
import SteklovAudit.MainConditional

/-!
# Truncated partial-sum remainder for the dihedral integrand (towards (7.38)/(7.45))

This module supplies an elementary comparison between a finite partial sum of the
dihedral integrand (1.4) and a model remainder. It is a pure scalar arithmetic
companion to the multi-entry defect matrix.

It does not define any operator, does not prove continuum estimates, and does not
identify the integral with a trace-class difference.
-/

namespace SteklovAudit.TruncatedDihedralRemainder

open SteklovAudit.MainConditional

/-- Partial sum of the integrand samples at the first N positive integers. -/
noncomputable def partialSum (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) : ℝ :=
  ∑ k ∈ Finset.range N, 
    Real.sinh ((Real.pi - α) * ((k + 1 : ℕ) : ℝ)) /
      (Real.cosh (Real.pi * ((k + 1 : ℕ) : ℝ)) * Real.sinh (α * ((k + 1 : ℕ) : ℝ)))

/-- The partial sum is nondecreasing in N for α ∈ (0, π). -/
theorem partialSum_mono (N M : ℕ) (hNM : N ≤ M) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    partialSum N α h0 hπ ≤ partialSum M α h0 hπ := by
  unfold partialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.mpr hNM
  · intro k _ _
    have hv : 0 < ((k + 1 : ℕ) : ℝ) := by
      norm_cast
      exact Nat.succ_pos k
    exact le_of_lt (SteklovAudit.DihedralSanity.integrand_pos α _ h0 hπ hv)

end SteklovAudit.TruncatedDihedralRemainder
