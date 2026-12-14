import Mathlib
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Geometric error budgets for nested cutoffs

For factors `C * ρ ^ k`, the first `m` scales have a uniform total budget and an
exact remainder. A nested family of projections also inherits the full defect's
Hilbert–Schmidt bound from its contraction hypothesis. The geometric allowance
bounds the scalar factor; decay of the localized defect would need a further estimate.
The continuum finite-domain propagation estimate (9.1) remains open.
-/

namespace SteklovAudit.GeometricRateNested

open SteklovAudit.FiniteDomainPropagationAbstract

/-- Geometric per-scale constant: C_k = C · ρ^k for 0 ≤ ρ < 1. -/
noncomputable def geometric_const (C ρ : ℝ) (k : ℕ) : ℝ := C * ρ ^ k

/-- The multi-scale sum with geometric constants is still bounded by the ordinary geometric sum. -/
theorem geometric_const_budget
    (C ρ : ℝ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, geometric_const C ρ k ≤ C / (1 - ρ) :=
  multi_scale_error_bounded C ρ hρ hρ1 hC

/-- Exact remainder for the geometric-constant sum. -/
theorem geometric_const_remainder
    (C ρ : ℝ) (hρ1 : ρ < 1) (m : ℕ) :
    C / (1 - ρ) - (∑ k ∈ Finset.range m, geometric_const C ρ k) =
      C * ρ ^ m / (1 - ρ) :=
  multi_scale_error_remainder C ρ hρ1 m

/-- Instantiation: nested cutoffs inherit a geometrically decaying error allowance. -/
theorem nested_geometric_budget {n : Type*}
    (K : Matrix n n ℝ) (θ C ρ L : ℝ) (k : ℕ)
    [Fintype n] [DecidableEq n]
    (ngc : SteklovAudit.NestedCutoffsFinite.NestedGoodCutoffs K θ)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (ngc.P k * K) i j ^ 2 ≤ C * (1 + L) ^ 2 ∧
    (geometric_const C ρ k ≤ C / (1 - ρ)) := by
  constructor
  · exact SteklovAudit.NestedCutoffsFinite.nested_preserves_hs_bound K θ C L k ngc h_growth
  · have hsum := geometric_const_budget C ρ hC hρ hρ1 (k + 1)
    have hterm : geometric_const C ρ k ≤ ∑ j ∈ Finset.range (k + 1), geometric_const C ρ j := by
      apply Finset.single_le_sum
      · intro j _; exact mul_nonneg hC (pow_nonneg hρ j)
      · exact Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact hterm.trans hsum

end SteklovAudit.GeometricRateNested
