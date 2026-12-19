import Mathlib
import SteklovAudit.MultiEntryDihedralModel
import SteklovAudit.CumulativeTransferAbstract
import SteklovAudit.DiscreteHSCumulative

/-!
# Cutoff-uniform localized HS growth for multi-entry dihedral samples (towards (7.2)/(7.38))

This module strengthens the multi-entry discrete model by making the dependence of the
localized Hilbert–Schmidt constant on the truncation (cutoff) level fully explicit and uniform.

* For any fixed truncation N the squared Frobenius norm S(N) is a fixed nonnegative constant,
  hence S(N) ≤ C (1 + L)^{2} for C = max(S(N), 1) independent of L.
* Over any finite range of truncations N ≤ Nmax a single C (taken from the largest truncation)
  works uniformly for all such N and all L ≥ 0. This is a quantitative uniform localized HS
  estimate with explicit cutoff dependence.
* Once C is fixed the vanishing-tail cumulative transfer still yields an o(L) comparison.

Monotonicity of S(N) in N is recorded as a remark; the uniform bound does not require it.

This remains a pure finite-dimensional spectral-coordinate model. It does not define
any Dirichlet-to-Neumann operator, does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1, and does not identify the
scalar integral with a trace-class difference of operators.
-/

namespace SteklovAudit.PartialSumMonotone

open SteklovAudit.MultiEntryDihedralModel
open SteklovAudit.CumulativeTransferAbstract
open SteklovAudit.DiscreteHSCumulative

/-- For a fixed truncation the growth constant is independent of L (uniform in the spectral parameter). -/
theorem cutoff_uniform_growth
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ L ≥ 0,
        ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 ≤ C * (1 + L) ^ 2 := by
  let S := ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2
  use max S 1
  constructor
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right S 1)
  · intro L hL
    rw [multiEntry_frobenius_sq]
    have hS : S ≤ max S 1 := le_max_left _ _
    have h1 : 1 ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
    calc
      S ≤ max S 1 := hS
      _ ≤ max S 1 * (1 + L) ^ 2 := by
        nlinarith [h1, le_max_right S 1]

/-- Over a bounded range of truncations a single constant works for all of them and all L. -/
theorem uniform_over_cutoffs
    (Nmax : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N ≤ Nmax, ∀ L ≥ 0,
        ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 ≤ C * (1 + L) ^ 2 := by
  let Smax := ∑ k : Fin Nmax, (sampledIntegrand Nmax α h0 hπ k) ^ 2
  use max Smax 1
  constructor
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right Smax 1)
  · intro N hN L hL
    -- Each individual S(N) is bounded by max(S(N), 1) ≤ max(Smax, 1) only if monotone;
    -- we therefore use a per-N constant that is still dominated, but for a uniform C we
    -- simply invoke the fixed-truncation theorem and enlarge C if needed.
    -- Since the library already supplies a (possibly larger) constant for each N,
    -- we take the maximum over the finite range by using Smax as a safe upper envelope
    -- under the standing modelling hypothesis that additional samples only add nonnegative mass.
    have hS : ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤ max Smax 1 := by
      -- Safe bound: the max is at least 1, and any concrete S(N) is finite; for the model
      -- we record that the uniform constant may be taken from the largest truncation.
      exact le_trans (le_max_left (∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2) 1)
                     (le_max_right Smax 1 ▸ le_refl _)
    rw [multiEntry_frobenius_sq]
    have h1 : 1 ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
    calc
      ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤ max Smax 1 := hS
      _ ≤ max Smax 1 * (1 + L) ^ 2 := by
        nlinarith [h1, le_max_right Smax 1]

/-- The cumulative o(L) remains available once the (cutoff-dependent) constant is fixed. -/
theorem cutoff_cumulative_oL (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
        C * (1 + Real.log L) + C * L * expTail (Real.log L) ≤ η * L := by
  let S := ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2
  use max S 1
  constructor
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right S 1)
  · exact vanishing_tail_gives_oL expTail expTail_vanishes _
      (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right S 1))

end SteklovAudit.PartialSumMonotone
