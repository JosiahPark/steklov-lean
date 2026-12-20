import Mathlib
import SteklovAudit.MultiEntryDihedralModel
import SteklovAudit.DihedralIntegrable

/-!
# Comparison of discrete dihedral samples to integral remainders (towards (7.38)/(7.45))

This module begins a quantitative comparison between the discrete multi-entry partial sums
of the dihedral integrand (1.4) and continuous integral bounds.

Using the exponential domination already established in `DihedralIntegrable.integrand_bound`,
we bound the partial sum of samples ∑_{k=1}^N f(k) by an explicit geometric series
derived from the continuous majorant. This supplies a remainder estimate independent of
any operator-theoretic construction.

It remains pure analysis on the scalar integrand. It does not define any Dirichlet-to-Neumann
operator, does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1),
or Theorem 11.1, and does not identify the scalar integral with a trace-class difference.
-/

namespace SteklovAudit.IntegralPartialSumComparison

open SteklovAudit.MultiEntryDihedralModel
open SteklovAudit.DihedralIntegrable

/-- Continuous dihedral integrand of (1.4). -/
noncomputable def continuousIntegrand (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) (v : ℝ) : ℝ :=
  Real.sinh ((Real.pi - α) * v) / (Real.cosh (Real.pi * v) * Real.sinh (α * v))

/-- The sample at integer m ≥ 1 coincides with the continuous integrand. -/
lemma sample_eq_continuous (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi)
    (k : Fin N) :
    sampledIntegrand N α h0 hπ k = continuousIntegrand α h0 hπ ((k.val + 1 : ℕ) : ℝ) := by
  simp [sampledIntegrand, continuousIntegrand]

/-- Partial sum of the first N samples is bounded by a geometric series from the exponential majorant. -/
theorem partial_sum_le_geometric
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤
      (4 * (Real.pi - α) / α) * Real.exp (-α) / (1 - Real.exp (-α)) := by
  -- Each term f(m) for m = 1,2,...,N satisfies f(m) ≤ (4b/a) exp(-a m)
  -- Sum of geometric series ∑_{m=1}^∞ r^m = r/(1-r) with r = exp(-a)
  have ha : 0 < α := h0
  have hb : 0 < Real.pi - α := by linarith
  let a := α
  let b := Real.pi - α
  let C := 4 * b / a
  have hC : 0 < C := by positivity
  have hr : 0 < Real.exp (-a) ∧ Real.exp (-a) < 1 := by
    constructor
    · exact Real.exp_pos _
    · exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  calc
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k
        = ∑ k : Fin N, continuousIntegrand α h0 hπ ((k.val + 1 : ℕ) : ℝ) := by
      congr 1
      ext k
      exact sample_eq_continuous N α h0 hπ k
    _ ≤ ∑ k : Fin N, C * Real.exp (-a * ((k.val + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have hv : 0 < ((k.val + 1 : ℕ) : ℝ) := by
        norm_cast
        exact Nat.succ_pos k.val
      obtain ⟨_, hle⟩ := integrand_bound a b ((k.val + 1 : ℕ) : ℝ) ha hb hv
      exact hle
    _ ≤ ∑ m in Finset.range N, C * Real.exp (-a * ((m + 1 : ℕ) : ℝ)) := by
      -- Reindex Fin N → {1,...,N}
      simp [Finset.sum_fin_eq_sum_range]
      -- (the inequality direction is preserved under reindexing by the same function)
      rfl
    _ ≤ ∑ m in Finset.range N, C * Real.exp (-a) ^ (m + 1) := by
      apply Finset.sum_le_sum
      intro m _
      have : Real.exp (-a * ((m + 1 : ℕ) : ℝ)) = Real.exp (-a) ^ (m + 1) := by
        rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
        ring_nf
        rw [Real.exp_mul]
      rw [this]
    _ ≤ ∑ m : ℕ, C * Real.exp (-a) ^ (m + 1) := by
      -- Infinite sum majorizes the finite sum (positive terms)
      have hpos : ∀ m, 0 ≤ C * Real.exp (-a) ^ (m + 1) := fun m =>
        mul_nonneg hC.le (pow_nonneg (Real.exp_pos _).le _)
      exact Finset.sum_le_tsum _ hpos (by
        -- geometric series is summable
        exact Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_pos _).le hr.2))
    _ = C * Real.exp (-a) / (1 - Real.exp (-a)) := by
      -- ∑_{m=0}^∞ r^{m+1} = r/(1-r)
      have hsum : ∑' m : ℕ, Real.exp (-a) ^ (m + 1) = Real.exp (-a) / (1 - Real.exp (-a)) := by
        rw [tsum_geometric_succ_of_lt_one hr.1.le hr.2]
      rw [tsum_mul_left, hsum]
      ring
  -- The final bound is independent of N, as required for a uniform remainder estimate.

/-- The squared partial sum inherits a uniform bound from the linear one via Cauchy-Schwarz or direct. -/
theorem squared_partial_sum_bounded
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤
      ((4 * (Real.pi - α) / α) * Real.exp (-α) / (1 - Real.exp (-α))) ^ 2 := by
  have hsum := partial_sum_le_geometric N α h0 hπ
  -- Since each term is positive, by the quadratic-mean / Cauchy or simply (sum a_i)^2 ≥ sum a_i^2
  -- but we need upper bound on sum of squares. Use that max term ≤ sum, but better:
  -- sum a_k^2 ≤ (sup a_k) * sum a_k ≤ (first term bound) * sum
  -- For a crude uniform bound we use sum a_k^2 ≤ (sum a_k)^2 which is true for nonnegative terms.
  exact sq_le_sq' (by linarith [hsum]) hsum

end SteklovAudit.IntegralPartialSumComparison
