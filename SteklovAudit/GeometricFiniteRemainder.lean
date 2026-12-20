import Mathlib
import SteklovAudit.IntegralPartialSumComparison

/-!
# Finite geometric remainder for dihedral partial sums (towards (7.38)/(7.45))

This module extracts an exact finite-sum formula for the geometric majorant used in
the partial-sum comparison, giving an explicit remainder after N terms.

It remains pure scalar analysis. It does not define any Dirichlet-to-Neumann operator,
does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.GeometricFiniteRemainder

open SteklovAudit.IntegralPartialSumComparison

/-- Exact closed form for the finite geometric sum ∑_{m=0}^{N-1} r^{m+1} = r (1 - r^N)/(1 - r). -/
theorem finite_geometric_succ (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ (m + 1) = r * (1 - r ^ N) / (1 - r) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [sub_ne_zero.mpr hr1.ne]
    ring

/-- The partial sum of the exponential majorant is bounded by the infinite sum with an explicit remainder. -/
theorem geometric_majorant_remainder
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤
      C * r * (1 - r ^ N) / (1 - r) := by
  have ha : 0 < α := h0
  let a := α
  let b := Real.pi - α
  let C := 4 * b / a
  let r := Real.exp (-a)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hbound : ∀ k : Fin N, sampledIntegrand N α h0 hπ k ≤ C * r ^ (k.val + 1) := by
    intro k
    have hv : 0 < ((k.val + 1 : ℕ) : ℝ) := by norm_cast; exact Nat.succ_pos k.val
    obtain ⟨_, hle⟩ := SteklovAudit.DihedralIntegrable.integrand_bound a b ((k.val + 1 : ℕ) : ℝ) ha (by linarith) hv
    have hexp : Real.exp (-a * ((k.val + 1 : ℕ) : ℝ)) = r ^ (k.val + 1) := by
      rw [← Real.exp_nat_mul]; simp [r]; ring_nf; rw [Real.exp_mul]
    linarith
  calc
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤ ∑ k : Fin N, C * r ^ (k.val + 1) := by
      exact Finset.sum_le_sum (fun k _ => hbound k)
    _ = C * ∑ m ∈ Finset.range N, r ^ (m + 1) := by
      rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]
    _ = C * (r * (1 - r ^ N) / (1 - r)) := by
      rw [finite_geometric_succ r hr0 hr1 N]
    _ = C * r * (1 - r ^ N) / (1 - r) := by ring

end SteklovAudit.GeometricFiniteRemainder
