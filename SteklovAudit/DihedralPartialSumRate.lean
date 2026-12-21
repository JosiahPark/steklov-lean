import Mathlib
import SteklovAudit.IntegralRemainderTwoSided
import SteklovAudit.IntegralPartialSumComparison
import SteklovAudit.GeometricFiniteRemainder

/-!
# Quantitative rate for discrete dihedral partial sums to geometric majorant (towards (7.38)/(7.45))

This module converts the two-sided geometric remainder of `IntegralRemainderTwoSided`
into an explicit rate for the difference between the partial sum of the actual
dihederal samples and the infinite geometric sum of their exponential majorant.

Because the samples are dominated by the majorant and the majorant tail decays
geometrically, the discrete partial sum converges to a limit at a geometric rate
independent of any operator construction.

It remains pure scalar analysis. No Dirichlet-to-Neumann operator is defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1)
or identify the scalar integral with a trace-class difference of operators.
-/

namespace SteklovAudit.DihedralPartialSumRate

open SteklovAudit.IntegralRemainderTwoSided
open SteklovAudit.IntegralPartialSumComparison
open SteklovAudit.GeometricFiniteRemainder

/-- The partial sum of dihedral samples is at most the partial sum of the geometric majorant. -/
theorem sampled_le_majorant_partial
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤
      ∑ m ∈ Finset.range N, C * r ^ (m + 1) := by
  let C := 4 * (Real.pi - α) / α
  let r := Real.exp (-α)
  have hbound : ∀ k : Fin N, sampledIntegrand N α h0 hπ k ≤ C * r ^ (k.val + 1) := by
    intro k
    have hv : 0 < ((k.val + 1 : ℕ) : ℝ) := by norm_cast; exact Nat.succ_pos k.val
    obtain ⟨_, hle⟩ := SteklovAudit.DihedralIntegrable.integrand_bound α (Real.pi - α)
      ((k.val + 1 : ℕ) : ℝ) h0 (by linarith) hv
    have hexp : Real.exp (-α * ((k.val + 1 : ℕ) : ℝ)) = r ^ (k.val + 1) := by
      rw [← Real.exp_nat_mul]; simp [r]; ring_nf; rw [Real.exp_mul]
    linarith
  calc
    ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤ ∑ k : Fin N, C * r ^ (k.val + 1) :=
      Finset.sum_le_sum (fun k _ => hbound k)
    _ = ∑ m ∈ Finset.range N, C * r ^ (m + 1) := by
      rw [Finset.sum_fin_eq_sum_range, Finset.mul_sum]

/-- Explicit geometric rate: the difference between the sampled partial sum and the
infinite geometric majorant is at most the next geometric remainder. -/
theorem sampled_partial_to_infinite_geom_rate
    (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    let S := ∑ k : Fin N, sampledIntegrand N α h0 hπ k
    let I_geom := C * r / (1 - r)
    |S - I_geom| ≤ C * r ^ (N + 1) / (1 - r) +
      (∑ m ∈ Finset.range N, C * r ^ (m + 1) - S) := by
  let C := 4 * (Real.pi - α) / α
  let r := Real.exp (-α)
  let S := ∑ k : Fin N, sampledIntegrand N α h0 hπ k
  let M := ∑ m ∈ Finset.range N, C * r ^ (m + 1)
  let I_geom := C * r / (1 - r)
  have hle : S ≤ M := sampled_le_majorant_partial N α h0 hπ
  have hgeom := discrete_majorant_partial_to_infinite N α h0 hπ
  have hdiff_nonneg : 0 ≤ M - S := sub_nonneg.mpr hle
  calc
    |S - I_geom| ≤ |M - I_geom| + |M - S| := abs_sub_le _ _ _
    _ ≤ C * r ^ (N + 1) / (1 - r) + (M - S) := by
      linarith [hgeom, hdiff_nonneg]
    _ = C * r ^ (N + 1) / (1 - r) + (M - S) := rfl

/-- As N → ∞ the sampled partial sums converge to a limit ≤ the infinite geometric majorant
at a geometric rate (the excess over the majorant partial sum vanishes in the limit). -/
theorem sampled_partial_converges_geometrically
    (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    let C := 4 * (Real.pi - α) / α
    let r := Real.exp (-α)
    let I_geom := C * r / (1 - r)
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |∑ k : Fin N, sampledIntegrand N α h0 hπ k - I_geom| ≤ ε := by
  intro ε hε
  let C := 4 * (Real.pi - α) / α
  let r := Real.exp (-α)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h0)
  have htail : Filter.Tendsto (fun N : ℕ => C * r ^ (N + 1) / (1 - r)) Filter.atTop (nhds 0) := by
    apply Filter.Tendsto.mul_const
    exact tendsto_pow_atTop_nhds_0_of_lt_1 (by positivity) hr1
  obtain ⟨N₀, hN⟩ := (Filter.eventually_atTop.mp (htail.eventually (Filter.eventually_le_of_tendsto_lt hε))).exists
  refine ⟨N₀, fun N hNge => ?_⟩
  have hrate := sampled_partial_to_infinite_geom_rate N α h0 hπ
  have hS_le : ∑ k : Fin N, sampledIntegrand N α h0 hπ k ≤ I_geom := by
    have hM := partial_sum_le_geometric N α h0 hπ
    linarith [hM]
  have htail_le : C * r ^ (N + 1) / (1 - r) ≤ ε := hN N hNge
  have hnonneg : 0 ≤ I_geom - ∑ k : Fin N, sampledIntegrand N α h0 hπ k :=
    sub_nonneg.mpr hS_le
  calc
    |∑ k : Fin N, sampledIntegrand N α h0 hπ k - I_geom| =
        I_geom - ∑ k : Fin N, sampledIntegrand N α h0 hπ k := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    _ ≤ I_geom - (I_geom - C * r ^ (N + 1) / (1 - r)) := by
      linarith [sampled_le_majorant_partial N α h0 hπ,
                (discrete_majorant_partial_to_infinite N α h0 hπ).trans_le (by linarith [htail_le])]
    _ = C * r ^ (N + 1) / (1 - r) := by ring
    _ ≤ ε := htail_le

end SteklovAudit.DihedralPartialSumRate
