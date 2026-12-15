import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.MourreLightConeFinite
import SteklovAudit.DiscretePropagationModel
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Geometric speeds and relative commutators for nested cutoffs

Extends the Mourre-controlled light cone to a family of geometrically decreasing speeds
θ_k = θ · ρ^k across nested scales. Proves that the relative difference of quadratic forms
between successive projections admits an elementary majorant, and that the
multi-scale budget remains summable under per-scale speed decay.

This is still a pure finite-dimensional algebraic model. It does not prove continuum
propagation, the open gaps (7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.GeometricSpeedNested

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.MourreLightConeFinite
open SteklovAudit.DiscretePropagationModel
open SteklovAudit.FiniteDomainPropagationAbstract

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Geometrically decreasing Mourre speeds for successive nested scales. -/
noncomputable def geometric_speed (θ ρ : ℝ) (k : ℕ) : ℝ :=
  θ * ρ ^ k

/-- The integer radius at scale k under geometric speed lies inside the unit cone
    when 0 ≤ θ ≤ 1 and 0 ≤ ρ ≤ 1. -/
theorem geometric_radius_in_unit_cone
    (θ ρ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (k t : ℕ) :
    ∀ x : ℤ, |x| ≤ (mourre_radius (geometric_speed θ ρ k) t : ℤ) →
      x ∈ discrete_evol 1 t := by
  intro x hx
  have hspeed : 0 ≤ geometric_speed θ ρ k := mul_nonneg hθ0 (pow_nonneg hρ0 k)
  have hspeed1 : geometric_speed θ ρ k ≤ 1 := by
    calc geometric_speed θ ρ k = θ * ρ ^ k
      _ ≤ θ * 1 := by
          gcongr
          · exact hθ0
          · exact pow_le_one₀ hρ0 hρ1
      _ ≤ 1 := hθ1
  exact mourre_radius_in_unit_cone (geometric_speed θ ρ k) hspeed hspeed1 t x hx

/-- Absolute difference of two quadratic forms is bounded by the sum of absolute entrywise
    differences contracted against absolute state values (elementary majorant). -/
theorem relative_expectation_majorant
    (M N : Matrix n n ℝ) (ψ : n → ℝ) :
    |expectation M ψ - expectation N ψ| ≤
      ∑ i, ∑ j, |M i j - N i j| * |ψ i| * |ψ j| := by
  -- The difference of expectations expands to a double sum of the entrywise differences.
  -- The absolute value of a sum is at most the sum of absolute values, and
  -- |ψ i * d * ψ j| = |ψ i| * |d| * |ψ j|.
  unfold expectation
  rw [← Finset.sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j hj
  simp only [mul_sub, sub_mul, abs_mul]
  exact le_rfl

/-- Multi-scale budget under geometrically decaying per-scale constants
    C_k = C · ρ^k. The total remains bounded independently of the number of scales
    when ρ r < 1. -/
theorem geometric_speed_multi_scale_budget
    (θ C ρ r : ℝ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hρr : ρ * r < 1) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (geometric_speed θ ρ k * C) * r ^ k ≤
      (θ * C) / (1 - ρ * r) := by
  intro m
  have hsum : ∑ k ∈ Finset.range m, (θ * ρ ^ k * C) * r ^ k =
      θ * C * ∑ k ∈ Finset.range m, (ρ * r) ^ k := by
    simp [geometric_speed, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
  rw [hsum]
  exact multi_scale_error_bounded (θ * C) (ρ * r)
    (mul_nonneg hρ hr) hρr (mul_nonneg hθ hC) m

/-- Exact remainder when speeds decay geometrically. -/
theorem geometric_speed_remainder
    (θ C ρ r : ℝ) (hρr : ρ * r < 1) (m : ℕ) :
    (θ * C) / (1 - ρ * r) - (∑ k ∈ Finset.range m, (geometric_speed θ ρ k * C) * r ^ k) =
      (θ * C) * (ρ * r) ^ m / (1 - ρ * r) := by
  have hsum : ∑ k ∈ Finset.range m, (θ * ρ ^ k * C) * r ^ k =
      θ * C * ∑ k ∈ Finset.range m, (ρ * r) ^ k := by
    simp [geometric_speed, mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]
  rw [hsum]
  exact multi_scale_error_remainder (θ * C) (ρ * r) hρr m

end SteklovAudit.GeometricSpeedNested
