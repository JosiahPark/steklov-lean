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
  have hspeed : geometric_speed θ ρ k ≤ θ :=
    mul_le_of_le_one_right hθ0 (pow_le_one₀ hρ0 hρ1)
  exact mourre_radius_in_unit_cone _ (mul_nonneg hθ0 (pow_nonneg hρ0 k))
    (hspeed.trans hθ1) t

/-- Absolute difference of two quadratic forms is bounded by the sum of absolute entrywise
    differences contracted against absolute state values (elementary majorant). -/
theorem relative_expectation_majorant
    (M N : Matrix n n ℝ) (ψ : n → ℝ) :
    |expectation M ψ - expectation N ψ| ≤
      ∑ i, ∑ j, |M i j - N i j| * |ψ i| * |ψ j| := by
  let d (i j : n) := ψ i * (M i j - N i j) * ψ j
  calc
    |expectation M ψ - expectation N ψ| = |∑ i, ∑ j, d i j| := by
      simp only [expectation, d, mul_sub, sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |∑ j, d i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |d i j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [d, abs_mul, mul_comm (|ψ _|) (|_ - _|)]

/-- Multi-scale budget under geometrically decaying per-scale constants
    C_k = C · ρ^k. The total remains bounded independently of the number of scales
    when ρ r < 1. -/
theorem geometric_speed_multi_scale_budget
    (θ C ρ r : ℝ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hρr : ρ * r < 1) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (geometric_speed θ ρ k * C) * r ^ k ≤
      (θ * C) / (1 - ρ * r) := by
  intro m
  simpa only [geometric_speed, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
    multi_scale_error_bounded (θ * C) (ρ * r) (mul_nonneg hρ hr) hρr (mul_nonneg hθ hC) m

/-- Exact remainder when speeds decay geometrically. -/
theorem geometric_speed_remainder
    (θ C ρ r : ℝ) (hρr : ρ * r < 1) (m : ℕ) :
    (θ * C) / (1 - ρ * r) - (∑ k ∈ Finset.range m, (geometric_speed θ ρ k * C) * r ^ k) =
      (θ * C) * (ρ * r) ^ m / (1 - ρ * r) := by
  simpa only [geometric_speed, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
    multi_scale_error_remainder (θ * C) (ρ * r) hρr m

end SteklovAudit.GeometricSpeedNested
