import Mathlib
import SteklovAudit.ConcreteMourreExample
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.GeometricSpeedNested
import SteklovAudit.CumulativeTransferAbstract

/-!
# Explicit relative commutator on the Fin 2 first-axis example

Computes the difference of quadratic forms between the full signed commutator
and its localization to the first axis. For the constant nested family
`first_axis_nested` the successive projections coincide, so the relative
expectation vanishes identically. A separate comparison with the unprojected
state yields an explicit non-positive remainder `-2 (ψ 1)^2`.

Also links the geometrically decaying multi-scale budget of
`GeometricSpeedNested` to the abstract time-factor cancellation used for
the fixed-time cumulative transfer (7.29): the unused geometric remainder,
once multiplied by a fixed observation time and cancelled against `1/|t|`,
remains bounded by a constant independent of the number of scales.

This is still a pure finite-dimensional algebraic model. It does not prove
the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.RelativeCommutatorExplicit

open SteklovAudit.ConcreteMourreExample
open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.GeometricSpeedNested
open SteklovAudit.CumulativeTransferAbstract

/-- Relative expectation between successive (identical) first-axis projections is zero. -/
theorem first_axis_nested_relative_zero
    (K : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (ψ : Fin 2 → ℝ) :
    let ngc := first_axis_nested_is_good K
    expectation (Apos * generator - generator * Apos)
      ((ngc.P (k + 1)).mulVec ψ) =
    expectation (Apos * generator - generator * Apos)
      ((ngc.P k).mulVec ψ) := by
  dsimp
  rw [first_axis_nested]
  -- both projections are literally the same matrix
  rfl

/-- Explicit difference between the unprojected signed form and the first-axis localization. -/
theorem first_axis_relative_remainder
    (ψ : Fin 2 → ℝ) :
    expectation (Apos * generator - generator * Apos) ψ -
      expectation (Apos * generator - generator * Apos)
        (fun i => ∑ j, firstAxis i j * ψ j) =
      -2 * ψ 1 ^ 2 := by
  rw [signed_form, first_axis_rate]
  simp only [normSq, Fin.sum_univ_two, firstAxis]
  ring

/-- The relative remainder is non-positive (localization does not increase the signed form). -/
theorem first_axis_relative_nonpos
    (ψ : Fin 2 → ℝ) :
    expectation (Apos * generator - generator * Apos) ψ ≤
      expectation (Apos * generator - generator * Apos)
        (fun i => ∑ j, firstAxis i j * ψ j) := by
  rw [← sub_nonpos, first_axis_relative_remainder]
  nlinarith [sq_nonneg (ψ 1)]

/-- Geometric multi-scale remainder, after fixed-time factor cancellation, is bounded
    independently of the number of scales (abstract form of the o(L) budget under
    geometric speed decay). -/
theorem geometric_speed_cumulative_cancellation
    (θ C ρ r t : ℝ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hρr : ρ * r < 1) (ht : 0 < |t|) (m : ℕ) :
    |t| * ((θ * C) * (ρ * r) ^ m / (1 - ρ * r)) / |t| =
      (θ * C) * (ρ * r) ^ m / (1 - ρ * r) := by
  exact time_factor_cancellation t ht ((θ * C) * (ρ * r) ^ m / (1 - ρ * r))

/-- The cancelled geometric remainder is at most the total budget (independent of m). -/
theorem geometric_speed_cancelled_le_budget
    (θ C ρ r : ℝ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hρr : ρ * r < 1) (m : ℕ) :
    (θ * C) * (ρ * r) ^ m / (1 - ρ * r) ≤ (θ * C) / (1 - ρ * r) := by
  have hpos : 0 < 1 - ρ * r := sub_pos.mpr hρr
  have hpow : 0 ≤ (ρ * r) ^ m := pow_nonneg (mul_nonneg hρ hr) m
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hθ hC) (pow_le_one_of_le_one (mul_le_of_le_one_left (mul_nonneg hρ hr) (by linarith)) hpow)) hpos.le

end SteklovAudit.RelativeCommutatorExplicit
