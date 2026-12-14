import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.MourreLightConeFinite
import SteklovAudit.FiniteDomainPropagationAbstract
import SteklovAudit.DiscretePropagationModel

/-!
# Geometric speeds and quadratic forms for nested projections

Each speed `θ * r ^ k` bounds an integer radius inside the unit-speed cone.
For `0 ≤ r < 1` the weighted errors admit a uniform geometric budget.
The difference of two projected states has a quadratic form with two mixed
terms. A lower bound for a difference of expectations uses an upper bound
on the subtracted expectation. All operators here are finite matrices.
The continuum finite-domain propagation estimate (9.1) remains open.
-/

namespace SteklovAudit.GeometricMourreNested

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.MourreLightConeFinite
open SteklovAudit.FiniteDomainPropagationAbstract
open SteklovAudit.DiscretePropagationModel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Geometrically decreasing family of speeds: θ_k = θ · r^k. -/
noncomputable def geometric_speeds (θ r : ℝ) (k : ℕ) : ℝ := θ * r ^ k

/-- The k-th speed is nonnegative when θ ≥ 0 and r ≥ 0. -/
theorem geometric_speeds_nonneg (θ r : ℝ) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ geometric_speeds θ r k :=
  mul_nonneg hθ (pow_nonneg hr k)

/-- Discrete light-cone radius controlled by the k-th geometric speed. -/
noncomputable def geometric_radius (θ r : ℝ) (k t : ℕ) : ℕ :=
  Nat.floor (geometric_speeds θ r k * (t : ℝ))

/-- When 0 ≤ θ ≤ 1 and 0 ≤ r ≤ 1 the geometric radii are nested inside the unit-speed cone. -/
theorem geometric_radius_in_unit_cone
    (θ r : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (k t : ℕ) :
    ∀ x : ℤ, |x| ≤ (geometric_radius θ r k t : ℤ) → x ∈ discrete_evol 1 t := by
  have hspeed : geometric_speeds θ r k ≤ θ :=
    mul_le_of_le_one_right hθ0 (pow_le_one₀ hr0 hr1)
  exact mourre_radius_in_unit_cone _ (geometric_speeds_nonneg θ r hθ0 hr0 k)
    (hspeed.trans hθ1) t

/-- Multi-scale geometric budget remains controlled when each scale uses its own speed θ_k
    (using the crude bound θ_k ≤ θ). -/
theorem geometric_multi_scale_budget
    (θ C r : ℝ) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (geometric_speeds θ r k * C) * r ^ k ≤
      (θ * C) / (1 - r) := by
  intro m
  calc
    _ ≤ ∑ k ∈ Finset.range m, (θ * C) * r ^ k := by
      apply Finset.sum_le_sum
      intro k _
      have hs : geometric_speeds θ r k ≤ θ :=
        mul_le_of_le_one_right hθ (pow_le_one₀ hr hr1.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hC) (pow_nonneg hr k)
    _ ≤ _ := multi_scale_error_bounded (θ * C) r hr hr1 (mul_nonneg hθ hC) m

/-- Expansion of the commutator expectation for the difference of successive
projected states. Both mixed terms occur for a general real commutator. -/
theorem relative_nested_commutator_expansion
    (H A : Matrix n n ℝ) (θ : ℝ) (ngc : NestedGoodCutoffs (0 : Matrix n n ℝ) θ)
    (k : ℕ) (ψ : n → ℝ) :
    let M := H * A - A * H
    let u := (ngc.P (k + 1)).mulVec ψ
    let v := (ngc.P k).mulVec ψ
    expectation M (u - v) = expectation M u + expectation M v -
      ∑ i, ∑ j, (u i * M i j * v j + v i * M i j * u j) := by
  dsimp only
  simp only [expectation, Pi.sub_apply, sub_mul, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- A Mourre lower bound on the first state and an upper bound on the second
give a lower bound on the difference of their expectations. -/
theorem relative_rate_of_upper_bound
    (H A : Matrix n n ℝ) (θ η : ℝ) (hmourre : HasPositiveCommutator H A θ)
    (P Q : Matrix n n ℝ) (ψ : n → ℝ)
    (hQ : expectation (H * A - A * H) (Q.mulVec ψ) ≤ η * normSq (Q.mulVec ψ)) :
    θ * normSq (P.mulVec ψ) - η * normSq (Q.mulVec ψ) ≤
      expectation (H * A - A * H) (P.mulVec ψ) -
        expectation (H * A - A * H) (Q.mulVec ψ) :=
  sub_le_sub (hmourre (P.mulVec ψ)) hQ

end SteklovAudit.GeometricMourreNested
