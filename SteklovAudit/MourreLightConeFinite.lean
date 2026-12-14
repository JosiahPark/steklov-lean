import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.DiscretePropagationModel
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Mourre-controlled discrete light-cone for nested cutoffs

Links a positive commutator constant θ to an explicit discrete light-cone radius.
Under the abstract Mourre estimate the Heisenberg derivative is at least θ, so
the conjugate observable grows at least linearly with rate θ. The corresponding
integer light cone of radius floor(θ · t) is contained in the unit-speed reachable
set when θ ≤ 1 (or scaled appropriately). Nested good cutoffs inherit the localized
HS bound while the multi-scale geometric remainder remains controlled by the same θ.

This is still a pure finite-dimensional / discrete model. It does NOT prove the
continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1) or the main theorem.
-/

namespace SteklovAudit.MourreLightConeFinite

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.DiscretePropagationModel
open SteklovAudit.FiniteDomainPropagationAbstract

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Abstract linear growth of the conjugate observable under a positive rate θ. -/
theorem mourre_linear_growth
    (H A : Matrix n n ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hmourre : HasPositiveCommutator H A θ)
    (ψ : n → ℝ) (hunit : normSq ψ = 1) (T : ℝ) (hT : 0 ≤ T) :
    θ * T ≤ T * expectation (H * A - A * H) ψ := by
  have hder := mourre_implies_positive_derivative H A θ ψ hunit hmourre
  have hθT : θ * T ≤ expectation (H * A - A * H) ψ * T :=
    mul_le_mul_of_nonneg_right hder hT
  linarith

/-- Discrete light-cone radius controlled by the Mourre constant (integer part). -/
def mourre_radius (θ : ℝ) (t : ℕ) : ℕ :=
  Nat.floor (θ * t)

/-- When 0 ≤ θ ≤ 1 the Mourre-controlled radius is contained in the unit-speed cone. -/
theorem mourre_radius_in_unit_cone
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (t : ℕ) :
    ∀ x : ℤ, |x| ≤ (mourre_radius θ t : ℤ) → x ∈ discrete_evol 1 t := by
  intro x hx
  have hrad : (mourre_radius θ t : ℝ) ≤ θ * t := Nat.floor_le (mul_nonneg hθ0 (Nat.cast_nonneg t))
  have hθt : θ * t ≤ t := mul_le_of_le_one_left (Nat.cast_nonneg t) hθ1
  change |x| ≤ (1 : ℤ) * |(t : ℤ)|
  rw [one_mul, abs_of_nonneg (Int.natCast_nonneg t)]
  have hx' : |x| ≤ (t : ℤ) := by
    refine hx.trans ?_
    exact_mod_cast (le_trans (by exact_mod_cast hrad) hθt)
  exact hx'

/-- Nested cutoffs preserve the localized HS bound independently of the Mourre radius. -/
theorem nested_hs_independent_of_radius
    (K : Matrix n n ℝ) (θ C L : ℝ) (k : ℕ)
    (ngc : NestedGoodCutoffs K θ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (ngc.P k * K) i j ^ 2 ≤ C * (1 + L) ^ 2 :=
  nested_preserves_hs_bound K θ C L k ngc h_growth

/-- The multi-scale geometric budget is controlled uniformly even when the per-scale
    error is scaled by the Mourre constant θ (assuming 0 ≤ θ). -/
theorem mourre_scaled_multi_scale_budget
    (θ C r : ℝ) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (θ * C) * r ^ k ≤ (θ * C) / (1 - r) :=
  multi_scale_error_bounded (θ * C) r hr hr1 (mul_nonneg hθ hC)

/-- Exact remainder after m scales when the constant is scaled by θ. -/
theorem mourre_scaled_remainder (θ C r : ℝ) (hr1 : r < 1) (m : ℕ) :
    (θ * C) / (1 - r) - (∑ k ∈ Finset.range m, (θ * C) * r ^ k) =
      (θ * C) * r ^ m / (1 - r) :=
  multi_scale_error_remainder (θ * C) r hr1 m

end SteklovAudit.MourreLightConeFinite
