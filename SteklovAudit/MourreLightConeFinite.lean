import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.DiscretePropagationModel
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Mourre-controlled discrete light-cone for nested cutoffs

For a unit state, a commutator lower bound θ gives a lower bound θ·T after
multiplication by a nonnegative time T. For 0 ≤ θ ≤ 1 the integer radius
⌊θ·t⌋ lies inside the unit-speed cone defined by `discrete_evol`.
The nested-cutoff and geometric-sum estimates keep their respective
contraction and scale assumptions. Continuum propagation in (9.1) remains open.
-/

namespace SteklovAudit.MourreLightConeFinite

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.DiscretePropagationModel
open SteklovAudit.FiniteDomainPropagationAbstract

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Scale the unit-state commutator lower bound by a nonnegative time. -/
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
noncomputable def mourre_radius (θ : ℝ) (t : ℕ) : ℕ :=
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
  have hbound : (mourre_radius θ t : ℝ) ≤ (t : ℝ) := hrad.trans hθt
  exact hx.trans (by exact_mod_cast hbound)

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
