import Mathlib

/-!
# Abstract skeleton for the finite-domain propagation theorem (9.1)

Packages the logical structure used in the multi-scale propagation argument of §9:
finite-speed support of evolved data and a summable geometric error budget per scale.

All analytic content (bicharacteristic flow, Mourre estimates, pseudodifferential calculus,
actual support theorems for face waves) remains named hypotheses.

What this file does NOT prove:
* the finite-domain propagation theorem (9.1) itself;
* any microlocal estimate on the tetrahedron or a model wedge;
* (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1 / (11.4).
It is a pure logical skeleton that can later be discharged once continuum tools are introduced.
-/

namespace SteklovAudit.FiniteDomainPropagationAbstract

/-- Finite-speed support: the evolved set at time t lies inside the light cone of radius speed·|t|. -/
def FiniteSpeedSupport (evol : ℝ → Set ℝ) (speed : ℝ) : Prop :=
  ∀ t : ℝ, ∀ x : ℝ, x ∈ evol t → |x| ≤ speed * |t|

/-- Immediate reflection/transmission support for incident face waves (named hypothesis). -/
def ImmediateSupport (support : Prop) : Prop := support

/-- Under geometric decay of per-scale errors the total multi-scale remainder is bounded independently of the number of scales. -/
theorem multi_scale_error_bounded
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, C * r ^ k ≤ C / (1 - r) :=
  by
    intro n
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]
    nlinarith [mul_nonneg hC (pow_nonneg hr n)]

/-- Exact unused error budget after the first `n` scales. -/
theorem multi_scale_error_remainder (C r : ℝ) (hr1 : r < 1) (n : ℕ) :
    C / (1 - r) - (∑ k ∈ Finset.range n, C * r ^ k) = C * r ^ n / (1 - r) := by
  apply (eq_div_iff (sub_pos.mpr hr1).ne').2
  rw [sub_mul, div_mul_cancel₀ _ (sub_pos.mpr hr1).ne', ← Finset.mul_sum,
    mul_assoc, geom_sum_mul_neg]
  ring

/-- Finite-speed support plus a summable multi-scale budget implies a uniform total propagation error bound (abstract form). -/
theorem abstract_propagation_error_bound
    (evol : ℝ → Set ℝ) (speed : ℝ) (hfs : FiniteSpeedSupport evol speed)
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, C * r ^ k ≤ C / (1 - r) :=
  fun n => multi_scale_error_bounded C r hr hr1 hC n

end SteklovAudit.FiniteDomainPropagationAbstract
