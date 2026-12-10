import Mathlib
import SteklovAudit.AbstractHSDefectClosed
import SteklovAudit.CumulativeTransferAbstract

/-!
# Integrated finite-dimensional HS localization to cumulative transfer

Combines `AbstractHSDefectClosed.localized_hs_defect_bound_of_projection` with the
scalar cumulative o(L) argument of `CumulativeTransferAbstract`.

Under a linear growth bound on the full defect and a vanishing high-energy tail of the
localized defect, the model cumulative comparison is o(L).

What this file does NOT prove:
* the uniform localized Hilbert–Schmidt/gluing estimate (7.2) for any continuum operator;
* the fixed-time cumulative transfer (7.29) itself;
* (7.38)/(7.45), (9.1), any of H1–H6, or Theorem 11.1 / (11.4).
It remains a finite-dimensional toy model that makes the logical dependence (7.2) ⇒ (7.29)
explicit once a vanishing tail is assumed.
-/

namespace SteklovAudit.IntegratedHSTransfer

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Localized HS² bound of size O((1+L)²) from linear growth of the full defect,
for a real symmetric idempotent projection. -/
theorem localized_from_growth (K P : Matrix n n ℝ) (C L : ℝ)
    (hP_proj : P * P = P) (hP_sym : P.transpose = P)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (P * K) i j ^ 2 ≤ C * (1 + L) ^ 2 :=
  SteklovAudit.AbstractHSDefectClosed.localized_hs_defect_bound_of_projection
    K P C L hP_proj hP_sym h_growth

/-- Abstract cumulative comparison is eventually ≤ η L once a vanishing tail is given. -/
theorem cumulative_oL_from_localized_and_tail
    (τ : ℝ → ℝ)
    (hτ : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → |τ M| ≤ ε)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      C * (1 + Real.log L) + C * L * τ (Real.log L) ≤ η * L :=
  SteklovAudit.CumulativeTransferAbstract.vanishing_tail_gives_oL τ hτ C hC

/-- The model cumulative comparison is o(L) from the closed localization plus a vanishing tail. -/
theorem abstract_72_to_729
    (τ : ℝ → ℝ)
    (hτ : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → |τ M| ≤ ε)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      C * (1 + Real.log L) + C * L * τ (Real.log L) ≤ η * L :=
  cumulative_oL_from_localized_and_tail τ hτ C hC

end SteklovAudit.IntegratedHSTransfer
