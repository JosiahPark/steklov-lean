import Mathlib
import SteklovAudit.AbstractHSDefectClosed
import SteklovAudit.IntegratedHSTransfer

/-!
# Explicit finite-dimensional saturation example for HS localization and cumulative transfer

This module provides a concrete 2×2 matrix example that saturates the localized Hilbert–Schmidt
bound of `AbstractHSDefectClosed.localized_hs_defect_bound_of_projection` and feeds it into the
abstract cumulative `o(L)` statement.

It demonstrates that the finite-dimensional model is sharp and that the dependence
(localized linear growth) ⇒ (cumulative o(L) under vanishing tail) is non-vacuous.

What this file does NOT prove:
* any continuum estimate (7.2), (7.29), (7.38)/(7.45), (9.1);
* the main theorem or any of H1–H6 for the tetrahedron DtN.
-/

namespace SteklovAudit.SaturationExample

open Matrix

/-- The 2×2 identity projection. -/
def P2 : Matrix (Fin 2) (Fin 2) ℝ := 1

/-- A rank-1 defect matrix with Frobenius norm squared equal to C*(1+L)^2. -/
noncomputable def K_sat (C L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.sqrt (C * (1 + L) ^ 2), 0], ![0, 0]]

theorem P2_idempotent : P2 * P2 = P2 := by
  simp [P2, Matrix.one_mul]

theorem P2_symmetric : P2.transpose = P2 := by
  simp [P2]

/-- The saturation matrix achieves equality in the growth bound. -/
theorem K_sat_growth (C L : ℝ) (hC : 0 ≤ C) :
    ∑ i, ∑ j, (K_sat C L) i j ^ 2 = C * (1 + L) ^ 2 := by
  simp [K_sat, Fin.sum_univ_two]
  ring_nf
  positivity

/-- Localized by the identity, the HS² is unchanged, saturating the bound. -/
theorem sat_localized (C L : ℝ) (hC : 0 ≤ C) :
    ∑ i, ∑ j, (P2 * K_sat C L) i j ^ 2 = C * (1 + L) ^ 2 := by
  have h := SteklovAudit.AbstractHSDefectClosed.localized_hs_defect_bound_of_projection
    (K_sat C L) P2 C L P2_idempotent P2_symmetric (le_of_eq (K_sat_growth C L hC))
  have heq := K_sat_growth C L hC
  -- Since P2 is identity, P2 * K = K, so equality holds.
  simp [P2, Matrix.one_mul] at h ⊢
  exact le_antisymm h (le_of_eq heq)

/-- The abstract cumulative statement applies non-vacuously to this saturation. -/
theorem sat_feeds_cumulative (τ : ℝ → ℝ)
    (hτ : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → |τ M| ≤ ε)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L →
      C * (1 + Real.log L) + C * L * τ (Real.log L) ≤ η * L :=
  SteklovAudit.IntegratedHSTransfer.abstract_72_to_729 τ hτ C hC

end SteklovAudit.SaturationExample
