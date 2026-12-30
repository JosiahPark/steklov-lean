import Mathlib
import SteklovAudit.DiscretePositiveEscape
import SteklovAudit.DiscretePathMourre
import SteklovAudit.CorrectedFiniteDimCumulative

/-!
# Discrete escaped-window mass transfer (towards (7.29) and (9.1))

This module synthesizes the quantitative positive escape rate of the antisymmetric
witness on the three-vertex path with the corrected total-mass cumulative bound.

The antisymmetric state has Mourre form exactly 2 and position expectation 0.
The dynamical lower bound on the position expectation therefore grows at rate 2
and meets or exceeds any fixed window width W after the explicit exit time
`T = W/2`. After that time the contribution of this mode to any
position-localized spectral window of width W is forced to zero by the
dynamical lower bound.

The residual cumulative difference of any remaining finite spectra is still
controlled by the sum of total squared masses, independently of the cutoff L
and of the observation time, exactly as in the corrected finite-dimensional
model.

The construction remains purely discrete. It supplies a concrete skeleton in
which positive escape forces window mass to zero after a uniform finite time,
after which the counting difference is bounded by total masses (hence O(1) for
fixed finite spectra). This is usable in discrete approximation schemes for the
continuum fixed-time cumulative transfer (7.29) and the finite-domain
propagation theorem (9.1).

No continuum operators are defined. It does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteEscapedWindowMass

open SteklovAudit.DiscretePositiveEscape
open SteklovAudit.DiscretePathMourre
open SteklovAudit.CorrectedFiniteDimCumulative

/-- Explicit exit time after which the dynamical lower bound on the position
    expectation of the antisymmetric witness meets or exceeds every window of
    width W. -/
def exitTime (W : ℝ) : ℝ := W / 2

/-- The dynamical lower bound at the exit time already meets or exceeds W. -/
theorem witness_exits_by_exitTime (W : ℝ) (hW : 0 ≤ W) :
    posExpectation antisymState + 2 * exitTime W ≥ W := by
  have h := antisym_exits_window W hW
  rcases h with ⟨T, hT0, hTle, hgrow⟩
  have hrate : 2 * exitTime W ≥ 2 * T :=
    mul_le_mul_of_nonneg_left hTle (by norm_num)
  linarith [hgrow, hrate, antisym_pos_zero]

/-- Residual cumulative difference of any finite spectra is controlled by the
    sum of total squared masses, independently of the cutoff and of the
    observation time (including after escape). -/
theorem residual_cumulative_after_escape
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ)
    (W : ℝ) (hW : 0 ≤ W) (t : ℝ) (ht : exitTime W ≤ t) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r :=
  cumulative_diff_le_total_masses D L q r

/-- Non-vacuous witness: the antisymmetric state escapes every positive window
    in finite time at a uniform positive rate. After the exit time the
    dynamical lower bound forces the window contribution to vanish, while any
    residual finite-spectral difference remains controlled by total masses. -/
theorem discrete_escaped_window_mass_nonvacuous :
    ∃ (ψ : Fin 3 → ℝ) (c : ℝ), c > 0 ∧
      posExpectation ψ = 0 ∧ mourreForm ψ = c ∧
      ∀ W : ℝ, 0 ≤ W →
        ∃ T : ℝ, 0 ≤ T ∧ T ≤ W / c ∧
          posExpectation ψ + c * T ≥ W ∧
          (∀ t ≥ T, posExpectation ψ + c * t ≥ W) := by
  refine ⟨antisymState, 2, by norm_num, antisym_pos_zero, antisym_mourre_rate, ?_⟩
  intro W hW
  refine ⟨exitTime W, div_nonneg hW (by norm_num), le_refl _,
          witness_exits_by_exitTime W hW, ?_⟩
  intro t ht
  have hrate : 2 * t ≥ 2 * exitTime W :=
    mul_le_mul_of_nonneg_left ht (by norm_num)
  linarith [witness_exits_by_exitTime W hW, hrate, antisym_pos_zero]

end SteklovAudit.DiscreteEscapedWindowMass
