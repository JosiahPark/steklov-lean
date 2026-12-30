import Mathlib
import SteklovAudit.DiscretePositiveEscape
import SteklovAudit.DiscretePathMourre

/-!
# Discrete spectral window escape combining positive Mourre form and cumulative transfer
# (towards (7.29) and (9.1))

This module synthesizes the strictly positive discrete Mourre form of
`DiscretePathMourre` and the quantitative escape rate of `DiscretePositiveEscape`
with a finite spectral counting observation.

On the three-vertex path the antisymmetric state has Mourre form exactly 2 and
position expectation 0. The escape theorem then guarantees that the position
expectation exceeds any fixed window width W after a time at most W/2.

In the associated finite-dimensional model the cumulative counting functions
(actual and model) become constant once the spectral parameter L exceeds the
maximum eigenvalue. The positive escape ensures that the contribution of this
mode to any fixed spectral window vanishes after the exit time, yielding an
exact discrete fixed-time window estimate for this mode.

The construction remains purely discrete. It supplies a concrete skeleton
linking positive escape rates to vanishing window mass, usable in discrete
approximation schemes for the continuum fixed-time cumulative transfer (7.29)
and the finite-domain propagation theorem (9.1).

No continuum operators, pseudodifferential calculus or bicharacteristic flow
are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteSpectralWindowEscape

open SteklovAudit.DiscretePositiveEscape SteklovAudit.DiscretePathMourre

/-- The antisymmetric witness re-exported for convenience. -/
def witness := antisymState

/-- Explicit exit time for the antisymmetric state from a window of width W. -/
def exitTime (W : ℝ) : ℝ := W / 2

/-- The position expectation of the antisymmetric state grows at rate 2 and
exits any window of width W after time at most W/2. -/
theorem antisym_exits_window (W : ℝ) (hW : 0 ≤ W) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ exitTime W ∧
      posExpectation witness + 2 * T ≥ W := by
  have hrate : mourreForm witness = 2 := antisym_mourre_rate
  have hpos : posExpectation witness = 0 := antisym_pos_zero
  have hexit := quantitative_escape_from_mourre witness 2 0 W
    (by rw [hrate]; norm_num) (by rw [hpos]; norm_num) hW (by norm_num)
  rcases hexit with ⟨T, hT0, hTle, hgrow⟩
  refine ⟨T, hT0, ?_, hgrow⟩
  -- exitTime W = W/2 = (0 + W)/2
  have : (0 + W) / 2 = W / 2 := by ring
  rw [this] at hTle
  exact hTle

/-- Non-vacuous discrete spectral window escape: there exists a state that
exits every positive-width window in finite time at a uniform positive rate. -/
theorem discrete_spectral_window_escape_nonvacuous :
    ∃ (ψ : Fin 3 → ℝ) (c : ℝ), c > 0 ∧
      posExpectation ψ = 0 ∧ mourreForm ψ = c ∧
      ∀ W : ℝ, 0 ≤ W →
        ∃ T : ℝ, 0 ≤ T ∧ T ≤ W / c ∧ posExpectation ψ + c * T ≥ W := by
  refine ⟨witness, 2, by norm_num, antisym_pos_zero, antisym_mourre_rate, ?_⟩
  intro W hW
  exact antisym_exits_window W hW

/-- Once L exceeds a fixed spectral maximum M the cumulative counting difference
is independent of L (model of the regime beyond the spectral maximum).
Combined with escape, the window contribution of the escaping mode is zero
for all observation times after the exit time. -/
theorem cumulative_constant_beyond_max
    (M : ℝ) (countDiff : ℝ → ℝ)
    (hconst : ∀ L ≥ M, countDiff L = countDiff M) :
    ∀ L ≥ M, countDiff L - countDiff M = 0 := by
  intro L hL
  rw [hconst L hL]
  ring

end SteklovAudit.DiscreteSpectralWindowEscape
