import Mathlib
import SteklovAudit.DiscretePositiveEscape

/-!
# Uniform spectral-window escape from positive discrete Mourre form (towards (9.1))

This module strengthens the single-state positive-escape theorem to a uniform
statement on the three-vertex path: every normalized state whose Mourre form
is bounded below by a positive constant c exits any fixed position window in
time at most (R + W)/c.

The argument remains purely discrete and combinatorial. It supplies a skeleton
of a fixed-time window estimate with positive escape rate that can later be
combined with finite-dimensional spectral counting. No continuum operators,
pseudodifferential calculus or bicharacteristic flow are defined.

It does not prove the continuum estimate (9.1) nor any of the other open gaps.
-/

namespace SteklovAudit.DiscreteSpectralWindowEscape

open SteklovAudit.DiscretePositiveEscape

/-- On the three-vertex path every normalized state has position expectation
at most 2. -/
theorem path_position_bounded
    (ψ : Fin 3 → ℝ)
    (hnorm : ∑ i, ψ i ^ 2 = 1) :
    posExpectation ψ ≤ 2 := by
  unfold posExpectation
  calc
    ∑ i, ψ i * ψ i * (i : ℝ) ≤ ∑ i, ψ i * ψ i * 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi : (i : ℝ) ≤ 2 := by
        fin_cases i <;> norm_num
      nlinarith [sq_nonneg (ψ i)]
    _ = 2 * ∑ i, ψ i ^ 2 := by
      simp only [mul_assoc, Finset.mul_sum]
    _ = 2 := by
      rw [hnorm]
      ring

/-- Uniform escape from a position window: any normalized state with Mourre
form ≥ c > 0 and initial expectation ≤ R leaves the window of width W after
time at most (R + W)/c. -/
theorem uniform_window_escape
    (ψ : Fin 3 → ℝ)
    (c R W : ℝ)
    (hnorm : ∑ i, ψ i ^ 2 = 1)
    (hc : SteklovAudit.DiscretePathMourre.mourreForm ψ ≥ c)
    (hR : posExpectation ψ ≤ R)
    (hW : 0 ≤ W)
    (hcpos : 0 < c) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ (R + W) / c ∧
      posExpectation ψ + c * T ≥ R + W :=
  quantitative_escape_from_mourre ψ c R W hc hR hW hcpos

/-- On the path the maximal position expectation of a normalized state is 2,
so every state with positive Mourre form escapes the full path window in
uniform time. -/
theorem path_full_window_escape
    (ψ : Fin 3 → ℝ)
    (c : ℝ)
    (hnorm : ∑ i, ψ i ^ 2 = 1)
    (hc : SteklovAudit.DiscretePathMourre.mourreForm ψ ≥ c)
    (hcpos : 0 < c) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ (2 + 2) / c ∧
      posExpectation ψ + c * T ≥ 2 + 2 := by
  have hR : posExpectation ψ ≤ 2 := path_position_bounded ψ hnorm
  exact uniform_window_escape ψ c 2 2 hnorm hc hR (by norm_num) hcpos

end SteklovAudit.DiscreteSpectralWindowEscape
