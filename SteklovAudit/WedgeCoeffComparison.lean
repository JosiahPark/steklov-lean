import Mathlib
import SteklovAudit.CumulativeTransferAbstract
import SteklovAudit.DiscreteHSCumulative

/-!
# Finite-dimensional model of the wedge coefficient comparison (towards (7.38)/(7.45))

This module supplies a non-vacuous discrete spectral-coordinate instantiation of the
comparison between a dihedral angle α and the flat angle π that appears in the linear
coefficient of the local edge formula.

* The flat model has vanishing defect (rank-zero).
* The wedge model is the rank-one defect of `DiscreteHSCumulative`.
* Their difference therefore has squared Frobenius norm exactly 1, furnishing an
  explicit positive coefficient.
* Under the same exponentially vanishing high-energy tail, the abstract cumulative
  transfer lemma yields an o(L) comparison, which is the discrete analogue of the
  passage from a localized HS bound to the cumulative statement (7.45).

This remains a pure finite-dimensional toy model. It does not define any
Dirichlet-to-Neumann operator, does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1, and does not identify
the scalar dihedral integral with a trace-class difference of operators.
-/

namespace SteklovAudit.WedgeCoeffComparison

open SteklovAudit.CumulativeTransferAbstract
open SteklovAudit.DiscreteHSCumulative

/-- Flat (π) model defect: identically zero. -/
def flatDefect {n : Type*} [Fintype n] [DecidableEq n] [Zero n] : Matrix n n ℝ :=
  fun _ _ => 0

/-- The squared Frobenius norm of the flat defect is zero. -/
theorem flat_frobenius_sq {n : Type*} [Fintype n] [DecidableEq n] [Zero n] :
    ∑ i : n, ∑ j : n, (flatDefect i j) ^ 2 = 0 := by
  simp [flatDefect]

/-- Difference of wedge (rank-one) and flat defects. -/
def wedgeMinusFlat {n : Type*} [Fintype n] [DecidableEq n] [Zero n] : Matrix n n ℝ :=
  rankOneDefect - flatDefect

/-- The difference has squared Frobenius norm exactly 1 (the model coefficient). -/
theorem wedgeMinusFlat_frobenius_sq {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    ∑ i : n, ∑ j : n, (wedgeMinusFlat i j) ^ 2 = 1 := by
  simp [wedgeMinusFlat, flatDefect, rankOne_frobenius_sq h0]

/-- Linear growth bound for the coefficient difference (model of (7.2)-style estimate). -/
theorem wedgeMinusFlat_linear_growth {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) (L : ℝ) (hL : 0 ≤ L) :
    ∑ i : n, ∑ j : n, (wedgeMinusFlat i j) ^ 2 ≤ (1 + L) ^ 2 := by
  rw [wedgeMinusFlat_frobenius_sq h0]
  nlinarith [sq_nonneg L]

/-- Model cumulative comparison is o(L) under the vanishing tail (discrete (7.29)/(7.45)). -/
theorem wedge_cumulative_oL (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C * (1 + Real.log L) + C * L * expTail (Real.log L) ≤ η * L :=
  vanishing_tail_gives_oL expTail expTail_vanishes C hC

/-- Explicit non-zero model coefficient (analogue of c_α - c_π > 0). -/
theorem model_coefficient_positive {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    0 < ∑ i : n, ∑ j : n, (wedgeMinusFlat i j) ^ 2 := by
  rw [wedgeMinusFlat_frobenius_sq h0]
  norm_num

end SteklovAudit.WedgeCoeffComparison
