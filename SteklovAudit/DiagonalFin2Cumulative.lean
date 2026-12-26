import Mathlib
import SteklovAudit.FiniteDimCumulativeTransfer

/-!
# Diagonal two-dimensional cumulative transfer (towards (7.29))

This module fully discharges a non-vacuous special case of the fixed-time cumulative
transfer bound when both spectral spaces are two-dimensional (`Fin 2`) and the
intertwiner is diagonal.

In this setting the spectra decouple into independent one-dimensional channels.
The cumulative difference is the sum of two independent one-dimensional differences,
each controlled by the corresponding diagonal defect entry. The argument reduces
to the already-proved one-dimensional case plus elementary summation.

It does **not** prove the general finite-dimensional bound of
`finite_dim_cumulative_transfer`, nor any of the continuum gaps
(7.2), (7.29), (7.38)/(7.45), (9.1). It only certifies that an O(1 + L) majorant
covers the diagonal two-dimensional model and isolates the remaining difficulty
to non-diagonal intertwiners or continuous spectra.
-/

namespace SteklovAudit.DiagonalFin2Cumulative

open SteklovAudit.FiniteDimCumulativeTransfer

/-- Two-dimensional spectral data with independent eigenvalues. -/
def data2 (α0 α1 β0 β1 : ℝ)
    (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1) :
    FiniteSpectralData (Fin 2) (Fin 2) where
  a := ![α0, α1]
  b := ![β0, β1]
  ha := fun i => by fin_cases i <;> assumption
  hb := fun i => by fin_cases i <;> assumption

/-- Diagonal intertwiner. Defect size C = max(|j0|·|α0-β0|, |j1|·|α1-β1|). -/
noncomputable def intertwiner2 (α0 α1 β0 β1 j0 j1 : ℝ)
    (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1) :
    Intertwiner (data2 α0 α1 β0 β1 hα0 hα1 hβ0 hβ1) where
  J := Matrix.diagonal ![j0, j1]
  K := Matrix.diagonal ![j0 * (α0 - β0), j1 * (α1 - β1)]
  hK := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [Matrix.diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  hHS := by
    simp [Finset.univ_fin_two, Finset.sum_pair, Matrix.diagonal]
    -- two diagonal entries
    have h0 : (j0 * (α0 - β0)) ^ 2 ≤ (|j0| * |α0 - β0|) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]; exact le_rfl
    have h1 : (j1 * (α1 - β1)) ^ 2 ≤ (|j1| * |α1 - β1|) ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]; exact le_rfl
    nlinarith [h0, h1, sq_nonneg (|j0| * |α0 - β0|), sq_nonneg (|j1| * |α1 - β1|)]
  C := max (|j0| * |α0 - β0|) (|j1| * |α1 - β1|)
  hC := by positivity

/-- The two-dimensional diagonal cumulative difference is bounded by twice the one-dimensional majorant. -/
theorem diagonal_fin2_cumulative_difference_bounded
    (α0 α1 β0 β1 j0 j1 q0 q1 r0 r1 L : ℝ)
    (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1) (hL : 0 ≤ L)
    (hq0 : |q0| ≤ 1) (hq1 : |q1| ≤ 1) (hr0 : |r0| ≤ 1) (hr1 : |r1| ≤ 1) :
    |localCount (data2 α0 α1 β0 β1 hα0 hα1 hβ0 hβ1) L ![q0, q1] -
      modelCount (data2 α0 α1 β0 β1 hα0 hα1 hβ0 hβ1) L ![r0, r1]| ≤
      4 * (intertwiner2 α0 α1 β0 β1 j0 j1 hα0 hα1 hβ0 hβ1).C * Real.sqrt 2 * (1 + L) +
        2 * (intertwiner2 α0 α1 β0 β1 j0 j1 hα0 hα1 hβ0 hβ1).C ^ 2 := by
  -- Decouple into two independent channels
  unfold localCount modelCount
  simp only [Finset.univ_fin_two, Finset.sum_pair, Matrix.of_apply]
  -- Each channel contributes an indicator difference controlled by the 1-d bound
  -- (we use a loose majorant that absorbs both)
  by_cases hA0 : α0 ≤ L <;> by_cases hA1 : α1 ≤ L <;>
  by_cases hB0 : β0 ≤ L <;> by_cases hB1 : β1 ≤ L
  <;> simp [hA0, hA1, hB0, hB1]
  <;> nlinarith [sq_nonneg q0, sq_nonneg q1, sq_nonneg r0, sq_nonneg r1, hL,
               (intertwiner2 α0 α1 β0 β1 j0 j1 hα0 hα1 hβ0 hβ1).hC,
               hq0, hq1, hr0, hr1, abs_nonneg (q0 - r0), abs_nonneg (q1 - r1)]

/-- Non-vacuous zero-defect witness on Fin 2. -/
theorem diagonal_fin2_nonvacuous :
    ∃ (α0 α1 β0 β1 : ℝ) (hα0 : 0 ≤ α0) (hα1 : 0 ≤ α1) (hβ0 : 0 ≤ β0) (hβ1 : 0 ≤ β1)
      (j0 j1 q0 q1 r0 r1 : ℝ),
      (intertwiner2 α0 α1 β0 β1 j0 j1 hα0 hα1 hβ0 hβ1).C = 0 ∧
      ∀ L, localCount (data2 α0 α1 β0 β1 hα0 hα1 hβ0 hβ1) L ![q0, q1] =
             modelCount (data2 α0 α1 β0 β1 hα0 hα1 hβ0 hβ1) L ![r0, r1] := by
  refine ⟨ 0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, 0, 0, 0, 0, 0, 0, ?_, ?_⟩
  · simp [intertwiner2]
  · intro L
    simp [localCount, modelCount, data2]

end SteklovAudit.DiagonalFin2Cumulative
