import Mathlib
import SteklovAudit.CumulativeTransferAbstract

/-!
# Discrete rank-one defect with explicit vanishing tail for cumulative transfer

The matrix has a single nonzero entry of size 1, so its squared Frobenius
norm is exactly 1. For the separately specified scalar tail τ(M) = exp(-M),
the abstract vanishing-tail estimate bounds the cumulative error budget by
ηL for every η > 0 and all sufficiently large L.

This is still a pure finite-dimensional spectral-coordinate model. It does not
prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.DiscreteHSCumulative

open SteklovAudit.CumulativeTransferAbstract

/-- Rank-one defect: the matrix with a 1 in the (0,0) position and zeros elsewhere. -/
def rankOneDefect {n : Type*} [Fintype n] [DecidableEq n] [Zero n] :
    Matrix n n ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- The squared Frobenius norm of the rank-one defect is exactly 1. -/
theorem rankOne_frobenius_sq {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    ∑ i : n, ∑ j : n, (rankOneDefect i j) ^ 2 = 1 := by
  simp [rankOneDefect, ite_and, apply_ite (fun x : ℝ => x ^ 2)]

/-- Linear growth bound (the O(1 + L) of the abstract localized HS estimate). -/
theorem rankOne_linear_growth {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) (L : ℝ) (hL : 0 ≤ L) :
    ∑ i : n, ∑ j : n, (rankOneDefect i j) ^ 2 ≤ (1 + L) ^ 2 := by
  rw [rankOne_frobenius_sq h0]
  nlinarith [sq_nonneg L]

/-- Exponentially vanishing high-energy tail. -/
noncomputable def expTail (M : ℝ) : ℝ := Real.exp (-M)

/-- The exponential tail vanishes at infinity. -/
theorem expTail_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, |expTail M| ≤ ε := by
  intro ε hε
  use -Real.log ε
  intro M hM
  change |Real.exp (-M)| ≤ ε
  rw [abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-M) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- On the discrete model the cumulative comparison is o(L). -/
theorem discrete_cumulative_oL (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C * (1 + Real.log L) + C * L * expTail (Real.log L) ≤ η * L :=
  vanishing_tail_gives_oL expTail expTail_vanishes C hC

end SteklovAudit.DiscreteHSCumulative
