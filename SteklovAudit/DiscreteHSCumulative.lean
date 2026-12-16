import Mathlib
import SteklovAudit.CumulativeTransferAbstract

/-!
# Discrete rank-one defect with explicit vanishing tail for cumulative transfer

Concrete finite-dimensional example illustrating the passage from a uniform
localized Hilbert–Schmidt bound of size O(1 + L) to an o(L) cumulative error
once a vanishing high-energy tail is present.

The defect is the rank-one matrix with a single entry 1; its Frobenius norm
is exactly 1, hence certainly O(1 + L). The model tail is the exponential
decay exp(-M), which vanishes at infinity. The abstract vanishing-tail lemma
then yields the o(L) statement.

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
  have hterm : ∀ i j : n, (rankOneDefect i j) ^ 2 = if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    simp only [rankOneDefect]
    split_ifs <;> norm_num
  simp only [hterm]
  have hsum : ∑ i : n, ∑ j : n, (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) = 1 := by
    calc
      ∑ i, ∑ j, (if i = 0 ∧ j = 0 then 1 else 0) =
          ∑ i, (if i = 0 then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = 0
            · simp [hi, Finset.sum_boole, Finset.card_singleton]
            · simp [hi]
      _ = 1 := by
            simp [Finset.sum_boole, Finset.card_singleton, h0]
  exact hsum

/-- Linear growth bound (the O(1 + L) of the abstract localized HS estimate). -/
theorem rankOne_linear_growth {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) (L : ℝ) (hL : 0 ≤ L) :
    ∑ i : n, ∑ j : n, (rankOneDefect i j) ^ 2 ≤ (1 + L) ^ 2 := by
  rw [rankOne_frobenius_sq h0]
  nlinarith [hL, sq_nonneg (1 + L)]

/-- Exponentially vanishing high-energy tail. -/
noncomputable def expTail (M : ℝ) : ℝ := Real.exp (-M)

/-- The exponential tail vanishes at infinity. -/
theorem expTail_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, |expTail M| ≤ ε := by
  intro ε hε
  use -Real.log ε
  intro M hM
  have hpos : 0 ≤ Real.exp (-M) := (Real.exp_pos _).le
  rw [abs_of_nonneg hpos]
  have hlog : Real.log ε ≤ -M := by
    linarith
  have : Real.exp (-M) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hlog
  simpa [Real.exp_log hε] using this

/-- On the discrete model the cumulative comparison is o(L). -/
theorem discrete_cumulative_oL (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C * (1 + Real.log L) + C * L * expTail (Real.log L) ≤ η * L :=
  vanishing_tail_gives_oL expTail expTail_vanishes C hC

end SteklovAudit.DiscreteHSCumulative
