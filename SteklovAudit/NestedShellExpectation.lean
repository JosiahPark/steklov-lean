import Mathlib
import SteklovAudit.NestedCutoffsFinite

/-!
# Quadratic forms on the shell between nested cutoffs

For consecutive orthogonal projections, the squared norm lost between scales
equals the squared norm on their difference. An observable commuting with the
inner projection satisfies the same splitting. Applying this to a commutator
transfers a lower bound on the shell to a difference of expectations.
The continuum propagation estimate (9.1) and its operator inputs remain open.
-/

namespace SteklovAudit.NestedShellExpectation

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.NestedCutoffsFinite

variable {n : Type*} [Fintype n]

/-- Express the finite real quadratic form as an ordinary dot product. -/
theorem expectation_eq_dotProduct_mulVec (M : Matrix n n ℝ) (v : n → ℝ) :
    expectation M v = dotProduct v (M.mulVec v) := by
  simp only [expectation, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Pull the quadratic form of a projected vector back to the original vector. -/
theorem expectation_mulVec_pullback (M P : Matrix n n ℝ) (ψ : n → ℝ) :
    expectation M (P.mulVec ψ) = dotProduct ψ ((P.transpose * M * P).mulVec ψ) := by
  rw [expectation_eq_dotProduct_mulVec]
  calc
    _ = dotProduct ψ (P.transpose.mulVec (M.mulVec (P.mulVec ψ))) := by
      rw [Matrix.dotProduct_mulVec ψ P.transpose, Matrix.vecMul_transpose]
    _ = _ := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

variable [DecidableEq n] {K : Matrix n n ℝ} {θ : ℝ}

/-- If the observable preserves the inner cutoff and its complement, the loss
of its expectation is exactly its expectation on the discarded shell. -/
theorem nested_shell_expectation (ngc : NestedGoodCutoffs K θ) (k : ℕ)
    (M : Matrix n n ℝ) (ψ : n → ℝ) (hcomm : M * ngc.P (k + 1) = ngc.P (k + 1) * M) :
    expectation M ((ngc.P k).mulVec ψ) - expectation M ((ngc.P (k + 1)).mulVec ψ) =
      expectation M ((ngc.P k - ngc.P (k + 1)).mulVec ψ) := by
  let P := ngc.P k
  let Q := ngc.P (k + 1)
  have hP : P.transpose = P := ngc.hP_sym k
  have hQ : Q.transpose = Q := ngc.hP_sym (k + 1)
  have hQP : Q * P = Q := ngc.hnested k
  have hPQ : P * Q = Q := by
    simpa only [Matrix.transpose_mul, hP, hQ] using congrArg Matrix.transpose hQP
  have hPMQ : P * M * Q = Q * M := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hPQ]
  have hQMP : Q * M * P = Q * M := by
    rw [← hcomm, Matrix.mul_assoc, hQP]
  have hQMQ : Q * M * Q = Q * M := by
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ngc.hP_idem (k + 1)]
  change expectation M (P.mulVec ψ) - expectation M (Q.mulVec ψ) =
    expectation M ((P - Q).mulVec ψ)
  simp only [expectation_mulVec_pullback, Matrix.transpose_sub, hP, hQ]
  rw [← dotProduct_sub, ← Matrix.sub_mulVec]
  congr 2
  rw [sub_mul, mul_sub, sub_mul, sub_mul, hPMQ, hQMP, hQMQ]
  abel

/-- The identity observable gives the exact squared norm lost between two scales. -/
theorem nested_shell_normSq (ngc : NestedGoodCutoffs K θ) (k : ℕ) (ψ : n → ℝ) :
    normSq ((ngc.P k).mulVec ψ) - normSq ((ngc.P (k + 1)).mulVec ψ) =
      normSq ((ngc.P k - ngc.P (k + 1)).mulVec ψ) := by
  simpa only [expectation_eq_dotProduct_mulVec, Matrix.one_mulVec, dotProduct, normSq, pow_two] using
    nested_shell_expectation ngc k 1 ψ (by simp)

/-- A lower bound on the discarded shell controls the difference between
the two nested expectations when the commutator commutes with the inner cutoff. -/
theorem nested_shell_rate (ngc : NestedGoodCutoffs K θ) (k : ℕ)
    (H A : Matrix n n ℝ) (ψ : n → ℝ) (c : ℝ)
    (hcomm : (H * A - A * H) * ngc.P (k + 1) = ngc.P (k + 1) * (H * A - A * H))
    (hshell : c * normSq ((ngc.P k - ngc.P (k + 1)).mulVec ψ) ≤
      expectation (H * A - A * H) ((ngc.P k - ngc.P (k + 1)).mulVec ψ)) :
    c * (normSq ((ngc.P k).mulVec ψ) - normSq ((ngc.P (k + 1)).mulVec ψ)) ≤
      expectation (H * A - A * H) ((ngc.P k).mulVec ψ) -
        expectation (H * A - A * H) ((ngc.P (k + 1)).mulVec ψ) := by
  rw [nested_shell_normSq, nested_shell_expectation ngc k _ ψ hcomm]
  exact hshell

end SteklovAudit.NestedShellExpectation
