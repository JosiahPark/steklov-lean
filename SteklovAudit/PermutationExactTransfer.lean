import Mathlib
import SteklovAudit.FiniteDimCumulativeTransfer

/-!
# Exact cumulative transfer for permutation intertwiners (towards (7.29))

This module discharges the zero-defect reindexing in a fully rigorous special case:
when the intertwiner is the matrix of a bijection σ : n ↔ m that matches eigenvalues exactly
(a i = b (σ i)) and the weights are transported by the same bijection (q i = r (σ i)).

In this situation K = 0 and the local and model counting functions agree for every L.
The argument is a direct reindexing of finite sums; no continuum operators are involved.

It does **not** prove the general zero-defect case of `zero_defect_exact_transfer`,
nor the continuum estimates (7.2), (7.29), (7.38)/(7.45) or (9.1).
It only certifies that exact matching of discrete spectra via a permutation yields
identical cumulative counts, isolating the remaining difficulty to non-bijective
or multiplicity-mismatched supports.
-/

namespace SteklovAudit.PermutationExactTransfer

open Finset Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- A permutation intertwiner: bijection σ with matching eigenvalues and the corresponding
permutation matrix as J. -/
structure PermutationIntertwiner (D : FiniteDimCumulativeTransfer.FiniteSpectralData n m) where
  σ : n ≃ m
  hσ : ∀ i, D.a i = D.b (σ i)
  J : Matrix n m ℝ
  hJ : J = fun i j => if j = σ i then 1 else 0

/-- The associated zero defect. -/
def permDefect (D : FiniteDimCumulativeTransfer.FiniteSpectralData n m)
    (P : PermutationIntertwiner D) : Matrix n m ℝ :=
  Matrix.diagonal D.a * P.J - P.J * Matrix.diagonal D.b

theorem perm_defect_zero
    (D : FiniteDimCumulativeTransfer.FiniteSpectralData n m)
    (P : PermutationIntertwiner D) :
    permDefect D P = 0 := by
  ext i j
  simp [permDefect, P.hJ, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : j = P.σ i
  · subst h
    simp [P.hσ i]
  · simp [h]

/-- Exact equality of counting functions under a permutation intertwiner and transported weights. -/
theorem permutation_exact_transfer
    (D : FiniteDimCumulativeTransfer.FiniteSpectralData n m)
    (P : PermutationIntertwiner D)
    (q : n → ℝ) (r : m → ℝ)
    (hweight : ∀ i, q i = r (P.σ i))
    (L : ℝ) :
    FiniteDimCumulativeTransfer.localCount D L q =
      FiniteDimCumulativeTransfer.modelCount D L r := by
  unfold FiniteDimCumulativeTransfer.localCount FiniteDimCumulativeTransfer.modelCount
  -- Reindex the sum over n via the bijection σ
  have hreindex : ∑ i, (if D.a i ≤ L then (q i) ^ 2 else 0) =
      ∑ j, (if D.b j ≤ L then (r j) ^ 2 else 0) := by
    -- Use the equivalence σ to reindex
    rw [← Equiv.sum_comp P.σ]
    congr 1
    ext i
    rw [P.hσ i, hweight i]
    rfl
  exact hreindex

/-- The permutation intertwiner satisfies the Intertwiner structure with C = 0. -/
def toIntertwiner (D : FiniteDimCumulativeTransfer.FiniteSpectralData n m)
    (P : PermutationIntertwiner D) :
    FiniteDimCumulativeTransfer.Intertwiner D where
  J := P.J
  K := 0
  hK := by
    rw [← perm_defect_zero D P]
    rfl
  hHS := by simp
  C := 0
  hC := le_rfl

end SteklovAudit.PermutationExactTransfer
