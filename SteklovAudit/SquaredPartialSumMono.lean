import Mathlib
import SteklovAudit.MultiEntryDihedralModel

/-!
# Monotonicity of the squared partial sum of dihedral samples under truncation

This module proves that the squared Frobenius norm of the multi-entry sampled defect
(the sum of squares of the first N integrand samples) is nondecreasing in the truncation
level N. Combined with the fixed-N uniform growth bound, this permits a single constant
C working simultaneously for all cutoffs N ≤ N_max.

It remains a pure finite-dimensional spectral-coordinate model. It does not define
any Dirichlet-to-Neumann operator, does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1, and does not identify the
scalar integral with a trace-class difference of operators.
-/

namespace SteklovAudit.SquaredPartialSumMono

open SteklovAudit.MultiEntryDihedralModel

/-- The sampled integrand value depends only on the integer index, not on the ambient Fin size. -/
lemma sampledIntegrand_castLE
    (N M : ℕ) (hNM : N ≤ M) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) (k : Fin N) :
    sampledIntegrand M α h0 hπ (Fin.castLE hNM k) =
      sampledIntegrand N α h0 hπ k := by
  simp [sampledIntegrand, Fin.val_castLE]

/-- Squared Frobenius norm (sum of squares of samples) is nondecreasing under truncation. -/
theorem frobenius_sq_mono
    (N M : ℕ) (hNM : N ≤ M) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤
      ∑ j : Fin M, (sampledIntegrand M α h0 hπ j) ^ 2 := by
  -- Reindex the left-hand sum via the order embedding Fin.castLE
  have h_inj : Function.Injective (Fin.castLE hNM) := Fin.castLE_injective hNM
  rw [← Finset.sum_image h_inj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.subset_univ _
  · intro j _ _
    exact sq_nonneg _
  · intro j hj
    obtain ⟨k, hk, hjk⟩ := Finset.mem_image.mp hj
    rw [← hjk, sampledIntegrand_castLE N M hNM α h0 hπ k]

end SteklovAudit.SquaredPartialSumMono
