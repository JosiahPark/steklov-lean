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
  have h_inj : Function.Injective (Fin.castLE hNM) := Fin.castLE_injective hNM
  calc
    ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2
        = ∑ k : Fin N, (sampledIntegrand M α h0 hπ (Fin.castLE hNM k)) ^ 2 := by
      congr 1
      ext k
      rw [sampledIntegrand_castLE]
    _ = ∑ j in Finset.image (Fin.castLE hNM) Finset.univ,
          (sampledIntegrand M α h0 hπ j) ^ 2 := by
      rw [Finset.sum_image h_inj]
    _ ≤ ∑ j : Fin M, (sampledIntegrand M α h0 hπ j) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.subset_univ _
      · intro j _ _
        exact sq_nonneg _

/-- A single constant works for all truncations up to a fixed N_max. -/
theorem uniform_cutoff_constant
    (Nmax : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, N ≤ Nmax →
        ∀ L ≥ 0,
          ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤ C * (1 + L) ^ 2 := by
  -- S(N) is nondecreasing, so S(N) ≤ S(Nmax) for N ≤ Nmax; take C = max(S(Nmax), 1)
  let Smax := ∑ k : Fin Nmax, (sampledIntegrand Nmax α h0 hπ k) ^ 2
  use max Smax 1
  constructor
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
  · intro N hN L hL
    have hS : ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤ Smax :=
      frobenius_sq_mono N Nmax hN α h0 hπ
    have h1 : 1 ≤ (1 + L) ^ 2 := by nlinarith [sq_nonneg L]
    calc
      ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 ≤ Smax := hS
      _ ≤ max Smax 1 := le_max_left _ _
      _ ≤ max Smax 1 * (1 + L) ^ 2 := by
        nlinarith [h1, le_max_right Smax 1]

end SteklovAudit.SquaredPartialSumMono
