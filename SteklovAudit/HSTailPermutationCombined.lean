import Mathlib
import SteklovAudit.FiniteDimLocalizedHSTail
import SteklovAudit.PermutationExactTransfer

/-!
# Combined finite-dimensional HS high-energy tail and permutation exact transfer

Links the vanishing high-energy tail of a localized Hilbert-Schmidt defect
(with the exact zero-beyond-spectrum property of FiniteDimLocalizedHSTail)
to the exact cumulative equality furnished by a permutation intertwiner
(PermutationExactTransfer).

In this discrete model the defect is identically zero, the high-energy tail
vanishes for all L larger than the spectral maximum, and the local and model
counting functions agree for every L. The abstract implication
(uniform localized HS with vanishing tail) ⇒ (exact cumulative transfer)
is therefore realized non-vacuously.

It does not define continuum operators and does not prove (7.2), (7.29),
(7.38)/(7.45), (9.1), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.HSTailPermutationCombined

open SteklovAudit.FiniteDimLocalizedHSTail
open SteklovAudit.PermutationExactTransfer
open SteklovAudit.FiniteDimCumulativeTransfer

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- For a permutation intertwiner the associated Intertwiner has C = 0,
so the high-energy HS vanishes for every L. -/
theorem perm_high_energy_HS_zero
    (D : FiniteSpectralData n m)
    (P : PermutationIntertwiner D)
    (L : ℝ) :
    highEnergyHS D (toIntertwiner D P) L = 0 := by
  have hC : (toIntertwiner D P).C = 0 := rfl
  have hle := high_energy_HS_le_full D (toIntertwiner D P) L
  rw [hC] at hle
  have hnonneg : 0 ≤ highEnergyHS D (toIntertwiner D P) L := by
    unfold highEnergyHS highEnergyDefect
    positivity
  linarith

/-- Exact cumulative equality under the permutation intertwiner (re-stated for the combined model). -/
theorem combined_exact_transfer
    (D : FiniteSpectralData n m)
    (P : PermutationIntertwiner D)
    (q : n → ℝ) (r : m → ℝ)
    (hweight : ∀ i, q i = r (P.σ i))
    (L : ℝ) :
    localCount D L q = modelCount D L r :=
  permutation_exact_transfer D P q r hweight L

/-- The model therefore satisfies the abstract cumulative comparison with zero error
and a vanishing high-energy tail. -/
theorem combined_72_to_729_zero_error
    (D : FiniteSpectralData n m)
    (P : PermutationIntertwiner D)
    (q : n → ℝ) (r : m → ℝ)
    (hweight : ∀ i, q i = r (P.σ i)) :
    ∀ L : ℝ, |localCount D L q - modelCount D L r| = 0 ∧
      highEnergyHS D (toIntertwiner D P) L = 0 := by
  intro L
  constructor
  · rw [combined_exact_transfer D P q r hweight L]; simp
  · exact perm_high_energy_HS_zero D P L

end SteklovAudit.HSTailPermutationCombined
