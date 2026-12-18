import Mathlib
import SteklovAudit.CumulativeTransferAbstract
import SteklovAudit.DiscreteHSCumulative
import SteklovAudit.MainConditional
import SteklovAudit.DihedralSanity

/-!
# Multi-entry discrete model of the dihedral coefficient via sampled integrand (towards (7.38)/(7.45))

This module supplies a non-vacuous multi-entry finite-dimensional spectral-coordinate
instantiation that links a truncated partial sum of the dihedral integrand (1.4)
to a positive model coefficient and an o(L) cumulative comparison.

* On Fin N, sample points v_k = (k+1 : ℝ).
* Each diagonal entry is the positive integrand value at that point (for fixed α in (0,π)).
* The squared Frobenius norm of the resulting diagonal defect is the sum of squares of the samples,
  which is strictly positive for N ≥ 1.
* Under the exponentially vanishing high-energy tail, the abstract cumulative transfer yields o(L).

This remains a pure finite-dimensional toy model complementary to the rank-one and wedge modules.
It does not define any Dirichlet-to-Neumann operator, does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1, and does not identify the scalar integral
with a trace-class difference of operators.
-/

namespace SteklovAudit.MultiEntryDihedralModel

open SteklovAudit.CumulativeTransferAbstract
open SteklovAudit.DiscreteHSCumulative
open SteklovAudit.MainConditional

/-- Sampled integrand values on Fin N at integer points v = k+1. -/
noncomputable def sampledIntegrand (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi)
    (k : Fin N) : ℝ :=
  Real.sinh ((Real.pi - α) * ((k.val + 1 : ℕ) : ℝ)) /
    (Real.cosh (Real.pi * ((k.val + 1 : ℕ) : ℝ)) * Real.sinh (α * ((k.val + 1 : ℕ) : ℝ)))

/-- Diagonal multi-entry defect whose nonzero entries are the sampled integrands. -/
noncomputable def multiEntryDefect (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i = j then sampledIntegrand N α h0 hπ i else 0

/-- Each sample is strictly positive. -/
theorem sampled_pos (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) (k : Fin N) :
    0 < sampledIntegrand N α h0 hπ k := by
  have hv : 0 < ((k.val + 1 : ℕ) : ℝ) := by
    norm_cast
    exact Nat.succ_pos k.val
  exact SteklovAudit.DihedralSanity.integrand_pos α _ h0 hπ hv

/-- The squared Frobenius norm is the sum of squares of the positive samples. -/
theorem multiEntry_frobenius_sq (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 =
      ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2 := by
  simp [multiEntryDefect, Finset.sum_ite_eq', Finset.sum_const_zero]

/-- The squared Frobenius norm is strictly positive for N ≥ 1. -/
theorem multiEntry_frobenius_sq_pos (N : ℕ) (hN : 0 < N) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    0 < ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 := by
  rw [multiEntry_frobenius_sq]
  have hpos : 0 < (sampledIntegrand N α h0 hπ ⟨0, hN⟩) ^ 2 :=
    sq_pos_of_pos (sampled_pos N α h0 hπ ⟨0, hN⟩)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, hpos⟩

/-- Linear growth bound (model of localized HS estimate). The sum of squares S is a fixed
    nonnegative constant (for fixed N, α), hence S ≤ max(S, 1) * (1 + L)^2 for all L ≥ 0. -/
theorem multiEntry_linear_growth (N : ℕ) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 ≤ C * (1 + L) ^ 2 := by
  rw [multiEntry_frobenius_sq]
  let S := ∑ k : Fin N, (sampledIntegrand N α h0 hπ k) ^ 2
  use max S 1
  constructor
  · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right S 1)
  · have hS : S ≤ max S 1 := le_max_left _ _
    have h1 : 1 ≤ (1 + L) ^ 2 := by
      nlinarith [sq_nonneg L]
    calc
      S ≤ max S 1 := hS
      _ ≤ max S 1 * (1 + L) ^ 2 := by
        calc
          max S 1 = max S 1 * 1 := by ring
          _ ≤ max S 1 * (1 + L) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right S 1))

/-- Model cumulative comparison is o(L) under the vanishing tail. -/
theorem multiEntry_cumulative_oL (C : ℝ) (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C * (1 + Real.log L) + C * L * expTail (Real.log L) ≤ η * L :=
  vanishing_tail_gives_oL expTail expTail_vanishes C hC

/-- Explicit positive model coefficient from the multi-entry defect (analogue of truncated c_α). -/
theorem model_coefficient_positive (N : ℕ) (hN : 0 < N) (α : ℝ) (h0 : 0 < α) (hπ : α < Real.pi) :
    0 < ∑ i : Fin N, ∑ j : Fin N, (multiEntryDefect N α h0 hπ i j) ^ 2 :=
  multiEntry_frobenius_sq_pos N hN α h0 hπ

end SteklovAudit.MultiEntryDihedralModel
