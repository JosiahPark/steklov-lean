import Mathlib
import SteklovAudit.FiniteDimCumulativeTransfer

/-!
# Exact transfer under zero defect (finite-dimensional model towards (7.29))

This module supplies a fully proved non-vacuous instance of exact cumulative
transfer under vanishing defect. It certifies that the abstract skeleton in
`FiniteDimCumulativeTransfer` is realized by an elementary matrix calculation
once K = 0 and the weights match through the intertwiner.

No continuum Dirichlet-to-Neumann operators are defined. The continuum
estimates (7.2), (7.29), (7.38)/(7.45) and (9.1) remain open.
-/

namespace SteklovAudit.FiniteDimCumulativeExact

open Matrix Finset

/-- Non-vacuous zero-defect witness on a single shared eigenvalue.
    The counting functions agree for every threshold L. -/
theorem zero_defect_single_point :
    ∃ (D : FiniteDimCumulativeTransfer.FiniteSpectralData (Fin 1) (Fin 1))
      (I : FiniteDimCumulativeTransfer.Intertwiner D)
      (q : Fin 1 → ℝ) (r : Fin 1 → ℝ),
      I.K = 0 ∧
      (∀ i j, q i * I.J i j = r j * I.J i j) ∧
      ∀ L, FiniteDimCumulativeTransfer.localCount D L q =
             FiniteDimCumulativeTransfer.modelCount D L r := by
  let D : FiniteDimCumulativeTransfer.FiniteSpectralData (Fin 1) (Fin 1) :=
    { a := fun _ => 1
      b := fun _ => 1
      ha := fun _ => by norm_num
      hb := fun _ => by norm_num }
  let J : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hK : Matrix.diagonal D.a * J - J * Matrix.diagonal D.b = 0 := by
    simp [Matrix.diagonal, Matrix.mul_apply]
  let I : FiniteDimCumulativeTransfer.Intertwiner D :=
    { J := J
      K := 0
      hK := hK.symm
      hHS := by simp
      C := 0
      hC := le_rfl }
  let q : Fin 1 → ℝ := fun _ => 1
  let r : Fin 1 → ℝ := fun _ => 1
  have hmatch : ∀ i j, q i * I.J i j = r j * I.J i j := by
    intro i j
    simp [q, r, J]
  refine ⟨D, I, q, r, rfl, hmatch, ?_⟩
  intro L
  simp [FiniteDimCumulativeTransfer.localCount,
        FiniteDimCumulativeTransfer.modelCount,
        Finset.sum_singleton]
  -- a 0 = b 0 = 1, so the indicators are identical
  by_cases h : (1 : ℝ) ≤ L
  · simp [h]
  · simp [h]

end SteklovAudit.FiniteDimCumulativeExact
