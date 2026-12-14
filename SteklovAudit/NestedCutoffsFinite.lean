import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.AbstractHSDefect
import SteklovAudit.FiniteDimGoodFamilyCutoff
import SteklovAudit.ConcreteMourreExample
import SteklovAudit.FiniteDomainPropagationAbstract

/-!
# Nested finite-dimensional cutoffs under good-family contraction

A discrete model of nested cutoffs χ ≺ χ₀ ≺ … that each contract the Hilbert–Schmidt
defect. Under a geometric ratio r < 1 the multi-scale error budget of the abstract
propagation theorem remains uniformly controlled, independently of the number of scales.

This strengthens the finite-dimensional skeleton linking the localized HS control of (7.2)
to the multi-scale geometric remainder of (9.1). It remains a pure algebraic model.

What this file does NOT prove:
* the uniform localized Hilbert–Schmidt/gluing estimate (7.2);
* the fixed-time cumulative transfer (7.29);
* the wedge coefficient comparison (7.38)/(7.45);
* the finite-domain propagation theorem (9.1);
* any continuum microlocal estimate, Mourre estimate on the tetrahedron, or Theorem 11.1.
-/

namespace SteklovAudit.NestedCutoffsFinite

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.AbstractHSDefect
open SteklovAudit.FiniteDomainPropagationAbstract

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A family of nested good cutoffs: each projection is symmetric and idempotent,
    contracts the defect in Frobenius norm, and is nested under composition. -/
structure NestedGoodCutoffs (K : Matrix n n ℝ) (θ : ℝ) where
  P : ℕ → Matrix n n ℝ
  hP_sym : ∀ k, (P k).transpose = P k
  hP_idem : ∀ k, P k * P k = P k
  hnested : ∀ k, P (k + 1) * P k = P (k + 1)
  hcontract : ∀ k, ProjFrobeniusContraction (P k) K

/-- Each successive localization inherits the squared HS bound from the full defect. -/
theorem nested_preserves_hs_bound
    (K : Matrix n n ℝ) (θ C L : ℝ) (k : ℕ)
    (ngc : NestedGoodCutoffs K θ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (ngc.P k * K) i j ^ 2 ≤ C * (1 + L) ^ 2 := by
  exact localized_hs_defect_bound K (ngc.P k) C L (ngc.hP_idem k) (ngc.hP_sym k)
    (ngc.hcontract k) h_growth

/-- The multi-scale geometric error budget applies uniformly to the family of localized defects
    (abstract form of the summable remainder used in the finite-domain argument). -/
theorem nested_multi_scale_budget
    (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, C * r ^ k ≤ C / (1 - r) :=
  multi_scale_error_bounded C r hr hr1 hC

/-- Exact unused error after the first m nested scales. -/
theorem nested_remainder (C r : ℝ) (hr1 : r < 1) (m : ℕ) :
    C / (1 - r) - (∑ k ∈ Finset.range m, C * r ^ k) = C * r ^ m / (1 - r) :=
  multi_scale_error_remainder C r hr1 m

/-- Concrete example: successive rank-one projections along the first coordinate on Fin 2,
    each of which contracts any defect. -/
def first_axis_nested (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ConcreteMourreExample.firstAxis

def first_axis_nested_is_good (K : Matrix (Fin 2) (Fin 2) ℝ) : NestedGoodCutoffs K 2 :=
  { P := first_axis_nested
    hP_sym := fun k => by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    hP_idem := fun k => by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [first_axis_nested, ConcreteMourreExample.firstAxis]
    hnested := fun k => by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [first_axis_nested, ConcreteMourreExample.firstAxis]
    hcontract := fun k => SteklovAudit.FiniteDimGoodFamilyCutoff.first_axis_contracts K }

end SteklovAudit.NestedCutoffsFinite
