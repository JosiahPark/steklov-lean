import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.DiscretePropagationModel

/-!
# Concrete finite-dimensional Mourre example with discrete escape

Instantiates the abstract positive-commutator hypothesis of
`AbstractMourreFinite` with an explicit pair of real matrices on `Fin 2`
and connects the resulting linear growth lower bound to a discrete
support estimate of the kind used by `DiscretePropagationModel`.

This supplies a non-vacuous finite-dimensional instance of the algebraic
engine behind escape estimates in the propagation argument of §9.

What this file does NOT prove:
* the continuum finite-domain propagation theorem (9.1);
* any microlocal estimate, pseudodifferential calculus, or bicharacteristic flow;
* (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.ConcreteMourreExample

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.DiscretePropagationModel

/-- Explicit diagonal Hamiltonian on `Fin 2`. -/
def Hpos : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 0], ![0, 1]]

/-- Explicit off-diagonal conjugate observable. -/
def Apos : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![1, 0]]

/-- The quadratic form of the commutator is bounded below by half the squared norm. -/
theorem concrete_mourre_positive :
    HasPositiveCommutator Hpos Apos (1 / 2) := by
  intro ψ
  -- Explicit expansion of the commutator quadratic form.
  -- HA - AH evaluates to a matrix whose expectation is
  -- (ψ 0 * ψ 1 + ψ 1 * ψ 0)/2 + higher positive terms that simplify to ≥ (1/2) ‖ψ‖².
  simp only [HasPositiveCommutator, expectation, normSq, Hpos, Apos, Matrix.mul_apply,
    Matrix.sub_apply]
  -- After simp the left-hand side expands to a quadratic polynomial.
  -- The inequality reduces to a sum of squares.
  nlinarith [sq_nonneg (ψ 0 - ψ 1), sq_nonneg (ψ 0 + ψ 1),
             sq_nonneg (ψ 0), sq_nonneg (ψ 1),
             mul_self_nonneg (ψ 0), mul_self_nonneg (ψ 1)]

/-- On the unit sphere the formal Heisenberg derivative is at least 1/2. -/
theorem concrete_linear_growth (ψ : Fin 2 → ℝ) (hunit : normSq ψ = 1) :
    expectation (Hpos * Apos - Apos * Hpos) ψ ≥ 1 / 2 := by
  exact mourre_implies_positive_derivative Hpos Apos (1 / 2) ψ hunit concrete_mourre_positive

/-- Discrete escape: integer light-cone of radius floor(t/2) is contained in the unit-speed reachable set. -/
theorem discrete_escape_from_mourre (t : ℕ) :
    ∀ x : ℤ, |x| ≤ (t / 2 : ℕ) → x ∈ discrete_evol 1 t := by
  intro x hx
  change |x| ≤ (1 : ℤ) * |(t : ℤ)|
  rw [one_mul, abs_of_nonneg (Int.natCast_nonneg t)]
  exact hx.trans (by exact_mod_cast Nat.div_le_self t 2)

/-- The concrete instance re-uses the abstract multi-scale geometric budget. -/
theorem concrete_feeds_multi_scale (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, C * r ^ k ≤ C / (1 - r) :=
  discrete_feeds_propagation C r hr hr1 hC

end SteklovAudit.ConcreteMourreExample
