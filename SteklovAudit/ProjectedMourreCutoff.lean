import Mathlib
import SteklovAudit.AbstractMourreFinite

/-!
# Projected finite-dimensional Mourre cutoff

Models the good-family cutoff appearing in the propagation argument of §9 by an
orthogonal projection. Under the abstract positive-commutator hypothesis the
quadratic form of the commutator on the image of the projection remains bounded
below by θ times the projected squared norm. When the state already lies in the
range of the projection the projected form coincides with the full form.

This supplies a finite-dimensional skeleton of the cutoff estimates used toward
the finite-domain propagation theorem (9.1). It remains a pure algebraic model.

What this file does NOT prove:
* the continuum finite-domain propagation theorem (9.1);
* any microlocal estimate, pseudodifferential calculus, or bicharacteristic flow;
* (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.ProjectedMourreCutoff

open SteklovAudit.AbstractMourreFinite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real orthogonal projection is a symmetric idempotent matrix. -/
def IsProjection (P : Matrix n n ℝ) : Prop :=
  P * P = P ∧ Matrix.transpose P = P

/-- Quadratic form of the commutator evaluated on the projected vector Pψ. -/
def projected_expectation (H A P : Matrix n n ℝ) (ψ : n → ℝ) : ℝ :=
  expectation (H * A - A * H) (fun i => ∑ j, P i j * ψ j)

/-- The positive-commutator lower bound is inherited by every projected state. -/
theorem projected_mourre_positive
    (H A P : Matrix n n ℝ) (θ : ℝ)
    (hmourre : HasPositiveCommutator H A θ)
    (ψ : n → ℝ) :
    projected_expectation H A P ψ ≥ θ * normSq (fun i => ∑ j, P i j * ψ j) := by
  exact hmourre (fun i => ∑ j, P i j * ψ j)

/-- On the range of a projection the projected expectation coincides with the full expectation. -/
theorem projected_equals_full_on_range
    (H A P : Matrix n n ℝ) (ψ : n → ℝ)
    (hinrange : (fun i => ∑ j, P i j * ψ j) = ψ) :
    projected_expectation H A P ψ = expectation (H * A - A * H) ψ := by
  simp [projected_expectation, hinrange]

/-- Concrete illustration: the identity is a projection and recovers the full Mourre bound. -/
theorem identity_is_projection (n : Type*) [Fintype n] [DecidableEq n] :
    IsProjection (1 : Matrix n n ℝ) := by
  constructor
  · simp [Matrix.one_mul]
  · simp [Matrix.transpose_one]

theorem identity_projected_equals_full
    (H A : Matrix n n ℝ) (ψ : n → ℝ) :
    projected_expectation H A 1 ψ = expectation (H * A - A * H) ψ := by
  have h : (fun i => ∑ j, (1 : Matrix n n ℝ) i j * ψ j) = ψ := by
    funext i
    simp [Matrix.one_apply]
  exact projected_equals_full_on_range H A 1 ψ h

end SteklovAudit.ProjectedMourreCutoff
