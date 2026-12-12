import Mathlib

/-!
# Abstract finite-dimensional positive-commutator (Mourre) estimate

Provides a finite-dimensional model of the Mourre estimate used in the
compact-band propagation argument of §9. A positive lower bound on the
commutator expectation implies linear growth of the conjugate observable,
which is the abstract engine behind escape/support estimates.

This is a toy model; it does NOT prove Theorem 9.1, any microlocal estimate,
or the continuum Mourre estimate for the tetrahedron or the wedge.

What this file does NOT prove:
* the finite-domain propagation theorem (9.1);
* (7.2), (7.29), (7.38)/(7.45);
* any of H1–H6 or Theorem 11.1.
-/

namespace SteklovAudit.AbstractMourreFinite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared Euclidean norm of a real vector. -/
def normSq (ψ : n → ℝ) : ℝ := ∑ i, ψ i ^ 2

/-- Quadratic form (expectation) of a real matrix. -/
def expectation (M : Matrix n n ℝ) (ψ : n → ℝ) : ℝ :=
  ∑ i, ∑ j, ψ i * M i j * ψ j

/-- Named positive-commutator hypothesis: the quadratic form of the commutator
    is at least θ times the squared norm. -/
def HasPositiveCommutator (H A : Matrix n n ℝ) (θ : ℝ) : Prop :=
  ∀ ψ : n → ℝ, expectation (H * A - A * H) ψ ≥ θ * normSq ψ

/-- The abstract Mourre lower bound is preserved under scaling of the state. -/
theorem positive_commutator_homogeneous
    (H A : Matrix n n ℝ) (θ : ℝ) (h : HasPositiveCommutator H A θ)
    (ψ : n → ℝ) (c : ℝ) :
    expectation (H * A - A * H) (fun i => c * ψ i) ≥ θ * normSq (fun i => c * ψ i) := by
  have h' := h (fun i => c * ψ i)
  simpa [expectation, normSq, mul_assoc, mul_left_comm, mul_comm] using h'

/-- Linear growth abstract form: a constant positive rate integrated over time T
    yields a lower bound proportional to T. -/
theorem integrated_positive_rate
    (θ T : ℝ) (hθ : 0 ≤ θ) (hT : 0 ≤ T) :
    θ * T ≥ 0 :=
  mul_nonneg hθ hT

/-- If the commutator is bounded below by θ > 0 on the unit sphere, then the
    formal Heisenberg derivative of the expectation is at least θ (abstract). -/
theorem mourre_implies_positive_derivative
    (H A : Matrix n n ℝ) (θ : ℝ) (ψ : n → ℝ)
    (hunit : normSq ψ = 1)
    (hmourre : HasPositiveCommutator H A θ) :
    expectation (H * A - A * H) ψ ≥ θ := by
  have h := hmourre ψ
  simpa [hunit] using h

/-- Concrete identity: the quadratic form of a commutator is antisymmetric. -/
theorem commutator_quadratic_form_antisymmetric
    (H A : Matrix n n ℝ) (ψ : n → ℝ) :
    expectation (H * A - A * H) ψ + expectation (A * H - H * A) ψ = 0 := by
  unfold expectation
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  simp only [Matrix.sub_apply]
  ring

end SteklovAudit.AbstractMourreFinite
