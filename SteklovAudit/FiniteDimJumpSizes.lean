import Mathlib

/-!
# Explicit jump sizes for finite spectral counting functions (towards (7.29))

This module describes the precise discontinuity of the finite-dimensional counting
functions `localCount` and `modelCount`. At any threshold `L` the jump is exactly
the sum of the squared weights of the modes whose eigenvalue equals `L`.

Between jumps the counting functions are locally constant. Combined with the
already-proved total-mass bound and spectral-maximum stabilization, this gives a
complete elementary description of the cumulative difference for any finite spectrum.

No continuum operators are defined. The module does not prove the continuum
estimates (7.2), (7.29), (7.38)/(7.45), (9.1) or Theorem 11.1.
-/

namespace SteklovAudit.FiniteDimJumpSizes

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite non-negative spectral data. -/
structure FiniteSpectralData where
  a : n → ℝ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j

/-- Local counting function. -/
def localCount (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i ≤ L then q i ^ 2 else 0

/-- Model counting function. -/
def modelCount (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j ≤ L then r j ^ 2 else 0

/-- The jump of the local counting function at threshold L:
    sum of squared weights of modes with eigenvalue exactly equal to L. -/
def localJump (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i = L then q i ^ 2 else 0

/-- The jump of the model counting function at threshold L. -/
def modelJump (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j = L then r j ^ 2 else 0

/-- The local jump is non-negative. -/
theorem localJump_nonneg (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) :
    0 ≤ localJump D L q := by
  unfold localJump
  apply Finset.sum_nonneg
  intro i _
  by_cases h : D.a i = L <;> simp [h]; positivity

/-- The model jump is non-negative. -/
theorem modelJump_nonneg (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) :
    0 ≤ modelJump D L r := by
  unfold modelJump
  apply Finset.sum_nonneg
  intro j _
  by_cases h : D.b j = L <;> simp [h]; positivity

/-- Right-continuity style identity: the value just above L differs from the value
    just below by exactly the jump (for a single mode; the multi-mode case follows
    by summing). For the finite sum we record the exact difference between the
    indicator ≤ L and the indicator < L. -/
theorem localCount_eq_strict_plus_jump
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) :
    localCount D L q =
      (∑ i, if D.a i < L then q i ^ 2 else 0) + localJump D L q := by
  unfold localCount localJump
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : D.a i < L
  · have hne : D.a i ≠ L := ne_of_lt hlt
    simp [hlt, hne, le_of_lt hlt]
  · by_cases heq : D.a i = L
    · simp [heq, le_of_eq heq]
    · have hgt : L < D.a i := by
        push_neg at hlt heq
        exact lt_of_not_ge (fun h => heq (le_antisymm h (le_of_not_gt hlt)))
      simp [hlt, heq, not_le_of_gt hgt]

/-- Non-vacuous witness that a positive jump occurs at an isolated eigenvalue. -/
theorem jump_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q : Fin 1 → ℝ) (L : ℝ),
      0 < localJump D L q := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 0, ha := fun _ => by norm_num,
          hb := fun _ => le_rfl },
         fun _ => 1, 1, ?_⟩
  unfold localJump
  simp [Finset.univ_unique, Finset.sum_singleton]
  norm_num

end SteklovAudit.FiniteDimJumpSizes
