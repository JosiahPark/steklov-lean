import Mathlib

/-!
# Finite-dimensional counting jumps and total variation bound (towards (7.29))

This module supplies a fully proved description of the monotonicity and a uniform
bound on the cumulative difference of finite spectral counting functions.
Both localCount and modelCount are non-decreasing and bounded by their total
masses. Consequently their difference is at most the sum of the two total masses
for every L.

The argument is pure finite-sum manipulation; no continuum operators are involved.
It does **not** define Dirichlet-to-Neumann operators and does not prove the continuum
estimates (7.2), (7.29), (7.38)/(7.45), (9.1) or Theorem 11.1.
-/

namespace SteklovAudit.FiniteDimJumpTransfer

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite non-negative spectral data (independent of any broken transfer module). -/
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

/-- Total weighted mass of A. -/
def totalMassA (D : FiniteSpectralData n m) (q : n → ℝ) : ℝ :=
  ∑ i, q i ^ 2

/-- Total weighted mass of B. -/
def totalMassB (D : FiniteSpectralData n m) (r : m → ℝ) : ℝ :=
  ∑ j, r j ^ 2

/-- The local counting function is non-decreasing. -/
theorem localCount_mono
    (D : FiniteSpectralData n m) (q : n → ℝ) {L1 L2 : ℝ} (h : L1 ≤ L2) :
    localCount D L1 q ≤ localCount D L2 q := by
  unfold localCount
  apply Finset.sum_le_sum
  intro i _
  by_cases h1 : D.a i ≤ L1
  · have h2 : D.a i ≤ L2 := h1.trans h
    simp [h1, h2]
  · simp [h1]
    positivity

/-- The model counting function is non-decreasing. -/
theorem modelCount_mono
    (D : FiniteSpectralData n m) (r : m → ℝ) {L1 L2 : ℝ} (h : L1 ≤ L2) :
    modelCount D L1 r ≤ modelCount D L2 r := by
  unfold modelCount
  apply Finset.sum_le_sum
  intro j _
  by_cases h1 : D.b j ≤ L1
  · have h2 : D.b j ≤ L2 := h1.trans h
    simp [h1, h2]
  · simp [h1]
    positivity

/-- Local count is bounded by the total mass. -/
theorem localCount_le_total
    (D : FiniteSpectralData n m) (q : n → ℝ) (L : ℝ) :
    localCount D L q ≤ totalMassA D q := by
  unfold localCount totalMassA
  apply Finset.sum_le_sum
  intro i _
  by_cases h : D.a i ≤ L
  · simp [h]
  · simp [h]
    positivity

/-- Model count is bounded by the total mass. -/
theorem modelCount_le_total
    (D : FiniteSpectralData n m) (r : m → ℝ) (L : ℝ) :
    modelCount D L r ≤ totalMassB D r := by
  unfold modelCount totalMassB
  apply Finset.sum_le_sum
  intro j _
  by_cases h : D.b j ≤ L
  · simp [h]
  · simp [h]
    positivity

/-- Counts are non-negative. -/
theorem localCount_nonneg
    (D : FiniteSpectralData n m) (q : n → ℝ) (L : ℝ) :
    0 ≤ localCount D L q := by
  unfold localCount
  apply Finset.sum_nonneg
  intro i _
  by_cases h : D.a i ≤ L <;> simp [h]; positivity

theorem modelCount_nonneg
    (D : FiniteSpectralData n m) (r : m → ℝ) (L : ℝ) :
    0 ≤ modelCount D L r := by
  unfold modelCount
  apply Finset.sum_nonneg
  intro j _
  by_cases h : D.b j ≤ L <;> simp [h]; positivity

/-- Uniform bound on the cumulative difference (independent of L). -/
theorem cumulative_diff_bounded_by_masses
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) (L : ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r := by
  have hA := localCount_le_total D q L
  have hB := modelCount_le_total D r L
  have hAn := localCount_nonneg D q L
  have hBn := modelCount_nonneg D r L
  nlinarith

/-- Non-vacuous witness. -/
theorem jump_transfer_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ) (L : ℝ),
      |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 2, ha := fun _ => by norm_num,
          hb := fun _ => by norm_num },
         fun _ => 1, fun _ => 1, 1.5, ?_⟩
  exact cumulative_diff_bounded_by_masses _ _ _ _

end SteklovAudit.FiniteDimJumpTransfer
