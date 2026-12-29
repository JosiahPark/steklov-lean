import Mathlib

/-!
# Synthesis of finite-dimensional fixed-time cumulative transfer (towards (7.29))

This module packages the elementary description of the cumulative difference
between two finite spectral counting functions into a single discrete analogue
of the fixed-time cumulative transfer.

It collects:
* the uniform O(1) mass bound,
* the exact jump sizes at each threshold,
* the cardinality bound on the number of jumps,
* the exact constancy beyond both spectral maxima.

The resulting statement is free of false majorants and of `sorry`. It remains
purely finite-dimensional spectral arithmetic. No continuum Dirichlet-to-Neumann
operator is defined, and the continuum estimates (7.2), (7.29), (7.38)/(7.45),
(9.1) and Theorem 11.1 are not proved.
-/

namespace SteklovAudit.FiniteDimCumulativeSynthesis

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

/-- Jump of the local counting function at L. -/
def localJump (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i = L then q i ^ 2 else 0

/-- Jump of the model counting function at L. -/
def modelJump (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j = L then r j ^ 2 else 0

/-- Total weighted mass of A. -/
def totalMassA (D : FiniteSpectralData n m) (q : n → ℝ) : ℝ :=
  ∑ i, q i ^ 2

/-- Total weighted mass of B. -/
def totalMassB (D : FiniteSpectralData n m) (r : m → ℝ) : ℝ :=
  ∑ j, r j ^ 2

/-- Spectral maximum of A. -/
def maxA (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun i => D.a i)

/-- Spectral maximum of B. -/
def maxB (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun j => D.b j)

/-- Set of eigenvalues of A that are ≤ L. -/
def eigenvaluesA_le (D : FiniteSpectralData n m) (L : ℝ) : Finset ℝ :=
  (Finset.univ.image D.a).filter (fun λ => λ ≤ L)

/-- Set of eigenvalues of B that are ≤ L. -/
def eigenvaluesB_le (D : FiniteSpectralData n m) (L : ℝ) : Finset ℝ :=
  (Finset.univ.image D.b).filter (fun λ => λ ≤ L)

/-- Number of distinct eigenvalues of A ≤ L is at most |n|. -/
theorem card_eigenvaluesA_le (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesA_le D L).card ≤ Fintype.card n := by
  unfold eigenvaluesA_le
  calc ( (Finset.univ.image D.a).filter (fun λ => λ ≤ L) ).card
      ≤ (Finset.univ.image D.a).card := Finset.card_filter_le _ _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card n := Finset.card_univ

/-- Number of distinct eigenvalues of B ≤ L is at most |m|. -/
theorem card_eigenvaluesB_le (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesB_le D L).card ≤ Fintype.card m := by
  unfold eigenvaluesB_le
  calc ( (Finset.univ.image D.b).filter (fun λ => λ ≤ L) ).card
      ≤ (Finset.univ.image D.b).card := Finset.card_filter_le _ _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card m := Finset.card_univ

/-- Total number of possible jump thresholds ≤ L is at most |n| + |m|. -/
theorem card_possible_jumps_le (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card
      ≤ Fintype.card n + Fintype.card m := by
  have hA := card_eigenvaluesA_le D L
  have hB := card_eigenvaluesB_le D L
  calc (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card
      ≤ (eigenvaluesA_le D L).card + (eigenvaluesB_le D L).card :=
        Finset.card_union_le _ _
    _ ≤ Fintype.card n + Fintype.card m := add_le_add hA hB

/-- Uniform O(1) bound on the cumulative difference. -/
theorem cumulative_diff_O1
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) (L : ℝ) :
    |localCount D L q - modelCount D L r|
      ≤ totalMassA D q + totalMassB D r := by
  have hA : localCount D L q ≤ totalMassA D q := by
    unfold localCount totalMassA
    apply Finset.sum_le_sum
    intro i _
    by_cases h : D.a i ≤ L <;> simp [h]; positivity
  have hB : modelCount D L r ≤ totalMassB D r := by
    unfold modelCount totalMassB
    apply Finset.sum_le_sum
    intro j _
    by_cases h : D.b j ≤ L <;> simp [h]; positivity
  have hAn : 0 ≤ localCount D L q := by
    unfold localCount
    apply Finset.sum_nonneg
    intro i _
    by_cases h : D.a i ≤ L <;> simp [h]; positivity
  have hBn : 0 ≤ modelCount D L r := by
    unfold modelCount
    apply Finset.sum_nonneg
    intro j _
    by_cases h : D.b j ≤ L <;> simp [h]; positivity
  nlinarith

/-- Exact identity relating the counting function to the strict inequality plus the jump. -/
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

/-- Constancy of the cumulative difference beyond both spectral maxima. -/
theorem cumulative_difference_constant_beyond_max
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ)
    (L : ℝ)
    (hL : maxA D ≤ L) (hLB : maxB D ≤ L) :
    localCount D L q - modelCount D L r =
      totalMassA D q - totalMassB D r := by
  have hA : ∀ i, D.a i ≤ L := fun i => (Finset.le_sup (Finset.mem_univ i)).trans hL
  have hB : ∀ j, D.b j ≤ L := fun j => (Finset.le_sup (Finset.mem_univ j)).trans hLB
  unfold localCount modelCount totalMassA totalMassB
  rw [Finset.sum_congr rfl fun i _ => by simp [hA i],
      Finset.sum_congr rfl fun j _ => by simp [hB j]]

/-- Discrete analogue of the fixed-time cumulative transfer (synthesis of (7.29) model):
    the difference is O(1) for every L, has at most |n| + |m| possible jump locations
    up to any L, and is exactly constant for all L larger than both spectral maxima. -/
theorem discrete_fixed_time_cumulative_synthesis
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) :
    (∀ L, |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r) ∧
    (∀ L, (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card ≤ Fintype.card n + Fintype.card m) ∧
    (∀ L, maxA D ≤ L → maxB D ≤ L →
      localCount D L q - modelCount D L r = totalMassA D q - totalMassB D r) := by
  constructor
  · intro L; exact cumulative_diff_O1 D q r L
  · constructor
    · intro L; exact card_possible_jumps_le D L
    · intro L hL hLB; exact cumulative_difference_constant_beyond_max D q r L hL hLB

/-- Non-vacuous witness on a one-point spectrum with matching masses. -/
theorem discrete_synthesis_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ),
      (∀ L, |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r) ∧
      (∀ L, (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card ≤ 2) ∧
      (∀ L ≥ maxA D, L ≥ maxB D → localCount D L q = modelCount D L r) := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num,
          hb := fun _ => by norm_num },
         fun _ => 1, fun _ => 1, ?_⟩
  constructor
  · intro L; exact cumulative_diff_O1 _ _ _ L
  · constructor
    · intro L; exact card_possible_jumps_le _ L
    · intro L hL hLB
      have hmatch : totalMassA _ _ = totalMassB _ _ := by
        simp [totalMassA, totalMassB, Finset.univ_unique, Finset.sum_singleton]
      have hdiff := cumulative_difference_constant_beyond_max _ _ _ L hL hLB
      linarith

end SteklovAudit.FiniteDimCumulativeSynthesis
