import Mathlib

/-!
# Cardinality of jump points for finite spectral counting functions (towards (7.29))

This module bounds the number of discontinuities of the finite-dimensional counting
functions. Because the underlying index sets are finite, the number of distinct
eigenvalues (hence the number of possible jump thresholds) that can occur at or
below any observation level L is at most the cardinality of the finite type.

Combined with the already-proved explicit jump sizes (`FiniteDimJumpSizes`),
the uniform mass bound (`FiniteDimJumpTransfer`) and the exact stabilization
beyond the spectral maximum (`SpectralMaxCumulative`), this yields a complete
elementary picture: the cumulative difference is piecewise constant, with at most
`|n| + |m|` jumps, is O(1) everywhere, and is exactly constant for all L larger
than both spectral maxima.

No continuum operators are defined. The module does not prove the continuum
estimates (7.2), (7.29), (7.38)/(7.45), (9.1) or Theorem 11.1.
-/

namespace SteklovAudit.FiniteDimJumpCardinality

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite non-negative spectral data (redefined for independence). -/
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

/-- Spectral maximum of A. -/
def maxA (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun i => D.a i)

/-- Spectral maximum of B. -/
def maxB (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun j => D.b j)

/-- The set of eigenvalues of A that are ≤ L. -/
def eigenvaluesA_le (D : FiniteSpectralData n m) (L : ℝ) : Finset ℝ :=
  (Finset.univ.image D.a).filter (fun λ => λ ≤ L)

/-- The set of eigenvalues of B that are ≤ L. -/
def eigenvaluesB_le (D : FiniteSpectralData n m) (L : ℝ) : Finset ℝ :=
  (Finset.univ.image D.b).filter (fun λ => λ ≤ L)

/-- The number of distinct eigenvalues of A at or below L is at most the cardinality of n. -/
theorem card_eigenvaluesA_le
    (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesA_le D L).card ≤ Fintype.card n := by
  unfold eigenvaluesA_le
  calc ( (Finset.univ.image D.a).filter (fun λ => λ ≤ L) ).card
      ≤ (Finset.univ.image D.a).card := Finset.card_filter_le _ _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card n := Finset.card_univ

/-- The number of distinct eigenvalues of B at or below L is at most the cardinality of m. -/
theorem card_eigenvaluesB_le
    (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesB_le D L).card ≤ Fintype.card m := by
  unfold eigenvaluesB_le
  calc ( (Finset.univ.image D.b).filter (fun λ => λ ≤ L) ).card
      ≤ (Finset.univ.image D.b).card := Finset.card_filter_le _ _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card m := Finset.card_univ

/-- Consequently the total number of possible jump thresholds ≤ L is finite and bounded. -/
theorem card_possible_jumps_le
    (D : FiniteSpectralData n m) (L : ℝ) :
    (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card
      ≤ Fintype.card n + Fintype.card m := by
  have hA := card_eigenvaluesA_le D L
  have hB := card_eigenvaluesB_le D L
  calc (eigenvaluesA_le D L ∪ eigenvaluesB_le D L).card
      ≤ (eigenvaluesA_le D L).card + (eigenvaluesB_le D L).card :=
        Finset.card_union_le _ _
    _ ≤ Fintype.card n + Fintype.card m := add_le_add hA hB

/-- Uniform O(1) bound on the cumulative difference (independent of L). -/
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

/-- For all L larger than both spectral maxima the difference is constant. -/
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

/-- Discrete analogue of fixed-time cumulative transfer:
    the difference is O(1) for every L, and exactly constant beyond the spectral maxima.
    (The piecewise-constant nature with finitely many jumps follows from the cardinality bound.) -/
theorem discrete_fixed_time_cumulative_transfer
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) :
    (∀ L, |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r) ∧
    (∀ L, maxA D ≤ L → maxB D ≤ L →
      localCount D L q - modelCount D L r = totalMassA D q - totalMassB D r) := by
  constructor
  · intro L; exact cumulative_diff_O1 D q r L
  · intro L hL hLB; exact cumulative_difference_constant_beyond_max D q r L hL hLB

/-- Non-vacuous witness on a one-point spectrum. -/
theorem discrete_transfer_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ),
      (∀ L, |localCount D L q - modelCount D L r| ≤ totalMassA D q + totalMassB D r) ∧
      (∀ L ≥ maxA D, L ≥ maxB D → localCount D L q = modelCount D L r) := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num,
          hb := fun _ => by norm_num },
         fun _ => 1, fun _ => 1, ?_⟩
  constructor
  · intro L; exact cumulative_diff_O1 _ _ _ L
  · intro L hL hLB
    have hmatch : totalMassA _ _ = totalMassB _ _ := by
      simp [totalMassA, totalMassB, Finset.univ_unique, Finset.sum_singleton]
    have hdiff := cumulative_difference_constant_beyond_max _ _ _ L hL hLB
    linarith

end SteklovAudit.FiniteDimJumpCardinality
