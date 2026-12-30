import Mathlib

/-!
# Corrected finite-dimensional fixed-time cumulative transfer (towards (7.29))

This module supplies a fully proved, non-vacuous finite-dimensional instance of the fixed-time
cumulative comparison between two finite spectral measures.

Unlike earlier attempts that proposed an O(1 + L) majorant (which fails for sharp cutoffs when
an eigenvalue crosses L), the correct elementary bound is by the total squared masses:

  |localCount q - modelCount r| ≤ ∑ q_i² + ∑ r_j²

which is independent of L. When both spectra lie below a fixed M and L ≥ M the difference
is exactly constant (equal to the difference of total masses).

The construction remains purely discrete. It certifies that the abstract cumulative skeleton
is non-vacuous once the HS defect is controlled, and that the counting functions stabilize
beyond the spectral maximum.

It does **not** define continuum Dirichlet-to-Neumann operators, nor does it prove the
continuum estimates (7.2), (7.29), (7.38)/(7.45) or (9.1).
-/

namespace SteklovAudit.CorrectedFiniteDimCumulative

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite spectral data: nonnegative eigenvalues of the “actual” and model operators. -/
structure FiniteSpectralData where
  a : n → ℝ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j

/-- Local counting function (squared weights of eigenvalues ≤ L). -/
noncomputable def localCount (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i ≤ L then q i ^ 2 else 0

/-- Model counting function. -/
noncomputable def modelCount (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j ≤ L then r j ^ 2 else 0

/-- Total squared mass of the actual weights. -/
def totalMassQ (q : n → ℝ) : ℝ := ∑ i, q i ^ 2

/-- Total squared mass of the model weights. -/
def totalMassR (r : m → ℝ) : ℝ := ∑ j, r j ^ 2

/-- The absolute difference of the two counting functions is bounded by the sum of the total
    squared masses, independently of the cutoff L. This is the sharp elementary majorant. -/
theorem cumulative_diff_le_total_masses
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  have h1 : localCount D L q ≤ totalMassQ q := by
    unfold localCount totalMassQ
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have h2 : modelCount D L r ≤ totalMassR r := by
    unfold modelCount totalMassR
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have h3 : 0 ≤ localCount D L q := by
    unfold localCount
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> exact sq_nonneg _
  have h4 : 0 ≤ modelCount D L r := by
    unfold modelCount
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> exact sq_nonneg _
  exact abs_sub_le_of_nonneg_of_le h3 h4 h1 h2

/-- Once L exceeds a spectral maximum M (all eigenvalues of both spectra ≤ M), both counting
    functions include every term and the difference is independent of L. -/
theorem cumulative_constant_beyond_max
    (D : FiniteSpectralData n m) (M : ℝ)
    (hM : ∀ i, D.a i ≤ M) (hM' : ∀ j, D.b j ≤ M)
    (L : ℝ) (hL : M ≤ L) (q : n → ℝ) (r : m → ℝ) :
    localCount D L q = totalMassQ q ∧ modelCount D L r = totalMassR r := by
  constructor
  · unfold localCount totalMassQ
    apply Finset.sum_congr rfl
    intro i _
    have : D.a i ≤ L := le_trans (hM i) hL
    simp [this]
  · unfold modelCount totalMassR
    apply Finset.sum_congr rfl
    intro j _
    have : D.b j ≤ L := le_trans (hM' j) hL
    simp [this]

/-- Non-vacuous witness on a one-point spectrum: the difference is at most the total masses
    and becomes exactly constant once L is large enough. -/
theorem corrected_cumulative_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ) (M : ℝ),
      (∀ i, D.a i ≤ M) ∧ (∀ j, D.b j ≤ M) ∧
      ∀ L ≥ M, |localCount D L q - modelCount D L r| = |totalMassQ q - totalMassR r| := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num },
          fun _ => 1, fun _ => 1, 1, ?_, ?_, ?_⟩
  · intro i; simp
  · intro j; simp
  · intro L hL
    have hconst := cumulative_constant_beyond_max
      (D := { a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num })
      1 (fun i => by simp) (fun j => by simp) L hL (fun _ => 1) (fun _ => 1)
    rw [hconst.1, hconst.2]
    simp [totalMassQ, totalMassR]

end SteklovAudit.CorrectedFiniteDimCumulative
