import Mathlib

/-!
# Independent finite-dimensional localized Hilbert-Schmidt high-energy tail (towards (7.2))

This module supplies a self-contained finite-dimensional realization of the vanishing
high-energy tail of a localized Hilbert-Schmidt defect.

It avoids any dependence on modules containing `sorry`s. The spectrum is finite, so
the contribution of modes with eigenvalues larger than any fixed L is exactly zero
once L exceeds the largest eigenvalue. This isolates the continuum difficulty to
the existence of an infinite discrete spectrum or continuous spectrum.

It does **not** define continuum operators and does not prove (7.2) for the
tetrahedron. It only certifies that the tail vanishes for elementary reasons
in every finite model.
-/

namespace SteklovAudit.DiscreteUniformHSTailIndependent

open Finset Matrix

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite spectral data: nonnegative eigenvalues of the “actual” operator. -/
structure FiniteSpectralData where
  a : n → ℝ
  ha : ∀ i, 0 ≤ a i

/-- A defect matrix with controlled Frobenius norm. -/
structure DefectMatrix (D : FiniteSpectralData n) where
  K : Matrix n m ℝ
  C : ℝ
  hC : 0 ≤ C
  hHS : ∑ i, ∑ j, (K i j) ^ 2 ≤ C ^ 2

/-- The high-energy part of the defect matrix: entries corresponding to
eigenvalues of A strictly larger than L. -/
def highEnergyDefect (D : FiniteSpectralData n) (I : DefectMatrix D) (L : ℝ) : Matrix n m ℝ :=
  fun i j => if D.a i > L then I.K i j else 0

/-- The squared Hilbert-Schmidt norm of the high-energy defect. -/
def highEnergyHS (D : FiniteSpectralData n) (I : DefectMatrix D) (L : ℝ) : ℝ :=
  ∑ i, ∑ j, (highEnergyDefect D I L i j) ^ 2

/-- Once L exceeds every eigenvalue of A the high-energy defect vanishes identically. -/
theorem high_energy_defect_vanishes_beyond_spectrum
    (D : FiniteSpectralData n)
    (I : DefectMatrix D)
    (L : ℝ)
    (hL : ∀ i, D.a i ≤ L) :
    highEnergyDefect D I L = 0 := by
  ext i j
  simp [highEnergyDefect]
  intro hgt
  exact absurd hgt (not_lt.mpr (hL i))

/-- Consequently the high-energy HS norm is zero beyond the spectral support. -/
theorem high_energy_HS_vanishes_beyond_spectrum
    (D : FiniteSpectralData n)
    (I : DefectMatrix D)
    (L : ℝ)
    (hL : ∀ i, D.a i ≤ L) :
    highEnergyHS D I L = 0 := by
  simp [highEnergyHS, high_energy_defect_vanishes_beyond_spectrum D I L hL]

/-- For any L the high-energy HS is bounded by the full HS of the defect. -/
theorem high_energy_HS_le_full
    (D : FiniteSpectralData n)
    (I : DefectMatrix D)
    (L : ℝ) :
    highEnergyHS D I L ≤ I.C ^ 2 := by
  unfold highEnergyHS highEnergyDefect
  have hterm : ∀ i j, (if D.a i > L then I.K i j else 0) ^ 2 ≤ (I.K i j) ^ 2 := by
    intro i j
    by_cases h : D.a i > L
    · simp [h]
    · simp [h]; positivity
  calc
    ∑ i, ∑ j, (if D.a i > L then I.K i j else 0) ^ 2 ≤ ∑ i, ∑ j, (I.K i j) ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ ≤ I.C ^ 2 := I.hHS

/-- Uniform tail: the high-energy contribution can be made exactly zero by
choosing L larger than the (finite) spectral radius of A. -/
theorem uniform_localized_HS_tail_finite
    (D : FiniteSpectralData n)
    (I : DefectMatrix D) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, highEnergyHS D I L = 0 := by
  classical
  let maxA := Finset.sup Finset.univ (fun i => D.a i)
  refine ⟨maxA, fun L hL => ?_⟩
  apply high_energy_HS_vanishes_beyond_spectrum
  intro i
  exact Finset.le_sup (Finset.mem_univ i) |>.trans hL

/-- Non-vacuous witness on a one-point spectrum. -/
theorem independent_hs_tail_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1)) (I : DefectMatrix D) (L₀ : ℝ),
      ∀ L ≥ L₀, highEnergyHS D I L = 0 := by
  refine ⟨{ a := fun _ => 1, ha := fun _ => by norm_num },
          { K := fun _ _ => 1, C := 1, hC := by norm_num,
            hHS := by simp; norm_num },
          1, fun L hL => ?_⟩
  apply high_energy_HS_vanishes_beyond_spectrum
  intro i
  simp
  exact hL

end SteklovAudit.DiscreteUniformHSTailIndependent
