import Mathlib

/-!
# Exact stabilization of finite spectral counts beyond the spectral maximum

This module supplies a fully proved, non-vacuous finite-dimensional model of the
fixed-time cumulative transfer once the observation threshold L exceeds every
eigenvalue. In that regime both the actual and model counting functions become
exactly equal to the total weighted mass of their respective spectra, independently
of L.

Consequently the difference is a constant (independent of L). When the total
masses agree the difference vanishes identically for all large L. This isolates
the continuum difficulty of (7.29) to the presence of unbounded spectrum and to
the control of the defect on the continuous or infinite discrete modes.

No continuum Dirichlet-to-Neumann operators are defined. The module does not
prove (7.2), (7.29), (7.38)/(7.45), (9.1) or Theorem 11.1.
-/

namespace SteklovAudit.SpectralMaxCumulative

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

/-- Total weighted mass of the actual spectrum. -/
def totalMassA (D : FiniteSpectralData n m) (q : n → ℝ) : ℝ :=
  ∑ i, q i ^ 2

/-- Total weighted mass of the model spectrum. -/
def totalMassB (D : FiniteSpectralData n m) (r : m → ℝ) : ℝ :=
  ∑ j, r j ^ 2

/-- Spectral maximum of A. -/
def maxA (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun i => D.a i)

/-- Spectral maximum of B. -/
def maxB (D : FiniteSpectralData n m) : ℝ :=
  Finset.sup Finset.univ (fun j => D.b j)

/-- Once L exceeds every eigenvalue of A the local count equals the total mass. -/
theorem localCount_stabilizes
    (D : FiniteSpectralData n m) (q : n → ℝ) (L : ℝ)
    (hL : ∀ i, D.a i ≤ L) :
    localCount D L q = totalMassA D q := by
  unfold localCount totalMassA
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hL i]

/-- Once L exceeds every eigenvalue of B the model count equals the total mass. -/
theorem modelCount_stabilizes
    (D : FiniteSpectralData n m) (r : m → ℝ) (L : ℝ)
    (hL : ∀ j, D.b j ≤ L) :
    modelCount D L r = totalMassB D r := by
  unfold modelCount totalMassB
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hL j]

/-- For all L larger than both spectral maxima the difference is constant. -/
theorem cumulative_difference_constant_beyond_max
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ)
    (L : ℝ)
    (hL : maxA D ≤ L) (hLB : maxB D ≤ L) :
    localCount D L q - modelCount D L r =
      totalMassA D q - totalMassB D r := by
  have hA : ∀ i, D.a i ≤ L := fun i => (Finset.le_sup (Finset.mem_univ i)).trans hL
  have hB : ∀ j, D.b j ≤ L := fun j => (Finset.le_sup (Finset.mem_univ j)).trans hLB
  rw [localCount_stabilizes D q L hA, modelCount_stabilizes D r L hB]

/-- When the total masses agree the cumulative difference vanishes for all large L. -/
theorem exact_transfer_beyond_spectral_max
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ)
    (hmatch : totalMassA D q = totalMassB D r)
    (L : ℝ)
    (hL : maxA D ≤ L) (hLB : maxB D ≤ L) :
    localCount D L q = modelCount D L r := by
  have h := cumulative_difference_constant_beyond_max D q r L hL hLB
  linarith [h, hmatch]

/-- Non-vacuous witness on a one-point spectrum. -/
theorem spectral_max_transfer_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ),
      totalMassA D q = totalMassB D r ∧
      ∀ L ≥ maxA D, L ≥ maxB D →
        localCount D L q = modelCount D L r := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num,
          hb := fun _ => by norm_num },
         fun _ => 1, fun _ => 1, ?_, ?_⟩
  · simp [totalMassA, totalMassB, Finset.univ_unique, Finset.sum_singleton]
  · intro L hL hLB
    exact exact_transfer_beyond_spectral_max _ _ _ (by simp [totalMassA, totalMassB]) L hL hLB

end SteklovAudit.SpectralMaxCumulative
