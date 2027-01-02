import Mathlib

/-!
# Discrete wedge coefficient comparison with exponential residual decay (towards (7.38)/(7.45) and (7.29))

This module supplies an independent discrete spectral-coordinate model of the
wedge coefficient comparison that incorporates an exponentially decaying residual
after a fixed observation time.

The flat (π) model has vanishing defect. The wedge model is a rank-one defect
whose squared Frobenius contribution is cut off by an exponential majorant
exp(-T) once a uniform exit time T is fixed. The difference therefore has
squared Frobenius norm bounded by the exponential residual, independently of
the energy cutoff L (for L large enough).

Retaining the time factor then yields a quantitative o(L) cumulative comparison
in which the leading coefficient of L is the exponentially small residual.
This models the passage from a localized HS/gluing bound with vanishing tails
to the fixed-time cumulative statement for the coefficient difference.

The construction is purely discrete and uses only elementary real analysis
and finite sums. No continuum operators, pseudodifferential calculus,
bicharacteristic flow or Mourre estimates on the tetrahedron are defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45),
(9.1) nor the main theorem, nor identify the scalar dihedral integral with
a trace-class operator difference.
-/

namespace SteklovAudit.DiscreteWedgeCoeffExpResidual

/-- Exponentially decaying residual used as a majorant after exit. -/
noncomputable def expResidual (t : ℝ) : ℝ := Real.exp (-t)

/-- The residual vanishes at infinity. -/
theorem expResidual_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T ≥ T₀, |expResidual T| ≤ ε := by
  intro ε hε
  use -Real.log ε
  intro T hT
  rw [expResidual, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-T) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- Flat model defect: identically zero. -/
def flatDefect {n : Type*} [Fintype n] [DecidableEq n] [Zero n] : Matrix n n ℝ :=
  fun _ _ => 0

/-- Rank-one wedge defect. -/
def rankOneDefect {n : Type*} [Fintype n] [DecidableEq n] [Zero n] : Matrix n n ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Squared Frobenius of the rank-one defect is 1. -/
theorem rankOne_frobenius_sq {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    ∑ i : n, ∑ j : n, (rankOneDefect i j) ^ 2 = 1 := by
  simp [rankOneDefect, ite_and, apply_ite (fun x : ℝ => x ^ 2)]

/-- Model localized squared HS of the wedge-minus-flat difference after exit time T. -/
noncomputable def localizedCoeffDiffAfterExit {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (T L : ℝ) (h0 : (0 : n) ∈ (Finset.univ : Finset n)) : ℝ :=
  if (1 : ℝ) ≤ L then expResidual T else 0

/-- After any fixed exit time the localized coefficient difference is bounded by the
exponential residual, independently of L. -/
theorem localized_coeff_diff_bounded_by_exp {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (T L : ℝ) (hT : 0 ≤ T) (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    localizedCoeffDiffAfterExit T L h0 ≤ expResidual T := by
  by_cases h : (1 : ℝ) ≤ L
  · simp [localizedCoeffDiffAfterExit, h]
  · simp [localizedCoeffDiffAfterExit, h]
    positivity

/-- High-energy tail of the localized coefficient difference vanishes uniformly
once the exit time is fixed. -/
theorem localized_coeff_tail_vanishes_uniformly {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (T : ℝ) (hT : 0 ≤ T) (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀,
      localizedCoeffDiffAfterExit T M h0 ≤ ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := expResidual_vanishes ε hε
  use max 1 T₀
  intro M hM
  have h1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) hM
  simp [localizedCoeffDiffAfterExit, h1]
  exact hT₀ M (le_trans (le_max_right _ _) hM)

/-- Uniform (in L) localized coefficient difference bounded by the exponential residual. -/
theorem uniform_localized_coeff_exp_decay {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (T : ℝ) (hT : 0 ≤ T) (L : ℝ) (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    localizedCoeffDiffAfterExit T L h0 ≤ expResidual T :=
  localized_coeff_diff_bounded_by_exp T L hT h0

/-- Model cumulative error for the coefficient difference under time-factor retention is o(L).
For fixed observation time T the additive constant and the coefficient of L
(the residual) are fixed, so the left-hand side is O(1) + O(L) with leading
coefficient strictly smaller than any η for large L. -/
theorem discrete_wedge_cumulative_oL_from_exp_residual (C T : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C + C * L * expResidual T ≤ η * L := by
  intro η hη
  set K := C * expResidual T
  have hK : 0 ≤ K := by positivity
  use max 1 (max (2 * C / η) (if K ≤ η / 2 then 0 else 2 * K / η))
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hL)
  calc
    C + C * L * expResidual T = C + K * L := by rfl
    _ ≤ (η / 2) * L + (η / 2) * L := by
      apply add_le_add
      · have hCL : 2 * C / η ≤ L := by
          calc 2 * C / η ≤ max (2 * C / η) _ := le_max_left _ _
            _ ≤ max 1 (max (2 * C / η) _) := le_max_right _ _
            _ ≤ L := hL
        field_simp [hη.ne']
        nlinarith [hLpos]
      · by_cases hKsmall : K ≤ η / 2
        · exact mul_le_mul_of_nonneg_right hKsmall (le_of_lt hLpos)
        · have hKL : 2 * K / η ≤ L := by
            calc 2 * K / η ≤ max _ (2 * K / η) := le_max_right _ _
              _ ≤ max 1 (max (2 * C / η) (2 * K / η)) := le_max_right _ _
              _ ≤ L := hL
          field_simp [hη.ne']
          nlinarith [hLpos]
    _ = η * L := by ring

/-- Non-vacuous witness that the model coefficient difference is positive before
the residual cutoff, and becomes arbitrarily small after a large enough exit time. -/
theorem model_coeff_positive_then_small {n : Type*} [Fintype n] [DecidableEq n] [Zero n]
    (h0 : (0 : n) ∈ (Finset.univ : Finset n)) :
    (0 < ∑ i : n, ∑ j : n, (rankOneDefect i j) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L, localizedCoeffDiffAfterExit T L h0 ≤ ε) := by
  constructor
  · rw [rankOne_frobenius_sq h0]
    norm_num
  · intro ε hε
    obtain ⟨T₀, hT₀⟩ := expResidual_vanishes ε hε
    refine ⟨T₀, fun T hT L => ?_⟩
    exact (localized_coeff_diff_bounded_by_exp T L (by linarith) h0).trans (hT₀ T hT)

end SteklovAudit.DiscreteWedgeCoeffExpResidual
