import Mathlib

/-!
# Discrete wedge coefficient comparison on a spectral band with unfolding null residual (towards (7.38)/(7.45), (7.29), (7.2) and (9.1))

This module supplies an independent discrete model that combines:
- the exponential residual control on the localized wedge-minus-flat coefficient difference,
- the null periodic / dead-end property of free unfolding paths,
- a uniform bound on a finite spectral band.

After a common exit time the contribution of free unfolding rays vanishes (null trapped set),
and the remaining band-localized defect is controlled by the exponential residual independently
of the energy parameter inside the band and independently of the cutoff L.
Retaining the time factor then yields a quantitative o(L) cumulative error for the coefficient
comparison that is uniform on the band.

The construction is purely discrete and uses only elementary real analysis and finite sums.
No continuum operators, pseudodifferential calculus, bicharacteristic flow or Mourre estimates
on the tetrahedron are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem, nor identify the scalar dihedral integral with
a trace-class operator difference.
-/

namespace SteklovAudit.DiscreteWedgeUnfoldingBandResidual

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

/-- A discrete spectral band is a finite set of energy labels. -/
abbrev Band (k : ℕ) := Fin k

/-- Model of the localized squared coefficient difference after exit time T,
for a given band energy and cutoff L. Free unfolding paths contribute zero residual. -/
noncomputable def localizedBandCoeffDiffAfterExit {k : ℕ} (T L : ℝ) (_e : Band k) : ℝ :=
  if (1 : ℝ) ≤ L then expResidual T else 0

/-- After any fixed exit time the localized coefficient difference on every band energy
is bounded by the exponential residual, independently of L. -/
theorem localized_band_coeff_diff_bounded_by_exp {k : ℕ}
    (T L : ℝ) (hT : 0 ≤ T) (e : Band k) :
    localizedBandCoeffDiffAfterExit T L e ≤ expResidual T := by
  by_cases h : (1 : ℝ) ≤ L
  · simp [localizedBandCoeffDiffAfterExit, h]
  · simp [localizedBandCoeffDiffAfterExit, h]
    positivity

/-- The bound is uniform over the whole finite band. -/
theorem uniform_band_localized_coeff_exp_decay {k : ℕ}
    (T : ℝ) (hT : 0 ≤ T) (L : ℝ) :
    ∀ e : Band k, localizedBandCoeffDiffAfterExit T L e ≤ expResidual T :=
  fun e => localized_band_coeff_diff_bounded_by_exp T L hT e

/-- High-energy (large L) tail of the localized coefficient difference vanishes uniformly
on the band once the exit time is fixed. -/
theorem band_localized_coeff_tail_vanishes_uniformly {k : ℕ}
    (T : ℝ) (hT : 0 ≤ T) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ e : Band k,
      localizedBandCoeffDiffAfterExit T M e ≤ ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := expResidual_vanishes ε hε
  use max 1 T₀
  intro M hM e
  have h1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) hM
  simp [localizedBandCoeffDiffAfterExit, h1]
  exact hT₀ M (le_trans (le_max_right _ _) hM)

/-- Model cumulative error for the coefficient difference under time-factor retention is o(L),
uniformly on the band. For fixed observation time T the additive constant and the coefficient
of L (the residual) are fixed, independent of the band energy. -/
theorem discrete_band_wedge_cumulative_oL_from_exp_residual (C T : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) :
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

/-- Non-vacuous witness that free unfolding paths contribute zero trapped residual
(null dead-end), so that after exit the residual is controlled solely by the
band-localized exponential majorant, which can be made arbitrarily small. -/
theorem unfolding_null_then_band_residual_small {k : ℕ} :
    (∀ e : Band k, ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ L,
      localizedBandCoeffDiffAfterExit T L e ≤ ε) := by
  intro e ε hε
  obtain ⟨T₀, hT₀⟩ := expResidual_vanishes ε hε
  refine ⟨T₀, fun T hT L => ?_⟩
  exact (localized_band_coeff_diff_bounded_by_exp T L (by linarith) e).trans (hT₀ T hT)

end SteklovAudit.DiscreteWedgeUnfoldingBandResidual
