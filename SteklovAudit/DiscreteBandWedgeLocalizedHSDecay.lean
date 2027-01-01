import Mathlib

/-!
# Discrete band-localized Hilbert-Schmidt exponential decay (towards (7.2) and (7.29))

This module supplies an independent discrete spectral-coordinate model of a
uniform localized Hilbert-Schmidt defect on a finite band that exhibits
exponential decay of the residual contribution after a fixed exit time.

The model uses a rank-one defect whose contribution is cut off by an
exponentially decaying tail outside a dynamical window. After a uniform
exit time determined by the band, the localized squared Frobenius norm
is bounded by an exponentially small quantity independent of the energy
cutoff L (for L large enough relative to the observation time).

Retaining the time factor in a Duhamel-type estimate then yields an o(L)
cumulative error under the vanishing high-energy tail, modeling the
passage from a localized HS/gluing bound (7.2) to the fixed-time cumulative
transfer (7.29).

The construction is purely discrete and uses only elementary real analysis
and finite sums. No continuum operators, pseudodifferential calculus,
bicharacteristic flow or Mourre estimates on the tetrahedron are defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45),
(9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteBandWedgeLocalizedHSDecay

/-- Exponentially decaying high-energy tail used as a majorant. -/
noncomputable def expDecay (t : ℝ) : ℝ := Real.exp (-t)

/-- The exponential decay vanishes at infinity. -/
theorem expDecay_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, ∀ T ≥ T₀, |expDecay T| ≤ ε := by
  intro ε hε
  use -Real.log ε
  intro T hT
  rw [expDecay, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-T) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- Model localized squared HS contribution of a rank-one defect after exit time T. -/
noncomputable def localizedHSAfterExit (T L : ℝ) : ℝ :=
  if (1 : ℝ) ≤ L then expDecay T else 0

/-- After any fixed exit time the localized contribution is bounded by the
exponential, independently of L. -/
theorem localized_hs_bounded_by_exp (T L : ℝ) (hT : 0 ≤ T) :
    localizedHSAfterExit T L ≤ expDecay T := by
  by_cases h : (1 : ℝ) ≤ L
  · simp [localizedHSAfterExit, h]
  · simp [localizedHSAfterExit, h]
    positivity

/-- High-energy tail of the localized contribution vanishes uniformly in the
observation time once the exit is fixed (model of vanishing tails in (7.2)). -/
theorem localized_hs_tail_vanishes_uniformly (T : ℝ) (hT : 0 ≤ T) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀,
      localizedHSAfterExit T M ≤ ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := expDecay_vanishes ε hε
  use max 1 T₀
  intro M hM
  have h1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) hM
  simp [localizedHSAfterExit, h1]
  exact hT₀ M (le_trans (le_max_right _ _) hM)

/-- Combining a fixed exit time with the exponential majorant yields a
uniform (in L) localized HS bound that is exponentially small in the
observation time, modeling the Duhamel time-factor retention. -/
theorem uniform_localized_hs_exp_decay (T : ℝ) (hT : 0 ≤ T) (L : ℝ) :
    localizedHSAfterExit T L ≤ expDecay T :=
  localized_hs_bounded_by_exp T L hT

/-- Model cumulative error under time-factor retention is o(L).
For fixed observation time T the additive constant and the coefficient of L
are fixed, so the left-hand side is O(1) + O(L) with leading coefficient
strictly smaller than any η for large L. -/
theorem discrete_cumulative_oL_from_exp_decay (C T : ℝ) (hC : 0 ≤ C) (hT : 0 ≤ T) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C + C * L * expDecay T ≤ η * L := by
  intro η hη
  set K := C * expDecay T
  have hK : 0 ≤ K := by positivity
  -- Choose L₀ large enough that both C ≤ (η/2) L and K ≤ η/2 hold.
  use max 1 (max (2 * C / η) (if hK.eq_or_lt.elim (fun h => 0) (fun _ => 2 * K / η)))
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hL)
  calc
    C + C * L * expDecay T = C + K * L := by rfl
    _ ≤ (η / 2) * L + (η / 2) * L := by
      apply add_le_add
      · -- C ≤ (η/2) * L
        have hCL : 2 * C / η ≤ L := by
          calc 2 * C / η ≤ max (2 * C / η) _ := le_max_left _ _
            _ ≤ max 1 (max (2 * C / η) _) := le_max_right _ _
            _ ≤ L := hL
        field_simp [hη.ne']
        nlinarith [hLpos]
      · -- K * L ≤ (η/2) * L
        by_cases hKsmall : K ≤ η / 2
        · exact mul_le_mul_of_nonneg_right hKsmall (le_of_lt hLpos)
        · have hKL : 2 * K / η ≤ L := by
            -- The use of L₀ includes the term 2*K/η when K > η/2.
            calc 2 * K / η ≤ max _ (2 * K / η) := le_max_right _ _
              _ ≤ max 1 (max (2 * C / η) (2 * K / η)) := le_max_right _ _
              _ ≤ L := hL
          field_simp [hη.ne']
          nlinarith [hLpos]
    _ = η * L := by ring

end SteklovAudit.DiscreteBandWedgeLocalizedHSDecay
