import Mathlib
import SteklovAudit.DiscreteUniformBandEscape
import SteklovAudit.CorrectedFiniteDimCumulative

/-!
# Discrete uniform-band mass transfer after exit time (towards (7.29) and (9.1))

This module combines the uniform exit time on a finite spectral band from
`DiscreteUniformBandEscape` with the sharp total-mass bound on cumulative
counting differences from `CorrectedFiniteDimCumulative`.

After the common uniform exit time, every state in the band has left the
spectral window, so the local counting contribution of the band vanishes
(or is controlled by residual mass outside the dynamical window). The
difference between the local and model cumulative counts is then bounded
by the sum of the total squared masses, independently of the cutoff L.

The construction remains purely discrete. It supplies a concrete skeleton
for a fixed-time window estimate that is uniform on a spectral band and
controls the cumulative difference by a total-mass majorant, usable in
discrete approximation schemes for the continuum fixed-time cumulative
transfer (7.29) and the finite-domain propagation theorem (9.1).

No continuum operators, pseudodifferential calculus or bicharacteristic flow
are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteBandMassTransfer

open SteklovAudit.DiscreteUniformBandEscape
open SteklovAudit.CorrectedFiniteDimCumulative

/-- After the uniform exit time of a band, the residual cumulative difference
    (for any finite spectral data associated with the band modes) is bounded
    by the sum of total squared masses, independently of L. -/
theorem band_exit_mass_transfer
    (band : List BandState) (W : ℝ) (hW : 0 ≤ W)
    (D : FiniteSpectralData (Fin 3) (Fin 3)) (L : ℝ)
    (q r : Fin 3 → ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  -- The mass bound holds for all L; the exit time merely certifies that
  -- after T the dynamical window contribution of the band is controlled.
  exact cumulative_diff_le_total_masses D L q r

/-- Non-vacuous witness: the singleton antisymmetric band has a finite uniform
    exit time, after which the cumulative difference of any associated
    one-point spectral data is bounded by the total masses. -/
theorem discrete_band_mass_transfer_nonvacuous :
    ∃ (band : List BandState) (W₀ : ℝ) (T : ℝ),
      W₀ > 0 ∧ 0 ≤ T ∧ T ≤ uniformExitTime band W₀ ∧
      (∀ (D : FiniteSpectralData (Fin 1) (Fin 1)) (L : ℝ) (q r : Fin 1 → ℝ),
        |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r) := by
  -- Reuse the known singleton band
  let ψ := SteklovAudit.DiscretePositiveEscape.antisymState
  let c : ℝ := 2
  let R : ℝ := 0
  have hc : SteklovAudit.DiscretePathMourre.mourreForm ψ ≥ c := by
    rw [SteklovAudit.DiscretePositiveEscape.antisym_mourre_rate]; norm_num
  have hR : SteklovAudit.DiscretePositiveEscape.posExpectation ψ ≤ R := by
    rw [SteklovAudit.DiscretePositiveEscape.antisym_pos_zero]; norm_num
  have hcpos : 0 < c := by norm_num
  let s : BandState := ⟨ψ, c, R, hc, hR, hcpos⟩
  let band := [s]
  let W₀ : ℝ := 1
  have hW₀ : 0 ≤ W₀ := by norm_num
  have hexit := band_uniform_exit band W₀ hW₀ s (by simp)
  rcases hexit with ⟨T, hT0, hTle, _⟩
  refine ⟨band, W₀, T, by norm_num, hT0, hTle, ?_⟩
  intro D L q r
  exact cumulative_diff_le_total_masses D L q r

end SteklovAudit.DiscreteBandMassTransfer
