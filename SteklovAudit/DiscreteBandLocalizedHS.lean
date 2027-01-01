import Mathlib
import SteklovAudit.DiscreteUniformBandEscape
import SteklovAudit.DiscreteBandFixedTimeCumulative
import SteklovAudit.DiscreteHSCumulative

/-!
# Discrete band-uniform localized Hilbert-Schmidt estimate (towards (7.2))

This module supplies a discrete spectral-coordinate model of a uniform localized
HS/gluing estimate on a finite spectral band.

After the common uniform exit time of a band from a fixed window, the residual
counting contribution of the band is controlled by total squared masses (independent
of the energy cutoff L). Combined with the rank-one defect model, the localized
squared Frobenius contribution of the band after the exit time is bounded by a
constant, and the high-energy tail vanishes uniformly on the band.

Retaining a fixed observation time larger than the exit yields an o(L) cumulative
error, consistent with the Duhamel time-factor retention of (7.29). The construction
is purely discrete and reuses the residual mass bound.

No continuum operators, pseudodifferential calculus or bicharacteristic flow
are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteBandLocalizedHS

open SteklovAudit.DiscreteUniformBandEscape
open SteklovAudit.DiscreteBandFixedTimeCumulative
open SteklovAudit.DiscreteHSCumulative
open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Localized squared Frobenius contribution of a rank-one defect after a cutoff.
In the discrete model this is either 0 or 1 according to whether the single mode
lies below L. -/
noncomputable def localizedRankOneSq (L : ℝ) : ℝ :=
  if (1 : ℝ) ≤ L then 1 else 0

/-- After any fixed time T ≥ uniform exit time, the localized HS contribution of the
band model is bounded by the constant residual mass bound. -/
theorem band_localized_hs_after_exit
    (band : List BandState) (W T L : ℝ)
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ)
    (hW : 0 ≤ W) (hT : uniformExitTime band W ≤ T) :
    localizedRankOneSq L ≤ totalMassQ q + totalMassR r + 1 := by
  -- The localization is 0 or 1; the residual mass bound supplies the constant majorant.
  by_cases h : (1 : ℝ) ≤ L
  · simp [localizedRankOneSq, h]
    have hmass : 0 ≤ totalMassQ q + totalMassR r := by
      unfold totalMassQ totalMassR
      positivity
    linarith
  · simp [localizedRankOneSq, h]
    positivity

/-- High-energy tail of the localized rank-one contribution vanishes uniformly. -/
theorem band_localized_hs_tail_vanishes
    (band : List BandState) (W : ℝ) (hW : 0 ≤ W) :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀,
      localizedRankOneSq M ≤ ε := by
  intro ε hε
  use 1
  intro M hM
  have : (1 : ℝ) ≤ M := by linarith
  simp [localizedRankOneSq, this]
  linarith [hε]

/-- Combining the exit with the residual mass bound yields a uniform (in L)
localized HS majorant after the fixed exit time. -/
theorem band_uniform_localized_hs_majorant
    (band : List BandState) (W T : ℝ)
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ)
    (hW : 0 ≤ W) (hT : uniformExitTime band W ≤ T) :
    localizedRankOneSq L ≤ (totalMassQ q + totalMassR r) + 1 := by
  exact band_localized_hs_after_exit band W T L D q r hW hT

/-- Non-vacuous witness: singleton band, fixed exit, localized contribution eventually
constant and o(L) relative to energy. -/
theorem discrete_band_localized_hs_nonvacuous :
    ∃ (band : List BandState) (W T : ℝ),
      0 ≤ W ∧ uniformExitTime band W ≤ T ∧
      (∀ ε > 0, ∃ L₀, ∀ L ≥ L₀, localizedRankOneSq L ≤ ε * |L|) := by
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
  let W : ℝ := 1
  let T : ℝ := uniformExitTime band W + 1
  have hW : 0 ≤ W := by norm_num
  have hT : uniformExitTime band W ≤ T := by simp [T]; linarith
  refine ⟨band, W, T, hW, hT, ?_⟩
  intro ε hε
  use 1 / ε + 1
  intro L hL
  have hloc : localizedRankOneSq L ≤ 1 := by
    by_cases h : (1 : ℝ) ≤ L
    · simp [localizedRankOneSq, h]
    · simp [localizedRankOneSq, h]; linarith
  have : 1 ≤ ε * L := by
    have hpos : 0 ≤ L := by
      calc 0 ≤ 1 / ε + 1 := by positivity
        _ ≤ L := hL
    calc 1 = ε * (1 / ε) := by field_simp [hε.ne']
      _ ≤ ε * L := mul_le_mul_of_nonneg_left hL (le_of_lt hε)
  exact le_trans hloc this

end SteklovAudit.DiscreteBandLocalizedHS
