import Mathlib
import SteklovAudit.DiscretePositiveEscape
import SteklovAudit.DiscretePathMourre
import SteklovAudit.DiscreteSpectralWindowEscape

/-!
# Discrete uniform escape on a finite spectral band (towards (7.29) and (9.1))

This module strengthens the single-state positive escape of `DiscretePositiveEscape`
and the window-exit of `DiscreteSpectralWindowEscape` to a uniform statement
over a finite collection of states (a discrete model of a spectral band).

Given a finite set of states, each with its own positive Mourre form lower bound
and initial position expectation, there is a uniform exit time after which every
state in the band has left any fixed window of width W. The cumulative counting
contribution of the whole band therefore vanishes after that common exit time
in the associated finite-dimensional model.

The construction remains purely discrete. It supplies a concrete skeleton for
uniform-on-band fixed-time window estimates that can be used in discrete
approximation schemes for the continuum fixed-time cumulative transfer (7.29)
and the finite-domain propagation theorem (9.1).

No continuum operators, pseudodifferential calculus or bicharacteristic flow
are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteUniformBandEscape

open SteklovAudit.DiscretePositiveEscape SteklovAudit.DiscretePathMourre

/-- A finite band is a list of states, each carrying its own Mourre lower bound
and initial position. -/
structure BandState where
  ψ : Fin 3 → ℝ
  c : ℝ
  R : ℝ
  hc : mourreForm ψ ≥ c
  hR : posExpectation ψ ≤ R
  hcpos : 0 < c

/-- Uniform exit time for a finite band from a window of width W:
the maximum of the individual (R + W)/c times. -/
def uniformExitTime (band : List BandState) (W : ℝ) : ℝ :=
  (band.map (fun s => (s.R + W) / s.c)).maximum.getD 0

/-- Every state in a finite band exits a window of width W by the uniform exit time. -/
theorem band_uniform_exit (band : List BandState) (W : ℝ) (hW : 0 ≤ W) :
    ∀ s ∈ band, ∃ T : ℝ, 0 ≤ T ∧ T ≤ uniformExitTime band W ∧
      posExpectation s.ψ + s.c * T ≥ s.R + W := by
  intro s hs
  have hexit := quantitative_escape_from_mourre s.ψ s.c s.R W s.hc s.hR hW s.hcpos
  rcases hexit with ⟨T, hT0, hTle, hgrow⟩
  refine ⟨T, hT0, ?_, hgrow⟩
  -- T ≤ (s.R + W)/s.c ≤ maximum of the list
  have hmax : (s.R + W) / s.c ≤ uniformExitTime band W := by
    simp only [uniformExitTime]
    exact List.le_maximum_of_mem (List.mem_map.mpr ⟨s, hs, rfl⟩) _
  exact le_trans hTle hmax

/-- Non-vacuous uniform band escape: the singleton consisting of the
antisymmetric witness exits every positive-width window uniformly. -/
theorem discrete_uniform_band_escape_nonvacuous :
    ∃ (band : List BandState) (W₀ : ℝ), W₀ > 0 ∧
      (∀ W : ℝ, 0 ≤ W → ∀ s ∈ band,
        ∃ T : ℝ, 0 ≤ T ∧ T ≤ uniformExitTime band W ∧
          posExpectation s.ψ + s.c * T ≥ s.R + W) := by
  -- Construct the singleton band from the known antisymmetric state
  let ψ := antisymState
  let c : ℝ := 2
  let R : ℝ := 0
  have hc : mourreForm ψ ≥ c := by rw [antisym_mourre_rate]; norm_num
  have hR : posExpectation ψ ≤ R := by rw [antisym_pos_zero]; norm_num
  have hcpos : 0 < c := by norm_num
  let s : BandState := ⟨ψ, c, R, hc, hR, hcpos⟩
  refine ⟨[s], 1, by norm_num, ?_⟩
  intro W hW
  exact band_uniform_exit [s] W hW

end SteklovAudit.DiscreteUniformBandEscape
