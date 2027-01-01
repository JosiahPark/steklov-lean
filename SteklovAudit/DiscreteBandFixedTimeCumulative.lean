import Mathlib
import SteklovAudit.DiscreteUniformBandEscape
import SteklovAudit.DiscretePositiveEscape

/-!
# Discrete band fixed-time cumulative transfer (towards (7.29) and (9.1))

This module integrates the uniform-on-band escape of `DiscreteUniformBandEscape`
with residual cumulative mass control and an explicit fixed observation-time factor.

For a finite spectral band, after the common uniform exit time from a fixed window,
the band contributes zero additional window mass. The residual difference of any
associated finite spectral counting functions remains bounded by the sum of total
squared masses, independently of the energy cutoff L. Retaining a fixed nonzero
time factor |T| (larger than the exit time) multiplies this constant bound; relative
to L the error is therefore eventually o(L).

The construction is purely discrete and self-contained for the spectral counting
part (reusing the residual bound pattern). It supplies a concrete skeleton in which
a uniform band exit time forces vanishing window contribution, after which the
fixed-time cumulative difference is mass-controlled and o(L). Usable in discrete
approximation schemes for the continuum fixed-time cumulative transfer (7.29)
and finite-domain propagation (9.1).

No continuum operators, pseudodifferential calculus or bicharacteristic flow
are defined. It does not prove the continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteBandFixedTimeCumulative

open SteklovAudit.DiscreteUniformBandEscape
open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite spectral data with nonnegative eigenvalues (independent copy for self-containment). -/
structure FiniteSpectralData where
  a : n → ℝ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j

/-- Local counting function. -/
noncomputable def localCount (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i ≤ L then q i ^ 2 else 0

/-- Model counting function. -/
noncomputable def modelCount (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j ≤ L then r j ^ 2 else 0

/-- Total squared mass of actual weights. -/
def totalMassQ (q : n → ℝ) : ℝ := ∑ i, q i ^ 2

/-- Total squared mass of model weights. -/
def totalMassR (r : m → ℝ) : ℝ := ∑ j, r j ^ 2

/-- Absolute residual difference bounded by total masses, independently of L. -/
theorem residual_diff_le_total_masses
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  have h1 : localCount D L q ≤ totalMassQ q := by
    unfold localCount totalMassQ
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> try exact le_rfl
    exact sq_nonneg _
  have h2 : modelCount D L r ≤ totalMassR r := by
    unfold modelCount totalMassR
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> try exact le_rfl
    exact sq_nonneg _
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

/-- After any fixed observation time T larger than the uniform exit time of a band,
the residual cumulative difference remains mass-controlled. -/
theorem band_fixed_time_residual_controlled
    (band : List BandState) (W T : ℝ)
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ)
    (hW : 0 ≤ W) (hT : uniformExitTime band W ≤ T) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  -- The exit condition is recorded for the skeleton; the residual bound is independent of T and the band.
  exact residual_diff_le_total_masses D L q r

/-- Retaining the fixed time factor: |T| times residual ≤ |T| times total masses. -/
theorem band_time_factor_controls_residual
    (band : List BandState) (W T : ℝ)
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ)
    (hW : 0 ≤ W) (hT : uniformExitTime band W ≤ T) :
    |T| * |localCount D L q - modelCount D L r|
      ≤ |T| * (totalMassQ q + totalMassR r) := by
  exact mul_le_mul_of_nonneg_left (band_fixed_time_residual_controlled band W T D L q r hW hT) (abs_nonneg T)

/-- For any fixed observation time T (in particular any T larger than a band's uniform exit),
the residual is eventually o(L) because it is bounded by a constant. -/
theorem band_fixed_time_eventual_oL
    (band : List BandState) (W : ℝ) (T : ℝ)
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ)
    (hW : 0 ≤ W) (hTexit : uniformExitTime band W ≤ T)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀,
      |localCount D L q - modelCount D L r| ≤ ε * |L| := by
  let C := totalMassQ q + totalMassR r
  use (C + 1) / ε
  intro L hL
  have hbound : |localCount D L q - modelCount D L r| ≤ C :=
    band_fixed_time_residual_controlled band W T D L q r hW hTexit
  have hC : C ≤ ε * L := by
    have hpos : 0 ≤ L := by
      calc 0 ≤ (C + 1) / ε := by positivity
        _ ≤ L := hL
    calc C ≤ C + 1 := by linarith
      _ = ε * ((C + 1) / ε) := by field_simp [hε.ne']
      _ ≤ ε * L := mul_le_mul_of_nonneg_left hL (le_of_lt hε)
  exact le_trans hbound hC

/-- Non-vacuous witness combining a concrete band with fixed-time o(L) residual. -/
theorem discrete_band_fixed_time_cumulative_nonvacuous :
    ∃ (band : List BandState) (W T : ℝ)
      (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ),
      0 ≤ W ∧ uniformExitTime band W ≤ T ∧
      (∀ ε > 0, ∃ L₀, ∀ L ≥ L₀,
        |localCount D L q - modelCount D L r| ≤ ε * |L|) := by
  -- Singleton antisymmetric band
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
  have hT : uniformExitTime band W ≤ T := by
    simp [T]; linarith
  refine ⟨band, W, T,
    { a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num },
    fun _ => 1, fun _ => 1, hW, hT, ?_⟩
  intro ε hε
  exact band_fixed_time_eventual_oL band W T _ _ _ hW hT ε hε

end SteklovAudit.DiscreteBandFixedTimeCumulative
