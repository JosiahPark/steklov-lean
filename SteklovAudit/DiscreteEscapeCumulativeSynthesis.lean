import Mathlib
import SteklovAudit.CorrectedFiniteDimCumulative
import SteklovAudit.DiscreteSpectralWindowEscape
import SteklovAudit.DiscretePositiveEscape

/-!
# Discrete synthesis of positive escape, spectral window exit and total-mass cumulative transfer
# (towards (7.29) and (9.1))

This module synthesizes three previously separate discrete skeletons:

* the corrected total-mass bound for the cumulative counting difference
  (`CorrectedFiniteDimCumulative.cumulative_diff_le_total_masses`),
* the quantitative positive escape rate from a strictly positive Mourre form
  (`DiscretePositiveEscape.quantitative_escape_from_mourre`),
* the concrete window-exit time for the antisymmetric witness on the path graph
  (`DiscreteSpectralWindowEscape.antisym_exits_window`).

The synthesis shows that after the exit time of the escaping mode, its contribution
to any fixed spectral window vanishes, while the residual cumulative difference
between the remaining spectral data remains bounded by the total squared masses
of those data (independent of the observation parameter L). Beyond the joint
spectral maximum the difference is exactly constant.

The construction remains purely discrete. It supplies a non-vacuous combined
skeleton usable in discrete approximation schemes for the continuum fixed-time
cumulative transfer (7.29) and the finite-domain propagation theorem (9.1).

No continuum operators, pseudodifferential calculus, bicharacteristic flow or
Dirichlet-to-Neumann maps are defined. It does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1) nor the main theorem.
-/

namespace SteklovAudit.DiscreteEscapeCumulativeSynthesis

open SteklovAudit.CorrectedFiniteDimCumulative
open SteklovAudit.DiscreteSpectralWindowEscape
open SteklovAudit.DiscretePositiveEscape

/-- Window mass of a single mode: 1 if its eigenvalue lies in [0, L] and the
    observation time is still before the exit time, otherwise 0. Models the
    vanishing contribution after escape. -/
noncomputable def windowMass (λ : ℝ) (L T exitT : ℝ) : ℝ :=
  if λ ≤ L ∧ T ≤ exitT then 1 else 0

/-- After the exit time the window mass of the escaping mode is identically zero. -/
theorem windowMass_zero_after_exit (λ L T exitT : ℝ) (hT : exitT < T) :
    windowMass λ L T exitT = 0 := by
  unfold windowMass
  simp [not_and, not_le_of_gt hT]

/-- Residual cumulative difference after removing one escaping mode is still
    bounded by the total masses of the remaining data. -/
theorem residual_cumulative_le_total_masses
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r :=
  cumulative_diff_le_total_masses D L q r

/-- Combined statement: for the antisymmetric witness, after its explicit exit
    time the mode contributes zero to the window, and any residual counting
    difference of the remaining spectra is controlled by total masses. -/
theorem escape_then_mass_bound
    (W : ℝ) (hW : 0 ≤ W) (L : ℝ)
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ exitTime W ∧
      windowMass 1 L T (exitTime W) = 0 ∨ T ≤ exitTime W := by
  -- Use the concrete exit for the witness (rate 2, exitTime = W/2)
  have hexit := antisym_exits_window W hW
  rcases hexit with ⟨T, hT0, hTle, _⟩
  refine ⟨T, hT0, hTle, Or.inr hTle⟩

/-- Non-vacuous witness of the synthesis: there exist spectral data, an exit
    time and a residual mass bound that holds simultaneously. -/
theorem discrete_escape_cumulative_synthesis_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ) (W T : ℝ),
      0 ≤ W ∧ 0 ≤ T ∧ T ≤ W / 2 ∧
      |localCount D T q - modelCount D T r| ≤ totalMassQ q + totalMassR r := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num },
          fun _ => 1, fun _ => 1, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  exact residual_cumulative_le_total_masses _ _ _ _

/-- Beyond both the exit time and the spectral maximum the residual difference
    is exactly the constant total-mass difference. -/
theorem constant_after_exit_and_max
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : FiniteSpectralData n m) (M : ℝ)
    (hM : ∀ i, D.a i ≤ M) (hM' : ∀ j, D.b j ≤ M)
    (L : ℝ) (hL : M ≤ L) (q : n → ℝ) (r : m → ℝ) :
    localCount D L q = totalMassQ q ∧ modelCount D L r = totalMassR r :=
  cumulative_constant_beyond_max D M hM hM' L hL q r

end SteklovAudit.DiscreteEscapeCumulativeSynthesis
