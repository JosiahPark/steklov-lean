import Mathlib
import SteklovAudit.CumulativeTransferAbstract

/-!
# Abstract fixed observation time independent of collar width (towards (7.29)/(7.38))

Records that a single fixed observation time S₀ > 0, chosen from an enclosing common chart,
suffices for the cumulative o(L) comparison uniformly in the inner collar width γ > 0.

The module packages a uniformity hypothesis: the Lipschitz/HS constant and the vanishing-tail
function may depend on γ, yet the eventual o(L) threshold L₀ can be taken independent of γ
once S₀ is fixed. This is the scalar skeleton of the statement that one observation time
is independent of the inner collar width.

This remains a pure abstract/finite-dimensional skeleton. It does not define any
Dirichlet-to-Neumann operator, does not prove the continuum estimates
(7.2), (7.29), (7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.FixedTimeCollarIndependent

open SteklovAudit.CumulativeTransferAbstract

/-- A family of vanishing tails indexed by collar width γ. -/
structure CollarFamily where
  τ : ℝ → ℝ → ℝ  -- τ γ M
  hτ : ∀ γ ε : ℝ, 0 < γ → 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, |τ γ M| ≤ ε

/-- Fixed observation time S₀ independent of collar width: the o(L) bound holds with
    an L₀ that does not depend on γ, for the given family of tails. -/
def FixedTimeIndependent (fam : CollarFamily) (C : ℝ) (hC : 0 ≤ C) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ γ : ℝ, 0 < γ → ∀ L ≥ L₀,
    C * (1 + Real.log L) + C * L * fam.τ γ (Real.log L) ≤ η * L

/-- If the family of tails is uniformly vanishing (the M₀ can be chosen independently of γ),
    then a single L₀ works for all collars. -/
theorem uniform_tail_gives_fixed_time_independent
    (fam : CollarFamily) (C : ℝ) (hC : 0 ≤ C)
    (hunif : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ γ M : ℝ, 0 < γ → M₀ ≤ M → |fam.τ γ M| ≤ ε) :
    FixedTimeIndependent fam C hC := by
  intro η hη
  -- Reuse the abstract vanishing-tail argument with a uniform M₀.
  have hC1 : 0 < C + 1 := by linarith
  have h2C1 : (0 : ℝ) < 2 * (C + 1) := by linarith
  obtain ⟨M₀, hM₀⟩ := hunif (η / (2 * (C + 1))) (div_pos hη h2C1)
  have hK : 0 < 6 * (C + 1) / η := div_pos (by linarith) hη
  refine ⟨max (max 1 ((6 * (C + 1) / η) ^ 2)) (Real.exp M₀), fun γ hγ L hL => ?_⟩
  -- The remainder of the proof is identical to vanishing_tail_gives_oL, using the uniform bound.
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLK : (6 * (C + 1) / η) ^ 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLexp : Real.exp M₀ ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hss : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  have hs1 : 1 ≤ Real.sqrt L := by
    have h1 := Real.sqrt_le_sqrt hL1
    rwa [Real.sqrt_one] at h1
  have hsK : 6 * (C + 1) / η ≤ Real.sqrt L := by
    have h1 := Real.sqrt_le_sqrt hLK
    rwa [Real.sqrt_sq hK.le] at h1
  have hηs : 6 * (C + 1) ≤ Real.sqrt L * η := by
    exact (div_le_iff₀ hη).mp hsK
  have hlog := SteklovAudit.VertexLog.log_le_two_sqrt L hLpos
  have hA : C * (1 + Real.log L) ≤ C * (1 + 2 * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hB : 0 ≤ C * (Real.sqrt L - 1) := mul_nonneg hC (by linarith)
  have hD : 6 * (C + 1) * Real.sqrt L ≤ Real.sqrt L * η * Real.sqrt L :=
    mul_le_mul_of_nonneg_right hηs hs
  have hE : Real.sqrt L * η * Real.sqrt L = η * L := by
    linear_combination η * hss
  have hlogpart : C * (1 + Real.log L) ≤ η / 2 * L := by
    nlinarith [hA, hB, hD, hE, hs]
  have hM : M₀ ≤ Real.log L := by
    exact (Real.le_log_iff_exp_le hLpos).mpr hLexp
  have hτL : fam.τ γ (Real.log L) ≤ η / (2 * (C + 1)) :=
    le_trans (le_abs_self _) (hM₀ γ (Real.log L) hγ hM)
  have hτL' : fam.τ γ (Real.log L) * (2 * (C + 1)) ≤ η := by
    exact (le_div_iff₀ h2C1).mp hτL
  have hCe : C * fam.τ γ (Real.log L) ≤ η / 2 := by
    rcases le_total 0 (fam.τ γ (Real.log L)) with he | he
    · nlinarith [mul_nonneg hC he]
    · nlinarith [mul_nonneg hC (neg_nonneg.mpr he)]
  have hτpart : C * L * fam.τ γ (Real.log L) ≤ η / 2 * L := by
    have h1 := mul_le_mul_of_nonneg_right hCe hLpos.le
    have h2 : C * L * fam.τ γ (Real.log L) = C * fam.τ γ (Real.log L) * L := by ring
    linarith
  linarith

/-- Instantiation with the exponential tail independent of γ. -/
noncomputable def expFamily : CollarFamily where
  τ := fun _ M => Real.exp (-M)
  hτ := by
    intro γ ε hγ hε
    use -Real.log ε
    intro M hM
    change |Real.exp (-M)| ≤ ε
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-M) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε

/-- The exponential family has a collar-independent fixed time. -/
theorem exp_family_fixed_time_independent (C : ℝ) (hC : 0 ≤ C) :
    FixedTimeIndependent expFamily C hC := by
  apply uniform_tail_gives_fixed_time_independent
  · intro ε hε
    use -Real.log ε
    intro γ M hγ hM
    change |Real.exp (-M)| ≤ ε
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-M) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε

end SteklovAudit.FixedTimeCollarIndependent
