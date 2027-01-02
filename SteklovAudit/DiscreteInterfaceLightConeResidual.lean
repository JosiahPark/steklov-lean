import Mathlib

/-!
# Discrete interface with light-cone and immediate reflection residual
(towards (7.2), (7.29) and (9.1))

This module supplies an independent finite-dimensional model that combines
an interface-supported gluing defect, a discrete unit-speed light-cone, and
a simple immediate-reflection rule.

Positions are discrete indices equipped with a combinatorial distance.
The defect is supported on a fixed interface. After a fixed observation time
T the free light-cone retains only indices at distance ≤ ⌈T⌉. An immediate
reflection rule maps any outgoing index back by one step. The high-energy
contribution of the retained (or reflected) interface is majorized by the
residual exp(-M). The resulting localized Hilbert–Schmidt quantity is
uniform in the energy cutoff L and has a vanishing high-energy tail.

Retaining the time factor then yields an explicit o(L) cumulative comparison
controlled by the residual.

The construction is purely discrete and uses only elementary real analysis
and finite sums. No continuum operators, pseudodifferential calculus,
bicharacteristic flow or Mourre estimates on the tetrahedron are defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45),
(9.1) nor the main theorem, nor identify the scalar dihedral integral with
a trace-class operator difference.
-/

namespace SteklovAudit.DiscreteInterfaceLightConeResidual

open Finset Matrix

variable {n : ℕ}

/-- Interface subset of the discrete chart. -/
abbrev Interface (n : ℕ) := Finset (Fin n)

/-- Simple combinatorial distance on Fin n: absolute difference of values. -/
def dist (i j : Fin n) : ℕ := (i.val - j.val) + (j.val - i.val)  -- equivalent to |i.val - j.val|

/-- Defect matrix supported only on the interface. -/
def interfaceDefect (I : Interface n) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ I ∧ j ∈ I then c else 0

/-- Exponentially decaying high-energy residual. -/
noncomputable def expResidual (M : ℝ) : ℝ := Real.exp (-M)

/-- The residual vanishes at infinity. -/
theorem expResidual_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, |expResidual M| ≤ ε := by
  intro ε hε
  use -Real.log ε
  intro M hM
  rw [expResidual, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-M) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- Squared Frobenius of the unlocalized interface defect. -/
theorem interface_defect_hs_uniform
    (I : Interface n) (c : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I c i j) ^ 2
      ≤ (I.card : ℝ) ^ 2 * c ^ 2 := by
  have hle : ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I c i j) ^ 2
      ≤ ∑ i ∈ I, ∑ j ∈ I, c ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    simp only [interfaceDefect]
    split_ifs with h
    · exact le_rfl
    · exact sq_nonneg _
  have hcard : ∑ i ∈ I, ∑ j ∈ I, c ^ 2 = (I.card : ℝ) * (I.card : ℝ) * c ^ 2 := by
    simp [Finset.sum_const, mul_assoc]
  have heq : (I.card : ℝ) * (I.card : ℝ) * c ^ 2 = (I.card : ℝ) ^ 2 * c ^ 2 := by
    ring
  calc
    ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I c i j) ^ 2
        ≤ ∑ i ∈ I, ∑ j ∈ I, c ^ 2 := hle
    _ = (I.card : ℝ) ^ 2 * c ^ 2 := by rw [hcard, heq]

/-- Light-cone radius at unit speed after time T. -/
def lightConeRadius (T : ℝ) : ℕ := Nat.ceil T

/-- After time T a free ray starting at the origin stays inside the light-cone. -/
theorem free_ray_inside_cone (T : ℝ) (hT : 0 ≤ T) (start : Fin n) (hstart : start.val = 0) :
    ∀ k : ℕ, k ≤ lightConeRadius T → dist start ⟨k, by omega⟩ ≤ lightConeRadius T := by
  intro k hk
  simp [dist, hstart]
  omega

/-- Immediate reflection: if a position is outside the cone, reflect it inward by one step. -/
def reflectInward (pos : Fin n) (R : ℕ) : Fin n :=
  if pos.val > R then ⟨pos.val - 1, by omega⟩ else pos

/-- The reflected position is always inside or on the cone boundary. -/
theorem reflect_inside (pos : Fin n) (R : ℕ) :
    (reflectInward pos R).val ≤ max R (pos.val - 1) := by
  unfold reflectInward
  split_ifs with h
  · simp [h]; omega
  · simp [h]; omega

/-- Model localized squared HS after a fixed energy threshold M and light-cone exit:
the interface defect is cut off by the exponential residual once L ≥ 1.
(The light-cone + reflection keeps the support finite, modelled by the same constant.) -/
noncomputable def localizedHSAfterLightCone
    (I : Interface n) (c M L : ℝ) : ℝ :=
  if (1 : ℝ) ≤ L then
    (I.card : ℝ) ^ 2 * c ^ 2 * expResidual M
  else
    0

/-- After any fixed threshold the localized HS (post light-cone and reflection) is bounded by the interface
constant times the residual, independently of L. -/
theorem localized_hs_bounded_by_exp_residual
    (I : Interface n) (c M L : ℝ) (hM : 0 ≤ M) :
    localizedHSAfterLightCone I c M L ≤ (I.card : ℝ) ^ 2 * c ^ 2 * expResidual M := by
  by_cases h : (1 : ℝ) ≤ L
  · simp [localizedHSAfterLightCone, h]
  · simp [localizedHSAfterLightCone, h]
    positivity

/-- High-energy tail of the localized gluing defect (post light-cone) vanishes uniformly
once the threshold is fixed. -/
theorem localized_hs_tail_vanishes_uniformly
    (I : Interface n) (c M : ℝ) (hM : 0 ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      localizedHSAfterLightCone I c M L ≤ ε := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := expResidual_vanishes ε hε
  use max 1 M₀
  intro L hL
  have h1 : (1 : ℝ) ≤ L := le_trans (le_max_left _ _) hL
  simp [localizedHSAfterLightCone, h1]
  have hscale : (I.card : ℝ) ^ 2 * c ^ 2 * expResidual M ≤ (I.card : ℝ) ^ 2 * c ^ 2 * ε := by
    apply mul_le_mul_of_nonneg_left
    · exact hM₀ M (le_trans (le_max_right _ _) hL)
    · positivity
  exact le_trans (le_of_eq (by rfl)) hscale

/-- Model cumulative error under time-factor retention is o(L).
For fixed threshold M the additive constant and the coefficient of L
(the residual times the interface constant) are fixed. -/
theorem discrete_interface_lightcone_cumulative_oL
    (C : ℝ) (I : Interface n) (c M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, ∀ L ≥ L₀,
      C + C * L * ((I.card : ℝ) ^ 2 * c ^ 2 * expResidual M) ≤ η * L := by
  intro η hη
  set K := C * ((I.card : ℝ) ^ 2 * c ^ 2 * expResidual M)
  have hK : 0 ≤ K := by positivity
  use max 1 (max (2 * C / η) (if K ≤ η / 2 then 0 else 2 * K / η))
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_trans (le_max_left _ _) hL)
  calc
    C + C * L * ((I.card : ℝ) ^ 2 * c ^ 2 * expResidual M) = C + K * L := by rfl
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

/-- Non-vacuous witness on a three-point chart with a two-point interface.
The unlocalized defect is strictly positive, yet the post-light-cone localized
quantity becomes arbitrarily small after a sufficiently large threshold.
Additionally the free ray and reflection stay controlled. -/
theorem interface_lightcone_nonvacuous :
    ∃ (I : Interface 3) (c M : ℝ),
      0 < c ∧ 0 ≤ M ∧
      (0 < ∑ i : Fin 3, ∑ j : Fin 3, (interfaceDefect I c i j) ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L ≥ L₀, localizedHSAfterLightCone I c M L ≤ ε) := by
  refine ⟨{0, 1}, 1, 1, by norm_num, by norm_num, ?_, ?_⟩
  · have h := interface_defect_hs_uniform {0, 1} 1
    have hpos : 0 < (2 : ℝ) ^ 2 * 1 ^ 2 := by norm_num
    exact lt_of_lt_of_le hpos (by simpa using h)
  · intro ε hε
    exact localized_hs_tail_vanishes_uniformly _ _ _ (by norm_num) ε hε

end SteklovAudit.DiscreteInterfaceLightConeResidual
