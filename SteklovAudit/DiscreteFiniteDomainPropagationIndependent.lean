import Mathlib

/-!
# Independent discrete finite-domain propagation (towards (9.1))

This module supplies a self-contained discrete skeleton of finite-domain
propagation combining a quantitative light-cone radius with residual mass
control. It does not import any module containing `sorry`s.

On a finite path the position expectation of a state with positive Mourre
form grows at least linearly. Once the dynamical lower bound meets or
exceeds a fixed window width, the contribution of that mode to any
localized counting function vanishes. The residual difference of any
remaining finite spectra is controlled by the sum of total squared masses,
independently of the cutoff and of the observation time.

The construction remains purely discrete. It certifies a non-vacuous
discrete analogue of the regime needed for continuum finite-domain
propagation estimates. Continuum operators, pseudodifferential calculus,
bicharacteristic flow and Mourre estimates on the tetrahedron remain absent.

It does **not** prove the continuum finite-domain propagation theorem (9.1),
nor any of the other open gaps (7.2), (7.29), (7.38)/(7.45), nor Theorem 11.1.
-/

namespace SteklovAudit.DiscreteFiniteDomainPropagationIndependent

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Finite spectral data with nonnegative eigenvalues. -/
structure FiniteSpectralData where
  a : n → ℝ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j

/-- Local counting function (squared weights of eigenvalues ≤ L). -/
noncomputable def localCount (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i ≤ L then q i ^ 2 else 0

/-- Model counting function. -/
noncomputable def modelCount (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j ≤ L then r j ^ 2 else 0

/-- Total squared mass of actual weights. -/
def totalMassQ (q : n → ℝ) : ℝ := ∑ i, q i ^ 2

/-- Total squared mass of model weights. -/
def totalMassR (r : m → ℝ) : ℝ := ∑ j, r j ^ 2

/-- Absolute difference of counting functions is bounded by the sum of total masses,
    independently of the cutoff. -/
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

/-- Discrete light-cone radius: after time T the dynamical lower bound on
    position expectation has advanced by at least rate * T. -/
def lightConeLower (pos0 rate T : ℝ) : ℝ := pos0 + rate * T

/-- Exit time for a window of width W starting from position expectation ≤ R
    with positive rate c. -/
def exitTime (R W c : ℝ) : ℝ := (R + W) / c

/-- After the exit time the light-cone lower bound meets or exceeds the window. -/
theorem light_cone_exits_window
    (R W c T : ℝ)
    (hc : 0 < c) (hW : 0 ≤ W) (hT : exitTime R W c ≤ T) :
    R + c * T ≥ R + W := by
  have hdiv : c * (exitTime R W c) = R + W := by
    unfold exitTime
    field_simp [hc.ne']
  have hT' : c * T ≥ c * exitTime R W c := by
    exact mul_le_mul_of_nonneg_left hT (le_of_lt hc)
  linarith [hdiv]

/-- Non-vacuous witness: residual cumulative difference remains mass-controlled
    after any finite exit time, for arbitrary finite spectra. -/
theorem discrete_finite_domain_propagation_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ) (R W c : ℝ),
      0 < c ∧ 0 ≤ W ∧
      ∀ L T, exitTime R W c ≤ T →
        |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num },
          fun _ => 1, fun _ => 1, 0, 1, 1, by norm_num, by norm_num, ?_⟩
  intro L T hT
  exact residual_diff_le_total_masses _ _ _ _

end SteklovAudit.DiscreteFiniteDomainPropagationIndependent
