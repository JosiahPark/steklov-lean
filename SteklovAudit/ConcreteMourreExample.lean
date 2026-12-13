import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.DiscretePropagationModel

/-!
# A commutator obstruction and a rank-one positive compression

The original real symmetric pair has zero quadratic form. For a separate
symmetric Hamiltonian and skew generator the commutator is diag(2,-2).
Only its first coordinate gives a positive rate. The discrete support
and scale estimates below are independent arithmetic statements.

What this file does NOT prove:
* the continuum finite-domain propagation theorem (9.1);
* any microlocal estimate, pseudodifferential calculus, or bicharacteristic flow;
* (7.2), (7.29), (7.38)/(7.45), any of H1–H6, or Theorem 11.1.
-/

namespace SteklovAudit.ConcreteMourreExample

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.DiscretePropagationModel

/-- Explicit diagonal Hamiltonian on `Fin 2`. -/
def Hpos : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 0], ![0, 1]]

/-- Explicit off-diagonal conjugate observable. -/
def Apos : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1], ![1, 0]]

/-- The original symmetric pair cannot supply a strict lower bound. -/
theorem original_expectation_zero (ψ : Fin 2 → ℝ) :
    expectation (Hpos * Apos - Apos * Hpos) ψ = 0 := by
  simp only [expectation, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Hpos, Apos]
  <;> ring

theorem original_no_positive_rate (θ : ℝ) (hθ : 0 < θ) :
    ¬ HasPositiveCommutator Hpos Apos θ := by
  intro h
  have he := h (fun _ => 1)
  rw [original_expectation_zero] at he
  simp [normSq] at he
  linarith

/-- Use the swap matrix Apos as Hamiltonian and a skew generator. -/
def generator : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]

def firstAxis : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]

theorem signed_form (ψ : Fin 2 → ℝ) :
    expectation (Apos * generator - generator * Apos) ψ =
      2 * (ψ 0 ^ 2 - ψ 1 ^ 2) := by
  simp only [expectation, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Apos, generator]
  <;> ring

/-- The rate is exact on the first axis and negative on the second. -/
theorem first_axis_rate (ψ : Fin 2 → ℝ) :
    expectation (Apos * generator - generator * Apos)
      (fun i => ∑ j, firstAxis i j * ψ j) =
      2 * normSq (fun i => ∑ j, firstAxis i j * ψ j) := by
  rw [signed_form]
  simp [normSq, firstAxis, Fin.sum_univ_two]

/-- Discrete escape: integer light-cone of radius floor(t/2) is contained in the unit-speed reachable set. -/
theorem half_speed_in_unit_cone (t : ℕ) :
    ∀ x : ℤ, |x| ≤ (t / 2 : ℕ) → x ∈ discrete_evol 1 t := by
  intro x hx
  change |x| ≤ (1 : ℤ) * |(t : ℤ)|
  rw [one_mul, abs_of_nonneg (Int.natCast_nonneg t)]
  exact hx.trans (by exact_mod_cast Nat.div_le_self t 2)

/-- The discrete model re-uses the abstract multi-scale geometric budget. -/
theorem concrete_feeds_multi_scale (C r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, C * r ^ k ≤ C / (1 - r) :=
  discrete_feeds_propagation C r hr hr1 hC

end SteklovAudit.ConcreteMourreExample
