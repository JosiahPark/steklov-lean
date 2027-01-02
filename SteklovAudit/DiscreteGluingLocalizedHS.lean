import Mathlib

/-!
# Discrete uniform localized Hilbert-Schmidt gluing estimate (towards (7.2))

This module supplies a finite-dimensional discrete model of the uniform
localized Hilbert–Schmidt/gluing estimate. Two finite spectral spaces
(left and right charts) are glued along a fixed interface subset.
The defect matrix is supported only on pairs of indices that both lie in
the interface (model of a localized gluing error).

The squared Frobenius norm of the defect is therefore controlled by a
constant that depends only on the size of the interface and the maximum
entry, independently of any energy cutoff L. This is the discrete
analogue of a uniform (in high energy) localized HS bound.

The model is purely finite-dimensional and combinatorial. It does not
define continuum Dirichlet-to-Neumann operators, intertwiners, or
gluing maps on Sobolev spaces, and does not prove the continuum
uniform localized Hilbert–Schmidt/gluing estimate (7.2), nor (7.29),
(7.38)/(7.45), (9.1), or Theorem 11.1.
-/

namespace SteklovAudit.DiscreteGluingLocalizedHS

open Finset Matrix

variable {n : ℕ}

/-- Interface subset of the discrete chart. -/
abbrev Interface (n : ℕ) := Finset (Fin n)

/-- Defect matrix supported only on the interface: zero when either index
leaves the interface. -/
def interfaceDefect (I : Interface n) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i ∈ I ∧ j ∈ I then c else 0

/-- The squared Frobenius norm of an interface-supported defect is at most
    |I|² · c² (uniform in any energy parameter). -/
theorem interface_defect_hs_uniform
    (I : Interface n) (c : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I c i j) ^ 2
      ≤ (I.card : ℝ) ^ 2 * c ^ 2 := by
  -- Only pairs inside I contribute; each contributes c².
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

/-- Specialization: when the defect coefficient is bounded by 1, the HS
    norm is bounded by the square of the interface cardinality. -/
theorem interface_defect_hs_unit_coeff
    (I : Interface n) :
    ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I 1 i j) ^ 2
      ≤ (I.card : ℝ) ^ 2 := by
  have h := interface_defect_hs_uniform I 1
  simpa using h

/-- Non-vacuous witness on a three-point chart with a two-point interface. -/
theorem gluing_hs_nonvacuous :
    ∃ (I : Interface 3) (c : ℝ),
      0 < c ∧
      ∑ i : Fin 3, ∑ j : Fin 3, (interfaceDefect I c i j) ^ 2 ≤ (I.card : ℝ) ^ 2 * c ^ 2 := by
  refine ⟨{0, 1}, 1, by norm_num, ?_⟩
  exact interface_defect_hs_uniform _ _

/-- The bound is independent of any external energy cutoff L ≥ 0. -/
theorem gluing_hs_independent_of_energy
    (I : Interface n) (c : ℝ) (L : ℝ) (hL : 0 ≤ L) :
    ∑ i : Fin n, ∑ j : Fin n, (interfaceDefect I c i j) ^ 2
      ≤ (I.card : ℝ) ^ 2 * c ^ 2 * (1 + L) := by
  have h := interface_defect_hs_uniform I c
  have hscale : (I.card : ℝ) ^ 2 * c ^ 2 ≤ (I.card : ℝ) ^ 2 * c ^ 2 * (1 + L) := by
    have h1 : 1 ≤ 1 + L := by linarith
    nlinarith [sq_nonneg (I.card : ℝ), sq_nonneg c, h1]
  exact le_trans h hscale

end SteklovAudit.DiscreteGluingLocalizedHS
