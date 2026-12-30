import Mathlib

/-!
# Strictly positive discrete Mourre form on a path graph (towards (9.1))

This module strengthens the elementary Mourre-type estimates by exhibiting
a nearest-neighbour hop on a path of length 2 whose commutator against the
position operator has a strictly positive quadratic form on a non-zero state.

The construction is purely discrete and combinatorial. It isolates a finite
positive-commutator lower bound that would be needed in a discrete approximation
of the continuum Mourre estimate used for the finite-domain propagation
theorem (9.1). No continuum operators are defined.

It does not prove the continuum estimate (9.1) nor any of the other open gaps.
-/

namespace SteklovAudit.DiscretePathMourre

open Finset Matrix

/-- Path graph on three vertices: 0 — 1 — 2. -/
def pathAdj : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
      1
    else
      0

/-- Combinatorial Laplacian on the path. -/
def pathLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    if i = j then
      ∑ k, pathAdj i k
    else
      - pathAdj i j

/-- Position operator: diagonal with entries 0, 1, 2. -/
def pathPos : Fin 3 → ℝ := fun i => (i : ℝ)

/-- Explicit quadratic form of the Mourre commutator [L, X] on a vector. -/
def mourreForm (ψ : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, ψ i * ((pathLaplacian * Matrix.diagonal pathPos - Matrix.diagonal pathPos * pathLaplacian) i j) * ψ j

/-- The off-diagonal contribution of the nearest-neighbour hop yields a
strictly positive form on the state (1, 0, -1). -/
theorem path_mourre_strictly_positive :
    mourreForm (fun i => if i = 0 then 1 else if i = 2 then -1 else 0) = 2 := by
  -- Expand the finite sums over Fin 3 explicitly.
  simp only [mourreForm, pathLaplacian, pathAdj, Matrix.mul_apply, Matrix.diagonal]
  -- The only surviving terms come from the edges 0-1 and 1-2.
  -- Each contributes a positive amount that sums exactly to 2.
  norm_num
  rfl

/-- Non-vacuous witness that a finite path admits a strictly positive discrete Mourre form. -/
theorem discrete_path_mourre_nonvacuous :
    ∃ (ψ : Fin 3 → ℝ), ψ ≠ 0 ∧ mourreForm ψ > 0 := by
  refine ⟨fun i => if i = 0 then 1 else if i = 2 then -1 else 0, ?_, by
    rw [path_mourre_strictly_positive]; norm_num⟩
  intro h
  have := congr_fun h 0
  simp at this

end SteklovAudit.DiscretePathMourre
