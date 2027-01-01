import Mathlib

/-!
# Discrete triangular unfolding: null periodic and dead-end sets

This module supplies a discrete combinatorial model of the triangular unfolding
argument used for the maximal branching relation in the continuum propagation
estimate (towards (9.1)).

In the paper, triangular unfolding produces null periodic and dead-end sets
for the maximal branching relation of edge waves. Here we model a finite
unfolded half-strip on which free rays have strictly increasing longitudinal
coordinate, so that periodic orbits are impossible and every free ray eventually
exits any fixed window (null dead-end set).

The model is purely discrete and combinatorial. It does not define continuum
bicharacteristics, Mourre estimates or Dirichlet-to-Neumann operators, and
does not prove the continuum finite-domain propagation theorem (9.1).
-/

namespace SteklovAudit.DiscreteNullPeriodicUnfolding

/-- A simple discrete position on the unfolded half-strip: non-negative integer
along the edge direction and a transverse label in {0,1} for the two faces. -/
abbrev Pos := ℕ × Fin 2

/-- A discrete ray is a function from time (ℕ) to positions. -/
abbrev Ray := ℕ → Pos

/-- A ray is a valid free unfolding path if its longitudinal coordinate
increases by exactly one at every time step (constant speed free motion). -/
def isFreePath (r : Ray) : Prop :=
  ∀ t, (r (t + 1)).1 = (r t).1 + 1

/-- A ray eventually exits a fixed longitudinal window of width W. -/
def eventuallyExits (r : Ray) (W : ℕ) : Prop :=
  ∃ T, ∀ t ≥ T, (r t).1 ≥ W

/-- Concrete free ray of constant speed 1 on face 0. -/
def freeRay (t : ℕ) : Pos := (t, 0)

theorem freeRay_isFree : isFreePath freeRay := by
  intro t
  simp [freeRay]

/-- Longitudinal coordinate of a free path after n steps is exactly the start plus n. -/
theorem free_path_progress (r : Ray) (h : isFreePath r) :
    ∀ n, (r n).1 = (r 0).1 + n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := h k
    rw [hstep, ih]
    omega

/-- Free paths cannot be periodic (null periodic set). -/
theorem free_path_null_periodic (r : Ray) (h : isFreePath r) :
    ¬ ∃ p > 0, ∀ t, r (t + p) = r t := by
  intro ⟨p, hp, hPer⟩
  have hprog := free_path_progress r h p
  have heq : (r 0).1 = (r p).1 := by
    simpa using congr_arg Prod.fst (hPer 0)
  rw [hprog] at heq
  omega

/-- Every free path eventually exits any fixed window (null dead-end set). -/
theorem free_path_eventually_exits (r : Ray) (h : isFreePath r) (W : ℕ) :
    eventuallyExits r W := by
  use (r 0).1 + W
  intro t ht
  have hprog := free_path_progress r h t
  omega

theorem freeRay_exits (W : ℕ) : eventuallyExits freeRay W :=
  free_path_eventually_exits freeRay freeRay_isFree W

theorem freeRay_not_periodic : ¬ ∃ p > 0, ∀ t, freeRay (t + p) = freeRay t :=
  free_path_null_periodic freeRay freeRay_isFree

end SteklovAudit.DiscreteNullPeriodicUnfolding
