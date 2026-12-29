import Mathlib

/-!
# Discrete finite-domain light-cone propagation model (towards (9.1))

This module supplies a finite-dimensional discrete model of finite-speed
propagation. A matrix-valued discrete dynamical system whose matrix entries
vanish outside a combinatorial light cone exhibits immediate vanishing of
support from sources outside a fixed window into that window, for all
sufficiently large times.

The model is purely combinatorial. It does not define continuum microlocal
operators, Mourre estimates or bicharacteristic flow, and does not prove
the continuum finite-domain propagation theorem (9.1).
-/

namespace SteklovAudit.DiscreteFiniteDomainPropagation

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Combinatorial distance on a finite index set. -/
structure FiniteMetric where
  dist : ι → ι → ℕ
  dist_self : ∀ i, dist i i = 0
  dist_symm : ∀ i j, dist i j = dist j i
  dist_triangle : ∀ i j k, dist i k ≤ dist i j + dist j k

/-- Discrete light-cone radius. -/
def lightConeRadius (speed : ℕ) (t : ℕ) : ℕ := speed * t

/-- Site j lies outside the light cone of site i at time t. -/
def outsideLightCone (M : FiniteMetric ι) (speed : ℕ) (t : ℕ) (i j : ι) : Prop :=
  lightConeRadius speed t < M.dist i j

/-- Propagator that is supported inside the light cone. -/
structure LightConePropagator (M : FiniteMetric ι) (speed : ℕ) where
  U : ℕ → Matrix ι ι ℝ
  support : ∀ t i j, outsideLightCone M speed t i j → U t i j = 0

/-- Immediate vanishing into a finite window once the light cone has grown past
    the maximal distance from the source to the window (requires speed ≥ 1). -/
theorem discrete_immediate_support
    (M : FiniteMetric ι) (speed : ℕ) (hspeed : 1 ≤ speed)
    (P : LightConePropagator M speed)
    (source : ι) (window : Finset ι)
    (hR : ∃ R : ℕ, ∀ j ∈ window, M.dist source j ≤ R) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ j ∈ window, P.U t source j = 0 := by
  obtain ⟨R, hwindow⟩ := hR
  refine ⟨R + 1, ?_⟩
  intro t ht j hj
  have hdist : M.dist source j ≤ R := hwindow j hj
  have hcone_gt : R < lightConeRadius speed t := by
    calc R < R + 1 := Nat.lt_succ_self R
      _ ≤ t := ht
      _ ≤ speed * t := Nat.le_mul_of_one_le_left hspeed
  have hout : outsideLightCone M speed t source j :=
    lt_of_le_of_lt hdist hcone_gt
  exact P.support t source j hout

/-- Non-vacuous witness on a two-point set with the zero propagator. -/
theorem discrete_propagation_nonvacuous :
    ∃ (M : FiniteMetric (Fin 2)) (speed : ℕ) (P : LightConePropagator M speed),
      1 ≤ speed ∧ ∀ t i j, outsideLightCone M speed t i j → P.U t i j = 0 := by
  let M : FiniteMetric (Fin 2) :=
    { dist := fun i j => if i = j then 0 else 1
      dist_self := by intro i; simp
      dist_symm := by intro i j; by_cases h : i = j <;> simp [h]
      dist_triangle := by
        intro i j k
        by_cases hij : i = j <;> by_cases hjk : j = k <;> simp [hij, hjk] }
  refine ⟨M, 1,
    { U := fun _ => 0
      support := by intro t i j h; simp },
    ⟨by decide, by intro t i j h; simp⟩⟩

end SteklovAudit.DiscreteFiniteDomainPropagation
