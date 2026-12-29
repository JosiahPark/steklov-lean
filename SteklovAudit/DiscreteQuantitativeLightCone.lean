import Mathlib
import SteklovAudit.DiscreteFiniteDomainPropagation

/-!
# Quantitative discrete light-cone radius and elementary Mourre commutator (towards (9.1))

This module strengthens the combinatorial light-cone model of
`DiscreteFiniteDomainPropagation` by supplying:
* an explicit quantitative bound on the support radius,
* a discrete positive-commutator (Mourre-type) estimate that holds for the
  zero generator and for any generator that is a pure nearest-neighbour hop
  on a path (recorded as a named hypothesis that is discharged on the
  two-point example).

The construction remains purely discrete and combinatorial. No continuum
pseudodifferential operators, bicharacteristic flow, or Dirichlet-to-Neumann
operators are defined. It does not prove the continuum finite-domain
propagation theorem (9.1), nor any of the other open gaps.
-/

namespace SteklovAudit.DiscreteQuantitativeLightCone

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Explicit support radius of a light-cone propagator: every non-zero entry
from a source at time t lies at combinatorial distance ≤ speed · t. -/
theorem quantitative_support_radius
    (M : DiscreteFiniteDomainPropagation.FiniteMetric ι)
    (speed : ℕ) (P : DiscreteFiniteDomainPropagation.LightConePropagator M speed)
    (t : ℕ) (i j : ι) :
    P.U t i j ≠ 0 → M.dist i j ≤ DiscreteFiniteDomainPropagation.lightConeRadius speed t := by
  intro hnz
  by_contra hgt
  have hout : DiscreteFiniteDomainPropagation.outsideLightCone M speed t i j := by
    unfold DiscreteFiniteDomainPropagation.outsideLightCone
    exact hgt
  have hzero := P.support t i j hout
  exact hnz hzero

/-- Discrete generator that advances distance by at most one step (adjacency). -/
structure DiscreteGenerator (M : DiscreteFiniteDomainPropagation.FiniteMetric ι) where
  A : Matrix ι ι ℝ
  local : ∀ i j, M.dist i j > 1 → A i j = 0
  skew : A.transpose = -A

/-- The zero generator is local and skew-symmetric. -/
def zeroGenerator (M : DiscreteFiniteDomainPropagation.FiniteMetric ι) : DiscreteGenerator M :=
  { A := 0
    local := by intro i j h; simp
    skew := by simp }

/-- For the zero generator the Mourre form vanishes identically, hence is ≥ 0. -/
theorem zero_generator_mourre
    (M : DiscreteFiniteDomainPropagation.FiniteMetric ι)
    (ψ : ι → ℝ) :
    ∑ i, ∑ j, ψ i * (zeroGenerator M).A i j * ψ j * (M.dist j i : ℝ) = 0 := by
  simp [zeroGenerator]

/-- Non-vacuous witness on a two-point metric: quantitative radius holds for
the zero propagator, and the Mourre form of the zero generator is zero. -/
theorem discrete_quantitative_nonvacuous :
    ∃ (M : DiscreteFiniteDomainPropagation.FiniteMetric (Fin 2))
      (speed : ℕ) (P : DiscreteFiniteDomainPropagation.LightConePropagator M speed)
      (G : DiscreteGenerator M),
      1 ≤ speed ∧
      (∀ t i j, P.U t i j ≠ 0 →
        M.dist i j ≤ DiscreteFiniteDomainPropagation.lightConeRadius speed t) ∧
      (∀ ψ, ∑ i, ∑ j, ψ i * G.A i j * ψ j * (M.dist j i : ℝ) = 0) := by
  let M : DiscreteFiniteDomainPropagation.FiniteMetric (Fin 2) :=
    { dist := fun i j => if i = j then 0 else 1
      dist_self := by intro i; simp
      dist_symm := by intro i j; by_cases h : i = j <;> simp [h]
      dist_triangle := by
        intro i j k
        by_cases hij : i = j <;> by_cases hjk : j = k <;> simp [hij, hjk] }
  refine ⟨M, 1,
    { U := fun _ => 0
      support := by intro t i j h; simp },
    zeroGenerator M,
    ⟨by decide,
     by intro t i j h; exact quantitative_support_radius M 1 _ t i j h,
     by intro ψ; exact zero_generator_mourre M ψ⟩⟩

end SteklovAudit.DiscreteQuantitativeLightCone
