# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-15)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-15 (continuation after 05:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-14_late.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit around 2026-12-14 22:39 UTC): 1581/1581 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-14_late.md)

### New module: `SteklovAudit/GeometricSpeedNested.lean`

- Definition `geometric_speed θ ρ k = θ * ρ ^ k`: family of geometrically decreasing Mourre speeds across nested scales.
- Theorem `geometric_radius_in_unit_cone`: when 0 ≤ θ ≤ 1 and 0 ≤ ρ ≤ 1 the integer radius controlled by the geometric speed at each scale remains inside the unit-speed discrete light cone of `DiscretePropagationModel`.
- Theorem `relative_expectation_majorant`: the absolute difference of quadratic-form expectations between two matrices is bounded by the entrywise absolute difference contracted against the absolute values of the state (elementary majorant for relative gluing estimates).
- Theorems `geometric_speed_multi_scale_budget` and `geometric_speed_remainder`: the abstract geometric multi-scale error budget remains uniformly controlled and has an exact closed-form remainder when the per-scale constant itself decays geometrically with ratio ρ, provided ρ r < 1.

This module strengthens the finite-dimensional connection between the positive-commutator engine of §9, the localized HS control of (7.2), nested cutoffs, and discrete light-cone support by allowing scale-dependent speeds. Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- Nested cutoffs, abstract Mourre, concrete examples, discrete propagation, cumulative transfer skeletons, Mourre light-cone, and dihedral scalar modules remain as previously documented.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Discharge a concrete relative commutator identity for the first-axis nested example on Fin 2, computing the difference explicitly.
- Isolate an elementary finite-matrix approximation to the dihedral integrand of (7.38)/(7.45) (e.g., a 2×2 rotation or hyperbolic matrix whose trace difference recovers a truncated version of the integral).
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced (spectral projection onto increasing finite subspaces).
- Connect the geometric-speed budget more tightly to the cumulative transfer time-factor cancellation of (7.29).

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
