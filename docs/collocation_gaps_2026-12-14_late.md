# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-14 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-14 (late / continuation after 05:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-14.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit around 2026-12-14 05:19 UTC): 1565/1565 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-14.md)

### New module: `SteklovAudit/MourreLightConeFinite.lean`

- Theorem `mourre_linear_growth`: under a positive commutator hypothesis with rate θ ≥ 0 and a unit vector, the abstract Heisenberg derivative yields linear growth θ · T of the conjugate observable expectation.
- Definition `mourre_radius θ t = Nat.floor (θ * t)`: explicit discrete light-cone radius controlled by the Mourre constant.
- Theorem `mourre_radius_in_unit_cone`: when 0 ≤ θ ≤ 1 the Mourre-controlled integer radius is contained in the unit-speed discrete light cone of `DiscretePropagationModel`.
- Theorem `nested_hs_independent_of_radius`: nested good cutoffs (from `NestedCutoffsFinite`) preserve the localized Frobenius/HS bound independently of the radius parameter.
- Theorems `mourre_scaled_multi_scale_budget` and `mourre_scaled_remainder`: the abstract geometric multi-scale error budget of `FiniteDomainPropagationAbstract` remains valid and exact when the per-scale constant is scaled by θ, linking the Mourre rate directly to the summable remainder used in the finite-domain propagation skeleton of (9.1).

This module strengthens the finite-dimensional connection between the positive-commutator engine of §9, the localized HS control of (7.2), the nested cutoffs, and the discrete light-cone support. Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- Nested cutoffs, abstract Mourre, concrete examples, discrete propagation, cumulative transfer skeletons, and dihedral scalar modules remain as previously documented.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Discharge a relative commutator estimate between successive nested projections in the finite-dimensional setting.
- Extend the light-cone radius to a family of speeds θ_k that decrease geometrically across nested scales.
- Isolate further elementary algebraic identities appearing in the model edge law (7.38)/(7.45), possibly relating the dihedral angle to finite-matrix traces.
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
