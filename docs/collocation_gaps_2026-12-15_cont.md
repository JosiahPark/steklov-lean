# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-15 continuation)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-15 (continuation after previous collocation)  
**Previous collocation:** docs/collocation_gaps_2026-12-15.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful audit (referenced in prior collocation): 1581/1581 theorems compile with only standard axioms (STATUS.md currently reports a transient failure at a later commit; last passing commit remains the reference).  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-15.md)

### New module: `SteklovAudit/RelativeCommutatorExplicit.lean`

- Theorem `first_axis_nested_relative_zero`: successive projections in the constant first-axis nested family are identical, so the relative commutator expectation vanishes.  
- Theorem `first_axis_relative_remainder`: explicit algebraic identity
  ```
  expectation(full) - expectation(first-axis projected) = -2 (ψ 1)^2
  ```
  for the signed form of ConcreteMourreExample.  
- Theorem `first_axis_relative_nonpos`: the relative remainder is non-positive (localization does not increase the signed quadratic form).  
- Theorems `geometric_speed_cumulative_cancellation` and `geometric_speed_cancelled_le_budget`: the unused geometric multi-scale remainder of GeometricSpeedNested, after multiplication by a fixed observation time and cancellation against the `1/|t|` kernel factor, is bounded by the total budget independently of the number of scales. This tightens the link between the geometric-speed engine (supporting (9.1) and (7.2) skeletons) and the fixed-time cumulative cancellation used for (7.29).

This module discharges the concrete relative-commutator identity recommended in the prior collocation and adds a direct connection from geometric speeds to the time-factor cancellation. Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- Nested cutoffs, abstract Mourre, concrete examples, discrete propagation, cumulative transfer skeletons, Mourre light-cone, geometric speeds, and dihedral scalar modules remain as previously documented.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.  
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Extend the relative remainder identity to a non-constant nested family of projections on a larger finite space (e.g., Fin 3 or Fin 4).  
- Isolate a 2×2 hyperbolic matrix family whose eigenvalue difference or trace difference recovers a truncated Riemann-sum version of the dihedral integrand (7.38)/(7.45).  
- Package the cancelled geometric remainder as an input to the abstract vanishing-tail o(L) statement of CumulativeTransferAbstract.  
- Outline a spectral-projection approximation scheme (increasing finite subspaces) that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
