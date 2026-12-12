# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-11 evening)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-11 (evening run)  
**Previous collocation:** docs/collocation_gaps_2026-12-11.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit): 1491/1491 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, or pure logical skeletons.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-11.md)

### New module: `SteklovAudit/DiscretePropagationModel.lean`

- Concrete discrete evolution `discrete_evol` on ℤ with integer speed.
- `discrete_finite_speed_int`: the integer light-cone satisfies the support bound used by the abstract `FiniteSpeedSupport`.
- `discrete_feeds_propagation` and `discrete_remainder`: the multi-scale geometric budget and exact unused remainder apply non-vacuously to this discrete model.

This strengthens the skeleton for (9.1) by exhibiting an explicit discrete instance that satisfies finite-speed support and feeds the already-proved geometric error bound. Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- `AbstractHSDefect.lean` / `AbstractHSDefectClosed.lean` / `UniformHS71.lean` / `IntegratedHSTransfer.lean` / `SaturationExample.lean`: finite-dimensional HS localization and its saturation; logical dependence (7.2-style growth) ⇒ (7.29-style o(L) under vanishing tail).
- `Cumulative729Support.lean` / `AbstractTransferB.lean`: scalar and spectral-coordinate models of the time-factor Duhamel cancellation that yields o(L).
- `EdgeFromModel.lean`: reduction of H5 to the pair (model law (7.38)/(7.45), cumulative comparison o(L)).
- Dihedral* modules: the scalar dihedral coefficient is integrable, positive, and satisfies the expected bounds and monotonicity.
- `FiniteDomainPropagationAbstract.lean`: the logical skeleton that the new discrete model instantiates.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Verify the new discrete module under CI and, if needed, strengthen the connection to the full abstract `FiniteSpeedSupport` definition.
- Add an abstract positive-commutator (Mourre) hypothesis for finite matrices and show it implies a discrete support or escape estimate.
- Continue to isolate further elementary identities that appear in the paper’s proof of the model edge law (7.38)/(7.45).
- Outline a finite-dimensional approximation scheme that could later be used to justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
