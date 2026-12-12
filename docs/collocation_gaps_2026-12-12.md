# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-12)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-12  
**Previous collocation:** docs/collocation_gaps_2026-12-11_v2.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit, 2026-12-12 13:01 UTC): 1494/1494 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-11_v2.md)

### New module: `SteklovAudit/AbstractMourreFinite.lean`

- Definitions of `normSq`, `expectation`, and `HasPositiveCommutator` for real finite matrices.
- Theorems: homogeneity of the positive-commutator bound, non-negativity of an integrated positive rate, implication from Mourre hypothesis to a positive formal derivative on the unit sphere, and the elementary antisymmetry of the quadratic form of a commutator.
- This supplies a finite-dimensional abstract positive-commutator (Mourre) hypothesis and shows it implies a linear growth lower bound on the conjugate observable, the algebraic engine behind escape estimates used in propagation arguments.

This strengthens the skeleton for (9.1) by isolating the finite-dimensional content of a Mourre estimate. Still no continuum microlocal content, pseudodifferential calculus, or bicharacteristic flow.

### Unchanged modules relevant to the gaps

- `DiscretePropagationModel.lean`: concrete integer-speed light-cone evolution that instantiates the abstract finite-speed support and feeds the geometric multi-scale budget.
- `FiniteDomainPropagationAbstract.lean`: logical skeleton of finite-speed support + summable geometric error.
- `AbstractHSDefect.lean` / related: finite-dimensional HS localization under projection contraction.
- Cumulative transfer modules: time-factor cancellation yielding o(L) under vanishing tails.
- Dihedral modules: scalar integrability and bounds for the model coefficient.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Instantiate the abstract Mourre hypothesis with a concrete finite matrix family that exhibits linear escape and connect it to a discrete support estimate.
- Add a finite-dimensional model of the good-family cutoff (pseudodifferential cutoffs replaced by projections) and show an abstract O(1) remainder under positive commutator.
- Continue isolating elementary identities appearing in the model edge law (7.38)/(7.45).
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
