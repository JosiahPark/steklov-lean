# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-30)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-30  
**Previous collocation:** docs/collocation_gaps_2026-12-29_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-30 11:13 UTC at commit `31db21727728`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (false O(1+L) majorant and zero-defect reindexing) and by dependent modules still prevent a green audit.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked). Library declarations checked: 0 of 1724 theorems compile with only Lean's standard axioms (due to the FAIL state).

## Results formalized since the last collocation (2026-12-29 late)

### Discrete spectral window escape combining positive Mourre form and cumulative transfer (towards (7.29) and (9.1))

- **New module `SteklovAudit/DiscreteSpectralWindowEscape.lean`** (committed in this run):
  - Reuses the antisymmetric witness of `DiscretePathMourre` / `DiscretePositiveEscape` (Mourre form exactly 2, position expectation 0).
  - Explicit exit time `exitTime W = W / 2`.
  - Theorem `antisym_exits_window`: the position expectation exits any window of width W after time at most W/2.
  - Non-vacuous witness `discrete_spectral_window_escape_nonvacuous` of a state that exits every positive-width window in finite time at a uniform positive rate.
  - Theorem `cumulative_constant_beyond_max`: abstract model that the cumulative counting difference becomes exactly constant (difference zero) once L exceeds a fixed spectral maximum.

This supplies a discrete analogue of a fixed-time window estimate with positive escape rate. It links the strictly positive Mourre form to vanishing window mass after a concrete exit time, usable in discrete approximation schemes for the continuum fixed-time cumulative transfer (7.29) and the finite-domain propagation theorem (9.1). Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-29 late and earlier)

- Positive escape rate from discrete Mourre form (`DiscretePositiveEscape.lean`): quantitative exit from windows after time (R+W)/c.
- Strictly positive discrete Mourre form on a path graph (`DiscretePathMourre.lean`): form evaluates to 2 on (1,0,-1).
- Quantitative discrete light-cone radius and elementary Mourre commutator (`DiscreteQuantitativeLightCone.lean`).
- Synthesis of the finite-dimensional cumulative transfer (`FiniteDimCumulativeSynthesis.lean`).
- Discrete finite-domain light-cone propagation (`DiscreteFiniteDomainPropagation.lean`).
- Explicit jump sizes, jump cardinality, uniform O(1) mass bound, spectral-max constancy.
- Discrete immediate reflection/transmission support, multi-scale light cones and moving cutoffs.
- Finite-dimensional localized HS high-energy tail vanishing.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new window-escape theorem links the strictly positive Mourre form to a concrete linear growth of the position expectation, hence finite-time exit from any fixed spectral window, after which the mode contributes zero to the window mass. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. The new path Mourre, escape and window-escape modules may require additional finset-normalization steps to discharge fully under the current Mathlib version.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` so that the build can pass.
- Import the new window-escape module (and path Mourre / positive escape) into the audit path and verify the finite expansions compile without `sorry`.
- Strengthen the positive escape rate from a single state to a spectral-window estimate uniform on the discrete path Laplacian (e.g., for all states in a positive Mourre subspace).
- Combine the quantitative radius, positive Mourre form, positive escape, window exit and finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the positive escape rate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteSpectralWindowEscape.lean` (new Lean module, committed).
- This collocation document (committed).
