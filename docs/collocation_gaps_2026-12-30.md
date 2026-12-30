# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-30)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-30  
**Previous collocation:** docs/collocation_gaps_2026-12-29_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL (as of 2026-12-30). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (false O(1+L) majorant and zero-defect reindexing) and by dependent modules still prevent a green audit.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-29 late)

### Mass-bounded cumulative counting for finite spectra (towards (7.29))

- **New module `SteklovAudit/MassBoundedCumulative.lean`** (committed in this run):
  - Pure list-based counting function for a finite collection of eigenvalues.
  - Theorem `counting_le_card`: the counting function is at most the list length for every L.
  - Theorem `cumulative_difference_bounded`: the absolute difference of two counting functions is bounded by the sum of the cardinalities, uniformly in L. This is an elementary O(1) mass bound free of false linear majorants.
  - Non-vacuous empty-spectrum witness.

This supplies a self-contained combinatorial model of the fixed-time cumulative transfer that isolates the O(1) mass control without any intertwiner, defect matrix or Hilbert–Schmidt norm. It can serve as a clean base layer for later discrete approximations of (7.29). Continuum difficulties remain.

### Uniform spectral-window escape from positive discrete Mourre form (towards (9.1))

- **New module `SteklovAudit/DiscreteSpectralWindowEscape.lean`** (committed in this run):
  - Theorem `path_position_bounded`: every normalized state on the three-vertex path has position expectation ≤ 2.
  - Theorem `uniform_window_escape`: any normalized state with Mourre form ≥ c > 0 exits a fixed position window of width W in time at most (R + W)/c.
  - Theorem `path_full_window_escape`: every such state escapes the full path window in uniform time bounded by 4/c.

This upgrades the single-state positive-escape rate of the previous collocation to a uniform statement on normalized states of the discrete path. It supplies a skeleton of a fixed-time window estimate with positive escape that can be combined with the finite-dimensional cumulative transfer. Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-29 late and earlier)

- Positive escape rate from discrete Mourre form (`DiscretePositiveEscape.lean`).
- Strictly positive discrete Mourre form on a path graph (`DiscretePathMourre.lean`).
- Quantitative discrete light-cone radius and elementary Mourre commutator.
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

In every finite-dimensional / discrete / list-based model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new mass-bounded counting theorem makes the O(1) control completely elementary and independent of any matrix data. The new uniform window-escape theorem links the strictly positive Mourre form to a concrete finite-time exit from any fixed position window, uniformly for normalized states. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. The new modules are self-contained and avoid those issues.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` so that the build can pass.
- Import the new mass-bounded and spectral-window-escape modules into the audit path and verify they compile without `sorry`.
- Combine the mass-bounded cumulative difference with the uniform window-escape estimate to obtain a discrete analogue of a fixed-time cumulative window estimate with positive escape rate.
- Strengthen the list-based model to include an explicit high-energy tail vanishing for a truncated counting function.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/MassBoundedCumulative.lean` (new Lean module, committed).
- `SteklovAudit/DiscreteSpectralWindowEscape.lean` (new Lean module, committed).
- This collocation document (committed).
