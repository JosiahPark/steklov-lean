# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-29)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-29  
**Previous collocation:** docs/collocation_gaps_2026-12-28.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL (as of 2026-12-29). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (false O(1+L) majorant and zero-defect reindexing) and by dependent modules.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-28)

### Synthesis of the finite-dimensional cumulative transfer (towards (7.29))

- **New module `SteklovAudit/FiniteDimCumulativeSynthesis.lean`**:
  - Self-contained redefinition of the finite spectral data, counting functions, jumps, total masses and spectral maxima.
  - Theorems collecting the uniform O(1) mass bound, the exact jump-size identity, the cardinality bound on the number of possible jump thresholds (≤ |n| + |m|), and the exact constancy of the cumulative difference beyond both spectral maxima.
  - Synthesis theorem `discrete_fixed_time_cumulative_synthesis` packaging the complete elementary discrete analogue of the fixed-time cumulative transfer.
  - Non-vacuous one-point witness.

This completes the packaging of the finite-dimensional model of (7.29): the cumulative difference is piecewise constant with an explicitly bounded number of jumps of explicit size, is O(1) for every observation level, and is exactly constant outside a finite spectral window. The continuum difficulty remains the control of the defect on the unbounded part of the spectrum.

### Discrete finite-domain light-cone propagation model (towards (9.1))

- **New module `SteklovAudit/DiscreteFiniteDomainPropagation.lean`**:
  - Combinatorial finite metric and light-cone radius.
  - Structure of a light-cone-supported discrete propagator.
  - Theorem `discrete_immediate_support`: for positive integer speed, once time exceeds the maximal combinatorial distance from a source to a finite window, all propagator entries from that source into the window vanish.
  - Non-vacuous zero-propagator witness on a two-point metric.

This supplies an elementary combinatorial skeleton of upper locality / immediate support, the discrete counterpart of the finite-domain propagation statement. Continuum microlocal content (Mourre estimates, bicharacteristic flow, pseudodifferential calculus) remains absent.

### Retained prior advances (unchanged)

- Explicit jump sizes (`FiniteDimJumpSizes.lean`).
- Jump cardinality bound (`FiniteDimJumpCardinality.lean`).
- Uniform O(1) mass bound (`FiniteDimJumpTransfer.lean`).
- Exact stabilization beyond the spectral maximum (`SpectralMaxCumulative.lean`).
- Discrete immediate reflection/transmission support, multi-scale light cones and moving cutoffs.
- Finite-dimensional localized HS high-energy tail vanishing.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit and free of false majorants. The new synthesis theorem makes the discrete model of (7.29) completely elementary. The discrete light-cone model isolates the combinatorial content of (9.1). The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. Remaining issues in discrete resonance models and dihedral sample convergence targets also persist.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` (replace the false O(1+L) bound by the O(1) mass bound, or move the file out of the audit path) so that the build can pass.
- Import the new synthesis and propagation modules into the audit path and verify they compile without `sorry`.
- Strengthen the discrete light-cone model to a quantitative bound on the support radius and a discrete Mourre-type positive-commutator estimate on a finite graph.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
