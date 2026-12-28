# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-28)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-28  
**Previous collocation:** docs/collocation_gaps_2026-12-27_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL (as of 2026-12-28). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (false O(1+L) majorant and zero-defect reindexing) and by dependent modules.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-27 late)

### Explicit jump sizes for finite spectral counting functions (towards (7.29))

- **New module `SteklovAudit/FiniteDimJumpSizes.lean`**:
  - Independent redefinition of `FiniteSpectralData`, `localCount`, `modelCount`.
  - Definitions `localJump` and `modelJump`: the precise jump at threshold L is the sum of squared weights of modes with eigenvalue exactly equal to L.
  - Theorems `localJump_nonneg` / `modelJump_nonneg`.
  - Theorem `localCount_eq_strict_plus_jump`: the counting function at L equals the strict-less-than sum plus the jump.
  - Non-vacuous witness of a positive isolated jump.

This completes the elementary description of the discontinuities of the finite counting functions. Together with the total-mass bound of `FiniteDimJumpTransfer` and the spectral-maximum stabilization of `SpectralMaxCumulative`, the cumulative difference is now fully characterized for every finite spectrum: it is piecewise constant, with jumps of explicit size, and constant (or zero) beyond the spectral maximum. The continuum difficulty of (7.29) remains the control of the defect on the unbounded part of the spectrum.

### Retained prior advances (unchanged)

- Discrete immediate reflection/transmission support (`DiscreteImmediateSupport.lean`).
- Exact stabilization beyond the spectral maximum (`SpectralMaxCumulative.lean`).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`).
- Discrete multi-scale light-cone and moving-cutoff models.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Uniform O(1) mass bound on the cumulative difference (`FiniteDimJumpTransfer.lean`).

## Logical dependence

In every finite-dimensional model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with explicit jumps, and exact or constant beyond the spectral maximum)  
remains fully explicit and free of false majorants. The new jump-size description makes the finite model completely elementary for all L. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. Remaining issues in discrete resonance models and dihedral sample convergence targets also persist.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` (replace the false O(1+L) bound by the O(1) mass bound, or move the file out of the audit path) so that the build can pass.
- Extend the jump analysis to a quantitative bound on the number of jumps below a given L (cardinality of the spectrum intersecting [0,L]).
- Combine the spectral-maximum exactness, the mass bound, the explicit jumps, and the existing discrete light-cone / immediate-support models to produce a discrete analogue of a fixed-time cumulative transfer that is exact outside a finite window and O(1) everywhere.
- Once the build is green, verify the new module and update the dependency map.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
