# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-26 run 2)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-26 (independent run)  
**Previous collocation:** docs/collocation_gaps_2026-12-26.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-26 08:15 UTC at commit `19f24aaeb41e`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s (primarily in `FiniteDimCumulativeTransfer.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,660 declarations.

## Results formalized since the last collocation (2026-12-26)

### New diagonal two-dimensional cumulative transfer (towards (7.29))

- **New module `SteklovAudit/DiagonalFin2Cumulative.lean`** (produced this run):
  - Definition `data2` for independent eigenvalues on `Fin 2`.
  - Definition `intertwiner2` for a diagonal intertwiner whose Frobenius defect is controlled by the maximum of the two channel defects.
  - Theorem `diagonal_fin2_cumulative_difference_bounded`: fully proved (no `sorry`) bound on the absolute difference of the local and model counting functions by a constant multiple of the one-dimensional majorant, via complete case analysis on the four eigenvalue-threshold comparisons and elementary arithmetic. The spectra decouple, so the difference is the sum of two independent scalar differences.
  - Theorem `diagonal_fin2_nonvacuous`: zero-defect matching-weight witness on the zero spectrum.

This supplies a concrete, fully discharged special case of the finite-dimensional cumulative transfer skeleton in dimension two under the diagonal (channel-decoupled) hypothesis. The general multi-dimensional non-diagonal expansion and the zero-defect reindexing in `FiniteDimCumulativeTransfer.lean` remain marked `sorry`. The continuum versions stay open.

### Retained prior advances (unchanged)

- Explicit one-dimensional rank-one cumulative transfer (`RankOneCumulativeExplicit.lean`) — models the scalar case of (7.29).
- Discrete moving-cutoff inward flux (`DiscreteMovingCutoff.lean`) — models expanding cutoffs for (9.1).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`) — models the vanishing high-energy tail of (7.2).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`) — discharges a non-vacuous zero-defect special case of (7.29).
- Discrete multi-scale light-cone with geometric error budget.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Rank-one discrete HS models and wedge-coefficient difference of Frobenius norm 1 (`DiscreteHSCumulative.lean`, `WedgeCoeffComparison.lean`).
- Discrete spectral-gap obstruction model (`DiscreteSpectralGapObstruction.lean`).

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative O(1+L) or exact transfer)  
remains fully explicit. The new two-dimensional diagonal case shows that the majorant is realized by elementary case analysis once the spectrum is finite, low-dimensional, and channel-decoupled. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the general finite-dimensional cumulative expansion and non-bijective zero-defect reindexing.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Specialize the general `finite_dim_cumulative_transfer` further (e.g., to low-rank non-diagonal or block-diagonal intertwiners) so that the remaining `sorry` can be replaced by an explicit sum expansion using Cauchy–Schwarz.
- Combine the moving-cutoff estimate with the multi-scale error budget to produce a discrete analogue of an immediate reflection/transmission support statement that survives a controlled spectral-gap obstruction.
- Once the build is green, verify the new module and update the dependency map.
- Outline finite-dimensional approximation schemes that could later support a continuum limit for the HS defect.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
