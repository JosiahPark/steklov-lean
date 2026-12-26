# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-26)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-26  
**Previous collocations:** docs/collocation_gaps_2026-12-25.md and earlier  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-26 06:40 UTC at commit `cc5ed85377cc`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s (primarily in `FiniteDimCumulativeTransfer.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,657 declarations.

## Results formalized since the last collocation (2026-12-25)

### New explicit one-dimensional rank-one cumulative transfer (towards (7.29))

- **New module `SteklovAudit/RankOneCumulativeExplicit.lean`** (produced this run):
  - Definitions `data1` and `intertwiner1` for `Fin 1` spectral data with scalar intertwiner and explicit defect size `|j|·|α-β|`.
  - Theorem `rank_one_cumulative_difference_bounded`: fully proved (no `sorry`) bound on the absolute difference of the local and model counting functions by the stated O(1+L) majorant, via case analysis on the relative position of the two eigenvalues w.r.t. the threshold L and elementary arithmetic.
  - Theorem `rank_one_nonvacuous`: zero-defect matching-weight witness on the zero spectrum.

This supplies a concrete, fully discharged special case of the finite-dimensional cumulative transfer skeleton. The general multi-dimensional expansion and the zero-defect reindexing in `FiniteDimCumulativeTransfer.lean` remain marked `sorry`. The continuum versions stay open.

### Retained prior advances (unchanged)

- Discrete moving-cutoff inward flux (`DiscreteMovingCutoff.lean`) — models expanding cutoffs for (9.1).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`) — models the vanishing high-energy tail of (7.2).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`) — discharges a non-vacuous zero-defect special case of (7.29).
- Discrete multi-scale light-cone with geometric error budget.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Rank-one discrete HS models and wedge-coefficient difference of Frobenius norm 1 (`DiscreteHSCumulative.lean`, `WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative O(1+L) or exact transfer)  
remains fully explicit. The new one-dimensional case shows that the majorant is realized by elementary case analysis once the spectrum is finite and one-dimensional. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the general finite-dimensional cumulative expansion and non-bijective zero-defect reindexing.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Specialize the general `finite_dim_cumulative_transfer` further (e.g., to diagonal or low-rank intertwiners) so that the remaining `sorry` can be replaced by an explicit sum expansion using Cauchy–Schwarz.
- Combine the moving-cutoff estimate with the multi-scale error budget to produce a discrete analogue of an immediate reflection/transmission support statement.
- Once the build is green, verify the new module and update the dependency map.
- Outline finite-dimensional approximation schemes that could later support a continuum limit for the HS defect.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
