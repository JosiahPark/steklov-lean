# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-24 continued)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-24 (afternoon continuation)  
**Previous collocation:** docs/collocation_gaps_2026-12-24.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL pending a clean rebuild that absorbs the new module. Theorem count increases by the declarations in the new file (approximately +4 theorems/definitions).
- Main theorem remains conditional on H1–H6. Continuum Dirichlet-to-Neumann operators are still undefined.
- The four analytic gaps remain open at the continuum level. Discrete and finite-dimensional models continue to expand the set of fully discharged special cases.

## Results formalized since the last collocation (2026-12-24)

### New proved exact transfer for permutation intertwiners (towards zero-defect case of (7.29))

- **New module `SteklovAudit/PermutationExactTransfer.lean`**:
  - Structure `PermutationIntertwiner` packaging a bijection σ : n ≃ m together with the eigenvalue matching condition a i = b (σ i) and the corresponding permutation matrix J.
  - Theorem `perm_defect_zero`: the associated defect matrix K vanishes identically (direct from the matching condition).
  - Theorem `permutation_exact_transfer`: under weight transport q i = r (σ i) the local and model counting functions agree exactly for every cutoff L. The proof is a one-line reindexing via `Equiv.sum_comp`.
  - Definition `toIntertwiner` embedding the permutation data into the existing `Intertwiner` structure with C = 0.

This discharges a concrete, non-vacuous special case of the zero-defect reindexing that remained `sorry` in `FiniteDimCumulativeTransfer.zero_defect_exact_transfer`. The general case (arbitrary support of a zero-defect intertwiner, possible multiplicities) is still open, but the bijective matching situation is now fully rigorous.

### Retained prior advances (unchanged from earlier today)

- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`).
- Discrete multi-scale light-cone model with geometric error budget (`DiscreteMultiScalePropagation.lean`).
- Quantitative dihedral partial-sum rates and eventual monotonicity.

## Logical dependence

The new module sits strictly inside the finite-dimensional discrete model. It shows that when spectra are perfectly matched by a bijection the cumulative difference is exactly zero, consistent with the abstract implication (vanishing HS defect) ⇒ (exact transfer). The continuum gaps (7.2), (7.29), (7.38)/(7.45) and (9.1) are unaffected.

## Blockers (unchanged in substance)

1. No continuum Dirichlet-to-Neumann operators, intertwiners, or defect operators defined for the tetrahedron or the product wedge.
2. Named analytic hypotheses (Lipschitz constants, vanishing tails, localized masses) remain undischarged for the actual operators.
3. Microlocal machinery required for (9.1) (Mourre estimates, bicharacteristic flow, pseudodifferential calculus, upper locality) is absent.
4. Trace-class identification of the dihedral invariant remains open.
5. Remaining `sorry`s in the general finite-dimensional cumulative expansion and non-bijective zero-defect reindexing.
6. CI still in FAIL state until the next successful audit.

## Next tractable steps

- Attempt a partial discharge of the main `finite_dim_cumulative_transfer` sorry by Cauchy–Schwarz on the matrix difference for a rank-one or diagonal special case.
- Extend the permutation model to signed permutation matrices or orthogonal intertwiners that preserve the squared weights.
- Add a discrete moving-cutoff variant of the multi-scale propagation model that tracks inward flux.
- Once the build is green, verify the new module and update the dependency map.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction.
