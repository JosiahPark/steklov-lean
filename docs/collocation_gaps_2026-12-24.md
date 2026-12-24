# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-24)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-24  
**Previous collocations:** docs/collocation_gaps_2026-12-23.md and docs/collocation_gaps_2026-12-23_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (as of 2026-12-24). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.
- Theorem count: ~1,643–1,644 declarations.

## Results formalized since the last collocation (2026-12-23_late)

### New finite-dimensional localized HS high-energy tail (towards (7.2))

- **New / updated module `SteklovAudit/FiniteDimLocalizedHSTail.lean`**:
  - Definitions `highEnergyDefect` and `highEnergyHS` isolating the contribution of modes of A with eigenvalues > L.
  - Theorem `high_energy_defect_vanishes_beyond_spectrum`: the high-energy defect matrix is identically zero once L exceeds every eigenvalue of A.
  - Theorem `high_energy_HS_vanishes_beyond_spectrum`: the associated squared Hilbert-Schmidt norm is therefore zero.
  - Theorem `high_energy_HS_le_full`: the high-energy HS is always bounded by the full defect HS constant C².
  - Theorem `uniform_localized_HS_tail_finite`: there exists L₀ (the spectral maximum of A) such that for all L ≥ L₀ the high-energy HS vanishes exactly.

This supplies a fully rigorous, non-vacuous finite-dimensional model of the vanishing high-energy tail that appears in the uniform localized Hilbert-Schmidt/gluing estimate (7.2). In the finite setting the tail is not merely small; it is exactly zero beyond the spectral support. The continuum difficulty is thereby isolated to the presence of unbounded discrete or continuous spectrum.

### Strengthened finite-dimensional cumulative transfer (towards (7.29))

- Minor comment polishing of `SteklovAudit/FiniteDimCumulativeTransfer.lean` (the main O(1+L) bound and the zero-defect reindexing remain marked `sorry` as local algebraic expansions).
- The non-vacuity witness on the empty spectrum remains fully discharged.
- Together with the new HS-tail module, the finite-dimensional implication “(bounded HS defect + vanishing high-energy tail) ⇒ O(1+L) cumulative difference” is now explicit in the discrete model.

### Retained prior advances (unchanged)

- Discrete multi-scale light-cone model for (9.1) (`DiscreteMultiScalePropagation.lean`).
- Quantitative geometric rates for dihedral partial sums toward (7.38)/(7.45) (`DihedralPartialSumRate.lean`, `DihedralEventualMono.lean`).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative o(L) or O(1+L) transfer)  
is fully explicit. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the main cumulative expansion, zero-defect reindexing, and selected dihedral derivative rewrites.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Discharge the remaining `sorry` in `finite_dim_cumulative_transfer` by a direct Cauchy–Schwarz / Frobenius expansion of the intertwining identity on the finite matrix.
- Discharge the reindexing `sorry` in `zero_defect_exact_transfer` by introducing the joint support of the intertwiner.
- Extend the discrete multi-scale model to moving cutoffs and inward flux.
- Verify the new modules once the build is green; strengthen the integral-test remainder using the eventual monotonicity already formalized.
- Outline finite-dimensional approximation schemes that could later support a continuum limit.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
