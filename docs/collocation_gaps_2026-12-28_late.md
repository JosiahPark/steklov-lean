# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-28 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-28 (late)  
**Previous collocation:** docs/collocation_gaps_2026-12-28.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL (as of 2026-12-28). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (false O(1+L) majorant and zero-defect reindexing) and by dependent modules.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,680+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-28)

### Cardinality of jump points and discrete fixed-time cumulative transfer (towards (7.29))

- **New module `SteklovAudit/FiniteDimJumpCardinality.lean`**:
  - Independent redefinition of `FiniteSpectralData`, counting functions, total masses, and spectral maxima.
  - Definitions `eigenvaluesA_le` / `eigenvaluesB_le`: the finite sets of distinct eigenvalues ≤ L.
  - Theorems `card_eigenvaluesA_le` / `card_eigenvaluesB_le`: the number of distinct eigenvalues ≤ L is at most the cardinality of the finite index type.
  - Theorem `card_possible_jumps_le`: the total number of possible jump thresholds ≤ L is at most `|n| + |m|`.
  - Theorem `cumulative_diff_O1`: the absolute cumulative difference is bounded by the sum of the two total masses (O(1), independent of L).
  - Theorem `cumulative_difference_constant_beyond_max`: beyond both spectral maxima the difference is exactly the constant `totalMassA - totalMassB`.
  - Theorem `discrete_fixed_time_cumulative_transfer`: packages the O(1) bound for every L together with exact constancy for all sufficiently large L.
  - Non-vacuous one-point witness.

This completes the elementary description requested in the previous collocation: the cumulative difference of any finite spectral counting pair is piecewise constant (with at most finitely many jumps, bounded by the dimensions), is O(1) everywhere, and is exactly constant beyond the spectral maximum. Combined with the explicit jump sizes of `FiniteDimJumpSizes`, the model is now fully elementary for all observation thresholds. The continuum difficulty of (7.29) remains the control of the defect on the unbounded part of the spectrum.

### Retained prior advances (unchanged)

- Explicit jump sizes (`FiniteDimJumpSizes.lean`).
- Uniform O(1) mass bound (`FiniteDimJumpTransfer.lean`).
- Exact stabilization beyond the spectral maximum (`SpectralMaxCumulative.lean`).
- Discrete immediate reflection/transmission support (`DiscreteImmediateSupport.lean`).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`).
- Discrete multi-scale light-cone and moving-cutoff models.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.

## Logical dependence

In every finite-dimensional model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference that is piecewise constant with finitely many jumps of explicit size, O(1) for all L, and exact or constant beyond the spectral maximum)  
remains fully explicit and free of false majorants. The new cardinality bound makes the finiteness of the jump set completely elementary. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. Remaining issues in discrete resonance models and dihedral sample convergence targets also persist.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` (replace the false O(1+L) bound by the O(1) mass bound, or move the file out of the audit path) so that the build can pass.
- Add an explicit description of the jump set as a finite subset of the eigenvalues and prove that the counting functions are locally constant on the complementary open intervals.
- Combine the discrete light-cone / immediate-support models with the spectral counting transfer to obtain a discrete analogue of propagation that feeds a fixed-time window.
- Once the build is green, verify the new module and update the dependency map.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
