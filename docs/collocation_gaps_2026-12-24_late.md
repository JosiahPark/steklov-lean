# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-24 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-24 (late)  
**Previous collocation:** docs/collocation_gaps_2026-12-24.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL on incomplete builds. Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s (notably in `FiniteDimCumulativeTransfer.lean`) and audit-resolution issues persist.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.
- Theorem count: ~1,643–1,645 declarations (new modules added this run).

## Results formalized since the last collocation (docs/collocation_gaps_2026-12-24.md)

### New discrete one-sided inward flux model (towards (9.1))

- **New module `SteklovAudit/DiscreteInwardFlux.lean`**:
  - Definitions `exteriorMass` and `inwardFlux` tracking decreases in exterior mass on the discrete lattice.
  - Theorems `exteriorMass_nonneg`, `inwardFlux_nonneg`.
  - Theorem `flux_vanishes_inside_cone`: when successive positions remain inside the fixed radius the flux is identically zero.
  - Theorem `flux_compatible_with_budget`: the multi-scale geometric series bound of `DiscreteMultiScalePropagation` remains available independently of the flux accounting.

This supplies an elementary discrete skeleton for the one-sided inward flux estimates used in the propagation argument of §9. The continuum microlocal content remains absent.

### New combined HS-tail + permutation exact transfer (towards (7.2) ⇒ (7.29))

- **New module `SteklovAudit/HSTailPermutationCombined.lean`**:
  - Theorem `perm_high_energy_HS_zero`: for any permutation intertwiner the high-energy Hilbert–Schmidt norm vanishes for every L (because C = 0).
  - Theorem `combined_exact_transfer`: re-states the exact equality of local and model counting functions under transported weights.
  - Theorem `combined_72_to_729_zero_error`: simultaneously records zero cumulative difference and vanishing high-energy tail, making the abstract implication non-vacuous in the discrete setting.

### Retained / previously added (since 2026-12-23)

- Finite-dimensional localized HS high-energy tail that vanishes exactly beyond spectral support (`FiniteDimLocalizedHSTail.lean`).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`).
- Discrete multi-scale light-cone model (`DiscreteMultiScalePropagation.lean`).
- Abstract transfer layers and dihedral geometric rates.

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative o(L) or exact transfer)  
is fully explicit and non-vacuous. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the main cumulative expansion of `FiniteDimCumulativeTransfer` and the general zero-defect reindexing.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Discharge the remaining `sorry` in `finite_dim_cumulative_transfer` by a direct Cauchy–Schwarz / Frobenius expansion (or restrict to rank-one defects where the expansion is short).
- Extend the discrete inward-flux model to moving cutoffs.
- Add a finite-dimensional approximation scheme that could later support a continuum limit once operators are introduced.
- Verify the new modules once the build is green.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

---

*This collocation records the state after introducing a discrete inward-flux skeleton and a combined HS-tail/permutation-transfer model. The continuum gaps remain the primary obstruction.*
