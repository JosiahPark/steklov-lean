# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-30 independent continuation)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-30 (late / this independent run)  
**Previous collocation:** docs/collocation_gaps_2026-12-30_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL (as of 2026-12-30 ~20:01 UTC). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s and false O(1+L) bounds in `FiniteDimCumulativeTransfer.lean` (and modules that import it, such as `FiniteDimLocalizedHSTail.lean`) still prevent a green audit.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-30 late)

### Independent discrete uniform localized HS high-energy tail (towards (7.2))

- **New module `SteklovAudit/DiscreteUniformHSTailIndependent.lean`** (produced this run):
  - Self-contained structures `FiniteSpectralData` and `DefectMatrix` that do not import any module containing `sorry`.
  - Definitions of `highEnergyDefect` and `highEnergyHS`.
  - Theorems: `high_energy_defect_vanishes_beyond_spectrum`, `high_energy_HS_vanishes_beyond_spectrum`, `high_energy_HS_le_full`, `uniform_localized_HS_tail_finite`.
  - Non-vacuous witness `independent_hs_tail_nonvacuous` on a one-point spectrum.
  - No `sorry`, no false statements, no dependence on the broken `FiniteDimCumulativeTransfer` module.

This supplies a clean, independent discrete skeleton of the uniform localized Hilbert-Schmidt high-energy tail. It certifies that in every finite model the high-energy contribution vanishes exactly once the cutoff exceeds the spectral radius, isolating the continuum difficulty to infinite discrete or continuous spectrum. Continuum operators remain absent.

### Retained prior advances (from 2026-12-30 late and earlier)

- Discrete escaped-window mass transfer combining positive escape with corrected total-mass bound (`DiscreteEscapedWindowMass.lean`).
- Corrected finite-dimensional cumulative transfer with sharp total-mass bound (`CorrectedFiniteDimCumulative.lean`).
- Discrete spectral window escape combining positive Mourre form and cumulative transfer (`DiscreteSpectralWindowEscape.lean`).
- Positive escape rate from discrete Mourre form (`DiscretePositiveEscape.lean`).
- Strictly positive discrete Mourre form on a path graph (`DiscretePathMourre.lean`).
- Quantitative discrete light-cone radius and elementary Mourre commutator.
- Finite-dimensional localized HS high-energy tail vanishing (dependent version).
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new independent HS-tail module isolates the vanishing high-energy contribution without relying on broken code. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or replaced by the corrected version. Dependent modules such as `FiniteDimLocalizedHSTail.lean` inherit the problem. New independent modules avoid this.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or replace `FiniteDimCumulativeTransfer.lean` with the corrected total-mass version so that the build can pass.
- Import the new independent HS-tail module into the audit path and verify it compiles without `sorry`.
- Strengthen the positive escape rate from a single state to a spectral-window estimate uniform on the discrete path Laplacian (for all states in a positive Mourre subspace).
- Combine the quantitative radius, positive Mourre form, positive escape, window exit, escaped-window vanishing, independent HS tail and the corrected finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the positive escape rate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteUniformHSTailIndependent.lean` (new Lean module, to be committed).
- This collocation document (to be committed).
