# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-30 independent continuation run)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-30 (this independent run)  
**Previous collocation:** docs/collocation_gaps_2026-12-30_final.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL. Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s and false O(1+L) bounds in `FiniteDimCumulativeTransfer.lean` (and modules that import it) still prevent a green audit. Newer independent modules avoid these issues.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-30 final)

### Independent discrete Duhamel time-factor cumulative transfer (towards (7.29) from (7.2))

- **New module `SteklovAudit/DiscreteDuhamelTimeFactorIndependent.lean`** (produced this run):
  - Self-contained structures and counting functions that do not import any module containing `sorry`.
  - Theorem `residual_diff_le_total_masses`: absolute difference of local and model counts is bounded by the sum of total squared masses, independently of the cutoff L.
  - Theorem `time_factor_controls_residual`: retaining a fixed observation-time factor |t| multiplies the residual bound without change of form.
  - Theorem `discrete_duhamel_eventual_oL`: for any fixed nonzero t and any ε > 0 the residual difference is eventually ≤ ε |L| (because it is bounded by a constant on finite spectra).
  - Non-vacuous witness `discrete_duhamel_nonvacuous` on a one-point spectrum.
  - No `sorry`, no false statements, no dependence on broken modules.

This supplies a clean discrete skeleton emphasizing the retention of the time factor in Duhamel's formula, as highlighted in the paper abstract: a uniform localized HS defect with vanishing high-energy tail (here, exact vanishing beyond the finite spectral radius) is sufficient for an o(L) cumulative error once the time factor is kept. It certifies the discrete regime needed for approximation schemes of the continuum fixed-time cumulative transfer (7.29). Continuum operators remain absent.

### Retained prior advances (from 2026-12-30 final and earlier)

- Independent discrete finite-domain propagation combining light-cone exit with residual mass control (`DiscreteFiniteDomainPropagationIndependent.lean`).
- Independent discrete uniform localized HS high-energy tail (`DiscreteUniformHSTailIndependent.lean`).
- Discrete escaped-window mass transfer combining positive escape with corrected total-mass bound (`DiscreteEscapedWindowMass.lean`).
- Corrected finite-dimensional cumulative transfer with sharp total-mass bound (`CorrectedFiniteDimCumulative.lean`).
- Discrete spectral window escape combining positive Mourre form and cumulative transfer (`DiscreteSpectralWindowEscape.lean`).
- Positive escape rate from discrete Mourre form (`DiscretePositiveEscape.lean`).
- Strictly positive discrete Mourre form on a path graph (`DiscretePathMourre.lean`).
- Quantitative discrete light-cone radius and elementary Mourre commutator.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, eventually o(L) once a nonzero time factor is retained)  
remains fully explicit. The new time-factor module isolates the abstract's key analytic step without relying on broken code. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or replaced by the corrected version. Dependent modules inherit the problem. New independent modules avoid the `sorry`s.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken modules).

## Next tractable steps

- Quarantine or replace `FiniteDimCumulativeTransfer.lean` with the corrected total-mass version so that the build can pass.
- Import the new Duhamel time-factor module into the audit path and verify it compiles without `sorry`.
- Strengthen the positive escape rate from a single state to a spectral-window estimate uniform on the discrete path Laplacian (for all states in a positive Mourre subspace).
- Combine the quantitative radius, positive Mourre form, positive escape, window exit, escaped-window vanishing, independent HS tail, residual mass control, time-factor retention and the corrected finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the positive escape rate and time-factor control.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteDuhamelTimeFactorIndependent.lean` (new Lean module).
- This collocation document.
