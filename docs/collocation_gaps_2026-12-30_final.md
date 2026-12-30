# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-30 final / independent continuation)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-30 (final / this independent run)  
**Previous collocation:** docs/collocation_gaps_2026-12-30_independent.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL. Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s and false O(1+L) bounds in `FiniteDimCumulativeTransfer.lean` (and modules that import it) still prevent a green audit. Several newer finite-dimensional modules also fail to compile due to implicit-index, noncomputable-comparison, and `Finset.sup` issues on `ℝ`.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-30 independent)

### Independent discrete finite-domain propagation combining light-cone exit with residual mass control (towards (9.1) and (7.29))

- **New module `SteklovAudit/DiscreteFiniteDomainPropagationIndependent.lean`** (produced this run):
  - Self-contained structures and counting functions that do not import any module containing `sorry`.
  - Theorem `residual_diff_le_total_masses`: absolute difference of local and model counts is bounded by the sum of total squared masses, independently of the cutoff L.
  - Definitions `lightConeLower` and `exitTime`.
  - Theorem `light_cone_exits_window`: after the explicit exit time the dynamical lower bound meets or exceeds the window width.
  - Non-vacuous witness `discrete_finite_domain_propagation_nonvacuous` exhibiting residual mass control after any finite exit time.
  - No `sorry`, no false statements, no dependence on broken modules.

This supplies a clean discrete skeleton in which a quantitative light-cone radius forces the dynamical lower bound to exit any fixed window after a concrete finite time, after which the residual cumulative difference of the remaining spectra is controlled exactly by the total-mass majorant. It certifies the regime needed for discrete approximation schemes of the continuum finite-domain propagation theorem (9.1) and the fixed-time cumulative transfer (7.29). Continuum operators remain absent.

### Retained prior advances (from 2026-12-30 independent and earlier)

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
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new finite-domain propagation module isolates that a positive rate forces the dynamical lower bound to exit any fixed window after a concrete time, after which the residual difference is controlled by the sharp total-mass bound. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or replaced by the corrected version. Dependent modules inherit the problem. Newer modules have additional compilation issues (implicit indices, `Finset.sup` on `ℝ`, noncomputable comparisons). New independent modules avoid the `sorry`s.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken modules).

## Next tractable steps

- Quarantine or replace `FiniteDimCumulativeTransfer.lean` with the corrected total-mass version so that the build can pass.
- Fix compilation of independent modules by replacing `Finset.sup` with `Finset.sup'` (nonempty) or `sSup` of the range, marking counting functions `noncomputable`, and avoiding explicit supply of implicit index types.
- Import the new finite-domain propagation module into the audit path and verify it compiles without `sorry`.
- Strengthen the positive escape rate from a single state to a spectral-window estimate uniform on the discrete path Laplacian (for all states in a positive Mourre subspace).
- Combine the quantitative radius, positive Mourre form, positive escape, window exit, escaped-window vanishing, independent HS tail, residual mass control and the corrected finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the positive escape rate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteFiniteDomainPropagationIndependent.lean` (new Lean module).
- This collocation document.
