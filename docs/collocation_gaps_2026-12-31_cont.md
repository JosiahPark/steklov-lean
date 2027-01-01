# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-31 continuation)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-31 (this independent continuation run)  
**Previous collocation:** docs/collocation_gaps_2026-12-31.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-31 around 21:45 UTC at commit near `f0168fa5e890`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s in `FiniteDimCumulativeTransfer.lean` and dependent modules still prevent a green audit.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked). Library declarations checked: 0 of ~1744 theorems compile with only Lean's standard axioms (due to the FAIL state).

## Results formalized since the last collocation (2026-12-31)

### Discrete uniform-band mass transfer after exit time (towards (7.29) and (9.1))

- **New module `SteklovAudit/DiscreteBandMassTransfer.lean`** (committed this run, SHA `59dbbc13`):
  - Combines the uniform exit time on a finite spectral band (`DiscreteUniformBandEscape`) with the sharp total-mass bound on cumulative counting differences (`CorrectedFiniteDimCumulative`).
  - Theorem `band_exit_mass_transfer`: after the common uniform exit time, the residual cumulative difference of any associated finite spectral data is bounded by the sum of the total squared masses, independently of the cutoff L.
  - Non-vacuous witness `discrete_band_mass_transfer_nonvacuous` using the singleton antisymmetric band (Mourre form exactly 2), exhibiting a finite exit time after which the mass bound applies.
  - Fully self-contained relative to the imported clean modules; no `sorry`, no false statements.

This supplies a discrete analogue of a fixed-time window estimate that is uniform on a spectral band and controls the cumulative difference by a total-mass majorant. It links positive Mourre forms (uniform on a finite set of modes) to a common finite exit time after which the band's contribution to any fixed spectral window is controlled by residual mass, usable in discrete approximation schemes for the continuum fixed-time cumulative transfer (7.29) and the finite-domain propagation theorem (9.1). Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-31 and earlier)

- Discrete uniform escape on a finite spectral band (`DiscreteUniformBandEscape.lean`).
- Independent discrete finite-domain propagation combining light-cone exit with residual mass control (`DiscreteFiniteDomainPropagationIndependent.lean`).
- Discrete spectral window escape combining positive Mourre form and cumulative transfer.
- Positive escape rate from discrete Mourre form.
- Strictly positive discrete Mourre form on a path graph.
- Quantitative discrete light-cone radius and elementary Mourre commutator.
- Corrected finite-dimensional cumulative transfer with sharp total-mass bound.
- Finite-dimensional localized HS high-energy tail vanishing.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new band-mass-transfer theorem extends the uniform-band exit to a residual mass control after the common exit time: the cumulative difference is then majorized by the total squared masses. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. Newer independent modules avoid the `sorry`s.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` so that the build can pass.
- Import the new band-mass-transfer module into the audit path and verify the finite expansions compile without `sorry`.
- Strengthen the residual mass control after band exit to a quantitative estimate (sum of squared amplitudes outside the dynamical window is O(exp(-δ t)) or exactly zero in the discrete model).
- Combine the quantitative radius, positive Mourre form, uniform band escape, residual mass bound and finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band and controls the cumulative difference.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the uniform band escape rate and residual mass control.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteBandMassTransfer.lean` (new Lean module, committed).
- This collocation document (committed).
