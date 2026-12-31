# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-31)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-31  
**Previous collocation:** docs/collocation_gaps_2026-12-30.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-31 07:21 UTC at commit `23d9d9ff84c8`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s in `FiniteDimCumulativeTransfer.lean` and dependent modules still prevent a green audit.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,670+ declarations (source count; not all compiler-checked). Library declarations checked: 0 of 1742 theorems compile with only Lean's standard axioms (due to the FAIL state).

## Results formalized since the last collocation (2026-12-30)

### Discrete uniform escape on a finite spectral band (towards (7.29) and (9.1))

- **New module `SteklovAudit/DiscreteUniformBandEscape.lean`** (committed in this run):
  - Introduces a `BandState` structure packaging a state, its Mourre lower bound `c > 0`, and initial position expectation `R`.
  - Defines `uniformExitTime` as the maximum of the individual escape times `(R + W)/c` over a finite list of band states.
  - Theorem `band_uniform_exit`: every state in a finite band exits a window of width `W` by the common uniform exit time.
  - Non-vacuous witness `discrete_uniform_band_escape_nonvacuous` using the antisymmetric path state (Mourre form exactly 2, position 0) as a singleton band.

This supplies a discrete analogue of a uniform-on-band fixed-time window estimate. It links a strictly positive Mourre form (uniform on a finite set of modes) to a common finite exit time after which the entire band contributes zero window mass. Usable in discrete approximation schemes for the continuum fixed-time cumulative transfer (7.29) and the finite-domain propagation theorem (9.1). Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-30 and earlier)

- Discrete spectral window escape combining positive Mourre form and cumulative transfer (`DiscreteSpectralWindowEscape.lean`).
- Positive escape rate from discrete Mourre form (`DiscretePositiveEscape.lean`).
- Strictly positive discrete Mourre form on a path graph (`DiscretePathMourre.lean`).
- Quantitative discrete light-cone radius and elementary Mourre commutator.
- Synthesis of the finite-dimensional cumulative transfer.
- Discrete finite-domain light-cone propagation.
- Explicit jump sizes, jump cardinality, uniform O(1) mass bound, spectral-max constancy.
- Discrete immediate reflection/transmission support, multi-scale light cones and moving cutoffs.
- Finite-dimensional localized HS high-energy tail vanishing.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference bounded by total masses, piecewise constant with at most |n|+|m| jumps of explicit size, and exact or constant beyond the spectral maximum)  
remains fully explicit. The new uniform-band escape theorem extends the single-state window-exit to a common exit time for an entire finite spectral band, after which the band's contribution to any fixed spectral window vanishes. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. The new band-escape module may require additional list-maximum lemmas to discharge fully under the current Mathlib version.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` so that the build can pass.
- Import the new uniform-band escape module into the audit path and verify the finite expansions compile without `sorry`.
- Strengthen the uniform band escape to a quantitative mass estimate (sum of squared amplitudes outside the window after the exit time is zero or O(exp(-δ t))).
- Combine the quantitative radius, positive Mourre form, uniform band escape and finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band and controls the cumulative difference.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the uniform band escape rate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteUniformBandEscape.lean` (new Lean module, committed).
- This collocation document (committed).
