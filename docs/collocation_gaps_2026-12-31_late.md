# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-31 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-31 (late / independent continuation)  
**Previous collocation:** docs/collocation_gaps_2026-12-31_evening.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (as of late 2026-12-31). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s in `FiniteDimCumulativeTransfer.lean` and dependent modules still prevent a green audit. New independent modules avoid the `sorry`s.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,675+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-31 evening)

### Discrete band-uniform localized HS estimate after exit time (towards (7.2) and (7.29))

- **New module `SteklovAudit/DiscreteBandLocalizedHS.lean`** (committed in this run):
  - Models a uniform localized Hilbert–Schmidt/gluing contribution of a rank-one defect on a finite spectral band.
  - After the common uniform exit time of the band from a fixed window, the localized squared Frobenius contribution is bounded by a constant (total residual masses + 1), independently of the energy cutoff L.
  - Theorems:
    - `band_localized_hs_after_exit`: post-exit localized contribution ≤ residual masses + 1.
    - `band_localized_hs_tail_vanishes`: the high-energy tail of the localized contribution vanishes (exactly zero for M ≥ 1 in the rank-one model).
    - `band_uniform_localized_hs_majorant`: uniform (in L) majorant after the fixed exit.
    - `discrete_band_localized_hs_nonvacuous`: non-vacuous witness with the antisymmetric singleton band, concrete exit time, and eventual o(L) of the localized term.
  - Purely discrete; reuses the residual mass bound and uniform exit time. Explicitly does not prove continuum gaps.

This supplies a discrete skeleton in which a uniform band exit time forces the localized HS defect of the band to become L-independent (and eventually constant), after which the high-energy tail vanishes and the fixed-time cumulative error remains o(L). It links the previous band fixed-time cumulative and uniform escape modules directly to a model of the vanishing high-energy tails of (7.2) that is uniform on the band, usable in discrete approximation schemes for the continuum uniform localized HS/gluing estimate (7.2) and its transfer to (7.29). Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-31 evening and earlier)

- Integrated discrete band fixed-time cumulative transfer (`DiscreteBandFixedTimeCumulative.lean`).
- Discrete uniform escape on a finite spectral band (`DiscreteUniformBandEscape.lean`).
- Independent discrete finite-domain propagation combining light-cone exit with residual mass control.
- Discrete Duhamel time-factor cumulative transfer.
- Discrete spectral window escape combining positive Mourre form and cumulative transfer.
- Positive escape rate from discrete Mourre form.
- Strictly positive discrete Mourre form on a path graph.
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
remains fully explicit. The new band-localized HS module shows that after a common exit time the localized contribution of a model defect becomes L-independent and the high-energy tail vanishes, so that the residual is mass-bounded and eventually o(L) independently of the (fixed) observation time. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` still contain `sorry`s and false bounds; the module should be quarantined or rewritten. Dependent modules inherit the problem. New independent modules avoid the `sorry`s.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken modules).

## Next tractable steps

- Quarantine or correct `FiniteDimCumulativeTransfer.lean` so that the build can pass.
- Import the new band-localized HS module into the audit path and verify the finite expansions compile without `sorry`.
- Strengthen the localized HS majorant to a quantitative decay (e.g., sum of squared amplitudes outside the dynamical window after the exit time is O(exp(-δ t)) or exactly zero).
- Combine the quantitative radius, positive Mourre form, uniform band escape, residual mass control, localized HS tail vanishing, time-factor retention and finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band and controls both the HS defect and the cumulative difference.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the uniform band escape rate, fixed-time residual control and localized HS vanishing.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteBandLocalizedHS.lean` (new Lean module, committed).
- This collocation document (committed).
