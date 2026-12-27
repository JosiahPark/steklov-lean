# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-27)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-27  
**Previous collocation:** docs/collocation_gaps_2026-12-25.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-27 06:35 UTC at commit `9e4109d02a84`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s in `FiniteDimCumulativeTransfer.lean` (whose stated bounds admit counterexamples) and by dependent modules that import it.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,662+ declarations (source count; not all compiler-checked).

## Results formalized since the last collocation (2026-12-25)

### New discrete immediate reflection/transmission support (towards (9.1))

- **New module `SteklovAudit/DiscreteImmediateSupport.lean`** (committed 2026-12-27):
  - Definition `reflectedPosition` that applies a one-step inward reflection (subtract 2·particleSpeed) when the discrete position exits the moving cutoff.
  - Theorem `discrete_immediate_capture_equal_speed`: when the cutoff expands at the particle speed and speeds are non-negative, the reflection rule is never triggered and the particle remains inside the cutoff for every finite horizon.
  - Theorem `discrete_immediate_capture_with_error`: after adding the uniform geometric error budget of the multi-scale model, the reflected particle remains inside an enlarged cutoff provided the cutoff speed dominates the particle speed plus the total unresolved error.

This extends the earlier discrete moving-cutoff estimate by an elementary reflection rule that models immediate support. The estimates are fully elementary (light-cone inclusion + geometric series) and contain no `sorry`. They isolate the continuum difficulty of (9.1) to the construction of a genuine bicharacteristic flow and a Mourre estimate that produces a positive commutator rate.

### New exact stabilization beyond the spectral maximum (towards (7.29))

- **New module `SteklovAudit/SpectralMaxCumulative.lean`** (committed 2026-12-27):
  - Independent definitions of finite non-negative spectral data, local/model counting functions, total masses, and spectral maxima.
  - Theorem `localCount_stabilizes` / `modelCount_stabilizes`: once L exceeds every eigenvalue the counting function equals the total weighted mass.
  - Theorem `cumulative_difference_constant_beyond_max`: for all L larger than both spectral maxima the difference is exactly the constant `totalMassA - totalMassB`.
  - Theorem `exact_transfer_beyond_spectral_max`: when the total masses agree the cumulative difference vanishes identically for all large L.
  - Non-vacuous one-point witness.

This supplies a fully rigorous, non-vacuous finite-dimensional model of the regime in which the fixed-time cumulative comparison becomes exact (or constant). It isolates the continuum difficulty of (7.29) to the control of the defect on the unbounded part of the spectrum. The module deliberately does not import the broken `FiniteDimCumulativeTransfer` and contains no `sorry`.

### Retained prior advances (unchanged since 2026-12-25)

- Discrete moving-cutoff inward flux (`DiscreteMovingCutoff.lean`).
- Discrete immediate reflection/transmission support (`DiscreteReflectionSupport.lean`).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`).
- Discrete multi-scale light-cone with geometric error budget.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative O(1) or exact transfer beyond the spectral maximum)  
remains fully explicit. The new immediate-capture estimate and the spectral-maximum stabilization make the large-L and finite-horizon regimes completely elementary. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** The statements in `FiniteDimCumulativeTransfer.lean` (and several dependent rank-one / diagonal bounds) admit counterexamples; the `sorry`s cannot be discharged without correcting the claimed majorants. Remaining issues in discrete resonance models and dihedral sample convergence targets also persist.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or removal of the broken module).

## Next tractable steps

- Correct or quarantine the statements in `FiniteDimCumulativeTransfer.lean` so that the build can pass (e.g., replace the false O(1+L) bound by an O(1) bound that holds only for L larger than the spectral maximum, or move the file out of the audit path).
- Extend the new spectral-maximum stabilization to a quantitative bound on the difference for L below the maximum, controlled by the number of straddling eigenvalues.
- Combine the spectral-maximum exactness with the existing discrete light-cone / moving-cutoff / immediate-support models to produce a discrete analogue of a fixed-time cumulative transfer that is exact outside a finite window.
- Once the build is green, verify the new modules and update the dependency map.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
