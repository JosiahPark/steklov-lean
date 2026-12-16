# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-16 cont.)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-16 (continuation, ~06:00 UTC)  
**Previous collocation:** docs/collocation_gaps_2026-12-16.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit around 2026-12-16 05:28 UTC): 1605/1605 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## New contribution on this run (2026-12-16 continuation)

### New module: `SteklovAudit/WedgeCoeffComparison.lean`

- Concrete comparison of a rank-one “wedge” defect against a zero “flat” (π) defect.
- Theorem `wedgeMinusFlat_frobenius_sq`: the squared Frobenius norm of the difference is exactly 1 (model coefficient).
- Theorem `wedgeMinusFlat_linear_growth`: the difference satisfies the abstract O((1 + L)²) linear growth bound used for localized HS estimates.
- Theorem `wedge_cumulative_oL`: the abstract vanishing-tail lemma yields that the model cumulative comparison is o(L).
- Theorem `model_coefficient_positive`: the model coefficient is strictly positive (discrete analogue of c_α − c_π > 0).

This supplies a non-vacuous discrete instantiation linking a localized HS difference (model of (7.2) and the coefficient comparison (7.38)) to an o(L) cumulative statement (model of (7.29)/(7.45)). It remains a finite-dimensional toy model complementary to `DiscreteHSCumulative.lean`.

### Supporting earlier modules (since 2026-12-16 previous collocation)

- `DiscreteHSCumulative.lean`: rank-one defect, exact Frobenius norm 1, linear growth, exponential tail vanishing, discrete cumulative o(L).
- `GeometricSpeedNested.lean`, `RelativeCommutatorExplicit.lean`: geometric speeds, relative commutators, multi-scale budgets.
- `CumulativeTransferAbstract.lean`, `IntegratedHSTransfer.lean`: abstract vanishing-tail ⇒ o(L) and finite-dimensional HS localization.

## Summary of blockers

1. **No continuum operators.** The largest obstruction is the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) in Lean. All progress is in finite-dimensional spectral coordinates or pure scalar arithmetic.
2. **Named analytic inputs.** Transitions from Hilbert–Schmidt/growth bounds to counting asymptotics still rely on explicit hypotheses (Lipschitz constants, vanishing high-energy tails, localized spectral masses).
3. **Microlocal machinery.** The continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow — is not formalized.
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Logical dependence

(7.2) ⇒ (7.29) remains the key algebraic step that has been made fully explicit in multiple finite-dimensional and discrete models, now also for a positive coefficient difference modelling the wedge/flat comparison of (7.38)/(7.45). The continuum estimates themselves, as well as the actual finite-domain propagation (9.1), stay open.

## Next tractable steps

- Further discrete models that incorporate a non-trivial intertwiner or a multi-entry defect whose HS norm matches a truncated partial sum of the dihedral integral.
- Abstract skeletons that record the dependence of the linear coefficient on the observation time S₀ independent of collar width.
- Continued avoidance of continuum operators until microlocal foundations are introduced.
