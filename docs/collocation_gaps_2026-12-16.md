# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-16)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-16  
**Previous collocation:** docs/collocation_gaps_2026-12-15_cont.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit around 2026-12-15): 1601/1601 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## New contribution on this run (2026-12-16)

### New module: `SteklovAudit/DiscreteHSCumulative.lean`

- Concrete rank-one defect matrix on a finite index type (single nonzero entry of size 1).
- Theorem `rankOne_frobenius_sq`: the squared Frobenius norm is exactly 1.
- Theorem `rankOne_linear_growth`: the defect satisfies the abstract linear growth bound of size O((1 + L)²) used for the localized HS estimate.
- Definition `expTail` of an exponentially decaying high-energy tail, together with `expTail_vanishes`.
- Theorem `discrete_cumulative_oL`: the abstract vanishing-tail lemma yields that the model cumulative comparison is o(L).

This provides a non-vacuous discrete instantiation of the logical dependence (7.2-style linear growth) ⇒ (7.29-style o(L) under vanishing tail), complementary to the earlier saturation example and the geometric-speed cancellation. It remains a finite-dimensional toy model.

### Supporting earlier modules (since 2026-12-15)

- `GeometricSpeedNested.lean`: geometrically decreasing Mourre speeds, multi-scale budget and exact remainder, relative expectation majorant.
- `RelativeCommutatorExplicit.lean`: explicit relative commutator identity and non-positivity on the Fin 2 first-axis example; geometric-speed remainder after fixed-time factor cancellation is bounded independently of the number of scales.
- `NestedCutoffsFinite.lean`, `IntegratedHSTransfer.lean`, `CumulativeTransferAbstract.lean`, `DiscretePropagationModel.lean`: previous finite-dimensional and discrete skeletons for localization, cumulative transfer, and finite-speed support.

## Summary of blockers

1. **No continuum operators.** The largest obstruction is the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) in Lean. All progress is in finite-dimensional spectral coordinates or pure scalar arithmetic.
2. **Named analytic inputs.** Transitions from Hilbert–Schmidt/growth bounds to counting asymptotics still rely on explicit hypotheses (Lipschitz constants, vanishing high-energy tails, localized spectral masses).
3. **Microlocal machinery.** The continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow — is not formalized.
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Logical dependence

(7.2) ⇒ (7.29) remains the key algebraic step that has been made fully explicit in multiple finite-dimensional and discrete models. The continuum estimates themselves, as well as the wedge coefficient comparison and finite-domain propagation, stay open.
