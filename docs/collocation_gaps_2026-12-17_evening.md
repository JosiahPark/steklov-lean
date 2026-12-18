# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-17 evening)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-17 (evening, ~04:00 UTC)  
**Previous collocation:** docs/collocation_gaps_2026-12-17.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful audit: 1612/1612 theorems compile with only standard axioms (Lean 4.35.0, commit around ffb67c3).
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## New contribution on this run (2026-12-17 evening)

### New module: `SteklovAudit/MultiEntryDihedralModel.lean`

- Sampled integrand values of the dihedral formula (1.4) at integer points v = k+1 on a finite index type.
- Diagonal multi-entry defect matrix whose nonzero entries are these strictly positive samples (for α ∈ (0, π)).
- Theorem `multiEntry_frobenius_sq_pos`: the squared Frobenius norm equals the sum of squares of the samples and is strictly positive whenever the index type is nonempty.
- Theorem `multiEntry_linear_growth`: the defect satisfies an O(card(n) · (1 + L)²) linear growth bound (model of localized HS).
- Theorem `multiEntry_cumulative_oL`: the abstract vanishing-tail lemma yields that the model cumulative comparison is o(L).
- Theorem `model_coefficient_positive`: explicit positive model coefficient from the multi-entry defect (discrete analogue of a truncated positive partial sum of c_α).

This supplies a non-vacuous multi-entry discrete instantiation that directly samples the dihedral integrand, linking a positive coefficient difference (model of (7.38)/(7.45)) to an o(L) cumulative statement (model of (7.29)) under a vanishing high-energy tail (model of the high-energy part of (7.2)). It is complementary to the rank-one, wedge-minus-flat, and collar-independent fixed-time skeletons.

### Supporting modules since previous collocation

- `FixedTimeCollarIndependent.lean`: abstract collar-independent fixed observation time S₀.
- `WedgeCoeffComparison.lean`: rank-one versus zero defect, positive model coefficient, discrete cumulative o(L).
- `DiscreteHSCumulative.lean`: single-entry defect with exponential tail.

## Summary of blockers

1. **No continuum operators.** The largest obstruction is the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) in Lean. All progress is in finite-dimensional spectral coordinates or pure scalar arithmetic.
2. **Named analytic inputs.** Transitions from Hilbert–Schmidt/growth bounds to counting asymptotics still rely on explicit hypotheses (Lipschitz constants, vanishing high-energy tails, localized spectral masses).
3. **Microlocal machinery.** The continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow — is not formalized.
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.
5. **Build hygiene.** All new source must be valid Lean; placeholder tokens break the build.

## Logical dependence

(7.2) ⇒ (7.29) remains the key algebraic step that has been made fully explicit in multiple finite-dimensional and discrete models, now also for a multi-entry defect whose entries are literal samples of the dihedral integrand, and with an abstract collar-independent fixed observation time. The continuum estimates themselves, as well as the actual finite-domain propagation (9.1), stay open.

## Next tractable steps

- Discrete models that incorporate a non-trivial intertwiner J and defect K = AJ − JB whose HS norm is controlled by a partial sum of the dihedral integral.
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates or geometric speeds.
- Continued avoidance of continuum operators until microlocal foundations are introduced.
- Ensure all new files compile before commit.
