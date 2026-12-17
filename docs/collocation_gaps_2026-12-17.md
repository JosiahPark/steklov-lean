# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-17)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-17  
**Previous collocation:** docs/collocation_gaps_2026-12-16_cont.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful audit (before the placeholder breakage): 1605–1610 theorems compile with only standard axioms (Lean 4.35.0).
- Current main build was broken: `SteklovAudit/FixedTimeCollarIndependent.lean` contained only the token `PLACEHOLDER`, causing a syntax error. This collocation accompanies a repair of that module.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## New contribution on this run (2026-12-17)

### Repaired / new module: `SteklovAudit/FixedTimeCollarIndependent.lean`

- Structure `CollarFamily` packaging a family of high-energy tails indexed by collar width γ.
- Definition `FixedTimeIndependent`: the abstract cumulative budget is eventually ≤ η L with an L₀ independent of γ.
- Theorem `uniform_tail_gives_fixed_time_independent`: if the tails vanish uniformly in γ (M₀ independent of γ), then a single fixed observation time yields a collar-independent o(L) bound.
- Instantiation `expFamily` with the exponential tail τ(M) = exp(−M) (independent of γ) and theorem `exp_family_fixed_time_independent`.

This supplies the abstract skeleton, requested in earlier collocations, that records the dependence of the linear coefficient / cumulative comparison on an observation time S₀ independent of the inner collar width. It remains a pure scalar skeleton complementary to the discrete HS and wedge models.

### Supporting modules since previous collocation (2026-12-16 cont.)

- `WedgeCoeffComparison.lean`: discrete rank-one minus zero defect, exact Frobenius norm 1, linear growth, positive model coefficient, discrete cumulative o(L).
- `DiscreteHSCumulative.lean`: rank-one defect, exact norm 1, exponential tail, discrete cumulative o(L).
- `CumulativeTransferAbstract.lean`, `FixedTimeCumulativeRate.lean`, geometric nested modules, etc.: algebraic dependence (7.2-style growth) ⇒ (7.29-style o(L)).

## Summary of blockers

1. **No continuum operators.** The largest obstruction is the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) in Lean. All progress is in finite-dimensional spectral coordinates or pure scalar arithmetic.
2. **Named analytic inputs.** Transitions from Hilbert–Schmidt/growth bounds to counting asymptotics still rely on explicit hypotheses (Lipschitz constants, vanishing high-energy tails, localized spectral masses).
3. **Microlocal machinery.** The continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow — is not formalized.
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.
5. **Build hygiene.** Placeholder tokens in source files break the build; future commits must contain valid Lean.

## Logical dependence

(7.2) ⇒ (7.29) remains the key algebraic step that has been made fully explicit in multiple finite-dimensional and discrete models, now also for a positive coefficient difference modelling the wedge/flat comparison of (7.38)/(7.45), and with an abstract collar-independent fixed observation time. The continuum estimates themselves, as well as the actual finite-domain propagation (9.1), stay open.

## Next tractable steps

- Further discrete models that incorporate a non-trivial intertwiner or a multi-entry defect whose HS norm matches a truncated partial sum of the dihedral integral.
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates.
- Continued avoidance of continuum operators until microlocal foundations are introduced.
- Ensure all new files compile before commit.
