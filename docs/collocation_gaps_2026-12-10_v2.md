# Collocation of formalization results for the open gaps of arXiv:2611.02733 (v2)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-10 (continuation)  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- 1480/1480 theorems compile with only Lean's standard axioms (prior STATUS; new files not yet audited).
- Main theorem (11.1 / (11.4)) is conditional on six named hypotheses H1–H6. None of H1–H6 is proved for the actual Dirichlet-to-Neumann operator of the tetrahedron (no DtN is defined in Lean).
- Open analytic gaps remain exactly (7.2), (7.29), (7.38)/(7.45) and (9.1). All other algebraic, geometric, Tauberian and finite-dimensional spectral-coordinate reductions are formalized.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-10.md)

### New module: `IntegratedHSTransfer.lean`

- `localized_from_growth`: localized HS² ≤ C(1+L)² from linear growth of the full defect for a real symmetric idempotent projection (reuses the already-proved contraction).
- `cumulative_oL_from_localized_and_tail` / `abstract_72_to_729`: the model cumulative comparison is eventually ≤ η L once a vanishing high-energy tail is assumed (reuses `vanishing_tail_gives_oL`).

Makes the logical dependence (7.2) ⇒ (7.29) explicit in one place. Does not close either gap.

### New module: `FiniteDomainPropagationAbstract.lean`

- `FiniteSpeedSupport`: abstract light-cone support of an evolved set.
- `ImmediateSupport`: named hypothesis placeholder for immediate reflection/transmission support of face waves.
- `multi_scale_error_bounded` / `abstract_propagation_error_bound`: geometric multi-scale remainder is bounded independently of the number of scales (reuses existing geometric budget arithmetic).

Skeleton only; actual bicharacteristic flow, Mourre estimates and support theorems remain open. Emphasizes (9.1) as the next major target.

## Updated blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) remains the largest obstruction. All progress is still in finite-dimensional spectral coordinates or pure scalar/abstract arithmetic.
2. **Named analytic inputs.** Passage from HS bounds to counting asymptotics still takes Lipschitz constants, vanishing tails, or localized masses as hypotheses.
3. **Microlocal machinery.** Propagation (9.1) and the face non-return estimates that feed H6 require tools (semiclassical pseudodifferential operators, Mourre estimates, finite-speed propagation) that have not been developed.
4. **Trace-class differences.** The dihedral invariant is defined and shown integrable, but its identification with a spectral shift of the wedge DtN is not formalized.

## Recommended next tractable steps

- Fix any compilation issues in the two new modules after the next CI run and, if needed, strengthen the geometric-budget call.
- Continue outlining additional named hypotheses that appear in the paper’s proof of (9.1) (positive commutator, upper locality, conical annulus estimates) as abstract lemmas.
- Add an explicit finite-dimensional matrix example that saturates both the HS localization and the o(L) cancellation.
- Formalize further scalar identities appearing in the dihedral integral and the model law (hyperbolic addition formulas, Fourier transforms of the smoothing kernel).

All existing and new modules correctly document that they do not prove the open gaps or the main theorem.
