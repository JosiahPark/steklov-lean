# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-21)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-21 (updated after new rate module)  
**Previous collocation:** docs/collocation_gaps_2026-12-20.md (and earlier Dec 21 draft)  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL as of 2026-12-21 16:13 UTC (commit `766ba43b300c`); last passing commit was `19c9e2cfe00b` with ~1600–1621 theorems compiling under Lean 4.35.0. The failure appears to be a build/audit infrastructure issue (names not found by Lean) rather than newly introduced `sorry`s; no escape hatches or tautologies are reported.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (and in this run)

### Toward (7.38)/(7.45) — quantitative dihedral partial-sum rates

- **New module `SteklovAudit/DihedralPartialSumRate.lean`** (committed this run): converts the two-sided geometric remainder of `IntegralRemainderTwoSided` into an explicit geometric rate for the difference between the partial sum of the actual dihedral samples and the infinite geometric sum of their exponential majorant.
  - `sampled_le_majorant_partial`: sampled partial sum ≤ geometric majorant partial sum.
  - `sampled_partial_to_infinite_geom_rate`: |S_N - I_geom| ≤ geometric tail + (majorant partial − S_N).
  - `sampled_partial_converges_geometrically`: the discrete partial sums converge to a limit ≤ I_geom at a geometric rate.
- Builds directly on the repaired modules of the previous run (`GeometricFiniteRemainder`, `IntegralPartialSumComparison`, `IntegralRemainderTwoSided`).
- Still pure scalar analysis; no operator is introduced.

### Supporting context from earlier Dec 21 and Dec 20 (unchanged)

- Two-sided majorant remainder skeletons in `IntegralRemainderTwoSided.lean`.
- Discrete geometric remainders, multi-entry models, rank-one vs flat coefficient comparison, cumulative o(L) under vanishing tails, finite-dimensional Mourre/light-cone skeletons, and extensive H5 cutoff-interface counting modules.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses.
3. **Microlocal machinery.** Continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus) is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Current CI status.** The audit is in a FAIL state; the next successful build will confirm whether the new rate module (and previously repaired modules) compile cleanly and advance the declaration count.

## Recommended next tractable steps

- Once the build is green, verify that `DihedralPartialSumRate` compiles and tighten the excess term (M − S) to a second geometric rate or an integral remainder.
- Further finite-dimensional Mourre examples exhibiting controlled leakage outside nested cutoffs (toward the discrete skeleton of (9.1)).
- Isolate additional elementary identities from the model edge law (7.38)/(7.45) and the fixed-time cumulative transfer (7.29).
- Outline a finite-dimensional approximation scheme for later continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
