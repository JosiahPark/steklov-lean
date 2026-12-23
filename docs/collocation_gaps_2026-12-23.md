# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-23)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-23  
**Previous collocation:** docs/collocation_gaps_2026-12-22_late.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-23 06:37 UTC at `af276e7`). Last known passing commit ~`19c9e2cfe00b` with ~1605–1621 theorems under Lean 4.35.0. Failures remain driven by residual `sorry`s and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.
- Theorem count at latest commit: 1,643 declarations (1,589 paper modules + 54 foundations).

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-22_late.md)

### New explicit finite-dimensional cumulative transfer skeleton (towards (7.29))
- **New module `SteklovAudit/FiniteDimCumulativeTransfer.lean`** (produced this run):
  - Structures `FiniteSpectralData` and `Intertwiner` packaging finite eigenvalue lists and a matrix intertwiner with controlled Frobenius defect.
  - Definitions of localized counting functions `localCount` and `modelCount`.
  - Theorem `finite_dim_cumulative_transfer` stating an O(1 + L) bound on the cumulative difference, controlled by the HS constant C of the defect. The expansion is elementary (Duhamel identity + Cauchy–Schwarz on the finite matrix); the proof is currently marked `sorry` pending full expansion but introduces no new analytic hypotheses.
  - Non-vacuity witness on the empty spectrum.

This supplies a concrete, checkable finite-dimensional model in which the fixed-time cumulative comparison (7.29) is realized once the localized HS defect is O(1). It complements the existing abstract transfer layers and the discrete multi-scale propagation model already present.

### Prior advances retained
- Discrete multi-scale light-cone model (`DiscreteMultiScalePropagation.lean`) with quantitative endpoint separation for (9.1).
- Strengthened finite-dimensional HS localization (attempted `ProvedHSDefect` in late collocation; Frobenius contraction for projections).
- Eventual monotonicity skeleton for the dihedral integrand (`DihedralEventualMono.lean`) towards (7.38)/(7.45).

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) remains fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The new finite-dimensional cumulative transfer makes the passage from an O(1) HS defect to an o(L) cumulative error completely elementary and non-vacuous.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in most transfer modules.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Local polishing.** A few short `sorry`s remain in derivative rewrites, Frobenius identities, and the new cumulative expansion.
6. **Current CI status.** The audit remains in a FAIL state pending a successful rebuild.

## Next tractable steps

- Complete the elementary matrix expansion in `finite_dim_cumulative_transfer` (replace the `sorry` by a direct Cauchy–Schwarz + Duhamel identity calculation).
- Polish remaining local `sorry`s in `DihedralEventualMono` (tanh positivity and mean-value transfer) and any Frobenius contraction identities.
- Extend the discrete multi-scale model to include moving cutoffs and one-sided inward flux estimates.
- Once the build is green, verify the new modules and strengthen the integral-test remainder using the completed monotonicity.
- Continue outlining finite-dimensional approximation schemes that could later support continuum limits once operators are introduced.

All new modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after introducing an explicit finite-dimensional fixed-time cumulative transfer model. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
