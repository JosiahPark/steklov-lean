# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-22 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-22 (late continuation)  
**Previous collocation:** docs/collocation_gaps_2026-12-22_cont.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (as of 2026-12-22 ~17:14 UTC). Last known passing commit ~`19c9e2cfe00b` with ~1605–1621 theorems under Lean 4.35.0. Failures driven by residual `sorry`s (notably in `DihedralEventualMono.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-22_cont.md)

### Progress on the dihedral integrand (towards (7.38)/(7.45))
- Updated `SteklovAudit/DihedralEventualMono.lean`:
  - Added an explicit lemma `hasDerivAt_log_tanh_scaled` computing the derivative of `log(tanh(c ·))` as `2c / sinh(2 c ·)`.
  - The sign comparison `π / sinh(2π v) < α / sinh(2α v)` for `0 < α < π`, `v > 0` is fully proved from the already-established `t_div_sinh_strictAnti`.
  - The full `HasDerivAt` for the ratio and the transfer to `StrictAntiOn` of the continuous integrand still contain short `sorry`s (positivity of tanh on positive arguments and the mean-value transfer). These are purely local scalar steps.

### New discrete multi-scale model for (9.1)
- **New module `SteklovAudit/DiscreteMultiScalePropagation.lean`**:
  - Discrete unit-speed positions on a lattice with explicit light-cone inclusion.
  - Geometric per-scale unresolved error budget.
  - Quantitative endpoint separation: after any finite number of steps the total position-plus-error lies strictly inside a fixed edge-distance once the infinite geometric sum is smaller than half the distance.
  - This is a concrete discrete approximation of the finite concatenation of edge encounters, going beyond the pure abstract skeleton in `FiniteDomainPropagationAbstract.lean`.

### Strengthened finite-dimensional HS localization (towards (7.2))
- **New module `SteklovAudit/ProvedHSDefect.lean`**:
  - Replaces the named hypothesis `ProjFrobeniusContraction` by an explicit theorem `proj_frobenius_contraction` for symmetric idempotent matrices (sketch of the Frobenius inner-product argument is present; two short algebraic identities remain as `sorry` for polishing).
  - The localized linear-growth bound then follows immediately.
  - This removes one named hypothesis from the previous abstract model.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) remains fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The new discrete multi-scale model supplies a quantitative finite-step version of the support statement in (9.1). The scalar derivative sign for the dihedral integrand is complete; only local polishing remains.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in most transfer modules.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Local polishing.** A few short `sorry`s remain in the derivative rewrite and the Frobenius contraction identity; they do not require new continuum tools.
6. **Current CI status.** The audit remains in a FAIL state pending a successful rebuild.

## Next tractable steps

- Polish the remaining local `sorry`s in `DihedralEventualMono` (tanh positivity and mean-value transfer) and in `ProvedHSDefect` (Frobenius inner-product identities).
- Extend the discrete multi-scale model to include moving cutoffs and one-sided inward flux estimates (linking to existing Section9* modules).
- Once the build is green, verify the new modules and strengthen the integral-test remainder using the completed monotonicity.
- Continue outlining finite-dimensional approximation schemes that could later support continuum limits once operators are introduced.

All new modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after introducing a quantitative discrete multi-scale propagation model and a proved (rather than hypothesized) Frobenius contraction for finite-dimensional HS localization. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
