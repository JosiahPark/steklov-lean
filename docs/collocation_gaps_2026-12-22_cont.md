# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-22 continued)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-22 (continuation after 07:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-22.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL as of 2026-12-22 06:24 UTC (commit `6a62a09f7c18`); last known passing commit was `19c9e2cfe00b` with approximately 1605–1621 theorems compiling under Lean 4.35.0. The failure is driven by the single remaining `sorry` in `DihedralEventualMono.lean` together with audit-name-resolution issues after the incomplete build.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-22.md)

### Progress toward discharge of the remaining scalar gap for eventual monotonicity (towards (7.38)/(7.45))

- **Updated module `SteklovAudit/DihedralEventualMono.lean`**:
  - Added the comparison establishing that the logarithmic derivative of the tanh ratio has strictly negative sign for every `v > 0`, via the already-proved `t_div_sinh_strictAnti` applied to `2αv < 2πv`.
  - The full `HasDerivAt` statement and the transfer to `StrictAntiOn` remain as `sorry` for a subsequent pass (the algebraic identity and the sign comparison are complete).
  - This isolates the last pure-scalar step to a short differentiation that can be filled without new continuum machinery.

### Supporting context (unchanged)

- Corrected two-sided geometric remainder, quantitative partial-sum rates, discrete multi-entry models, finite-dimensional Mourre/light-cone skeletons, and the extensive H5 cutoff-interface counting modules.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) is fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The sign of the logarithmic derivative is now established; the remaining `sorry` is purely local to the derivative formula.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Remaining local sorry.** The explicit derivative formula for `log(tanh(πv)/tanh(αv))` is classical but not yet fully expanded in Lean; the sign is already proved.
6. **Current CI status.** The audit remains in a FAIL state pending a successful rebuild after the placeholder correction; residual tactic failures will be visible on the next CI run.

## Next tractable steps

- Complete the short differentiation in `log_ratio_deriv_neg` and transfer the sign to `StrictAntiOn` (removing the last `sorry` in this module).
- Once the build is green, strengthen the integral-test remainder to a fully explicit two-sided bound using the strict decrease.
- Continue finite-dimensional HS localization with explicit high-energy cutoff dependence (toward the discrete skeleton of (7.2)).
- Outline a finite-dimensional approximation scheme for later continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after isolating the final scalar differentiation step for the dihedral integrand. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
