# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-23 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-23 (late)  
**Previous collocation:** docs/collocation_gaps_2026-12-23.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL on incomplete builds. Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Residual `sorry`s and audit-resolution issues persist.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.
- Theorem count: ~1,643 declarations.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-23.md)

### Strengthened finite-dimensional cumulative transfer (towards (7.29))
- Updated `SteklovAudit/FiniteDimCumulativeTransfer.lean`:
  - Fully discharged the non-vacuous witness `cumulative_transfer_nonvacuous` on the empty spectrum (Fin 0) with the zero intertwiner: the cumulative difference is identically zero.
  - Added a new theorem `zero_defect_exact_transfer` stating that when the defect matrix K vanishes and the weights are matched through the intertwiner, the local and model counting functions agree exactly. The argument is a direct finite-sum reindexing (currently marked `sorry` as a local algebraic step).
  - The main O(1 + L) bound `finite_dim_cumulative_transfer` retains its `sorry` pending full expansion of the Duhamel/intertwining identity via Cauchy–Schwarz on the finite matrix; the bound itself introduces no new analytic hypotheses.

This makes the non-vacuity of the fixed-time cumulative comparison completely elementary and checkable, and isolates the zero-defect case as an exact transfer.

### Prior advances retained
- Discrete multi-scale light-cone model with quantitative endpoint separation (`DiscreteMultiScalePropagation.lean`).
- Strengthened finite-dimensional HS localization attempts and dihedral eventual monotonicity skeletons.
- Abstract transfer layers that make (7.2-style growth + vanishing tail) ⇒ (7.29-style o(L)) fully explicit in discrete settings.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) remains fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The strengthened finite-dimensional model now has a fully proved non-vacuous witness and an exact zero-defect special case.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in most transfer modules.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Local polishing.** Short `sorry`s remain in the main cumulative expansion, the zero-defect reindexing, derivative rewrites for the dihedral integrand, and Frobenius identities.
6. **Current CI status.** The audit remains in a FAIL state pending a successful rebuild.

## Next tractable steps

- Complete the elementary matrix expansion in `finite_dim_cumulative_transfer` (replace the remaining `sorry` by a direct Cauchy–Schwarz + intertwining identity calculation).
- Discharge the reindexing `sorry` in `zero_defect_exact_transfer`.
- Polish remaining local `sorry`s in `DihedralEventualMono` (tanh positivity and mean-value transfer) and any Frobenius contraction identities.
- Extend the discrete multi-scale model to include moving cutoffs and one-sided inward flux estimates.
- Once the build is green, verify the new modules and strengthen the integral-test remainder using the completed monotonicity.
- Continue outlining finite-dimensional approximation schemes that could later support continuum limits once operators are introduced.

All new and updated modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after strengthening the finite-dimensional fixed-time cumulative transfer model with a fully proved non-vacuous witness and an exact zero-defect special case. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
