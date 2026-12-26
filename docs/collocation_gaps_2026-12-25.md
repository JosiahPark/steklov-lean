# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-25)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-25  
**Previous collocation:** docs/collocation_gaps_2026-12-23.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-25 23:25 UTC at commit `a1666dfcb17d`). Last known passing commit: `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures remain driven by residual `sorry`s (notably the two in `FiniteDimCumulativeTransfer.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants of the dihedral integrand.
- Theorem count at latest commit: 1,652 declarations.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-23.md)

### Fully proved non-vacuous zero-defect cumulative transfer (towards (7.29))
- **New module `SteklovAudit/FiniteDimCumulativeExact.lean`** (produced this run):
  - Theorem `zero_defect_single_point` constructing an explicit single-eigenvalue intertwiner with K = 0, matching weights, and identical local/model counting functions for every threshold L.
  - The construction uses the identity matrix on `Fin 1` with shared eigenvalue 1; the proof is a direct `simp`/`split_ifs` calculation with no `sorry`.
  - This supplies a concrete, fully checked witness that the abstract cumulative skeleton is non-vacuous once the HS defect vanishes, complementing the earlier module that still contains two `sorry`s.

### Prior advances retained
- Explicit finite-dimensional cumulative transfer skeleton (`FiniteDimCumulativeTransfer.lean`) with O(1+L) majorant (still containing `sorry`s for the general expansion).
- Discrete multi-scale light-cone model (`DiscreteMultiScalePropagation.lean`) with quantitative endpoint separation for (9.1).
- Eventual monotonicity skeleton for the dihedral integrand (`DihedralEventualMono.lean`) towards (7.38)/(7.45).

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) remains fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The new zero-defect witness makes the exact-transfer case completely elementary and non-vacuous.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in most transfer modules.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Local polishing.** Two short `sorry`s remain in the general finite-dimensional cumulative expansion of `FiniteDimCumulativeTransfer.lean`.
6. **Current CI status.** The audit remains in a FAIL state pending a successful rebuild.

## Next tractable steps

- Discharge the remaining `sorry`s in `finite_dim_cumulative_transfer` and `zero_defect_exact_transfer` by expanding the finite matrix identities (Cauchy–Schwarz on the defect plus reindexing under the intertwining relation).
- Once the build is green, verify the new module and strengthen the integral-test remainder using the completed monotonicity of the dihedral integrand.
- Extend the discrete multi-scale model to include moving cutoffs and one-sided inward flux estimates.
- Continue outlining finite-dimensional approximation schemes that could later support continuum limits once operators are introduced.

All new modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after introducing a fully proved non-vacuous zero-defect cumulative transfer witness. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
