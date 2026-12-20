# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-20)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-20  
**Previous collocation:** docs/collocation_gaps_2026-12-19.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results since the last collocation (2026-12-19)

### New module: `SteklovAudit/SquaredPartialSumMono.lean`

- Lemma `sampledIntegrand_castLE`: the multi-entry sampled integrand value is independent of the ambient finite dimension and depends only on the integer index (via `Fin.val`).  
- Theorem `frobenius_sq_mono`: for N ≤ M the sum of squares of the first N dihedral integrand samples is ≤ the sum of squares of the first M samples. This is proved by reindexing via the order embedding `Fin.castLE` and the nonnegativity of the summands.  
- Theorem `uniform_cutoff_constant`: for any fixed N_max there exists a single C ≥ 0 such that for every N ≤ N_max and every L ≥ 0 the squared partial sum S(N) ≤ C (1 + L)^{2}. The constant is taken from S(N_max) via the new monotonicity.  
- Consequently, the localized HS-style growth bound is now uniform in the cutoff level (within any fixed finite range) in the discrete multi-entry model.

This supplies the fully rigorous monotonicity of the multi-entry Frobenius norm under truncation that was identified as the next tractable step in the previous collocation, and the immediate corollary of a uniform-in-cutoff constant.

### Supporting modules already present (unchanged)

- `PartialSumMonotone.lean`: fixed-N cutoff-uniform growth S(N) ≤ C(1+L)² and the resulting o(L) cumulative transfer.  
- `MultiEntryDihedralModel.lean`: multi-entry diagonal defect with strictly positive squared Frobenius norm and linear growth / vanishing-tail o(L).  
- `TruncatedDihedralRemainder.lean`: monotonicity of the unsquared partial sums.  
- `WedgeCoeffComparison.lean`, `DiscreteHSCumulative.lean`, `FixedTimeCollarIndependent.lean`, discrete Mourre/propagation models.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) is fully explicit in multiple finite-dimensional and discrete models, now with cutoff-monotone squared partial sums and a single C for all N ≤ N_max. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ - JB.  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** The discrete multi-entry model samples the integrand at integers; a rigorous comparison of partial sums to the integral remainder (and thus to the true c_α) is not yet formalized.

## Next tractable steps

- Discrete models that incorporate a non-trivial intertwiner J whose spectral defect K matches a truncated partial sum more quantitatively.  
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates, or a finite model of immediate reflection/transmission support.  
- Begin comparison of the discrete partial sums against integral remainders of the dihedral integrand (still pure analysis, no operators).  
- Quantitative uniform localized HS estimates that make the constant dependence on the high-energy tail more precise (continued).

---

*This collocation records the state after the addition of the squared-partial-sum monotonicity and the uniform-cutoff constant on 2026-12-20. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
