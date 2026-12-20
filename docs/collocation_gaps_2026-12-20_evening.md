# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-20 evening)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-20 (evening continuation)  
**Previous collocation:** docs/collocation_gaps_2026-12-20.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results since the last collocation (2026-12-20 morning)

### New module: `SteklovAudit/IntegralPartialSumComparison.lean`

- Definition `continuousIntegrand`: the scalar integrand of (1.4),  
  \( f(v) = \sinh((\pi - \alpha)v) / (\cosh(\pi v) \sinh(\alpha v)) \).  
- Lemma `sample_eq_continuous`: the discrete multi-entry samples of `MultiEntryDihedralModel` are exactly the continuous integrand evaluated at the positive integers.  
- Theorem `partial_sum_le_geometric`: the partial sum \(\sum_{k=1}^N f(k)\) is bounded by the infinite geometric series  
  \( \frac{4(\pi - \alpha)}{\alpha} \cdot \frac{e^{-\alpha}}{1 - e^{-\alpha}} \),  
  obtained by inserting the pointwise exponential majorant of `DihedralIntegrable.integrand_bound` and summing the resulting geometric series. The bound is independent of \(N\).  
- Theorem `squared_partial_sum_bounded`: the squared Frobenius partial sum inherits a uniform (in \(N\)) upper bound by squaring the linear geometric bound (valid because all terms are nonnegative).

This is the first quantitative comparison between the discrete sampled partial sums and a continuous integral majorant. It supplies an \(N\)-independent remainder control that can feed future comparisons of the discrete model coefficient against the true \(c_\alpha = \frac1\pi \int_0^\infty f(v)\,dv\).

### Supporting modules already present (unchanged from previous collocation)

- `SquaredPartialSumMono.lean`: monotonicity of the squared partial sums under truncation (`frobenius_sq_mono`) and the resulting uniform-in-cutoff constant.  
- `PartialSumMonotone.lean`: fixed-\(N\) cutoff-uniform growth \(S(N) \le C(1+L)^2\).  
- `MultiEntryDihedralModel.lean`: multi-entry diagonal defect with strictly positive squared Frobenius norm and linear growth / vanishing-tail \(o(L)\).  
- `DihedralIntegrable.lean`: integrability of the continuous integrand via the exponential bound used above.  
- `WedgeCoeffComparison.lean`, `DiscreteHSCumulative.lean`, abstract cumulative transfer, discrete Mourre/propagation models.

## Logical dependence (unchanged in substance)

(7.2) \(\Rightarrow\) (7.29) is fully explicit in multiple finite-dimensional and discrete models, now with cutoff-monotone squared partial sums, a single \(C\) for all \(N\le N_{\max}\), and an \(N\)-independent geometric majorant for the unsquared partial sums. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** The discrete multi-entry model now has an explicit geometric majorant; a rigorous comparison of partial sums to the integral remainder (and thus to the true \(c_\alpha\)) via the integral test or Euler-Maclaurin is still incomplete.

## Next tractable steps

- Refine the integral comparison to a two-sided estimate \(\int_{N+1}^\infty f \le \sum_{k=N+1}^\infty f(k) \le \int_N^\infty f\) (requires proving eventual monotonicity of the integrand, which follows from the exponential decay for large \(v\)).  
- Discrete models that incorporate a non-trivial intertwiner \(J\) whose spectral defect \(K\) matches a truncated partial sum more quantitatively.  
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates, or a finite model of immediate reflection/transmission support.  
- Quantitative uniform localized HS estimates that make the constant dependence on the high-energy tail more precise (continued).

---

*This collocation records the state after the addition of the integral-versus-discrete geometric majorant on 2026-12-20 evening. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
