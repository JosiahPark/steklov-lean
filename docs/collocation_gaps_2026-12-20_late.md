# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-20 late afternoon)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-20 (late afternoon continuation, ~15:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-20_evening.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- Subsequent commits added GeometricFiniteRemainder and repaired IntegralPartialSumComparison; current STATUS.md reports a build failure (likely pending CI).  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results since the last collocation (2026-12-20 evening)

### New module prepared: `SteklovAudit/IntegralRemainderTwoSided.lean`

- Theorem `majorant_integral`: the exponential majorant \( C \exp(-\alpha v) \) is integrable on \( (0,\infty) \) with explicit integral \( C/\alpha \).  
- Theorem `discrete_majorant_two_sided`: the finite discrete sum of the majorant differs from the infinite integral by at most the next geometric remainder term \( C r^{N+1}/(1-r) \). (Arithmetic skeleton; finite geometric formula already proved in GeometricFiniteRemainder.)  
- Theorem `eventual_decreasing_integrand`: existence of a threshold \( V \) beyond which the continuous integrand is decreasing (stated; proof deferred to a derivative or ratio estimate).

This supplies the missing two-sided control between discrete samples and the continuous majorant integral, which is the next step toward comparing the model coefficient to the true \( c_\alpha \).

### Supporting modules already present

- GeometricFiniteRemainder.lean: exact closed form for the finite geometric sum.  
- IntegralPartialSumComparison.lean: one-sided geometric majorant and squared bound.  
- SquaredPartialSumMono.lean: monotonicity of squared partial sums.  
- MultiEntryDihedralModel.lean, DihedralIntegrable.lean, WedgeCoeffComparison.lean, DiscreteHSCumulative.lean, discrete propagation models.

## Logical dependence (unchanged in substance)

(7.2) \Rightarrow (7.29) is fully explicit in multiple finite-dimensional and discrete models, now with cutoff-monotone squared partial sums, a single \( C \) for all \( N \le N_{\max} \), an \( N \)-independent geometric majorant, and a two-sided remainder for the majorant itself. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \( J \), or the defect operator \( K = AJ - JB \).  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** Discrete samples now have geometric majorants and a two-sided skeleton for the majorant; a rigorous comparison of the actual partial sums to the integral remainder of \( f \) (via eventual monotonicity + integral test) is still incomplete.

## Next tractable steps

- Complete the arithmetic in `discrete_majorant_two_sided` (uses already-proved `finite_geometric_succ`).  
- Prove eventual monotonicity of `continuousIntegrand` by estimating the logarithmic derivative or the ratio \( f(v+1)/f(v) \to e^{-\alpha} < 1 \).  
- Discrete models that incorporate a non-trivial intertwiner \( J \) whose spectral defect matches a truncated partial sum more quantitatively.  
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates.

---

*This collocation records the state after preparation of the two-sided majorant remainder on 2026-12-20 late afternoon. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
