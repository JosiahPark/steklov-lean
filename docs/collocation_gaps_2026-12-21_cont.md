# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-21 continuation)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-21 (this run, after 09:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-21.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- Current STATUS.md (prior to this commit) reports a build failure (0 of 1632 checked) caused by three `sorry`s in `IntegralRemainderTwoSided.lean`.  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-21.md)

### Correction and completion of the two-sided majorant remainder (towards (7.38)/(7.45))

The previous statement of `discrete_majorant_two_sided` was mathematically false: the infinite geometric sum of the majorant equals \(C/(e^\alpha-1)\), which is strictly smaller than the continuous integral \(C/\alpha\) (by \(e^\alpha > 1+\alpha\)). The difference therefore contains a positive constant term independent of \(N\).

**Updated module `SteklovAudit/IntegralRemainderTwoSided.lean`** (no remaining `sorry`s):

- `majorant_integral`: proved using the existing `DihedralBounds.ioi_integral_exp_neg_mul` together with `MeasureTheory.integral_const_mul`. Explicit value \(C/\alpha\).
- `discrete_majorant_partial_to_infinite`: corrected two-sided comparison of the finite partial sum against the *infinite geometric sum* of the majorant (not against the integral). The absolute difference is bounded by the exact geometric tail \(C r^{N+1}/(1-r)\), obtained from `GeometricFiniteRemainder.finite_geometric_succ`.
- `majorant_strictly_below_integral`: the infinite geometric sum is strictly less than the continuous integral of the majorant.
- `majorant_is_decreasing`: the pure exponential majorant itself is strictly decreasing on \((0,\infty)\) (elementary).

These statements restore a buildable, mathematically correct skeleton for quantitative comparison of discrete samples of the majorant against its continuous integral. The passage from the majorant to the actual dihedral integrand \(f\) (via eventual monotonicity of \(f\)) remains open, as does any identification with a trace-class difference of operators.

### Supporting observation

The logarithmic-derivative argument for eventual monotonicity of the actual integrand \(f(v)=\sinh((\pi-\alpha)v)/(\cosh(\pi v)\sinh(\alpha v))\) is available on paper: \(1+f(v)=\tanh(\pi v)/\tanh(\alpha v)\) and the derivative of \(\log(1+f)\) is negative because \(t/\sinh t\) is decreasing for \(t>0\). Formalizing this remains the next tractable scalar step.

## Logical dependence (unchanged in substance)

(7.2) \(\Rightarrow\) (7.29) is fully explicit in multiple finite-dimensional and discrete models, now with a corrected two-sided geometric remainder for the majorant. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** Discrete samples of the majorant now have a corrected two-sided geometric remainder; a rigorous comparison of the actual partial sums of \(f\) to the integral remainder of \(f\) (via eventual monotonicity + integral test) is still incomplete.

## Next tractable steps

- Discharge eventual monotonicity of `continuousIntegrand` via the hyperbolic identity and the monotonicity of \(t/\sinh t\).  
- Strengthen the discrete light-cone skeleton with an explicit one-step evolution that uses the commutator rate.  
- Continue finite-dimensional HS localization with explicit high-energy cutoff dependence.

---

*This collocation records the state after the mathematical correction of the two-sided majorant remainder and the restoration of a sorry-free skeleton. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
