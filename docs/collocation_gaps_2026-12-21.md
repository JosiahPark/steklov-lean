# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-21)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-21 (continuation after 06:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-20_late.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- Current STATUS.md (2026-12-21 06:19 UTC) reports a build failure (0 of 1632 checked), with `sorry`s remaining in `IntegralRemainderTwoSided.lean`.  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-20_late.md)

### Continued work on two-sided majorant remainder

- Module `SteklovAudit/IntegralRemainderTwoSided.lean` (introduced late 2026-12-20):  
  - `majorant_integral`: explicit integral of the exponential majorant \(C\exp(-\alpha v)\) on \((0,\infty)\) equals \(C/\alpha\).  
  - `discrete_majorant_two_sided`: skeleton for the finite geometric sum differing from the infinite integral by the explicit tail \(C r^{N+1}/(1-r)\), relying on `finite_geometric_succ` from `GeometricFiniteRemainder`.  
  - `eventual_decreasing_integrand`: existence of a threshold beyond which the continuous integrand is decreasing (still conditional).  
- This run produced an improved draft adding an auxiliary lemma on the asymptotic ratio of successive samples \(\to e^{-\alpha}\), which is the analytic engine for eventual monotonicity. All remaining steps still require Mathlib integral or asymptotic lemmas that have not yet been discharged.

### New discrete light-cone skeleton (new feature)

- Prepared a pure finite-dimensional discrete light-cone model (`DiscreteLightCone.lean`) that packages a positive-commutator rate into a light-cone radius proportional to observation time. This is an exploratory step toward encoding finite propagation speed without continuum microlocal tools.

### Supporting modules already present (unchanged)

- `GeometricFiniteRemainder.lean`: exact closed form \(\sum_{m<N} r^{m+1} = r(1-r^N)/(1-r)\).  
- `IntegralPartialSumComparison.lean`: one-sided geometric majorant and squared bound for partial sums of samples.  
- `SquaredPartialSumMono.lean`, `PartialSumMonotone.lean`, `MultiEntryDihedralModel.lean`.  
- Discrete HS cumulative, abstract transfer, and finite Mourre/propagation skeletons.

## Logical dependence (unchanged in substance)

(7.2) \(\Rightarrow\) (7.29) is fully explicit in multiple finite-dimensional and discrete models, now with cutoff-monotone squared partial sums, a single \(C\) for all \(N\le N_{\max}\), an \(N\)-independent geometric majorant, and a two-sided remainder skeleton for the majorant itself. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** Discrete samples now have geometric majorants and a two-sided skeleton for the majorant; a rigorous comparison of the actual partial sums to the integral remainder of \(f\) (via eventual monotonicity + integral test) is still incomplete because the asymptotic ratio and the half-line exponential integral have not been fully formalized in this project.

## Next tractable steps

- Discharge the exponential integral identity in `majorant_integral` using Mathlib’s existing Laplace or antiderivative lemmas.  
- Complete the arithmetic in `discrete_majorant_two_sided` by combining `finite_geometric_succ` with the infinite geometric sum.  
- Prove the successive-ratio limit and then eventual monotonicity of `continuousIntegrand`.  
- Flesh out the discrete light-cone bound with an explicit evolution step that uses the commutator rate.  
- Strengthen finite-dimensional HS localization with explicit dependence on the high-energy cutoff.

---

*This collocation records the state after the 2026-12-21 continuation. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
