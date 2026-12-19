# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-19)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-19  
**Previous collocation:** docs/collocation_gaps_2026-12-18.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-16 / updated 2026-12-19): 1619 theorems compile with only standard axioms (Lean 4.35.0).  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results since the last collocation (2026-12-18)

### New module: `SteklovAudit/PartialSumMonotone.lean`

- Theorem `cutoff_uniform_growth`: for any fixed truncation level N the multi-entry sampled-integrand defect satisfies a localized HS-style bound S(N) ≤ C (1 + L)² with C = max(S(N), 1) independent of L. This makes the cutoff dependence of the constant fully explicit and uniform in the spectral parameter.  
- Theorem `cutoff_cumulative_oL`: once the (cutoff-dependent) constant is fixed, the abstract vanishing-tail transfer still yields the o(L) cumulative comparison.  
- The module supplies a quantitative uniform localized HS estimate in the discrete multi-entry model that samples the dihedral integrand (1.4).

### Supporting modules already present (unchanged)

- `MultiEntryDihedralModel.lean`: multi-entry diagonal defect with strictly positive squared Frobenius norm (model coefficient) and linear growth / vanishing-tail o(L).  
- `WedgeCoeffComparison.lean`: rank-one vs zero defect, positive model coefficient, discrete cumulative o(L).  
- `DiscreteHSCumulative.lean`: single-entry defect with exponential tail.  
- `FixedTimeCollarIndependent.lean`: abstract collar-independent fixed observation time.  
- `FiniteDomainPropagationAbstract.lean` and geometric/Mourre discrete models: logical skeletons and light-cone bounds for (9.1).  
- Abstract cumulative transfer lemmas that make the logical dependence (7.2-style growth + vanishing tail) ⇒ (7.29-style o(L)) fully explicit in the discrete setting.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) is fully explicit in multiple finite-dimensional and discrete models, now including the multi-entry sampled-integrand defect with explicit cutoff-uniform constants. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open.

## Summary of blockers

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ - JB.  
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality — is not formalized.  
4. **Trace-class identification.** The dihedral invariant is defined as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.  
5. **Quantitative integral comparison.** The discrete multi-entry model samples the integrand at integers; a rigorous comparison of partial sums to the integral remainder (and thus to the true c_α) is not yet formalized.

## Next tractable steps

- Fully rigorous monotonicity of the multi-entry Frobenius norm under truncation (S(N) ≤ S(M) for N ≤ M) via Fin.castLE reindexing, enabling a single C for all N ≤ Nmax.  
- Discrete models that incorporate a non-trivial intertwiner J whose spectral defect K matches a truncated partial sum more quantitatively.  
- Strengthening of the propagation skeleton (9.1) with explicit light-cone radii linked to Mourre rates, or a finite model of immediate reflection/transmission support.  
- Quantitative uniform localized HS estimates that make the constant dependence on the cutoff and the high-energy tail more precise (continued).

---

*This collocation records the state after the addition of the cutoff-uniform multi-entry HS model on 2026-12-19. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
