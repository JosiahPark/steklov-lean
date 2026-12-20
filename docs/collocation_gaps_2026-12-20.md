# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-20)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-20 (updated)  
**Previous collocation:** docs/collocation_gaps_2026-12-19.md (and earlier Dec 12)  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (around 2026-12-20 05:42 UTC): 1621 theorems compile with only standard axioms (Lean 4.35.0).  
- CI was failing on `SquaredPartialSumMono.lean` and `IntegralPartialSumComparison.lean`; reindexing, summation binders, and geometric-sum proofs have been repaired in this run. A new module `GeometricFiniteRemainder.lean` was added.  
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.  
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (and in this run)

### Discrete models toward (7.2) and (7.38)/(7.45)

- `SquaredPartialSumMono.lean`: monotonicity of the squared partial sum of dihedral samples under truncation (`frobenius_sq_mono` via `Fin.castLE` reindexing); a single constant C works for all cutoffs N ≤ N_max (`uniform_cutoff_constant`). Proofs repaired for compilation.  
- `IntegralPartialSumComparison.lean`: quantitative comparison of discrete samples ∑ f(k) to the continuous exponential majorant from `DihedralIntegrable`; N-independent geometric bound on the partial sum and on the squared sum. Reindexing and geometric proofs repaired.  
- `GeometricFiniteRemainder.lean` (new this run): exact closed form ∑_{m<N} r^{m+1} = r(1 - r^N)/(1 - r) and an explicit remainder for the majorant of the partial sum of samples.  
- `PartialSumMonotone.lean`: fixed-N cutoff-uniform growth S(N) ≤ C(1+L)² and resulting o(L) under the vanishing tail.  
- `MultiEntryDihedralModel.lean`: multi-entry diagonal defect with strictly positive squared Frobenius norm, linear growth, and positive model coefficient.  
- `WedgeCoeffComparison.lean`: rank-one versus flat defect comparison yielding model coefficient 1, with o(L) cumulative transfer.  
- Scalar Dihedral* modules: integrability, positivity, exponential domination, and bounds for the integrand of Theorem 1.1.

### Skeletons for (7.29) and (9.1)

- Cumulative transfer modules: time-factor cancellation in Duhamel’s formula turning O(1+L) HS bounds + vanishing tails into o(L); collar-independent observation time under uniform tails.  
- Propagation skeletons: multi-scale geometric error budgets, nested cutoffs, positive-commutator (Mourre) hypotheses, discrete light-cone support. Concrete rotation/re-entry examples show why positivity alone is insufficient.  
- HS/Duhamel modules: elementary inequalities, finite-dimensional HS localization, spectral-coordinate Duhamel bounds, window-shaped full-trace smallness.

### Other supporting progress

- Extensive H5 cutoff-interface and counting modules isolating required rows for the edge contribution.  
- Geometric, scaling, Tauberian, and partition-trace scaffolding reducing the counting law to named analytic hypotheses.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.  
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses.  
3. **Microlocal machinery.** Continuum content of (9.1) (compact-band Mourre, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus) is not formalized.  
4. **Trace-class identification.** The dihedral invariant is a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.  
5. **CI confirmation.** The next audit will confirm whether the repaired modules and new remainder compile cleanly and advance the declaration count.

## Recommended next tractable steps

- Confirm the repaired modules and new finite-remainder theorem compile; strengthen quantitative comparisons of discrete partial sums to integral remainders.  
- Further finite-dimensional Mourre examples exhibiting controlled leakage outside nested cutoffs.  
- Isolate additional elementary identities from the model edge law (7.38)/(7.45) and cumulative transfer (7.29).  
- Outline a finite-dimensional approximation scheme for later continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
