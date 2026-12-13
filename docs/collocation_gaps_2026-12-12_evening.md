# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-12 evening)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-12 (evening / 2026-12-13 05:02 UTC)  
**Previous collocation:** docs/collocation_gaps_2026-12-12.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful full audit (per previous collocation): 1494/1494 theorems with only standard axioms (STATUS.md snapshot 2026-12-12 13:01 UTC). Subsequent CI may report temporary failures due to build ordering; content remains standard-axiom only.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and concrete Mourre instances.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-12.md)

### New module: `SteklovAudit/ConcreteMourreExample.lean`

**Correction, December 13.** The original matrices have a skew commutator and zero expectation on every real vector. The claimed global positive rate was false. The replacement example uses a different pair and establishes positivity only on a rank-one compression. The discrete light-cone inclusion and geometric budget are independent of this calculation.

### New module: `SteklovAudit/ProjectedMourreCutoff.lean`

- Definition of `IsProjection` (symmetric idempotent real matrix).
- Definition of `projected_expectation` (commutator quadratic form evaluated on the projected vector).
- Theorems:
  - `projected_mourre_positive`: the abstract positive-commutator lower bound is inherited by every projected state.
  - `projected_equals_full_on_range`: on the range of the projection the projected form coincides with the full form.
  - Concrete verification that the identity matrix is a projection and recovers the full expectation.
- This supplies a finite-dimensional model of the good-family cutoff (pseudodifferential cutoffs replaced by orthogonal projections) appearing in the multi-scale propagation argument. It shows that the Mourre lower bound survives restriction to the projected subspace and is exact when the state is already supported in the range.

The abstract projection result is conditional. The new compressed example does not supply its global hypothesis.

### Unchanged modules relevant to the gaps (recap)

- `AbstractMourreFinite.lean`: abstract positive-commutator definitions and homogeneity / derivative implications.
- `DiscretePropagationModel.lean`: concrete integer-speed light-cone evolution.
- `FiniteDomainPropagationAbstract.lean`: logical skeleton of finite-speed support + summable geometric error.
- HS-defect, cumulative-transfer, and dihedral modules: finite-dimensional or scalar reductions for (7.2)-style localization, (7.29)-style o(L) under vanishing tails, and the model coefficient.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator remains the largest obstruction.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Control leakage under evolution before drawing conclusions about escape from the compressed estimate.
- Add a finite-dimensional model of an approximate cutoff (projection plus controlled off-range defect) and quantify the O(1) remainder under the positive-commutator hypothesis.
- Continue isolating elementary identities or comparisons appearing in the model edge law (7.38)/(7.45), e.g., cutoff versions of the dihedral integral.
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
