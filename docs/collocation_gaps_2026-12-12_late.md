# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-12 late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-12 late (after 22:00 CST)  
**Previous collocation:** docs/collocation_gaps_2026-12-12_evening.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Last successful audit: 1494/1494 theorems with only standard axioms. Recent CI FAIL was caused by type mismatches in `AbstractMourreFinite.lean` (use of `Fin n` on a general `Type*`); fixed by changing state vectors to `n → ℝ`.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress is still in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-12_evening.md)

### Fix: `SteklovAudit/AbstractMourreFinite.lean`

- Corrected vector types from the erroneous `Fin n → ℝ` to the proper `n → ℝ`. This eliminates the application type mismatches that caused the latest build failure.
- Content otherwise unchanged: definitions of `normSq`, `expectation`, `HasPositiveCommutator`; theorems on homogeneity, integrated rate, positive derivative on the unit sphere, and commutator antisymmetry.

### New module: `SteklovAudit/MourreGrowthFinite.lean`

- Defines `formal_heisenberg_derivative` as the quadratic form of the commutator.
- Theorems establishing that the formal derivative is ≥ θ on unit states, that a constant positive rate integrates to a nonnegative quantity, and that a rate bounded below by θ yields a linear increment at least θ T.
- Makes the algebraic passage from a positive-commutator hypothesis to linear growth of the conjugate observable fully explicit, strengthening the finite-dimensional skeleton for the escape estimates in (9.1).

### Recap of other recent additions (from prior collocates)

- `ConcreteMourreExample.lean`: explicit 2	imes2 matrices realizing the Mourre hypothesis with θ = 1/2 and linking to discrete light-cone support.
- HS-localization and cumulative-transfer modules: finite-dimensional contraction of Frobenius norms under projections and the logical implication from O(1 + L) growth + vanishing tails to o(L) cumulative error.
- Dihedral modules: scalar integrability and bounds for the model coefficient.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Add a finite-dimensional family of matrices indexed by a discrete energy cutoff that exhibits a uniform positive commutator on a spectral window (toy compact-band Mourre).
- Connect the linear growth lower bound to an explicit discrete light-cone radius proportional to the Mourre constant θ.
- Isolate further elementary algebraic identities appearing in the model edge law (7.38)/(7.45).
- Continue documenting that every new module does not prove the open gaps or the main theorem.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
