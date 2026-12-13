# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-13)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-13  
**Previous collocation:** docs/collocation_gaps_2026-12-12.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit, 2026-12-12): 1494/1494 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-12.md)

### New module: `SteklovAudit/FiniteDimGoodFamilyCutoff.lean`

- Structure `GoodCutoff` packaging a symmetric idempotent projection that contracts the Frobenius norm of a defect (via the named hypothesis `ProjFrobeniusContraction`) together with a positive-commutator pair `(H, A)`.
- Theorem `good_cutoff_preserves_hs_bound`: the localized Hilbert–Schmidt growth bound is inherited from the full defect under the contraction hypothesis. This is the finite-dimensional content of the O(1) local trace error appearing in Lemma 7.2.
- Theorem `mourre_rate_independent_of_cutoff`: the positive rate on the unit sphere is at least the Mourre constant θ, independent of any high-energy cutoff scale.
- Concrete instantiation `concrete_good_cutoff` on `Fin 2` using the matrices of `ConcreteMourreExample`, together with the corresponding preservation and rate theorems.
- Strengthens the skeleton linking the positive-commutator engine of (9.1) to the localized HS control of (7.2). Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- `AbstractMourreFinite.lean` / `ConcreteMourreExample.lean`: abstract and concrete positive-commutator estimates.
- `DiscretePropagationModel.lean`: concrete integer-speed light-cone evolution.
- `FiniteDomainPropagationAbstract.lean`: logical skeleton of finite-speed support + summable geometric error.
- `AbstractHSDefect.lean`: finite-dimensional HS localization under projection contraction.
- Cumulative transfer modules: time-factor cancellation yielding o(L) under vanishing tails.
- Dihedral modules: scalar integrability and bounds for the model coefficient.

## Blockers (unchanged in substance)

1. **No continuum operators.** The largest obstruction remains the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner, or the defect operator.
2. **Named analytic inputs.** All passages from Hilbert–Schmidt/growth bounds to counting asymptotics still take Lipschitz constants, vanishing high-energy tails, or localized spectral masses as explicit hypotheses.
3. **Microlocal machinery.** The continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, immediate reflection/transmission support, bicharacteristic flow) is not formalized.
4. **Trace-class identification.** The dihedral invariant is well-defined as a scalar integral, but its identification with the trace-class difference of massive Neumann-to-Dirichlet operators on the wedge is not present.

## Recommended next tractable steps

- Discharge the remaining relative commutator estimates in the finite-dimensional setting.
- Add a discrete model of nested cutoffs (χ ≺ χ₀ ≺ …) and show the abstract multi-scale budget applies under the good-family contraction.
- Continue isolating elementary identities appearing in the model edge law (7.38)/(7.45).
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
