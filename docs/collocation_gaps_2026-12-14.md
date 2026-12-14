# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-14)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-14  
**Previous collocation:** docs/collocation_gaps_2026-12-13.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- STATUS.md (as of last successful audit around 2026-12-14 04:01 UTC): 1562/1562 theorems compile with only standard axioms.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, or discrete models.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-13.md)

### New module: `SteklovAudit/NestedCutoffsFinite.lean`

- Structure `NestedGoodCutoffs` packaging a family of nested symmetric idempotent projections, each of which contracts the Frobenius norm of a given defect (via the named `ProjFrobeniusContraction` hypothesis).
- Theorem `nested_preserves_hs_bound`: each successive localization inherits the linear HS growth bound from the full defect.
- Theorems `nested_multi_scale_budget` and `nested_remainder`: the abstract geometric multi-scale error budget of `FiniteDomainPropagationAbstract` applies uniformly to the family, with exact unused remainder after any finite number of scales.
- Concrete instantiation `first_axis_nested_is_good` on `Fin 2` using the constant first-axis projection of `ConcreteMourreExample` / `FiniteDimGoodFamilyCutoff`; every member contracts any defect and the family is nested.
- Strengthens the finite-dimensional skeleton connecting the localized HS control of (7.2) to the summable multi-scale remainder appearing in the finite-domain propagation argument of (9.1). Still no continuum microlocal content.

### Unchanged modules relevant to the gaps

- `AbstractMourreFinite.lean` / `ConcreteMourreExample.lean` / `MourreGrowthFinite.lean`: abstract and concrete positive-commutator estimates and linear growth.
- `FiniteDimGoodFamilyCutoff.lean`: good-family cutoff under positive commutator.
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

- Link the nested cutoffs to an explicit discrete light-cone radius controlled by the Mourre constant θ.
- Discharge a relative commutator estimate between successive projections in the finite-dimensional setting.
- Isolate further elementary algebraic identities appearing in the model edge law (7.38)/(7.45).
- Outline a finite-dimensional approximation scheme that could later justify continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
