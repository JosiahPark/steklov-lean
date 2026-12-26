# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-25 evening / 2026-12-26)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-25 20:00 CST (2026-12-26 02:00 UTC)  
**Previous collocation:** docs/collocation_gaps_2026-12-25.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2026-12-26 00:35 UTC at commit `65301a03ab79`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s (primarily in `FiniteDimCumulativeTransfer.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,650+ declarations (new module adds several elementary theorems).

## Results formalized since the last collocation (2026-12-25)

### New discrete immediate reflection/transmission support (towards (9.1))

- **New module `SteklovAudit/DiscreteReflectionSupport.lean`**:
  - Definitions `reflectedSpeed` and `transmittedSpeed` modelling post-interaction radial speeds.
  - Theorem `discrete_immediate_support_reflection`: a reflected particle remains inside the expanding moving cutoff for every finite horizon when the cutoff speed strictly exceeds the incident speed.
  - Theorem `discrete_immediate_support_transmission`: the analogous statement for a transmitted particle with transmission coefficient in [0,1].
  - Theorem `discrete_support_with_error_budget`: the support persists after adding the uniform geometric error budget of the multi-scale model, once the cutoff speed dominates the particle speed plus the total unresolved error.

These statements are obtained by direct application of the previously formalized moving-cutoff captures (`DiscreteMovingCutoff.lean`) and the multi-scale light-cone error bound. They are fully elementary (arithmetic-progression comparisons and geometric series) and contain no `sorry`. They furnish a discrete skeleton of the immediate reflection/transmission support that the continuum argument of §9 obtains from compact-band Mourre estimates and harmonic comparison.

### Retained prior advances (unchanged)

- Discrete moving-cutoff inward flux (`DiscreteMovingCutoff.lean`).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`) — models the vanishing high-energy tail of (7.2).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`) — discharges a non-vacuous zero-defect special case of (7.29).
- Discrete multi-scale light-cone with geometric error budget.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative O(1+L) or exact transfer)  
remains fully explicit. The new reflection/transmission support shows that a discrete expanding cutoff can absorb both the particle motion and a uniform geometric error while still capturing the post-interaction trajectory, consistent with the finite-speed propagation skeleton of (9.1). The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the general finite-dimensional cumulative expansion and non-bijective zero-defect reindexing (the latter statement as written appears to require additional support hypotheses on the weights).
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Specialize the two `sorry`s in `FiniteDimCumulativeTransfer.lean` to diagonal or rank-one intertwiners (where reindexing is immediate) so that the general majorant can be replaced by an exact identity in those cases.
- Extend the discrete reflection/transmission model to include a discrete mass-gap or spectral-gap obstruction, mirroring the continuum near-resonance analysis.
- Once the build is green, verify the new module and update the dependency map.
- Outline finite-dimensional approximation schemes that could later support a continuum limit for the HS defect.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
