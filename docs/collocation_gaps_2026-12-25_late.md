# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-25 late / night)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-25 22:00 CST  
**Previous collocation:** docs/collocation_gaps_2026-12-25_evening.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL. Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1605–1621 theorems under Lean 4.35.0. Failures continue to be driven by residual `sorry`s (primarily in `FiniteDimCumulativeTransfer.lean`) and audit-name-resolution after incomplete builds.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. Progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Theorem count: ~1,650+ declarations (new module adds elementary theorems).

## Results formalized since the last collocation (2026-12-25 evening)

### New discrete spectral-gap obstruction model (towards (9.1))

- **New module `SteklovAudit/DiscreteSpectralGapObstruction.lean`**:
  - Definition `resonantJumps` counting controlled large jumps at a fixed period.
  - Definition `resonantPosition` combining nominal unit-speed travel with outward jumps of fixed size Δ.
  - Theorem `discrete_resonance_ejection`: a single resonant jump larger than the cutoff speed margin ejects the particle from the expanding cutoff, even when the nominal speed is strictly slower than the cutoff.
  - Theorem `discrete_resonance_captured_when_gap_small`: when the gap Δ is absorbed by the speed margin, the resonant particle remains inside the moving cutoff for every finite horizon.

These statements are obtained by elementary arithmetic-progression and counting arguments applied to the previously formalized moving-cutoff captures. They contain no `sorry`. They furnish a discrete skeleton of a near-resonance or mass-gap obstruction that can interrupt immediate support, isolating the continuum difficulty of (9.1) to the construction of a genuine positive commutator (Mourre) rate that rules out such large jumps.

### Retained prior advances (unchanged)

- Discrete immediate reflection/transmission support (`DiscreteReflectionSupport.lean`).
- Discrete moving-cutoff inward flux (`DiscreteMovingCutoff.lean`).
- Finite-dimensional localized HS high-energy tail vanishing exactly beyond the spectral radius (`FiniteDimLocalizedHSTail.lean`) — models the vanishing high-energy tail of (7.2).
- Exact cumulative transfer for permutation intertwiners (`PermutationExactTransfer.lean`) — discharges a non-vacuous zero-defect special case of (7.29).
- Discrete multi-scale light-cone with geometric error budget.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).

## Logical dependence

In every finite-dimensional or discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative O(1+L) or exact transfer)  
remains fully explicit. The new spectral-gap obstruction shows that a discrete expanding cutoff can fail to capture a trajectory once occasional large jumps exceed the speed margin, consistent with the continuum near-resonance analysis of §9. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Remaining `sorry`s in the general finite-dimensional cumulative expansion and non-bijective zero-defect reindexing (the latter statement as written appears to require additional support hypotheses on the weights). The proposed general bound in `finite_dim_cumulative_transfer` admits a counterexample when J = K = 0 but the counting functions differ.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild.

## Next tractable steps

- Specialize or correct the two `sorry`s in `FiniteDimCumulativeTransfer.lean` to diagonal or rank-one intertwiners (where reindexing is immediate) so that the general majorant can be replaced by an exact identity in those cases, or add an explicit support hypothesis that restores the bound.
- Extend the discrete spectral-gap model to a multi-scale version that incorporates the geometric error budget.
- Once the build is green, verify the new module and update the dependency map.
- Outline finite-dimensional approximation schemes that could later support a continuum limit for the HS defect.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.
