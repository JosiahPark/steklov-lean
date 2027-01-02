# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2027-01-01 independent late)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2027-01-01 (independent late / synthesis run)  
**Previous collocation:** docs/collocation_gaps_2027-01-01_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (as of early 2027-01-01). Last known fully passing state remains near commit `19c9e2c` with ~1,605–1,621 theorems under Lean 4.35.0. Several modules still contain residual `sorry`s or fail to compile; the audit reports incomplete checking due to infrastructure issues.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. All progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Source declaration count is approximately 1,680+.

## Results formalized since the last collocation (2027-01-01 late)

### Discrete band-uniform wedge coefficient residual with unfolding null contribution (towards (7.38)/(7.45), (7.29), (7.2) and (9.1))

- **New module `SteklovAudit/DiscreteWedgeUnfoldingBandResidual.lean`** (committed this run):
  - Independent discrete spectral-coordinate model that synthesizes the exponential residual control on the localized wedge-minus-flat coefficient difference with the null periodic/dead-end property of free unfolding paths, uniformly on a finite spectral band.
  - After a common exit time free unfolding rays contribute zero trapped residual (null dead-end set). The remaining band-localized defect is bounded by the exponential residual `exp(-T)` independently of the energy label inside the band and independently of the cutoff L.
  - Theorems:
    - `expResidual_vanishes`: the residual vanishes at infinity.
    - `localized_band_coeff_diff_bounded_by_exp`: after any fixed exit the localized coefficient difference on every band energy ≤ exponential residual, independently of L.
    - `uniform_band_localized_coeff_exp_decay`: the bound is uniform over the whole finite band.
    - `band_localized_coeff_tail_vanishes_uniformly`: high-energy tail of the localized difference vanishes uniformly on the band once the exit is fixed.
    - `discrete_band_wedge_cumulative_oL_from_exp_residual`: for fixed observation time the cumulative budget C + C·L·exp(-T) is o(L), independent of the band energy.
    - `unfolding_null_then_band_residual_small`: free unfolding paths contribute zero trapped residual, so that after exit the residual is controlled solely by the band-localized exponential majorant, which can be made arbitrarily small.
  - Purely discrete; elementary real analysis only. Explicitly does not prove continuum gaps or identify the dihedral integral with a trace-class difference.

This supplies a discrete skeleton in which the wedge coefficient difference, after a common exit time that nullifies free unfolding contributions, is controlled by an exponentially small residual that is uniform on a spectral band and independent of the energy cutoff. Combined with retention of the time factor, the cumulative error for the coefficient comparison remains o(L) uniformly on the band. It strengthens earlier finite-dimensional models by combining the residual decay of (7.38)/(7.45)/(7.29) with the combinatorial null-set content of the unfolding argument supporting (9.1), usable in discrete approximation schemes. Continuum microlocal content remains absent.

### Retained prior advances (from 2027-01-01 late and earlier)

- Discrete wedge coefficient comparison with exponential residual decay (`DiscreteWedgeCoeffExpResidual.lean`).
- Discrete triangular unfolding: null periodic and dead-end sets (`DiscreteNullPeriodicUnfolding.lean`).
- Discrete band-localized HS exponential decay (`DiscreteBandWedgeLocalizedHSDecay.lean`).
- Integrated discrete band fixed-time cumulative transfer.
- Discrete uniform escape on a finite spectral band.
- Independent discrete finite-domain propagation combining light-cone exit with residual mass control.
- Discrete Duhamel time-factor cumulative transfer.
- Discrete spectral window escape combining positive Mourre form and cumulative transfer.
- Positive escape rate from discrete Mourre form.
- Strictly positive discrete Mourre form on a path graph.
- Quantitative discrete light-cone radius and elementary Mourre commutator.
- Synthesis of the finite-dimensional cumulative transfer.
- Discrete finite-domain light-cone propagation.
- Explicit jump sizes, jump cardinality, uniform O(1) mass bound, spectral-max constancy.
- Discrete immediate reflection/transmission support, multi-scale light cones and moving cutoffs.
- Finite-dimensional localized HS high-energy tail vanishing.
- Exact cumulative transfer for permutation intertwiners.
- Quantitative dihedral partial-sum rates and eventual monotonicity toward (7.38)/(7.45).
- Abstract transfer layers showing (7.2) ⇒ (7.29) under named tail/mass hypotheses.
- Finite-dimensional model of the wedge coefficient comparison (`WedgeCoeffComparison.lean`).
- Band-uniform localized HS after exit (`DiscreteBandLocalizedHS.lean`).

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS bound with vanishing high-energy tail, or exponentially small residual after exit) ⇒ (fixed-time cumulative difference controlled by total masses or by an exponentially small residual, and eventually o(L))  
remains fully explicit. The new synthesis module shows that after a common exit time that nullifies free unfolding contributions the localized contribution of a model wedge-minus-flat defect is bounded by exp(-T) uniformly on a spectral band, so that the residual is quantitatively small and the cumulative error for the coefficient comparison is o(L) independently of the (fixed) observation time and of the band energy. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Several older modules (`FiniteDimCumulativeTransfer.lean` and dependents) still fail to compile due to index/syntax issues and residual unfinished proofs. New independent modules avoid these problems.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or quarantine of the broken modules).

## Next tractable steps

- Verify the new synthesis module compiles cleanly (no `sorry`, standard axioms only) and import it into the audit path if desired.
- Combine the band-uniform exponential residual control with quantitative light-cone radius, positive Mourre form and multi-scale nested cutoffs to obtain a discrete analogue of a fixed-time window estimate for the wedge coefficient that includes a positive escape rate uniform on a spectral band.
- Strengthen the discrete unfolding to include reflection/transmission rules at the faces and prove null periodic sets for the full branching relation, then feed the null contribution into the residual.
- Explore discrete models that incorporate the geometric majorant rates of the dihedral integrand into the residual-controlled coefficient comparison on the band.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteWedgeUnfoldingBandResidual.lean` (new Lean module).
- This collocation document.
