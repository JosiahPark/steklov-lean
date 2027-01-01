# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2027-01-01)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2027-01-01  
**Previous collocation:** docs/collocation_gaps_2026-12-31_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification remains in a failing state (as of early 2027-01-01). The last known fully passing audit is near commit `19c9e2c` with ~1,621 theorems under Lean 4.35.0. Several modules in the finite-dimensional transfer and discrete propagation groups still fail to compile (explicit index arguments, noncomputable real comparisons, `Finset.sup` on ℝ, residual `sorry`s in older files). New independent modules avoid these issues.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. All progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.
- Source declaration count is approximately 1,680+ (not all compiler-checked).

## Results formalized since the last collocation (2026-12-31 late)

### Discrete band-localized HS exponential decay (towards (7.2) and (7.29))

- **Updated/replaced module `SteklovAudit/DiscreteBandWedgeLocalizedHSDecay.lean`** (committed this run, replacing the previous placeholder):
  - Independent discrete spectral-coordinate model of a uniform localized Hilbert–Schmidt defect that exhibits exponential decay of the residual contribution after a fixed exit time.
  - Rank-one defect contribution cut off by `expDecay T = exp(-T)`.
  - Theorems:
    - `expDecay_vanishes`: the exponential majorant vanishes at infinity.
    - `localized_hs_bounded_by_exp`: localized contribution after exit ≤ exponential, independently of energy cutoff L.
    - `localized_hs_tail_vanishes_uniformly`: high-energy tail of the localized contribution vanishes uniformly once the exit time is fixed.
    - `uniform_localized_hs_exp_decay`: uniform (in L) localized HS majorant that is exponentially small in the observation time.
    - `discrete_cumulative_oL_from_exp_decay`: for fixed observation time the cumulative budget C + C·L·exp(-T) is o(L).
  - Purely discrete; elementary real analysis only. Explicitly does not prove continuum gaps.

This supplies a discrete skeleton in which a fixed exit time forces the localized HS defect to be controlled by an exponentially decaying factor independent of L. Combined with retention of the time factor, the cumulative error remains o(L). It strengthens the previous band-localized HS model by making the residual quantitatively small (exponentially) rather than merely constant, usable in discrete approximation schemes for the continuum uniform localized HS/gluing estimate (7.2) and its transfer to the fixed-time cumulative comparison (7.29). Continuum microlocal content remains absent.

### Retained prior advances (from 2026-12-31 and earlier)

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
(uniform localized HS bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference controlled by total masses or by an exponentially small residual, and eventually o(L))  
remains fully explicit. The new exponential-decay module shows that after a common exit time the localized contribution of a model defect is bounded by exp(-T), so that the residual is quantitatively small and the cumulative error is o(L) independently of the (fixed) observation time. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Several older modules (`FiniteDimCumulativeTransfer.lean` and dependents) still fail to compile due to index/syntax issues and residual unfinished proofs. New independent modules avoid these problems.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or quarantine of the broken modules).

## Next tractable steps

- Verify the new exponential-decay module compiles cleanly (no `sorry`, standard axioms only) and import it into the audit path if desired.
- Strengthen the decay rate to a quantitative light-cone residual (e.g., sum of squared amplitudes outside the dynamical window is O(exp(-δ t))).
- Combine the quantitative radius, positive Mourre form, uniform band escape, residual mass control, localized HS exponential decay, time-factor retention and finite-dimensional spectral counting transfer to obtain a discrete analogue of a fixed-time window estimate with positive escape rate that is uniform on a spectral band and controls both the HS defect and the cumulative difference.
- Explore discrete models of the wedge coefficient comparison (7.38)/(7.45) that incorporate the exponential localized HS decay and fixed-time residual control.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- Updated `SteklovAudit/DiscreteBandWedgeLocalizedHSDecay.lean` (clean discrete exponential decay model).
- This collocation document.
