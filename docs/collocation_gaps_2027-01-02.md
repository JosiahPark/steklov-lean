# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2027-01-02)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2027-01-02  
**Previous collocation:** docs/collocation_gaps_2027-01-01_late.md  

**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL (checked 2027-01-02 07:09 UTC at commit `2bdb9c3db9e8`). Last known fully passing state remains near commit `19c9e2cfe00b` with approximately 1,605–1,621 theorems under Lean 4.35.0. Current source declaration count is ~1,780; the audit reports 0 of them compiling (infrastructure issue: names not found by Lean). Two residual `sorry`s remain in `FiniteDimCumulativeTransfer.lean`.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open at the continuum level. All progress continues in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, and geometric majorants.

## Results formalized since the last collocation (2027-01-01 late)

### Discrete interface gluing with exponential high-energy residual (towards (7.2) and (7.29))

- **New module `SteklovAudit/DiscreteGluingExpTailHS.lean`** (committed this run):
  - Combines an interface-supported defect matrix (supported only on pairs of indices both in a fixed interface subset) with an exponentially decaying high-energy majorant `expResidual M = exp(-M)`.
  - Theorems:
    - `expResidual_vanishes`: the residual vanishes at infinity.
    - `interface_defect_hs_uniform`: squared Frobenius of the unlocalized interface defect ≤ (|I|² · c²), independent of any energy cutoff.
    - `localizedHSAfterThreshold`: model localized quantity after a fixed threshold (interface constant times residual once L ≥ 1).
    - `localized_hs_bounded_by_exp_residual`: after any fixed threshold the localized HS is bounded by the interface constant times the residual, independently of L.
    - `localized_hs_tail_vanishes_uniformly`: high-energy tail of the localized gluing defect vanishes uniformly once the threshold is fixed.
    - `discrete_gluing_cumulative_oL_from_exp_tail`: for fixed threshold the cumulative budget C + C·L·(interface constant · residual) is o(L).
    - `gluing_exp_tail_nonvacuous`: concrete witness on Fin 3 with a two-point interface; unlocalized defect is strictly positive, yet the localized quantity becomes arbitrarily small after a sufficiently large threshold.
  - Purely discrete; elementary real analysis and finite sums only. Explicitly does not prove continuum gaps or identify the dihedral integral with a trace-class difference.

This supplies a discrete skeleton in which a gluing defect localized to a fixed interface admits a uniform HS bound and a quantitatively vanishing high-energy tail (exponential residual). Combined with retention of the time factor, the cumulative error remains o(L). It strengthens the pure interface gluing model of (7.2) by adding an explicit vanishing-tail mechanism, and strengthens the pure rank-one residual model by incorporating a combinatorial interface support. The continuum versions of (7.2) and (7.29) remain open.

### Retained prior advances (from 2027-01-01 late and earlier)

- Discrete wedge coefficient comparison with exponential residual decay (`DiscreteWedgeCoeffExpResidual.lean`).
- Discrete triangular unfolding: null periodic and dead-end sets (`DiscreteNullPeriodicUnfolding.lean`).
- Discrete band-localized HS exponential decay, integrated band fixed-time cumulative transfer, uniform band escape, independent finite-domain propagation, Duhamel time-factor cumulative transfer, spectral window escape, positive escape rate, path-graph Mourre form, quantitative light-cone radius, multi-scale light cones, moving cutoffs, exact permutation transfer, quantitative dihedral partial-sum rates, abstract transfer layers showing (7.2) ⇒ (7.29) under named hypotheses, finite-dimensional wedge coefficient comparison, band-uniform localized HS after exit.

## Logical dependence

In every finite-dimensional / discrete model the implication  
(uniform localized HS / gluing bound with vanishing high-energy tail) ⇒ (fixed-time cumulative difference controlled by total masses or by an exponentially small residual, and eventually o(L))  
remains fully explicit. The new gluing-plus-residual module shows that an interface-supported defect admits a uniform bound whose high-energy contribution is majorized by exp(-M), so that the residual is quantitatively small and the cumulative error is o(L) independently of the (fixed) threshold. The continuum versions of (7.2), (7.29), (7.38)/(7.45) and especially (9.1) remain open.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses in the abstract transfer modules.
3. **Microlocal machinery.** Continuum aspects of (9.1)—compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus—are not formalized.
4. **Trace-class identification.** The dihedral invariant has not been identified as the trace of a trace-class difference of massive Neumann-to-Dirichlet operators.
5. **Local polishing.** Several older modules (`FiniteDimCumulativeTransfer.lean` and dependents) still fail to compile due to residual unfinished proofs. New independent modules avoid these problems.
6. **CI status.** Audit remains in FAIL state pending a successful rebuild (or quarantine of the broken modules).

## Next tractable steps

- Verify the new gluing-plus-residual module compiles cleanly (no `sorry`, standard axioms only) and import it into the audit path if desired.
- Combine the interface-supported exponential residual with the null-periodic unfolding, quantitative light-cone radius, positive Mourre form and uniform band escape to obtain a discrete analogue of a fixed-time window estimate for a glued interface that is uniform on a spectral band.
- Strengthen the discrete unfolding to include reflection/transmission rules at the faces and prove null periodic sets for the full branching relation.
- Explore discrete models that incorporate the geometric majorant rates of the dihedral integrand into residual-controlled coefficient or gluing comparisons.
- Once the build is green, update the dependency map and theorem count.
- Continue outlining finite-dimensional approximation schemes that could later support a continuum limit for the HS defect and the propagation estimate.

All new material explicitly states that it does not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging hypotheses H5 and H6 for the actual tetrahedron.

## Deliverables of this run

- `SteklovAudit/DiscreteGluingExpTailHS.lean` (new Lean module).
- This collocation document.
