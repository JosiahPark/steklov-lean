# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2027-01-01)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2027-01-01  
**Previous collocation:** docs/collocation_gaps_2026-12-21.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL as of 2027-01-02 02:34 UTC (commit `f267e375cfa6`). Last passing commit was `19c9e2cfe00b` with approximately 1600–1621 theorems compiling under Lean 4.35.0. Current library declaration count is reported as 1773, but 0 of them are compiling in the latest audit (infrastructure issue: names not found by Lean). Two `sorry`s remain in `FiniteDimCumulativeTransfer.lean`.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.
- Recent commits (since Dec 21) include discrete triangular unfolding (`DiscreteNullPeriodicUnfolding.lean`) providing null periodic and dead-end sets, updates to the dependency map, and status records.

## Results formalized since the previous collocation (and in this run)

### Toward (7.2) — discrete uniform localized HS gluing estimate

- **New module `SteklovAudit/DiscreteGluingLocalizedHS.lean`** (produced this run):
  - `interfaceDefect`: defect matrix supported only on pairs of indices both belonging to a fixed interface subset.
  - `interface_defect_hs_uniform`: squared Frobenius norm ≤ (|I|² · c²), independent of any energy cutoff.
  - `interface_defect_hs_unit_coeff`: specialization for coefficient 1.
  - `gluing_hs_independent_of_energy`: the same bound remains valid after multiplication by a linear (1 + L) factor (discrete model of uniformity).
  - `gluing_hs_nonvacuous`: concrete witness on Fin 3 with a two-point interface.
- Pure finite-dimensional combinatorial model. Does not introduce continuum operators.

### Supporting context from intervening modules (unchanged in substance)

- Discrete null periodic and dead-end configurations via triangular unfolding (`DiscreteNullPeriodicUnfolding`).
- Numerous discrete light-cone, Mourre, band-escape, and cumulative transfer skeletons continuing the finite-dimensional approach to (7.29) and (9.1).
- Dihedral partial-sum geometric rates from the previous collocation remain available.

## Blockers (unchanged in substance)

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner J, or the defect operator K = AJ − JB.
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses.
3. **Microlocal machinery.** Continuum content of (9.1) (compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus) is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Current CI status.** The audit is in a FAIL state; the next successful build will confirm whether new discrete modules compile cleanly and advance the declaration count. Two `sorry`s persist in one cumulative-transfer file.

## Recommended next tractable steps

- Repair the two `sorry`s in `FiniteDimCumulativeTransfer.lean` and restore a green CI build.
- Strengthen the discrete gluing model to a multi-chart or collar-width dependent localization that still yields a uniform HS bound.
- Combine the interface-supported defect with the existing vanishing-tail cumulative lemmas to obtain an explicit discrete (7.2) ⇒ (7.29) instance under gluing.
- Outline a finite-dimensional approximation scheme for later continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.
