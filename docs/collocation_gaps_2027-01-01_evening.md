# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2027-01-01 evening)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2027-01-01 (evening CST)  
**Previous collocation:** docs/collocation_gaps_2027-01-01_late.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md continues to report FAIL due to residual `sorry`s in older modules (notably `FiniteDimCumulativeTransfer.lean`) and audit infrastructure. Last known green state remains near `19c9e2cfe00b` (~1605–1621 theorems, Lean 4.35.0). Source count continues to grow.
- Main theorem remains conditional on H1–H6. No continuum DtN operators are defined.
- The four analytic gaps remain open at the continuum level. Progress is confined to discrete/finite-dimensional models.

## Results formalized since the previous collocation (docs/collocation_gaps_2027-01-01_late.md)

### Discrete fixed-time cumulative transfer from interface-supported gluing HS bound (towards (7.29) from (7.2))

- **New module `SteklovAudit/DiscreteFixedTimeFromGluing.lean`** (committed this run, fully proved, no `sorry`):
  - Defines `cumulativeCount` on a finite chart.
  - Proves `cumulative_diff_by_interface`: absolute difference of cumulative counting functions is at most twice the interface cardinality when weights agree outside the interface and are bounded by 1 on it (independent of spectra and of L).
  - Proves `cumulative_from_gluing_hs`: combines the interface difference bound with the uniform Frobenius majorant from `DiscreteGluingLocalizedHS` to obtain an explicit O(1 + L) majorant depending only on interface size and defect coefficient.
  - Supplies a non-vacuous Fin 3 witness.

This makes the step from a uniform localized HS/gluing estimate to a fixed-time cumulative comparison fully explicit and proved in a pure combinatorial model. It complements the exponential-residual coefficient comparison of the preceding collocation by focusing on the gluing/interface support aspect of (7.2).

### Supporting context from the immediately preceding run

- Discrete wedge coefficient comparison with exponentially decaying residual after a fixed observation time (`DiscreteWedgeCoeffExpResidual.lean`), yielding an o(L) cumulative budget for the coefficient difference.
- Discrete uniform localized HS gluing (`DiscreteGluingLocalizedHS.lean`).
- Discrete spectral window escape, null-periodic unfolding, positive Mourre forms, light-cone estimates, and dihedral eventual-monotonicity skeletons remain available.

## Logical dependence

The new module proves outright  
(uniform localized HS bound on an interface-supported defect) ⇒ (fixed-time cumulative difference controlled by a constant depending only on the interface).  
Together with the exponential residual control on the wedge coefficient, the discrete skeletons now cover both the gluing defect and the model-coefficient comparison that feed the fixed-time cumulative transfer. Continuum estimates remain open.

## Blockers (unchanged in substance)

1. No continuum operators (DtN, intertwiner J, defect K).
2. Named analytic inputs (Lipschitz, vanishing tails, localized masses) still required in abstract layers.
3. Microlocal machinery for (9.1) absent.
4. Trace-class identification of the dihedral integral absent.
5. Residual `sorry`s in older cumulative-transfer modules prevent a green audit.
6. CI remains in FAIL state.

## Next tractable steps

- Quarantine or correct the remaining `sorry`s so that a green build becomes possible.
- Combine the interface-supported cumulative majorant with an explicit discrete high-energy cutoff to obtain a fully discrete o(L) statement.
- Link the exponential residual of the wedge coefficient with the interface gluing bound in a single discrete model.
- Continue outlining finite-dimensional approximation schemes usable for a later continuum limit.

All modules continue to document that they do not prove the open continuum gaps or the main theorem. The continuum analytic gaps remain the primary obstruction to discharging H5 and H6.

## Deliverables of this run

- `SteklovAudit/DiscreteFixedTimeFromGluing.lean` (new fully proved Lean module).
- This collocation document.
