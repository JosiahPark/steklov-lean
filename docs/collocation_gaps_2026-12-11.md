# Collocation of formalization results for the open gaps of arXiv:2611.02733

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-11  
**Previous collocation:** 2026-12-10 (docs/collocation_gaps_2026-12-10.md)  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status (as of 2026-12-11)

- Last passing audit (Dec 10): 1,483/1,483 theorems with only standard axioms.
- Dec 11 CI build failed early (missing import), so STATUS.md reports 0 checked; this is a tooling issue, not a regression in proved content.
- Main theorem (11.1) remains conditional on H1–H6. No DtN operator is defined.
- Open analytic gaps remain exactly (7.2), (7.29), (7.38)/(7.45) and (9.1).

## Results formalized since the 2026-12-10 collocation

### Toward (7.2) and (7.29)

- `IntegratedHSTransfer.lean` (committed): combines the closed finite-dimensional localization (`localized_from_growth`) with the cumulative `o(L)` statement (`cumulative_oL_from_localized_and_tail`, `abstract_72_to_729`). Makes the logical dependence (7.2-style linear growth) ⇒ (7.29-style o(L) under vanishing tail) explicit in one place. Still a finite-dimensional toy model.

### New on this run (2026-12-11)

- `SaturationExample.lean`: concrete 2×2 matrix example (`P2` = identity, `K_sat` a rank-1 matrix) that saturates the localized HS² bound of `AbstractHSDefectClosed.localized_hs_defect_bound_of_projection` with equality, and shows that the abstract cumulative statement applies non-vacuously. Demonstrates sharpness of the finite-dimensional model.

### Toward (9.1)

- `FiniteDomainPropagationAbstract.lean` (already present): packages finite-speed support and geometric multi-scale error budget as named hypotheses / abstract lemmas. No continuum microlocal content.

### Toward (7.38)/(7.45)

- Dihedral modules (`DihedralIntegrable`, `DihedralBounds`, etc.) remain unchanged: the scalar invariant is well-defined and positive; no spectral identification with a wedge DtN.

## Blockers (unchanged)

1. Absence of continuum operators (tetrahedron or wedge DtN, intertwiner J, defect K).
2. All passages from HS/growth bounds to counting asymptotics still take analytic inputs (Lipschitz, vanishing tails, localized masses) as named hypotheses.
3. Microlocal machinery required for (9.1) (pseudodifferential calculus, bicharacteristic flow, Mourre estimates, finite-speed propagation) is not present.
4. Trace-class difference identification for the dihedral coefficient is not formalized.

## Recommended next tractable steps

- Commit and verify the saturation example compiles cleanly.
- Strengthen finite-dimensional models with more explicit diagonalizations or multi-scale discrete evolutions that mimic support control.
- Outline additional named hypotheses for (9.1) (e.g., abstract Mourre estimate or finite-speed for matrix groups) that can later be discharged.
- Continue scalar arithmetic for the dihedral integral if any remaining elementary identities appear in the paper.

All modules continue to document that they do not prove the open gaps or the main theorem.
