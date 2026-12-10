# Collocation of formalization results for the open gaps of arXiv:2611.02733

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-10  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status (from latest STATUS.md / README)

- 1480/1480 theorems compile with only Lean's standard axioms.
- Main theorem (11.1 / (11.4)) is conditional on six named hypotheses H1–H6. None of H1–H6 is proved for the actual Dirichlet-to-Neumann operator of the tetrahedron (no DtN is defined in Lean).
- Open analytic gaps remain exactly (7.2), (7.29), (7.38)/(7.45) and (9.1). All other algebraic, geometric, Tauberian and finite-dimensional spectral-coordinate reductions are formalized.

## Results already formalized that support the gaps

### Toward (7.2) — uniform localized HS/gluing bound

| Module | Key theorems | What is proved | What remains open |
|--------|--------------|----------------|-------------------|
| `UniformHS71.lean` | A1–A11 checklist | Elementary inequalities, finite-dim matrix estimates, power integrals used in a written proof of Lemma 7.1′ | Lemma 7.1′ itself for any continuum operator |
| `AbstractHSDefect.lean` | `localized_hs_defect_bound` | Finite-dim: Frobenius contraction of a projection + linear growth of full defect ⇒ same linear growth of localized defect (named contraction hypothesis) | Continuum gluing |
| `AbstractHSDefectClosed.lean` | `localized_hs_defect_bound_of_projection` | Discharges the contraction hypothesis for every real symmetric idempotent matrix | Still finite-dimensional toy model |
| `ReviewCandidates.lean` | `projection_frobenius_contracts` | Proves the Frobenius contraction used above | — |

**Blocker for (7.2):** No definition of the tetrahedron DtN operator, the model wedge DtN, the intertwiner J, or the defect K = AJ − JB in Lean. All estimates remain conditional on named growth hypotheses.

### Toward (7.29) — fixed-time cumulative transfer

| Module | Key theorems | What is proved | What remains open |
|--------|--------------|----------------|-------------------|
| `AbstractTransfer.lean` / `AbstractTransferB.lean` | B2–B5: `duhamel_cos_hs`, `split_trace_bound`, `cumulative_transfer_bound`, `little_o_of_vanishing_tail`, `transfer_sharp_law` | Spectral-coordinate Duhamel with time factor, energy splitting by Cauchy–Schwarz, cumulative bound from named tail/mass hypotheses, ordered-limit o(L) | Analytic inputs (Lipschitz of smoothed counting function, vanishing HS tail, localized masses) are named |
| `Cumulative729Support.lean` | `log_plus_vanishing_is_o_L` | C(1 + log L) + C L ε(1/L) = o(L) | — |
| `CumulativeTransferAbstract.lean` | `time_factor_cancellation`, `duhamel_time_controlled`, `vanishing_tail_gives_oL` | Time-factor cancellation and the same o(L) statement with τ(log L) | — |
| `DuhamelSpectral.lean`, `DuhamelWindow.lean`, `FourierOneOverT.lean` | Various | HS Duhamel bound in spectral coordinates, window bound 2 T · defect, 1/t cancellation | Finite spectral data only |

**Blocker for (7.29):** Requires the uniform localized HS bound (7.2) (or an equivalent vanishing high-energy tail of the defect) as an input. The ordered-limit argument is fully formalized once that input is supplied.

### Toward (7.38)/(7.45) — wedge coefficient comparison / model edge law

| Module | Key theorems | What is proved | What remains open |
|--------|--------------|----------------|-------------------|
| `DihedralIntegrable.lean`, `DihedralSanity.lean`, `DihedralBounds.lean`, `DihedralBracket.lean`, `DihedralThird.lean` | Integrability, positivity, bounds, monotonicity, numeric bracket for `dihedralCoeff` | The explicit dihedral invariant of Theorem 1.1 is well-defined, positive, and satisfies the expected inequalities | Computation of the trace-class difference of the massive wedge DtN operators |
| `EdgeFromModel.lean` | `edge_of_model_compare`, `Thm111InputsC4` | Model edge law + o(L) comparison ⇒ H5 edge | Both the model law and the comparison remain named inputs |

**Blocker for (7.38)/(7.45):** Requires a definition of the product-wedge DtN and a proof of its two-term asymptotic for edge-localized test functions (the linear coefficient being the dihedral invariant). No continuum spectral theory for the wedge is present.

### Toward (9.1) — finite-domain propagation theorem

| Module | Key theorems | What is proved | What remains open |
|--------|--------------|----------------|-------------------|
| `Section9PropagationScales.lean`, `Section9ScaleBudget.lean`, `Section9CellBudget.lean` | Exponent positivity, geometric scale budgets, finite phase-cell error budgets | Abstract scale and budget arithmetic used in the propagation argument | Actual semiclassical propagation / Mourre estimates / support theorems for face waves |

**Blocker for (9.1):** Requires pseudodifferential calculus, bicharacteristic flow on the tetrahedron, and upper-locality estimates. None of these are formalized.

**Priority note (2026-12-10):** Gap (9.1) is now emphasized as the key remaining analytic ingredient feeding H5/H6. Proving the finite-domain propagation theorem is the next major target once continuum microlocal tools (pseudodifferential calculus, Mourre estimates, finite-speed propagation) can be introduced.

## New contribution on this run

**File:** `IntegratedHSTransfer.lean` (skeleton only; not yet committed as a compiling module)

Combines the closed finite-dimensional HS localization with the cumulative o(L) step into a single abstract skeleton:

- `localized_from_growth` — localized HS² ≤ C(1+L)² from linear growth of the full defect (no extra contraction hypothesis).
- `cumulative_oL_from_localized_and_tail` / `abstract_72_to_729` — the model cumulative comparison is o(L) once a vanishing high-energy tail is assumed.

This does not close any gap; it makes the logical dependence (7.2) ⇒ (7.29) explicit in one place and reuses the already-proved contraction and o(L) lemmas.

## Summary of blockers

1. **No continuum operators.** The largest obstruction is the absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or wedge) in Lean. All progress is in finite-dimensional spectral coordinates or pure scalar arithmetic.
2. **Named analytic inputs.** Every passage from HS bounds to counting asymptotics still takes Lipschitz constants, vanishing tails, or localized masses as hypotheses.
3. **Microlocal machinery.** Propagation (9.1) and the face non-return estimates that feed H6 require tools (semiclassical pseudodifferential operators, Mourre estimates, finite-speed propagation) that have not been developed in the project.
4. **Trace-class differences.** The dihedral invariant itself is defined and shown integrable, but its identification with a spectral shift of the wedge DtN is not formalized.

## Recommended next tractable steps (independent of full operator construction)

- Continue strengthening the finite-dimensional models (e.g., add an explicit diagonalization or matrix example that saturates the HS bound and the o(L) cancellation).
- Formalize more of the scalar arithmetic that appears in the paper’s proofs of the dihedral integral and the model law (hyperbolic identities, Fourier transforms of the smoothing kernel).
- Produce a machine-checked proof of the elementary inequalities that convert a fixed-time smoothed model law into the sharp two-term law (already largely present via `FixedScaleTauberian` and `SmoothedBridge`).
- **Emphasize and begin formalization toward (9.1):** outline the required microlocal estimates (finite-speed, support control, Mourre) as named hypotheses or abstract lemmas that can later be discharged.

All existing modules correctly document that they do not prove the open gaps or the main theorem.
