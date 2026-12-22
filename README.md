# Steklov tetrahedron: Lean verification

This Lean 4 + Mathlib (v4.35.0) project formalizes the checkable lemmas behind
"Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron".
GitHub Actions rebuilds it and audits its axioms on every push, and every 6 hours as a safety check.

**Theorem count (December 22 UTC, at `cd1745f`): 1,643 `theorem`/`lemma` declarations** in 286 Lean files.
1,589 are in the paper modules (`SteklovAudit.lean` and `SteklovAudit/*.lean`) and 54 are in the
toy foundations models (`SteklovAudit/Foundations/`). This counts statements in the source, using the
same rule as `axiom_audit.py`. The build at this commit is failing, so they are not all compiler-checked;
the last passing build verified 1,621 at `19c9e2c`.

---

### **DEPENDENCY: (9.1) MUST BE PROVED FOR THE MAIN THEOREM**

**The finite-domain propagation theorem (9.1) is the key open analytic gap.**  
It is required to feed H5 (edge) and H6 (face) of Theorem 11.1 / (11.4).  
Proving (9.1) requires continuum microlocal tools (pseudodifferential calculus, bicharacteristic flow, Mourre estimates, finite-speed propagation / upper-locality) that are not yet in the Lean formalization.  
See [docs/collocation_gaps_2026-12-10.md](docs/collocation_gaps_2026-12-10.md) for the full collocation of open gaps (7.2), (7.29), (7.38)/(7.45), (9.1).

---

## Dependency map

**Passing snapshot · December 16 UTC · 1,605/1,605.**

![Colored dependency map from the passing snapshot](https://raw.githubusercontent.com/JosiahPark/steklov-lean/6da7ba435d70c17de7156b1673c3dd018d03f5b4/docs/map/map.svg)

[Current dependency diagram](docs/map/map.svg) · [Current verification report](verification/STATUS.md)

The [interactive map](https://josiahpark.github.io/steklov-lean/docs/map/) lets you click a module to list
its theorems, what each checks and where it sits in the paper. In §§9–10, `GeometricRateNested` gives the exact unused allowance after each cutoff scale. `GeometricMourreNested` places each radius inside the discrete unit-speed cone and expands the commutator expectation for successive projected states, including both mixed terms. The §7 saturation example treats a finite-dimensional Hilbert–Schmidt bound. The continuum estimate (9.1) remains open.

The [rotation example](SteklovAudit/Section9RotationLeakage.lean) shows why positivity on a cutoff alone cannot certify propagation. Starting at (1, 0), the state rotates to (cos t, sin t). The commutator rate 2 cos(2t) first reaches zero at π/4. The [interactive §9 model](https://josiahpark.github.io/steklov-lean/docs/map/?view=latest) shows the return to the same axis at π. The [re-entry estimates](SteklovAudit/Section9Reentry.lean) bound completed returns across a fixed mass gap in terms of an integrated commutator norm. The [one-sided estimate](SteklovAudit/Section9InwardFlux.lean) counts only decreases in exterior mass. The rotation incurs exactly one unit of inward transfer during the first half-turn. For [moving cutoffs](SteklovAudit/Section9MovingCutoff.lean), a conditional estimate bounds inward transfer by the integrated squared error. The signed flux inequality and uniform error estimate for the tetrahedron remain open.

Each box is a Lean module, placed in the section of the paper it formalizes. Its bar splits its theorems
into green (paper step, outright), amber (paper step, from named hypotheses) and grey (supporting). Lines
join modules that use each other. The boxes on the right show the six open inputs H1–H6 of Theorem 11.1. Dashed lines connect them to supporting modules. Unchecked declarations have no colored bar segment.

CI redraws the picture after every verification run (`tools/build_map.py`).
[docs/map/README.md](docs/map/README.md) lists every module with its counts.

## Verification status

On December 16 UTC the build and axiom audit verified **1,605 of 1,605 theorem and lemma declarations** at `cbbcd94` on Lean and Mathlib 4.35.0. [Passing run](https://github.com/JosiahPark/steklov-lean/actions/runs/49723431848) · [Audit record](https://github.com/JosiahPark/steklov-lean/blob/6da7ba435d70c17de7156b1673c3dd018d03f5b4/verification/STATUS.json) · [Module breakdown](docs/map/README.md)

The finite-dimensional transfer model proves that localizing a finite matrix by an orthogonal projection preserves its squared Hilbert–Schmidt upper bound. It also proves a scalar cumulative error is `o(L)` under a vanishing-tail hypothesis. The continuum estimates (7.2) and (7.29) remain open for the tetrahedron operator. [IntegratedHSTransfer.lean](SteklovAudit/IntegratedHSTransfer.lean)

- **Not checked: the main theorem.** Theorem 11.1 is proved in Lean only from six named hypotheses H1–H6
  (`SteklovAudit/MainConditional.lean`). None of them is proved for the tetrahedron's
  Dirichlet-to-Neumann operator, which Lean has no definition of. The open gaps (7.2), (7.29),
  (7.38)/(7.45) and (9.1) are outside what this project proves.

**Collocation (2026-12-10):** see [docs/collocation_gaps_2026-12-10.md](docs/collocation_gaps_2026-12-10.md) for the supporting modules already formalized toward each gap, the blockers, and the logical dependence (7.2) ⇒ (7.29). **Priority:** proving the finite-domain propagation theorem (9.1) is now emphasized as the key remaining analytic step that feeds H5/H6; it requires introducing continuum microlocal tools (pseudodifferential calculus, bicharacteristic flow, Mourre estimates, finite-speed propagation) currently absent from the project.

## Inputs of Theorem 11.1 still to prove (0 of 6 done)

| Input | Paper | Statement | Lean work that reduces it |
|---|---|---|---|
| H1 | §11.2 | Splitting: trace linearity of the squared partition | `PartitionTrace`, `FiniteSpectralTrace` |
| H2 | §11.2 | Area terms add to √3a²/(4π) | `PartitionTrace` |
| H3 | §11.2 | Edge length kept by vertex cutoffs is 6a − O(ε) | `EdgeLength` |
| H4 | §7.8 | Vertex part, (7.49) | `VertexLog` |
| H5 | §7, §9, §11 | Edge part, (11.3) ← (7.29), (7.38)/(7.45), (9.1) | `EdgeFromModel`, `AbstractTransferB`, `UniformHS71`, `SpectralCounting`, `SharpLawTransfer`, `RpowScale`, `H5Compare`, `H5CutoffInterface`, `H5CutoffTerminal`, `H5PinnedSumSmall`, `H5PinnedDataRows` |
| H6 | §7.5, §10 | Face part, Lemma 7.4 with §10.2 | none yet |

Current work targets H5, the edge part: the H5 modules in §11 test which rows of its input table are
needed and which are independent. See [`ROADMAP.md`](ROADMAP.md), sections F and G.

Selected earlier H5 results are listed below.

| Items | Modules | What they add to H5 |
|---|---|---|
| G109–G112 | `H5PinnedDataRows`, `H5PinnedCutoffIsTarget`, `H5PinnedPtsLip`, `H5PinnedPtsLipStrict` | Pinned-row interfaces: data rows, cutoff row equivalent to the target, Lipschitz row weakened to pinned points (strictly weaker) |
| G122 | `H5CutoffTerminal` (+ `H5CutoffTerminalIff`) | The cutoff route needs a third estimate, full-trace smallness `S_L = o(L)`; given the other two it is equivalent to H5's conclusion |
| G123 | `H5CutoffObstruction` | Block example: that third estimate cannot be dropped |
| G124, G126 | `AffineWitnessFromOperator`, `AffineFullTrace`, `AffineParsevalDischarge` | Affine witness fields derived from a symmetric operator with an eigenbasis; full centered trace `O(B/a²)` |
| G125, G127 | `TaylorRemainder`, `TriangleQuadrature` | Second-order Taylor remainder; exact quadratic quadrature on the triangle |
| — | `CumulativeBudgetSplit` | Fixed-window `o(L)` plus uniform tail `C L / M` gives `o(L)` |
| G128 | `H5CutoffSplitTerminal` | Full-trace smallness restated as a fixed-window part plus a uniform tail `C L / M` (equivalent form) |
| G129 | `DuhamelSpectral` | HS Duhamel bound in spectral coordinates: propagated difference at most `\|t\|` times the commutator defect |
| G130 | `FourierOneOverT` | The `1/t` weight of the cumulative Fourier integral cancels the `\|t\|`: window bound `2 T ε` |
| G131, G138 | `HSBasisIndependence` | The HS norm does not depend on the orthonormal basis (finite dimension): `hsSq M = Re tr(MᴴM)`, unchanged by unitaries on either side. G138 rewrote the file and dropped G131's five theorems (`parseval_sq`, `hs_sum_eq_double`, `hs_sum_eq_adjoint`, `hs_sum_basis_indep`, `hs_sum_id`); they are restored unchanged in `HSBasisIndependenceReal` (`f3e06b9`) |
| G132 | `FullTraceSmallSeparate` | Zero-weight family: full-trace smallness holds while `D = L` is not `o(L)`, so trace matching is the only link to `D` |
| G133 | `CumulativeBudgetQuantifiers` | Order-of-limits forms of the (7.29) budget, incl. the window-defect shape `C L / T + K T L ε(1/L)` |
| G134 | `DuhamelWindow` | Chains G129 into G130 for finite spectral data: `hsDiff t ≤ \|t\| · hsDefect`, window bound `2 T · hsDefect` |
| G135 | `WindowDefectFullTrace` | Full-trace smallness from the named window-shaped bound `C L / T + K T L ε(1/L)` |
| G136 | `H5CutoffRatioSufficient` | The cutoff ratio row from a named linear gap and named small energy `Lip · E = o(L²)` |
| G137 | `H5CutoffWeakRows` | Cutoff route on trace matching plus the three weaker inputs; zero family shows they are jointly satisfiable and that trace matching cannot be dropped |
| G139–G142 | see `ROADMAP.md` | HS Duhamel bound for diagonalized matrices; localized form `≤ \|t\| ε(h)`; trace comparison with local mass; affine harmonic functions in 3D (Foundations) |

## Paper proofs from the hourly runs

[`docs/paper-proofs/`](docs/paper-proofs/) records every result the hourly runs proved on paper in their
reports (57 results: statement, full proof, checks, Lean status, caveats), with an index and the findings
that bear on the manuscript. Most of these results are not formalized in Lean; the index says which are.
None is an estimate for the Dirichlet-to-Neumann operator of the tetrahedron.

## Layout

- `SteklovAudit.lean`: 44 of the original modules merged into one file, one commented section each.
- `SteklovAudit/`: the other modules, one file each (`SteklovAudit/<Name>.lean`).
- `SteklovAudit/Foundations/`: the long-term foundations track of `ROADMAP.md`, one file per item
  (`Trace1D`, `TraceHalfLine`, `DiskSteklov`, `HalfPlaneDtN`). The audit and the map scan this
  folder too (recursive since G118).
- `axiom_audit.py`: after `lake build`, runs `#print axioms` on every theorem and fails on `sorry` or on
  non-standard axioms. It writes `verification/STATUS.md` and `verification/STATUS.json`.
- `tools/build_map.py`: draws `docs/map/` from the build. `docs/map/paper_map.json` classifies theorems
  as paper steps.
- `.github/workflows/lean.yml`: builds and audits the project, then commits the status and map whenever
  they change.
- `ROADMAP.md`: the formalization plan and its checklist.

## Running locally

With elan installed and network access to the Mathlib cache:

```
lake exe cache get && lake build && python3 axiom_audit.py
```
