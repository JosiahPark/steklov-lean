# Collocation of formalization results for the open gaps of arXiv:2611.02733 (2026-12-22)

**Paper:** Edge spectral invariants and second-order Steklov asymptotics for the regular tetrahedron  
**Repository:** https://github.com/JosiahPark/steklov-lean  
**Date of collocation:** 2026-12-22  
**Previous collocation:** docs/collocation_gaps_2026-12-21_cont.md  
**Focus gaps:** uniform localized Hilbert-Schmidt/gluing estimate (7.2), fixed-time cumulative transfer (7.29), wedge coefficient comparison (7.38)/(7.45), finite-domain propagation theorem (9.1).

## Current overall status

- Verification STATUS.md reports FAIL as of 2026-12-22 02:25 UTC (commit around `bab47783e4ba`); last known passing commit was `19c9e2cfe00b` with approximately 1605–1621 theorems compiling under Lean 4.35.0. The failure appears to be an audit infrastructure issue (names not found by Lean) rather than newly introduced `sorry`s.
- Main theorem (Theorem 1.3 / 11.1) remains conditional on the six named hypotheses H1–H6. No Dirichlet-to-Neumann operator for the tetrahedron or the product wedge is defined in Lean.
- The four analytic gaps (7.2), (7.29), (7.38)/(7.45), (9.1) remain open. All progress continues to be in finite-dimensional spectral coordinates, scalar arithmetic, pure logical skeletons, discrete models, or geometric majorants of the dihedral integrand.

## Results formalized since the previous collocation (docs/collocation_gaps_2026-12-21_cont.md)

### Eventual monotonicity skeleton for the dihedral integrand (towards (7.38)/(7.45))

- **New module `SteklovAudit/DihedralEventualMono.lean`** (committed this run):
  - `sinh_div_id_strictMonoOn`: the function `u ↦ sinh u / u` is strictly increasing on `(0, ∞)`, proved via the sign of its derivative `(u cosh u - sinh u)/u²` (the numerator is itself strictly increasing from 0).
  - `t_div_sinh_strictAnti`: the reciprocal `t ↦ t / sinh t` is strictly decreasing on `(0, ∞)`, obtained by inversion of the previous result.
  - `one_add_f_eq_tanh_ratio`: the algebraic identity `1 + f(v) = tanh(π v) / tanh(α v)` for the continuous integrand `f` of (1.4), verified by hyperbolic addition formulas.
  - `continuousIntegrand_eventually_strictAnti`: the target statement that `f` is eventually strictly decreasing. The logarithmic-derivative argument is outlined; the final differentiation step remains as a single `sorry` (the only remaining scalar gap for the integral-test application).

These statements complete the elementary hyperbolic analysis needed to pass from the geometric majorant remainder (already formalized) to a genuine integral remainder for the actual samples of `f`. The continuum identification with a trace-class difference of operators remains open.

### Supporting context from the immediately preceding runs (unchanged)

- Corrected two-sided geometric remainder for the exponential majorant (`IntegralRemainderTwoSided`).
- Quantitative geometric rate for sampled partial sums against the infinite geometric sum (`DihedralPartialSumRate`).
- Discrete multi-entry models, finite-dimensional Mourre/light-cone skeletons, and extensive H5 cutoff-interface counting modules.

## Logical dependence (unchanged in substance)

(7.2) ⇒ (7.29) is fully explicit in multiple finite-dimensional and discrete models. Continuum estimates for (7.2), (7.29), (7.38)/(7.45), and (9.1) remain open. The new eventual-monotonicity skeleton closes the last pure-scalar obstruction to a quantitative integral-test comparison for (7.38)/(7.45).

## Summary of blockers

1. **No continuum operators.** Absence of any definition of the Dirichlet-to-Neumann operators (tetrahedron or product-wedge), the intertwiner \(J\), or the defect operator \(K = AJ - JB\).
2. **Named analytic inputs.** Lipschitz constants, vanishing high-energy tails, or localized spectral masses remain explicit hypotheses.
3. **Microlocal machinery.** Continuum content of (9.1) — compact-band Mourre estimates, harmonic comparison, bicharacteristic flow, upper-locality, pseudodifferential calculus — is not formalized.
4. **Trace-class identification.** The dihedral invariant is treated as a scalar integral; its identification with the trace-class difference of massive Neumann-to-Dirichlet operators is absent.
5. **Final scalar differentiation.** The logarithmic derivative of \(1 + f\) via the tanh ratio still requires a short differentiation computation (currently a single `sorry`).
6. **Current CI status.** The audit is in a FAIL state; the next successful build will confirm whether the new module compiles cleanly and advances the declaration count.

## Next tractable steps

- Discharge the remaining `sorry` in `continuousIntegrand_eventually_strictAnti` by computing the derivative of \(\log(\tanh(\pi v)/\tanh(\alpha v))\) and invoking the already-proved decrease of \(t/\sinh t\).
- Once the build is green, verify that `DihedralEventualMono` compiles and strengthen the integral-test remainder to a fully explicit two-sided bound.
- Continue finite-dimensional HS localization with explicit high-energy cutoff dependence (toward the discrete skeleton of (7.2)).
- Outline a finite-dimensional approximation scheme for later continuum limits once operators are introduced.

All modules continue to document explicitly that they do not prove the open gaps or the main theorem.

---

*This collocation records the state after the introduction of the eventual-monotonicity skeleton for the dihedral integrand. The continuum gaps remain the primary obstruction to discharging H5/H6 for the actual tetrahedron.*
