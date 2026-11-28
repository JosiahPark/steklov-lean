# Collocation review — 2026-11-28

Baseline: upstream verification/STATUS.md, 20:39 UTC, commit 2e6bfab366d6,
1467 verified declarations, 249 audited files, actual operator ledger 0/6.
This is a source review, not a new Lean audit. No Git clone, compiler or Lake
available here. The two Steklov modules supplied separately in the distribution are uncompiled candidates;
run the pinned toolchain before integrating. Do not update the verification count.

## Decisions

- CoordProjFrobenius: coordinate case only; superseded by proposed general
  symmetric-idempotent projection Pythagorean identity for rectangular real
  matrices. UniformHS71 already treats diagonal contractions. The cited
  ProjFrobeniusContraction draft in COLLATION was not attached; report says it
  has unfinished algebra. The new candidate does not depend on that draft.
- Both DAlembert versions: same names with different argument ordering. Merge
  neither unchanged. One asserts x-ct <= x+ct for arbitrary t, impossible for
  negative time. Other misuses reverse triangle inequality and lacks correct
  positive-x absolute-value rewrite. Candidate uses unordered interval and
  integral_congr. It proves support of the formula and initial displacement,
  not PDE verification, Mourre estimates, or the DtN propagation theorem.
- Both CollarGeometric variants: do not add. UniformHS71 already has
  geom_partial_le_two_sub, geom_partial_le_two, collar_geometric_bound and
  collar_geometric_bound_sum. The 12C bound is literally identical.
- AbstractCumulativeFromHS: skip. Cumulative729Support.log_plus_vanishing_is_o_L
  and CumulativeTransferAbstract.vanishing_tail_gives_oL already cover the
  asymptotic mechanism. The candidate's Tendsto/IsLittleO conversions are not
  valid as written. CumulativeBudgetSplit and CumulativeBudgetQuantifiers
  cover ordered limits.
- AbstractCumulativeTransfer versions: reject. Both contain holes; the shorter
  uses a zero placeholder for a purported defect term and no enforced
  intertwining or trace matching. Example: one eigenvalue a=0, one b=2,
  J=K=0, L=1, C=0; counts differ by 1 but RHS is 0. Even K=AJ-JB holds.
  The longer version uses fixed finite index sets, making its asymptotic
  conclusion automatic irrespective of defect. Its highEnergyTail_mono is
  mathematically elementary; not a meaningful new continuum result.
- Constant263: separate entropy repository only; repair the arithmetic
  and monotonicity steps; compare with current upstream before adding.
- EntropyLeanIndependent and EntropyQuotients (3): unfinished and not Steklov
  modules. Do not add to an audited library.
- Reports disagree about right-angle normalization: use upstream c(pi/2)=1/(2*pi)
  for the coefficient with the manuscript normalization; do not add a 1/2
  statement without specifying a different normalization.
- Reports mention KIntegral, NextTractableLemma, WedgeCoefficientComparison,
  ProjFrobeniusContraction and OrderedLimit729 but these source files were
  not among the uploads. KIntegral and WedgeCoefficientComparison are
  explicitly incomplete in the reports; no recommendation to import unseen code.

## Mathematical value of proposed matrix addition

For a symmetric idempotent real matrix P, Q=I-P is symmetric idempotent,
P+Q=I. For any rectangular M, (PM)^T(PM)=M^T PM and similarly for Q.
Adding and taking diagonal sums gives
  ||PM||_F^2 + ||QM||_F^2 = ||M||_F^2.
This discharges the finite-dimensional contraction property in mathematical
form, without assuming orthogonal diagonalization; exact upstream interface
and row/column summation order still require a compatibility check.
The upstream audit already lists `AbstractHSDefectClosed.projFrobeniusContraction_of_projection` and `localized_hs_defect_bound_of_projection`. Therefore contraction itself is not a new closure. The proposed addition is the explicit complementary-projection Pythagorean identity and rectangular formulation; check the current implementation for duplication before promotion. It says nothing about actual harmonic extension or HS membership of a DtN defect.

## Scope of the combined distribution

Entropy candidates are excluded from the Steklov update. The review records why those uploads were not merged; their source is not distributed here. The only Lean candidates are the generalized matrix identity and d'Alembert support. The documentation and numerical model can be committed independently of their compilation status. The current audited baseline is unchanged until CI proves otherwise.

## References checked
- https://github.com/JosiahPark/steklov-lean/blob/main/verification/STATUS.md
- https://github.com/JosiahPark/steklov-lean/blob/main/SteklovAudit/UniformHS71.lean
- https://github.com/JosiahPark/entropy-quotients-lean
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.html
