import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.AbstractHSDefect
import SteklovAudit.ConcreteMourreExample

/-!
# Finite-dimensional good-family cutoff under positive commutator

Toy model of the O(1) local trace error for a smooth functional calculus
cutoff (related to Lemma 7.2) and the abstract remainder control used in
good-family face propagation (towards Theorem 9.1).

A spectral projection of the conjugate observable that is "good" (contracts
the Frobenius norm of the defect) localizes the defect so that the
Hilbert–Schmidt growth bound is preserved, yielding an abstract O(1)
remainder under the positive-commutator hypothesis.

This is a pure finite-dimensional spectral-coordinate construction.
It does NOT prove any continuum estimate, pseudodifferential calculus,
bicharacteristic flow, Lemma 7.2, Theorem 9.1, or the open gaps
(7.2), (7.29), (7.38)/(7.45).

What this file does NOT prove:
* the uniform localized Hilbert–Schmidt/gluing estimate (7.2);
* the fixed-time cumulative transfer (7.29);
* the wedge coefficient comparison (7.38)/(7.45);
* the finite-domain propagation theorem (9.1);
* any of H1–H6 or Theorem 11.1.
-/

namespace SteklovAudit.FiniteDimGoodFamilyCutoff

open SteklovAudit.AbstractMourreFinite
open SteklovAudit.AbstractHSDefect

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A good-family cutoff is a symmetric idempotent projection that contracts
    the Frobenius norm of the defect, paired with a positive-commutator
    hypothesis on the pair (H, A). -/
structure GoodCutoff (H A K : Matrix n n ℝ) (θ : ℝ) where
  P : Matrix n n ℝ
  hP_sym : P.transpose = P
  hP_idem : P * P = P
  hcontract : ProjFrobeniusContraction P K
  hmourre : HasPositiveCommutator H A θ

/-- Under a positive commutator and a good cutoff, the localized defect
    still satisfies the linear growth bound of the full defect.
    This is the finite-dimensional content of the O(1) local error. -/
theorem good_cutoff_preserves_hs_bound
    (H A K : Matrix n n ℝ) (θ C L : ℝ)
    (gc : GoodCutoff H A K θ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (gc.P * K) i j ^ 2 ≤ C * (1 + L) ^ 2 := by
  exact localized_hs_defect_bound K gc.P C L gc.hP_idem gc.hP_sym gc.hcontract h_growth

/-- The positive rate on the unit sphere is at least θ, which is independent
    of any high-energy cutoff. Combined with the localized HS bound this
    supplies the abstract engine for an O(1) remainder. -/
theorem mourre_rate_independent_of_cutoff
    (H A : Matrix n n ℝ) (θ : ℝ)
    (hmourre : HasPositiveCommutator H A θ)
    (ψ : n → ℝ) (hunit : normSq ψ = 1) :
    expectation (H * A - A * H) ψ ≥ θ :=
  mourre_implies_positive_derivative H A θ ψ hunit hmourre

/-- Concrete instantiation on Fin 2 using the positive example.
    The identity projection contracts every defect (equality). -/
def concrete_good_cutoff : GoodCutoff
    SteklovAudit.ConcreteMourreExample.Hpos
    SteklovAudit.ConcreteMourreExample.Apos
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 / 2) :=
  { P := 1
    hP_sym := by simp [Matrix.one_transpose]
    hP_idem := by simp
    hcontract := by
      simp [ProjFrobeniusContraction, Matrix.one_mul]
    hmourre := SteklovAudit.ConcreteMourreExample.concrete_mourre_positive }

/-- The concrete good cutoff preserves the HS bound of any defect that satisfies linear growth. -/
theorem concrete_cutoff_preserves_bound
    (K : Matrix (Fin 2) (Fin 2) ℝ) (C L : ℝ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (concrete_good_cutoff.P * K) i j ^ 2 ≤ C * (1 + L) ^ 2 := by
  exact good_cutoff_preserves_hs_bound _ _ _ _ _ _ concrete_good_cutoff h_growth

/-- On the unit sphere the concrete rate is at least 1/2, independent of cutoff. -/
theorem concrete_rate_o1 (ψ : Fin 2 → ℝ) (hunit : normSq ψ = 1) :
    expectation (SteklovAudit.ConcreteMourreExample.Hpos *
                 SteklovAudit.ConcreteMourreExample.Apos -
                 SteklovAudit.ConcreteMourreExample.Apos *
                 SteklovAudit.ConcreteMourreExample.Hpos) ψ ≥ 1 / 2 := by
  exact SteklovAudit.ConcreteMourreExample.concrete_linear_growth ψ hunit

end SteklovAudit.FiniteDimGoodFamilyCutoff
