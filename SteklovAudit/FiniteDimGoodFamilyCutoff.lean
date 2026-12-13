import Mathlib
import SteklovAudit.AbstractMourreFinite
import SteklovAudit.AbstractHSDefect
import SteklovAudit.ConcreteMourreExample

/-!
# Finite-dimensional good-family cutoff under positive commutator

The cutoff contracts the defect in Frobenius norm. The rate hypothesis
is imposed only on projected states. These are separate estimates and
do not imply a continuum trace remainder.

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
  hmourre : ∀ ψ : n → ℝ, expectation (H * A - A * H) (fun i => ∑ j, P i j * ψ j) ≥
    θ * normSq (fun i => ∑ j, P i j * ψ j)

/-- Contraction alone propagates the squared HS bound. -/
theorem good_cutoff_preserves_hs_bound
    (H A K : Matrix n n ℝ) (θ C L : ℝ)
    (gc : GoodCutoff H A K θ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (gc.P * K) i j ^ 2 ≤ C * (1 + L) ^ 2 := by
  exact localized_hs_defect_bound K gc.P C L gc.hP_idem gc.hP_sym gc.hcontract h_growth

/-- A separate conditional implication for a global rate. -/
theorem mourre_rate_independent_of_cutoff
    (H A : Matrix n n ℝ) (θ : ℝ)
    (hmourre : HasPositiveCommutator H A θ)
    (ψ : n → ℝ) (hunit : normSq ψ = 1) :
    expectation (H * A - A * H) ψ ≥ θ :=
  mourre_implies_positive_derivative H A θ ψ hunit hmourre

open SteklovAudit.ConcreteMourreExample

/-- The projection drops exactly the second row of any defect. -/
theorem first_axis_contracts (K : Matrix (Fin 2) (Fin 2) ℝ) :
    ProjFrobeniusContraction firstAxis K := by
  simp only [ProjFrobeniusContraction, Matrix.mul_apply, Fin.sum_univ_two]
  simp [firstAxis]
  <;> nlinarith [sq_nonneg (K 1 0), sq_nonneg (K 1 1)]

def concrete_good_cutoff (K : Matrix (Fin 2) (Fin 2) ℝ) :
    GoodCutoff Apos generator K 2 where
  P := firstAxis
  hP_sym := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  hP_idem := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [firstAxis]
  hcontract := first_axis_contracts K
  hmourre := fun ψ => (first_axis_rate ψ).ge

theorem concrete_cutoff_preserves_bound
    (K : Matrix (Fin 2) (Fin 2) ℝ) (C L : ℝ)
    (h_growth : ∑ i, ∑ j, K i j ^ 2 ≤ C * (1 + L) ^ 2) :
    ∑ i, ∑ j, (firstAxis * K) i j ^ 2 ≤ C * (1 + L) ^ 2 :=
  good_cutoff_preserves_hs_bound Apos generator K 2 C L (concrete_good_cutoff K) h_growth

/-- The projected unit sphere is nonempty and the rate is attained. -/
theorem first_axis_witness :
    ∃ ψ : Fin 2 → ℝ, normSq ψ = 1 ∧ (∀ i, ∑ j, firstAxis i j * ψ j = ψ i) ∧
      expectation (Apos * generator - generator * Apos) ψ = 2 := by
  refine ⟨![1, 0], ?_, ?_, ?_⟩
  · norm_num [normSq, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> simp [firstAxis, Fin.sum_univ_two]
  · rw [signed_form]
    norm_num

end SteklovAudit.FiniteDimGoodFamilyCutoff
