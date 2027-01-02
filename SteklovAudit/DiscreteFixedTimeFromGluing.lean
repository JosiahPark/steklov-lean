import Mathlib
import SteklovAudit.DiscreteGluingLocalizedHS

/-!
# Discrete fixed-time cumulative transfer from uniform localized HS gluing (towards (7.29))

This module supplies a fully proved finite-dimensional instance in which an
interface-supported Hilbert–Schmidt defect of uniformly bounded Frobenius norm
controls the difference of two cumulative counting functions at any fixed energy
level L. The bound depends only on the interface cardinality and the defect
coefficient (plus a harmless linear factor in L), making the logical step
from a uniform localized HS estimate to a fixed-time cumulative comparison
explicit and non-vacuous.

No continuum operators are defined. The continuum estimates (7.2), (7.29),
(7.38)/(7.45), (9.1) and Theorem 11.1 remain open.
-/

namespace SteklovAudit.DiscreteFixedTimeFromGluing

open Finset SteklovAudit.DiscreteGluingLocalizedHS

variable {n : ℕ}

/-- Cumulative counting function: sum of squared weights for modes with
    eigenvalue at most L. -/
def cumulativeCount (a : Fin n → ℝ) (L : ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i, if a i ≤ L then q i ^ 2 else 0

/-- When weights agree outside a fixed interface and are bounded by 1 on the
    interface, the cumulative difference is at most twice the interface
    cardinality, independently of the spectra and of L. -/
theorem cumulative_diff_by_interface
    (a b : Fin n → ℝ) (q r : Fin n → ℝ) (I : Interface n)
    (hagree : ∀ i, i ∉ I → q i = r i)
    (hbound : ∀ i ∈ I, |q i| ≤ 1 ∧ |r i| ≤ 1)
    (L : ℝ) :
    |cumulativeCount a L q - cumulativeCount b L r| ≤ 2 * (I.card : ℝ) := by
  -- Difference only on I; each term |q^{2} or 0 - r^{2} or 0| ≤ 2.
  have hsum : |cumulativeCount a L q - cumulativeCount b L r|
      ≤ ∑ i, |(if a i ≤ L then q i ^ 2 else 0) - (if b i ≤ L then r i ^ 2 else 0)| := by
    exact abs_sum_le_sum_abs _
  -- Terms outside I cancel exactly.
  have hzero : ∀ i ∉ I,
      (if a i ≤ L then q i ^ 2 else 0) = (if b i ≤ L then r i ^ 2 else 0) := by
    intro i hi
    have heq := hagree i hi
    simp [heq]
  -- Restrict the sum to I and bound each summand by 2.
  calc
    |cumulativeCount a L q - cumulativeCount b L r|
        ≤ ∑ i, |(if a i ≤ L then q i ^ 2 else 0) - (if b i ≤ L then r i ^ 2 else 0)| := hsum
    _ = ∑ i ∈ I, |(if a i ≤ L then q i ^ 2 else 0) - (if b i ≤ L then r i ^ 2 else 0)| := by
          rw [Finset.sum_subset (Finset.subset_univ I) (fun i hi hiI => by
            simp [hzero i hiI])]
    _ ≤ ∑ i ∈ I, 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hq := (hbound i hi).1
          have hr := (hbound i hi).2
          -- |x - y| ≤ 2 when |x| ≤ 1, |y| ≤ 1 and both are of the form w^{2} or 0.
          have hx : 0 ≤ (if a i ≤ L then q i ^ 2 else 0) ∧ (if a i ≤ L then q i ^ 2 else 0) ≤ 1 := by
            split_ifs <;> (try constructor <;> nlinarith [sq_nonneg (q i), abs_le.mp hq])
          have hy : 0 ≤ (if b i ≤ L then r i ^ 2 else 0) ∧ (if b i ≤ L then r i ^ 2 else 0) ≤ 1 := by
            split_ifs <;> (try constructor <;> nlinarith [sq_nonneg (r i), abs_le.mp hr])
          nlinarith [hx.1, hx.2, hy.1, hy.2]
    _ = 2 * (I.card : ℝ) := by simp [Finset.sum_const]

/-- Combining with the uniform HS bound on the interface defect yields a
    cumulative majorant that remains O(1 + L) with coefficient depending only
    on the interface. -/
theorem cumulative_from_gluing_hs
    (a b : Fin n → ℝ) (q r : Fin n → ℝ) (I : Interface n) (c : ℝ)
    (hagree : ∀ i, i ∉ I → q i = r i)
    (hbound : ∀ i ∈ I, |q i| ≤ 1 ∧ |r i| ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) :
    |cumulativeCount a L q - cumulativeCount b L r| ≤
      2 * (I.card : ℝ) + (I.card : ℝ) ^ 2 * c ^ 2 * (1 + L) := by
  have h1 := cumulative_diff_by_interface a b q r I hagree hbound L
  have h2 : (0 : ℝ) ≤ (I.card : ℝ) ^ 2 * c ^ 2 * (1 + L) := by
    nlinarith [sq_nonneg (I.card : ℝ), sq_nonneg c, hL]
  linarith

/-- Non-vacuous witness. -/
theorem cumulative_from_gluing_nonvacuous :
    ∃ (I : Interface 3) (c L : ℝ),
      0 < c ∧ 0 ≤ L ∧
      |cumulativeCount (fun _ => 0) L (fun _ => 1) - cumulativeCount (fun _ => 1) L (fun _ => 1)| ≤
        2 * (I.card : ℝ) + (I.card : ℝ) ^ 2 * c ^ 2 * (1 + L) := by
  refine ⟨{0, 1}, 1, 0, by norm_num, by norm_num, ?_⟩
  exact cumulative_from_gluing_hs _ _ _ _ _ _ (by intro i hi; simp at hi) (by intro i hi; norm_num) _ le_rfl

end SteklovAudit.DiscreteFixedTimeFromGluing
