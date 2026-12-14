import Mathlib
import SteklovAudit.ConcreteMourreExample

/-!
# Finite-time leakage for the two-coordinate model in §9

The skew generator rotates the first axis out of the cutoff. The observable is
the expectation of the swap matrix. Its derivative is the signed commutator
form, including the contribution of the discarded coordinate. Time is real.
The final estimate permits an integrable error in a one-sided rate inequality.
No identification with a tetrahedron or wedge evolution is assumed or proved.
-/

namespace SteklovAudit.Section9RotationLeakage

open SteklovAudit.AbstractMourreFinite SteklovAudit.ConcreteMourreExample
open Real MeasureTheory

def rate (v : Fin 2 → ℝ) : ℝ :=
  expectation (Apos * generator - generator * Apos) v

/-- Off-axis mass carries a penalty of four per unit of squared norm. -/
theorem rate_identity (v : Fin 2 → ℝ) :
    rate v = 2 * normSq v - 4 * (v 1) ^ 2 := by
  rw [rate, signed_form, normSq, Fin.sum_univ_two]
  ring

theorem positive_iff (v : Fin 2 → ℝ) :
    0 < rate v ↔ 2 * (v 1) ^ 2 < normSq v := by
  rw [rate_identity]
  constructor <;> intro h <;> linarith

noncomputable def orbit (t : ℝ) : Fin 2 → ℝ := ![cos t, sin t]

theorem orbit_unit (t : ℝ) : normSq (orbit t) = 1 := by
  simp [normSq, orbit, Fin.sum_univ_two, add_comm]

/-- The path solves the evolution equation for the skew generator. -/
theorem orbit_evolves (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s => orbit s i) (∑ j, generator i j * orbit t j) t := by
  fin_cases i
  · simpa [orbit, generator, Fin.sum_univ_two] using Real.hasDerivAt_cos t
  · simpa [orbit, generator, Fin.sum_univ_two] using Real.hasDerivAt_sin t

theorem orbit_rate (t : ℝ) : rate (orbit t) = 2 * cos (2 * t) := by
  rw [rate_identity, orbit_unit, cos_two_mul]
  simp [orbit]
  nlinarith [sin_sq_add_cos_sq t]

/-- Sharp time of first loss of strict positivity for the first-axis initial state. -/
theorem first_zero :
    (∀ t : ℝ, 0 ≤ t → t < π / 4 → 0 < rate (orbit t)) ∧
    rate (orbit (π / 4)) = 0 ∧
    (∀ t : ℝ, π / 4 < t → t ≤ π / 2 → rate (orbit t) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hu
    rw [orbit_rate]
    exact mul_pos (by norm_num) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩)
  · rw [orbit_rate, show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two, mul_zero]
  · intro t ht hu
    rw [orbit_rate]
    exact mul_neg_of_pos_of_neg (by norm_num)
      (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos]))

theorem observable_eq (t : ℝ) : expectation Apos (orbit t) = sin (2 * t) := by
  simp [expectation, Apos, orbit, Fin.sum_univ_two, sin_two_mul]
  ring

theorem observable_derivative (t : ℝ) :
    HasDerivAt (fun s => expectation Apos (orbit s)) (rate (orbit t)) t := by
  simp only [observable_eq, orbit_rate]
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sin

theorem integrated_rate (a b : ℝ) :
    (∫ t in a..b, rate (orbit t)) = sin (2 * b) - sin (2 * a) := by
  rw [← observable_eq b, ← observable_eq a]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => observable_derivative t)
  simp only [orbit_rate]
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id'))).intervalIntegrable _ _

/-- Exact integrated mass outside the cutoff, on any oriented interval. -/
theorem integrated_leakage (a b : ℝ) :
    (∫ t in a..b, (orbit t 1) ^ 2) =
      (b - a) / 2 - (sin (2 * b) - sin (2 * a)) / 4 := by
  let F : ℝ → ℝ := fun t => t / 2 - expectation Apos (orbit t) / 4
  have hd (t : ℝ) : HasDerivAt F ((orbit t 1) ^ 2) t := by
    have h := ((hasDerivAt_id' t).div_const 2).sub ((observable_derivative t).div_const 4)
    rw [rate_identity, orbit_unit] at h
    convert h using 1
    ring
  have hi : IntervalIntegrable (fun t => (orbit t 1) ^ 2) volume a b := by
    change IntervalIntegrable (fun t => sin t ^ 2) volume a b
    exact (show Continuous (fun t : ℝ => sin t ^ 2) from Real.continuous_sin.pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  simp only [F, observable_eq]
  ring

/-- A persistent rate with an integrable error forces leakage if observable
growth is capped. The assumptions concern only the interval under study. -/
theorem leakage_from_growth_cap (a b c B : ℝ) (hab : a ≤ b)
    (F d mass err : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt F (d t) t)
    (hi : IntervalIntegrable d volume a b)
    (hm : IntervalIntegrable mass volume a b)
    (he : IntervalIntegrable err volume a b)
    (hl : ∀ t ∈ Set.Icc a b, c - 4 * mass t - err t ≤ d t)
    (hB : F b - F a ≤ B) :
    (c * (b - a) - B - (∫ t in a..b, err t)) / 4 ≤ ∫ t in a..b, mass t := by
  have hx := intervalIntegral.integral_mono_on hab
    (((intervalIntegrable_const (c := c)).sub (hm.const_mul 4)).sub he) hi hl
  rw [intervalIntegral.integral_sub ((intervalIntegrable_const (c := c)).sub (hm.const_mul 4)) he,
    intervalIntegral.integral_sub intervalIntegrable_const (hm.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by rwa [Set.uIcc_of_le hab] at ht)) hi] at hx
  linarith

/-- A finite residence bound. If leakage stayed below m throughout a longer
interval, the observable would exceed its growth budget. -/
theorem must_leave (a b c B m : ℝ) (hab : a ≤ b)
    (F d mass err : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt F (d t) t)
    (hi : IntervalIntegrable d volume a b)
    (hm : IntervalIntegrable mass volume a b)
    (he : IntervalIntegrable err volume a b)
    (hl : ∀ t ∈ Set.Icc a b, c - 4 * mass t - err t ≤ d t)
    (hB : F b - F a ≤ B)
    (hT : B + (∫ t in a..b, err t) < (c - 4 * m) * (b - a)) :
    ∃ t ∈ Set.Icc a b, m < mass t := by
  have hx := leakage_from_growth_cap a b c B hab F d mass err hd hi hm he hl hB
  by_contra! h
  have hu := intervalIntegral.integral_mono_on hab hm (intervalIntegrable_const (c := m)) h
  rw [intervalIntegral.integral_const, smul_eq_mul] at hu
  linarith

/-- The time-averaged leakage approaches one half with explicit error. -/
theorem average_leakage_error (a b : ℝ) (hab : a < b) :
    |(∫ t in a..b, (orbit t 1) ^ 2) / (b - a) - 1 / 2| ≤ 1 / (2 * (b - a)) := by
  rw [integrated_leakage, abs_le]
  have hp := sub_pos.mpr hab
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hp, add_mul, neg_mul,
      show 1 / (2 * (b - a)) * (b - a) = 1 / 2 by
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos (by norm_num) hp).ne' (by norm_num)]
        ring]
    linarith [sin_le_one (2 * b), neg_one_le_sin (2 * a)]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul,
      show 1 / (2 * (b - a)) * (b - a) = 1 / 2 by
        rw [div_mul_eq_mul_div, div_eq_div_iff (mul_pos (by norm_num) hp).ne' (by norm_num)]
        ring]
    linarith [sin_le_one (2 * a), neg_one_le_sin (2 * b)]

end SteklovAudit.Section9RotationLeakage
