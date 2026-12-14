import Mathlib
import SteklovAudit.Section9Reentry

/-!
# §9. One-sided cost of re-entry

For exterior mass M and derivative d, only the negative part of d pays
for a return. The estimate below retains the sign of the cutoff pairing.
It is exact for a rotating state over a half-turn. The hypotheses on the
trajectory and generator remain to be checked for the tetrahedron.
-/

namespace SteklovAudit.Section9InwardFlux

open Real MeasureTheory SteklovAudit.Section9Reentry
open scoped RealInnerProductSpace

noncomputable def inward (d : ℝ → ℝ) (t : ℝ) : ℝ := max 0 (-d t)

theorem inward_continuous {d : ℝ → ℝ} (hd : Continuous d) :
    Continuous (inward d) := continuous_const.max hd.neg

/-- Recover the one-sided integral from total variation and endpoint drift. -/
theorem inward_balance (a b : ℝ) (M d : ℝ → ℝ) (hc : Continuous d)
    (hd : ∀ t ∈ Set.uIcc a b, HasDerivAt M (d t) t) :
    2 * (∫ t in a..b, inward d t) = (∫ t in a..b, |d t|) + M a - M b := by
  have he : (fun t => 2 * inward d t) = fun t => |d t| - d t := by
    funext t
    unfold inward
    rcases le_total 0 (d t) with h | h
    · rw [max_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]
      ring
    · rw [max_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]
      ring
  rw [← intervalIntegral.integral_const_mul, he,
    intervalIntegral.integral_sub (hc.abs.intervalIntegrable a b) (hc.intervalIntegrable a b),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable a b)]
  ring

/-- The budget is independent of how much mass moved outward earlier. -/
theorem inward_return_count (a b lo hi : ℝ) (hab : a ≤ b) (gap : lo < hi)
    (M d : ℝ → ℝ) (hc : Continuous d)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt M (d t) t)
    (s e : ℕ → ℝ) (n : ℕ)
    (times : ∀ i < n, a ≤ s i ∧ s i ≤ e i ∧ e i ≤ b)
    (order : ∀ i j, i < j → j < n → e i ≤ s j)
    (cross : ∀ i < n, hi ≤ M (s i) ∧ M (e i) ≤ lo) :
    (n : ℝ) ≤ (∫ t in a..b, inward d t) / (hi - lo) := by
  refine return_count a b lo hi hab gap M (inward d) (inward_continuous hc)
    (fun _ => le_max_left _ _) ?_ s e n times order cross
  intro x y hx hxy hy
  exact drop_le_integral hxy M d (inward d)
    (fun t h => hd t (Set.Icc_subset_Icc hx hy h)) (hc.intervalIntegrable x y)
    ((inward_continuous hc).intervalIntegrable x y) (fun _ _ => le_max_right _ _)

/-- An outgoing main term of any size is admissible. Only the accumulated
defect in the lower bound for M' has to fit in the threshold gap. -/
theorem exit_with_inward_error (a b T lo hi c B : ℝ) (hab : a ≤ b) (hbT : b ≤ T)
    (F d M v err loss : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt F (d t) t)
    (hiD : IntervalIntegrable d volume a b)
    (hm : IntervalIntegrable M volume a b)
    (he : IntervalIntegrable err volume a b)
    (hl : ∀ t ∈ Set.Icc a b, c - 4 * M t - err t ≤ d t)
    (hB : F b - F a ≤ B)
    (hTime : B + (∫ t in a..b, err t) < (c - 4 * hi) * (b - a))
    (hv : ∀ t ∈ Set.Icc a T, HasDerivAt M (v t) t)
    (hvc : Continuous v) (hlc : Continuous loss)
    (hn : ∀ t, 0 ≤ loss t)
    (hdef : ∀ t ∈ Set.Icc a T, -loss t ≤ v t)
    (budget : (∫ t in a..T, loss t) ≤ hi - lo) :
    ∃ s ∈ Set.Icc a b, s ≤ T ∧ hi < M s ∧ ∀ t ∈ Set.Icc s T, lo < M t := by
  obtain ⟨s, hs, hhigh⟩ := SteklovAudit.Section9RotationLeakage.must_leave
    a b c B hi hab F d M err hd hiD hm he hl hB hTime
  refine ⟨s, hs, hs.2.trans hbT, hhigh, ?_⟩
  intro t ht
  have sub : Set.Icc s t ⊆ Set.Icc a T := Set.Icc_subset_Icc hs.1 ht.2
  have hdrop := drop_le_integral ht.1 M v loss (fun r h => hv r (sub h))
    (hvc.intervalIntegrable s t) (hlc.intervalIntegrable s t)
    (fun r h => by linarith [hdef r (sub h)])
  have hsub : (∫ r in s..t, loss r) ≤ ∫ r in a..T, loss r :=
    intervalIntegral.integral_mono_interval hs.1 ht.1 ht.2
      (Filter.Eventually.of_forall hn) (hlc.intervalIntegrable _ _)
  linarith

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discarding the outward part never increases the old norm estimate. -/
theorem inward_le_norm (x y : E) :
    max 0 (-(2 * ⟪x, y⟫)) ≤ 2 * ‖x‖ * ‖y‖ := by
  refine max_le (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)) ?_
  linarith [(neg_le_abs _).trans (abs_real_inner_le_norm x y)]

theorem cutoff_inward_count (P : E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b lo hi : ℝ) (hab : a ≤ b) (gap : lo < hi)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a b, ⟪P (u t), G (P (u t))⟫ = 0)
    (hc : Continuous u) (hg : Continuous (fun t => P (G (u t)) - G (P (u t))))
    (s e : ℕ → ℝ) (n : ℕ)
    (times : ∀ i < n, a ≤ s i ∧ s i ≤ e i ∧ e i ≤ b)
    (order : ∀ i j, i < j → j < n → e i ≤ s j)
    (cross : ∀ i < n, hi ≤ ‖P (u (s i))‖ ^ 2 ∧ ‖P (u (e i))‖ ^ 2 ≤ lo) :
    (n : ℝ) ≤ (∫ t in a..b, max 0 (-(2 * ⟪P (u t), P (G (u t)) - G (P (u t))⟫))) /
      (hi - lo) := by
  have hp : Continuous (fun t => P (u t)) := P.continuous.comp hc
  exact inward_return_count a b lo hi hab gap (fun t => ‖P (u t)‖ ^ 2)
    (fun t => 2 * ⟪P (u t), P (G (u t)) - G (P (u t))⟫)
    (continuous_const.mul (hp.inner hg))
    (fun t h => cutoff_derivative P G u t (hu t h) (hs t h)) s e n times order cross

end Cutoff

/-- With first-axis initial data the exterior mass is sin²(t). -/
theorem rotation_mass_derivative (t : ℝ) :
    HasDerivAt (fun x : ℝ => sin x ^ 2) (sin (2 * t)) t := by
  convert (Real.hasDerivAt_sin t).pow 2 using 1
  rw [sin_two_mul]
  norm_num

theorem outward_cost_zero (b : ℝ) (h0 : 0 ≤ b) (hb : b ≤ π / 2) :
    (∫ t in (0 : ℝ)..b, inward (fun x => sin (2 * x)) t) = 0 := by
  have h : Set.EqOn (inward (fun x => sin (2 * x))) (fun _ => (0 : ℝ)) (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le h0]
    intro x hx
    exact max_eq_left (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hx.1]) (by linarith [hx.2])))
  rw [intervalIntegral.integral_congr h]
  simp

/-- Exact cumulative inward cost on the returning leg of the first half-turn. -/
theorem returning_cost (b : ℝ) (hb : π / 2 ≤ b) (hu : b ≤ π) :
    (∫ t in (0 : ℝ)..b, inward (fun x => sin (2 * x)) t) = 1 - sin b ^ 2 := by
  have hc : Continuous (fun x : ℝ => sin (2 * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id')
  have h : Set.EqOn (inward (fun x => sin (2 * x))) (fun x => -sin (2 * x))
      (Set.uIcc (π / 2) b) := by
    rw [Set.uIcc_of_le hb]
    intro x hx
    have hn : sin (2 * x) ≤ 0 := by
      rw [show 2 * x = (2 * x - π) + π by ring, sin_add_pi]
      exact neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hx.1]) (by linarith [hx.2]))
    exact max_eq_right (neg_nonneg.mpr hn)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((inward_continuous hc).intervalIntegrable 0 (π / 2))
      ((inward_continuous hc).intervalIntegrable (π / 2) b),
    outward_cost_zero _ (by linarith [pi_pos]) le_rfl,
    intervalIntegral.integral_congr h, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => rotation_mass_derivative t) (hc.intervalIntegrable _ _), sin_pi_div_two]
  ring

theorem half_turn_cost :
    (∫ t in (0 : ℝ)..π, inward (fun x => sin (2 * x)) t) = 1 := by
  rw [returning_cost π (by linarith [pi_pos]) le_rfl, sin_pi]
  norm_num

end SteklovAudit.Section9InwardFlux
