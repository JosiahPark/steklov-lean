import Mathlib
import SteklovAudit.Section9RotationLeakage

/-!
# §9. Re-entry costs for a continuous trajectory

An exit need not persist. Each completed drop from high exterior mass to low
exterior mass costs at least the threshold gap in integrated inward flux.
The cutoff calculation below works on real inner product spaces without a
dimension bound. The evolution and integrability assumptions are explicit.
This does not construct the tetrahedron evolution or establish (9.1).
-/

namespace SteklovAudit.Section9Reentry

open MeasureTheory Real SteklovAudit.Section9RotationLeakage
open scoped RealInnerProductSpace

/-- In every half-turn the exterior mass reaches one and returns to zero. -/
theorem repeated_return (n : ℕ) :
    (orbit (n * π + π / 2) 1) ^ 2 = 1 ∧
    (orbit (((n : ℝ) + 1) * π) 1) ^ 2 = 0 := by
  change sin (n * π + π / 2) ^ 2 = 1 ∧ sin (((n : ℝ) + 1) * π) ^ 2 = 0
  rw [sin_add_pi_div_two, add_mul, one_mul, sin_add_pi, sin_nat_mul_pi]
  have h := sin_sq_add_cos_sq (n * π)
  rw [sin_nat_mul_pi] at h
  constructor
  · linarith
  · norm_num

/-- Integrate a one-sided bound for the mass derivative. -/
theorem drop_le_integral {a b : ℝ} (hab : a ≤ b) (M d q : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt M (d t) t)
    (hi : IntervalIntegrable d volume a b)
    (hq : IntervalIntegrable q volume a b)
    (hl : ∀ t ∈ Set.Icc a b, -d t ≤ q t) :
    M a - M b ≤ ∫ t in a..b, q t := by
  have h := intervalIntegral.integral_mono_on hab hi.neg hq hl
  change (∫ t in a..b, -d t) ≤ _ at h
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by rwa [Set.uIcc_of_le hab] at ht)) hi] at h
  linarith

/-- Count any ordered family of completed high-to-low transitions.
Gaps between transitions may have arbitrary dynamics. -/
theorem return_count (a b lo hi : ℝ) (hab : a ≤ b) (gap : lo < hi)
    (M q : ℝ → ℝ) (hc : Continuous q) (hn : ∀ t, 0 ≤ q t)
    (drop : ∀ s t, a ≤ s → s ≤ t → t ≤ b → M s - M t ≤ ∫ r in s..t, q r)
    (s e : ℕ → ℝ) (n : ℕ)
    (times : ∀ i < n, a ≤ s i ∧ s i ≤ e i ∧ e i ≤ b)
    (order : ∀ i j, i < j → j < n → e i ≤ s j)
    (cross : ∀ i < n, hi ≤ M (s i) ∧ M (e i) ≤ lo) :
    (n : ℝ) ≤ (∫ r in a..b, q r) / (hi - lo) := by
  have mono : Monotone (fun t => ∫ r in a..t, q r) := by
    intro x y hxy
    change (∫ r in a..x, q r) ≤ ∫ r in a..y, q r
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a x) (hc.intervalIntegrable x y)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hxy hn)
  have aux : ∀ k : ℕ, k ≤ n → ∀ u : ℝ, a ≤ u → (∀ i < k, e i ≤ u) →
      (k : ℝ) * (hi - lo) ≤ ∫ r in a..u, q r := by
    intro k
    induction k with
    | zero =>
      intro _ u hu _
      simpa using intervalIntegral.integral_nonneg_of_forall (μ := volume) hu hn
    | succ k ih =>
      intro hk u _ hu
      have hkn : k < n := hk
      obtain ⟨ha, hs, hb⟩ := times k hkn
      have earlier : ∀ i < k, e i ≤ s k := fun i h => order i k h hkn
      have prev := ih (by omega) (s k) ha earlier
      have last := drop (s k) (e k) ha hs hb
      have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable a (s k)) (hc.intervalIntegrable (s k) (e k))
      have hend : (∫ r in a..e k, q r) ≤ ∫ r in a..u, q r := mono (hu k (by omega))
      obtain ⟨h₁,h₂⟩ := cross k hkn
      push_cast
      linarith
  exact (le_div_iff₀ (sub_pos.mpr gap)).2
    (aux n le_rfl b hab (fun i h => (times i h).2.2))

section Cutoff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- P measures the exterior component. G need only be specified on the
trajectory and its cutoff states. Skewness is used only on those states. -/
theorem cutoff_derivative (P : E →L[ℝ] E) (G : E → E) (u : ℝ → E) (t : ℝ)
    (hu : HasDerivAt u (G (u t)) t)
    (hs : ⟪P (u t), G (P (u t))⟫ = 0) :
    HasDerivAt (fun r => ‖P (u r)‖ ^ 2)
      (2 * ⟪P (u t), P (G (u t)) - G (P (u t))⟫) t := by
  rw [inner_sub_right, hs, sub_zero]
  exact (P.hasFDerivAt.comp_hasDerivAt t hu).norm_sq

/-- The commutator controls inward transfer in arbitrary dimension. -/
theorem cutoff_drop (P : E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a b, ⟪P (u t), G (P (u t))⟫ = 0)
    (hc : Continuous u) (hg : Continuous (fun t => P (G (u t)) - G (P (u t)))) :
    ‖P (u a)‖ ^ 2 - ‖P (u b)‖ ^ 2 ≤
      ∫ t in a..b, 2 * ‖P (u t)‖ * ‖P (G (u t)) - G (P (u t))‖ := by
  have hp : Continuous (fun t => P (u t)) := P.continuous.comp hc
  refine drop_le_integral hab (fun t => ‖P (u t)‖ ^ 2)
    (fun t => 2 * ⟪P (u t), P (G (u t)) - G (P (u t))⟫) _
    (fun t h => cutoff_derivative P G u t (hu t h) (hs t h))
    (Continuous.intervalIntegrable (continuous_const.mul (hp.inner hg)) _ _)
    (Continuous.intervalIntegrable ((continuous_const.mul hp.norm).mul hg.norm) _ _) ?_
  intro t _
  have h := (neg_le_abs _).trans (abs_real_inner_le_norm (P (u t)) (P (G (u t)) - G (P (u t))))
  linarith

/-- Combine the previous exit criterion on [a,b] with a commutator budget
on [a,T]. Once the upper threshold is crossed, the lower one cannot be
reached again before T. Only exterior mass is controlled. -/
theorem persistent_exit (P : E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b T lo hi c B : ℝ) (hab : a ≤ b) (hbT : b ≤ T)
    (hu : ∀ t ∈ Set.Icc a T, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a T, ⟪P (u t), G (P (u t))⟫ = 0)
    (hc : Continuous u) (hg : Continuous (fun t => P (G (u t)) - G (P (u t))))
    (F d err : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt F (d t) t)
    (hiD : IntervalIntegrable d volume a b) (he : IntervalIntegrable err volume a b)
    (hl : ∀ t ∈ Set.Icc a b, c - 4 * ‖P (u t)‖ ^ 2 - err t ≤ d t)
    (hB : F b - F a ≤ B)
    (hTime : B + (∫ t in a..b, err t) < (c - 4 * hi) * (b - a))
    (budget : (∫ t in a..T, 2 * ‖P (u t)‖ * ‖P (G (u t)) - G (P (u t))‖) ≤ hi - lo) :
    ∃ s ∈ Set.Icc a b, s ≤ T ∧ hi < ‖P (u s)‖ ^ 2 ∧
      ∀ t ∈ Set.Icc s T, lo < ‖P (u t)‖ ^ 2 := by
  have hp : Continuous (fun t => P (u t)) := P.continuous.comp hc
  have hm : Continuous (fun t => ‖P (u t)‖ ^ 2) := hp.norm.pow 2
  obtain ⟨s, hsa, hhigh⟩ := must_leave a b c B hi hab F d _ err hd hiD
    (hm.intervalIntegrable a b) he hl hB hTime
  refine ⟨s, hsa, hsa.2.trans hbT, hhigh, ?_⟩
  intro t ht
  have sub : Set.Icc s t ⊆ Set.Icc a T := Set.Icc_subset_Icc hsa.1 ht.2
  have hdrop := cutoff_drop P G u s t ht.1 (fun x h => hu x (sub h))
    (fun x h => hs x (sub h)) hc hg
  let q := fun r => 2 * ‖P (u r)‖ * ‖P (G (u r)) - G (P (u r))‖
  have hq : Continuous q := (continuous_const.mul hp.norm).mul hg.norm
  have hpos : ∀ r, 0 ≤ q r := fun r =>
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
  have hsub : (∫ r in s..t, q r) ≤ ∫ r in a..T, q r :=
    intervalIntegral.integral_mono_interval hsa.1 ht.1 ht.2
      (Filter.Eventually.of_forall hpos) (hq.intervalIntegrable _ _)
  have hcost := hdrop.trans (hsub.trans budget)
  linarith

/-- The commutator integral pays for every completed return, including
when the observation windows do not cover the whole interval. -/
theorem cutoff_return_count (P : E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b lo hi : ℝ) (hab : a ≤ b) (gap : lo < hi)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a b, ⟪P (u t), G (P (u t))⟫ = 0)
    (hc : Continuous u) (hg : Continuous (fun t => P (G (u t)) - G (P (u t))))
    (s e : ℕ → ℝ) (n : ℕ)
    (times : ∀ i < n, a ≤ s i ∧ s i ≤ e i ∧ e i ≤ b)
    (order : ∀ i j, i < j → j < n → e i ≤ s j)
    (cross : ∀ i < n, hi ≤ ‖P (u (s i))‖ ^ 2 ∧ ‖P (u (e i))‖ ^ 2 ≤ lo) :
    (n : ℝ) ≤ (∫ t in a..b, 2 * ‖P (u t)‖ * ‖P (G (u t)) - G (P (u t))‖) /
      (hi - lo) := by
  have hp : Continuous (fun t => P (u t)) := P.continuous.comp hc
  refine return_count a b lo hi hab gap (fun t => ‖P (u t)‖ ^ 2)
    (fun t => 2 * ‖P (u t)‖ * ‖P (G (u t)) - G (P (u t))‖)
    ((continuous_const.mul hp.norm).mul hg.norm)
    (fun t => mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))
    ?_ s e n times order cross
  intro x y hx hxy hy
  have sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx hy
  exact cutoff_drop P G u x y hxy (fun t h => hu t (sub h)) (fun t h => hs t (sub h)) hc hg

end Cutoff

/-- On the rotating orbit any continuous nonnegative drop budget must grow
by at least one per half-turn. A time-uniform budget is impossible. -/
theorem rotation_budget_lower (n : ℕ) (q : ℝ → ℝ) (hc : Continuous q)
    (hn : ∀ t, 0 ≤ q t)
    (drop : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ n * π →
      (orbit s 1) ^ 2 - (orbit t 1) ^ 2 ≤ ∫ r in s..t, q r) :
    (n : ℝ) ≤ ∫ t in (0 : ℝ)..n * π, q t := by
  have h := return_count 0 (n * π) 0 1
    (mul_nonneg (Nat.cast_nonneg n) pi_pos.le) (by norm_num)
    (fun t => (orbit t 1) ^ 2) q hc hn drop
    (fun i => i * π + π / 2) (fun i => ((i : ℝ) + 1) * π) n
  simp only [sub_zero, div_one] at h
  apply h
  · intro i hi
    have hle : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hi)
    have h0 := mul_nonneg (Nat.cast_nonneg i) pi_pos.le
    exact ⟨by linarith [pi_pos], by linarith [pi_pos],
      mul_le_mul_of_nonneg_right hle pi_pos.le⟩
  · intro i j hij _
    have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    linarith [mul_le_mul_of_nonneg_right hle pi_pos.le, pi_pos]
  · intro i _
    exact ⟨(repeated_return i).1.ge, (repeated_return i).2.le⟩

end SteklovAudit.Section9Reentry
