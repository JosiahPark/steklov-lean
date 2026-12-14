import Mathlib
import SteklovAudit.Section9InwardFlux

/-!
# §9. Moving exterior cutoffs and square-integrable errors

The transport term includes the time derivative of the observation operator.
A positive square plus a mixed error loses at most the squared error, with
constant one. The outgoing factorization is an explicit hypothesis, still
needed for the tetrahedron. No differentiability of an operator group in
operator norm is assumed.
-/

namespace SteklovAudit.Section9MovingCutoff

open MeasureTheory SteklovAudit.Section9InwardFlux
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The signed flux of a moving observation window. -/
noncomputable def flux (P D : ℝ → E →L[ℝ] E) (G : E → E) (u : ℝ → E) (t : ℝ) : ℝ :=
  2 * ⟪P t (u t), D t (u t) + P t (G (u t)) - G (P t (u t))⟫

theorem moving_derivative (P D : ℝ → E →L[ℝ] E) (G : E → E) (u : ℝ → E) (t : ℝ)
    (hp : HasDerivAt P (D t) t) (hu : HasDerivAt u (G (u t)) t)
    (hs : ⟪P t (u t), G (P t (u t))⟫ = 0) :
    HasDerivAt (fun s => ‖P s (u s)‖ ^ 2) (flux P D G u t) t := by
  rw [flux, inner_sub_right, hs, sub_zero]
  exact (hp.clm_apply hu).norm_sq

/-- The loss constant is one, independently of the size of z. -/
theorem square_loss (z r : F) : -‖r‖ ^ 2 ≤ ‖z‖ ^ 2 + 2 * ⟪z, r⟫ := by
  linarith [norm_add_sq_real z r, sq_nonneg ‖z + r‖]

theorem square_loss_attained (r : F) :
    ‖-r‖ ^ 2 + 2 * ⟪-r, r⟫ = -‖r‖ ^ 2 := by
  have h := norm_add_sq_real (-r) r
  rw [neg_add_cancel, norm_zero] at h
  linarith

/-- A sufficient operator identity. B and A are paired on the observed
state and the mixed term. They need not be bounded on an entire space. -/
theorem paired_factor (x y : E) (B : E → F) (A : F → E) (r : F)
    (hy : y = A ((1 / 2 : ℝ) • B x + r))
    (hadj : ∀ w, ⟪x, A w⟫ = ⟪B x, w⟫) :
    2 * ⟪x, y⟫ = ‖B x‖ ^ 2 + 2 * ⟪B x, r⟫ := by
  rw [hy, hadj, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- A lower bound suffices, so extra outgoing terms cost nothing. -/
theorem inward_le_square (d : ℝ → ℝ) (t : ℝ) (z r : F)
    (hf : ‖z‖ ^ 2 + 2 * ⟪z, r⟫ ≤ d t) :
    inward d t ≤ ‖r‖ ^ 2 := by
  exact max_le (sq_nonneg _) (by linarith [square_loss z r])

theorem integrated_inward_le_square (a b : ℝ) (hab : a ≤ b) (d : ℝ → ℝ)
    (z r : ℝ → F) (hd : Continuous d) (hr : Continuous r)
    (hf : ∀ t ∈ Set.Icc a b, ‖z t‖ ^ 2 + 2 * ⟪z t, r t⟫ ≤ d t) :
    (∫ t in a..b, inward d t) ≤ ∫ t in a..b, ‖r t‖ ^ 2 := by
  have hrc : Continuous (fun t => ‖r t‖ ^ 2) := hr.norm.pow 2
  exact intervalIntegral.integral_mono_on hab ((inward_continuous hd).intervalIntegrable a b)
    (hrc.intervalIntegrable a b) (fun t h => inward_le_square d t (z t) (r t) (hf t h))

/-- Each complete return consumes at least the threshold gap in error energy. -/
theorem moving_return_count (P D : ℝ → E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b lo hi : ℝ) (hab : a ≤ b) (gap : lo < hi)
    (hp : ∀ t ∈ Set.Icc a b, HasDerivAt P (D t) t)
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a b, ⟪P t (u t), G (P t (u t))⟫ = 0)
    (hc : Continuous (flux P D G u)) (z r : ℝ → F) (hr : Continuous r)
    (hf : ∀ t ∈ Set.Icc a b, ‖z t‖ ^ 2 + 2 * ⟪z t, r t⟫ ≤ flux P D G u t)
    (s e : ℕ → ℝ) (n : ℕ)
    (times : ∀ i < n, a ≤ s i ∧ s i ≤ e i ∧ e i ≤ b)
    (order : ∀ i j, i < j → j < n → e i ≤ s j)
    (cross : ∀ i < n, hi ≤ ‖P (s i) (u (s i))‖ ^ 2 ∧ ‖P (e i) (u (e i))‖ ^ 2 ≤ lo) :
    (n : ℝ) * (hi - lo) ≤ ∫ t in a..b, ‖r t‖ ^ 2 := by
  have h := inward_return_count a b lo hi hab gap (fun t => ‖P t (u t)‖ ^ 2)
    (flux P D G u) hc
    (fun t ht => moving_derivative P D G u t (hp t ht) (hu t ht) (hs t ht))
    s e n times order cross
  exact ((le_div_iff₀ (sub_pos.mpr gap)).mp h).trans
    (integrated_inward_le_square a b hab _ z r hc hr hf)

/-- The §9 exit criterion with a moving cutoff and a quadratic error budget. -/
theorem moving_persistent_exit (P D : ℝ → E →L[ℝ] E) (G : E → E) (u : ℝ → E)
    (a b T lo hi c B : ℝ) (hab : a ≤ b) (hbT : b ≤ T)
    (hp : ∀ t ∈ Set.Icc a T, HasDerivAt P (D t) t)
    (hu : ∀ t ∈ Set.Icc a T, HasDerivAt u (G (u t)) t)
    (hs : ∀ t ∈ Set.Icc a T, ⟪P t (u t), G (P t (u t))⟫ = 0)
    (hc : Continuous (flux P D G u)) (z r : ℝ → F) (hr : Continuous r)
    (hf : ∀ t ∈ Set.Icc a T, ‖z t‖ ^ 2 + 2 * ⟪z t, r t⟫ ≤ flux P D G u t)
    (obs d err : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt obs (d t) t)
    (hiD : IntervalIntegrable d volume a b) (he : IntervalIntegrable err volume a b)
    (hl : ∀ t ∈ Set.Icc a b, c - 4 * ‖P t (u t)‖ ^ 2 - err t ≤ d t)
    (hB : obs b - obs a ≤ B)
    (hTime : B + (∫ t in a..b, err t) < (c - 4 * hi) * (b - a))
    (budget : (∫ t in a..T, ‖r t‖ ^ 2) ≤ hi - lo) :
    ∃ s ∈ Set.Icc a b, s ≤ T ∧ hi < ‖P s (u s)‖ ^ 2 ∧
      ∀ t ∈ Set.Icc s T, lo < ‖P t (u t)‖ ^ 2 := by
  have hm : ∀ t ∈ Set.Icc a T, HasDerivAt (fun x => ‖P x (u x)‖ ^ 2) (flux P D G u t) t :=
    fun t h => moving_derivative P D G u t (hp t h) (hu t h) (hs t h)
  have hcont : ContinuousOn (fun x => ‖P x (u x)‖ ^ 2) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (hm t ⟨ht.1, ht.2.trans hbT⟩).continuousAt.continuousWithinAt
  exact exit_with_inward_error a b T lo hi c B hab hbT obs d
    (fun x => ‖P x (u x)‖ ^ 2) (flux P D G u) err (fun t => ‖r t‖ ^ 2)
    hd hiD hcont.intervalIntegrable he hl hB hTime hm hc (hr.norm.pow 2)
    (fun _ => sq_nonneg _) (fun t h => (square_loss (z t) (r t)).trans (hf t h)) budget

/-- A pointwise residual bound gives an explicit time horizon.
The constant is retained when the time interval shrinks to a point. -/
theorem energy_le_duration (a b ε : ℝ) (hab : a ≤ b) (r : ℝ → F)
    (hr : Continuous r) (hε : ∀ t ∈ Set.Icc a b, ‖r t‖ ≤ ε) :
    (∫ t in a..b, ‖r t‖ ^ 2) ≤ (b - a) * ε ^ 2 := by
  have hrc : Continuous (fun t => ‖r t‖ ^ 2) := hr.norm.pow 2
  have h := intervalIntegral.integral_mono_on hab
    (hrc.intervalIntegrable (μ := volume) a b) (intervalIntegrable_const (c := ε ^ 2))
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hε t ht) 2)
  rwa [intervalIntegral.integral_const, smul_eq_mul] at h

/-- No factorization of the specified kind can hide repeated rotation
in a residual of uniformly bounded total energy. -/
theorem rotation_energy_lower (n : ℕ) (z r : ℝ → F) (hr : Continuous r)
    (hf : ∀ t ∈ Set.Icc 0 (n * Real.pi),
      ‖z t‖ ^ 2 + 2 * ⟪z t, r t⟫ ≤ Real.sin (2 * t)) :
    (n : ℝ) ≤ ∫ t in (0 : ℝ)..n * Real.pi, ‖r t‖ ^ 2 := by
  have hrc : Continuous (fun t => ‖r t‖ ^ 2) := hr.norm.pow 2
  have hd : Continuous (fun t : ℝ => Real.sin (2 * t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id')
  apply SteklovAudit.Section9Reentry.rotation_budget_lower n _ hrc (fun _ => sq_nonneg _)
  intro s t hs hst ht
  change Real.sin s ^ 2 - Real.sin t ^ 2 ≤ _
  refine SteklovAudit.Section9Reentry.drop_le_integral hst
    (fun x => Real.sin x ^ 2) (fun x => Real.sin (2 * x)) _
    (fun x _ => rotation_mass_derivative x) (hd.intervalIntegrable s t)
    (hrc.intervalIntegrable s t) ?_
  intro x hx
  exact (le_max_right _ _).trans (inward_le_square (fun y => Real.sin (2 * y)) x
    (z x) (r x) (hf x (Set.Icc_subset_Icc hs ht hx)))

end SteklovAudit.Section9MovingCutoff
