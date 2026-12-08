import Mathlib

/-!
# F3.1 The integral defining `K_{iν}`: integrability and the bound by `K_0`

Roadmap item F3.1 (Foundations). For `ν r : ℝ` put
`K ν r = ∫ t in (0, ∞), exp (-r cosh t) · cos (ν t)`,
the standard integral representation of the modified Bessel function `K_{iν}(r)` of imaginary
order. This file proves, for `r > 0`:

* `cosh_ge_half` : `t / 2 ≤ cosh t` for every real `t` (used for the exponential majorant);
* `integrableOn_exp_cosh` : `t ↦ exp (-r cosh t)` is integrable on `(0, ∞)`;
* `integrableOn_integrand` : `t ↦ exp (-r cosh t) · cos (ν t)` is integrable on `(0, ∞)`, so the
  Bochner integral `K ν r` is a genuine (not junk-valued) integral;
* `K_zero` : `K 0 r = ∫ t in (0, ∞), exp (-r cosh t)`, and `K_zero_nonneg` : `0 ≤ K 0 r`;
* `abs_K_le_K_zero` : `|K ν r| ≤ K 0 r`.

"Real" in the roadmap item is by construction: `K` is defined as a real integral of a real
integrand (the imaginary part `∫ exp (-r cosh t) sin (ν t)` over the half-line is not used).

What this file does NOT prove: that `K` agrees with any other definition of `K_{iν}` (Mathlib
has no modified Bessel functions), evenness in `ν` or continuity in `r` (F3.2), the Bessel ODE
(F3.3), asymptotics, the Kontorovich–Lebedev transform or its inversion, or anything about the
tetrahedron, `[H1]`–`[H6]`, or Theorem 1.3 / 11.1. It is a one-dimensional toy fact only.
-/

namespace SteklovAudit.Foundations.KIntegral

open Real MeasureTheory Set

/-- The integral representation `K_{iν}(r) = ∫₀^∞ e^{-r cosh t} cos (ν t) dt`. -/
noncomputable def K (ν r : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), exp (-r * cosh t) * cos (ν * t)

/-- `cosh t ≥ t / 2` for every real `t` (from `exp t ≥ t + 1` and `exp (-t) > 0`). -/
theorem cosh_ge_half (t : ℝ) : t / 2 ≤ cosh t := by
  rw [Real.cosh_eq]
  have h1 := Real.add_one_le_exp t
  have h2 := Real.exp_pos (-t)
  linarith

/-- For `r ≥ 0`, `exp (-r cosh t) ≤ exp (-(r/2) t)` for every real `t`. -/
theorem exp_cosh_le (r t : ℝ) (hr : 0 ≤ r) : exp (-r * cosh t) ≤ exp (-(r / 2) * t) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (cosh_ge_half t) hr
  nlinarith [h]

theorem integrableOn_exp_cosh (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => exp (-r * cosh t)) (Ioi (0 : ℝ)) := by
  have hg : IntegrableOn (fun t => exp (-(r / 2) * t)) (Ioi (0 : ℝ)) :=
    exp_neg_integrableOn_Ioi 0 (half_pos hr)
  refine Integrable.mono' hg ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh) :
      Continuous fun t => exp (-r * cosh t)).aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    show ‖exp (-r * cosh t)‖ ≤ exp (-(r / 2) * t)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_cosh_le r t hr.le

/-- Pointwise domination of the `K_{iν}` integrand by the `K_0` integrand. -/
theorem norm_integrand_le (ν r t : ℝ) :
    ‖exp (-r * cosh t) * cos (ν * t)‖ ≤ exp (-r * cosh t) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc exp (-r * cosh t) * |cos (ν * t)| ≤ exp (-r * cosh t) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
    _ = exp (-r * cosh t) := mul_one _

theorem integrableOn_integrand (ν r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t => exp (-r * cosh t) * cos (ν * t)) (Ioi (0 : ℝ)) := by
  refine Integrable.mono' (integrableOn_exp_cosh r hr) ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)) :
      Continuous fun t => exp (-r * cosh t) * cos (ν * t)).aestronglyMeasurable
  · exact ae_of_all _ fun t => norm_integrand_le ν r t

theorem K_zero (r : ℝ) : K 0 r = ∫ t in Ioi (0 : ℝ), exp (-r * cosh t) := by
  simp [K]

theorem K_zero_nonneg (r : ℝ) : 0 ≤ K 0 r := by
  rw [K_zero]
  exact setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le

/-- `|K_{iν}(r)| ≤ K_0(r)` for `r > 0`. -/
theorem abs_K_le_K_zero (ν r : ℝ) (hr : 0 < r) : |K ν r| ≤ K 0 r := by
  rw [K_zero, ← Real.norm_eq_abs]
  show ‖∫ t in Ioi (0 : ℝ), exp (-r * cosh t) * cos (ν * t)‖ ≤ _
  exact norm_integral_le_of_norm_le (integrableOn_exp_cosh r hr)
    (ae_of_all _ fun t => norm_integrand_le ν r t)

end SteklovAudit.Foundations.KIntegral
