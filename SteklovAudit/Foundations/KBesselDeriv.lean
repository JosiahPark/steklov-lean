import Mathlib
import SteklovAudit.Foundations.KIntegral
import SteklovAudit.Foundations.KBesselIntegrand

/-!
# F3.3b(i) `r ↦ K_{iν}(r)` is differentiable on `(0, ∞)`, with `K' = ∫ ∂_r (integrand)`

Roadmap item F3.3b(i) (Foundations; second sub-step of F3.3). With
`K ν r = ∫ t in (0, ∞), exp (-r cosh t) · cos (ν t)` (`SteklovAudit.Foundations.KIntegral`) and
the integrand `g` and its `r`-derivative `gr ν r t = -cosh t · exp (-r cosh t) cos (ν t)`
(`SteklovAudit.Foundations.KBesselIntegrand`), this file proves:

* `mul_exp_le` : `x · exp (-c x) ≤ (2 / c) · exp (-(c/2) x)` for `c > 0` and all real `x`
  (from `y ≤ exp y`);
* `norm_gr_le` : for `x > r₀/2 > 0`, `‖gr ν x t‖ ≤ (2/(r₀/2)) · exp (-(r₀/2/2) cosh t)`, an
  `x`-uniform majorant that is integrable on `(0, ∞)` by F3.1's `integrableOn_exp_cosh`;
* `hasDerivAt_K` : for `r₀ > 0`, `t ↦ gr ν r₀ t` is integrable on `(0, ∞)` and
  `HasDerivAt (fun r => K ν r) (∫ t in (0, ∞), gr ν r₀ t) r₀` (differentiation under the
  integral sign, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`);
* `deriv_K` : `deriv (fun r => K ν r) r₀ = ∫ t in (0, ∞), gr ν r₀ t` for `r₀ > 0`.

What this file does NOT prove: the second derivative `K'' = ∫ grr` (F3.3b(ii)), that the flux
of F3.3a tends to 0 at infinity, and hence NOT the Bessel ODE `r² K'' + r K' - (r² - ν²) K = 0`
(F3.3c); nothing about `r → 0⁺`, the Kontorovich–Lebedev transform, the tetrahedron,
`[H1]`–`[H6]`, or Theorem 1.3 / 11.1. It is a one-dimensional toy fact only.
-/

namespace SteklovAudit.Foundations.KBesselDeriv

open Real MeasureTheory Set Filter Topology
open SteklovAudit.Foundations.KIntegral SteklovAudit.Foundations.KBesselIntegrand

/-- `x e^{-cx} ≤ (2/c) e^{-(c/2)x}` for `c > 0`, all real `x`. -/
theorem mul_exp_le (c x : ℝ) (hc : 0 < c) :
    x * exp (-c * x) ≤ (2 / c) * exp (-(c / 2) * x) := by
  have hy : c / 2 * x ≤ exp (c / 2 * x) := by linarith [Real.add_one_le_exp (c / 2 * x)]
  have hE := Real.exp_pos (-(c / 2) * x)
  have hsplit : exp (-c * x) = exp (-(c / 2) * x) * exp (-(c / 2) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have e1 : exp (c / 2 * x) * exp (-(c / 2) * x) = 1 := by
    rw [← Real.exp_add]
    have h0 : c / 2 * x + -(c / 2) * x = 0 := by ring
    rw [h0, Real.exp_zero]
  have h1 : c / 2 * x * exp (-(c / 2) * x) ≤ 1 := by
    calc c / 2 * x * exp (-(c / 2) * x) ≤ exp (c / 2 * x) * exp (-(c / 2) * x) :=
          mul_le_mul_of_nonneg_right hy hE.le
      _ = 1 := e1
  have h2 : x * exp (-(c / 2) * x) ≤ 2 / c := by
    rw [le_div_iff₀ hc]
    nlinarith [h1]
  rw [hsplit]
  calc x * (exp (-(c / 2) * x) * exp (-(c / 2) * x))
        = x * exp (-(c / 2) * x) * exp (-(c / 2) * x) := by ring
    _ ≤ 2 / c * exp (-(c / 2) * x) := mul_le_mul_of_nonneg_right h2 hE.le

theorem continuous_g (ν r : ℝ) : Continuous fun t => g ν r t := by
  unfold g
  fun_prop

theorem continuous_gr (ν r : ℝ) : Continuous fun t => gr ν r t := by
  unfold gr
  fun_prop

/-- The `x`-uniform majorant for `‖∂_r g‖` on `x > r₀ / 2`. -/
theorem norm_gr_le (ν t : ℝ) {r₀ x : ℝ} (hr₀ : 0 < r₀) (hx : r₀ / 2 < x) :
    ‖gr ν x t‖ ≤ 2 / (r₀ / 2) * exp (-(r₀ / 2 / 2) * cosh t) := by
  have hc := Real.cosh_pos t
  have h1 : ‖gr ν x t‖ ≤ cosh t * exp (-x * cosh t) := by
    unfold gr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hc,
      abs_of_pos (Real.exp_pos _)]
    calc cosh t * exp (-x * cosh t) * |cos (ν * t)| ≤ cosh t * exp (-x * cosh t) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_pos hc (Real.exp_pos _)).le
      _ = cosh t * exp (-x * cosh t) := mul_one _
  have h2 : cosh t * exp (-x * cosh t) ≤ cosh t * exp (-(r₀ / 2) * cosh t) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
    nlinarith [mul_lt_mul_of_pos_right hx hc]
  have h3 := mul_exp_le (r₀ / 2) (cosh t) (half_pos hr₀)
  exact h1.trans (h2.trans h3)

/-- Differentiation of `K_{iν}` under the integral sign at every `r₀ > 0`. -/
theorem hasDerivAt_K (ν : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IntegrableOn (fun t => gr ν r₀ t) (Ioi (0 : ℝ)) ∧
      HasDerivAt (fun r => K ν r) (∫ t in Ioi (0 : ℝ), gr ν r₀ t) r₀ := by
  have hmeas : ∀ᶠ x in 𝓝 r₀,
      AEStronglyMeasurable (fun t => g ν x t) (volume.restrict (Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun x => (continuous_g ν x).aestronglyMeasurable
  have hint : Integrable (fun t => g ν r₀ t) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_integrand ν r₀ hr₀
  have hmeas' : AEStronglyMeasurable (fun t => gr ν r₀ t) (volume.restrict (Ioi (0 : ℝ))) :=
    (continuous_gr ν r₀).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball r₀ (r₀ / 2),
      ‖gr ν x t‖ ≤ 2 / (r₀ / 2) * exp (-(r₀ / 2 / 2) * cosh t) := by
    refine ae_of_all _ fun t x hx => ?_
    have hx' : r₀ / 2 < x := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      linarith [hx.1]
    exact norm_gr_le ν t hr₀ hx'
  have hbint : Integrable (fun t => 2 / (r₀ / 2) * exp (-(r₀ / 2 / 2) * cosh t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (integrableOn_exp_cosh (r₀ / 2 / 2) (by positivity)) (2 / (r₀ / 2))
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ Metric.ball r₀ (r₀ / 2),
      HasDerivAt (fun x => g ν x t) (gr ν x t) x :=
    ae_of_all _ fun t x _ => hasDerivAt_g_r ν x t
  obtain ⟨h1, h2⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun r t => g ν r t)
    (F' := fun r t => gr ν r t) (x₀ := r₀)
    (bound := fun t => 2 / (r₀ / 2) * exp (-(r₀ / 2 / 2) * cosh t))
    (Metric.ball_mem_nhds r₀ (half_pos hr₀)) hmeas hint hmeas' hbound hbint hdiff
  exact ⟨h1, h2⟩

theorem deriv_K (ν : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    deriv (fun r => K ν r) r₀ = ∫ t in Ioi (0 : ℝ), gr ν r₀ t :=
  (hasDerivAt_K ν hr₀).2.deriv

end SteklovAudit.Foundations.KBesselDeriv
