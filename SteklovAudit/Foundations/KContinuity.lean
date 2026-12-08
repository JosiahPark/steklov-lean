import Mathlib
import SteklovAudit.Foundations.KIntegral

/-!
# F3.2 `K_{iν}(r)` is even in `ν` and continuous in `r` on `(0, ∞)`

Roadmap item F3.2 (Foundations). With `K ν r = ∫ t in (0, ∞), exp (-r cosh t) · cos (ν t)` as
defined in `SteklovAudit.Foundations.KIntegral` (item F3.1), this file proves:

* `K_neg` : `K (-ν) r = K ν r` for all real `ν, r` (evenness in the order; it holds pointwise in
  the integrand because `cos` is even, so no integrability is needed);
* `K_even` : the same as a `∀ ν` statement: `ν ↦ K ν r` is unchanged by `ν ↦ -ν`;
* `norm_integrand_le_of_le` : for `s ≤ r` the integrand at `r` is dominated by `exp (-s cosh t)`;
* `continuousAt_K` : for `r₀ > 0`, `r ↦ K ν r` is continuous at `r₀`. Proof: dominated
  convergence for parametric integrals (`continuousAt_of_dominated`), with the `r`-uniform majorant
  `exp (-(r₀/2) cosh t)` on the neighbourhood `r > r₀/2`, integrable by F3.1's
  `integrableOn_exp_cosh`;
* `continuousOn_K` : `r ↦ K ν r` is continuous on `(0, ∞)`.

What this file does NOT prove: continuity in `ν` or joint continuity, differentiability in `r`
(needed for F3.3), behaviour as `r → 0⁺` or `r → ∞`, agreement with any other definition of
`K_{iν}`, the Kontorovich–Lebedev transform, or anything about the tetrahedron, `[H1]`–`[H6]`,
or Theorem 1.3 / 11.1. It is a one-dimensional toy fact only.
-/

namespace SteklovAudit.Foundations.KContinuity

open Real MeasureTheory Set Filter Topology
open SteklovAudit.Foundations.KIntegral

/-- Evenness in the order `ν`. -/
theorem K_neg (ν r : ℝ) : K (-ν) r = K ν r := by
  simp only [K, neg_mul, Real.cos_neg]

theorem K_even (r : ℝ) : ∀ ν : ℝ, K (-ν) r = K ν r := fun ν => K_neg ν r

/-- For `r ≥ s ≥ 0` the integrand is dominated by the `K_0`-integrand at `s`. -/
theorem norm_integrand_le_of_le (ν r s t : ℝ) (hs : s ≤ r) :
    ‖exp (-r * cosh t) * cos (ν * t)‖ ≤ exp (-s * cosh t) := by
  have hc := Real.cosh_pos t
  calc ‖exp (-r * cosh t) * cos (ν * t)‖ ≤ exp (-r * cosh t) := norm_integrand_le ν r t
    _ ≤ exp (-s * cosh t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hs hc.le]

/-- Continuity of `r ↦ K_{iν}(r)` at every `r₀ > 0`. -/
theorem continuousAt_K (ν : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) : ContinuousAt (fun r => K ν r) r₀ := by
  show ContinuousAt (fun r => ∫ t in Ioi (0 : ℝ), exp (-r * cosh t) * cos (ν * t)) r₀
  refine continuousAt_of_dominated
    (F := fun r t => exp (-r * cosh t) * cos (ν * t))
    (bound := fun t => exp (-(r₀ / 2) * cosh t)) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun r =>
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)) :
        Continuous fun t => exp (-r * cosh t) * cos (ν * t)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (half_lt_self hr₀)] with r hr
    have hr' : r₀ / 2 < r := hr
    exact ae_of_all _ fun t => norm_integrand_le_of_le ν r (r₀ / 2) t hr'.le
  · exact integrableOn_exp_cosh (r₀ / 2) (half_pos hr₀)
  · refine ae_of_all _ fun t => ?_
    exact ((Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul
      continuous_const : Continuous fun r : ℝ => exp (-r * cosh t) * cos (ν * t)).continuousAt

/-- Continuity of `r ↦ K_{iν}(r)` on `(0, ∞)`. -/
theorem continuousOn_K (ν : ℝ) : ContinuousOn (fun r => K ν r) (Ioi 0) :=
  fun _ hr => (continuousAt_K ν hr).continuousWithinAt

end SteklovAudit.Foundations.KContinuity
