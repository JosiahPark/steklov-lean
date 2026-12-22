import Mathlib
import SteklovAudit.Foundations.KIntegral

/-!
# F3.3a The modified Bessel operator on the `K_{iν}` integrand is a total `t`-derivative

Roadmap item F3.3a (Foundations; first sub-step of F3.3). With
`K ν r = ∫ t in (0, ∞), exp (-r cosh t) · cos (ν t)` from `SteklovAudit.Foundations.KIntegral`,
write `g ν r t = exp (-r cosh t) cos (ν t)` for the integrand. This file proves, pointwise in `t`:

* `K_eq_integral_g` : `K ν r = ∫ t in (0, ∞), g ν r t` (definitional);
* `hasDerivAt_g_r` : `∂_r g = gr := -cosh t · exp (-r cosh t) cos (ν t)`;
* `hasDerivAt_gr_r` : `∂_r gr = grr := cosh² t · exp (-r cosh t) cos (ν t)`;
* `hasDerivAt_flux` : with
  `flux ν r t = ν exp (-r cosh t) sin (ν t) - r sinh t · exp (-r cosh t) cos (ν t)`,
  `∂_t flux = r² grr + r gr - (r² - ν²) g`, i.e. the modified Bessel operator applied to the
  integrand in the variable `r` is an exact derivative in `t` (uses `cosh² - sinh² = 1`);
* `flux_zero` : `flux ν r 0 = 0`;
* `integral_bessel_integrand` : for every `T`,
  `∫ t in 0..T, (r² grr + r gr - (r² - ν²) g) = flux ν r T`.

What this file does NOT prove: differentiation under the integral sign (that `K` is twice
differentiable in `r` with `∂_r K = ∫ gr`, `∂_r² K = ∫ grr`), that `flux ν r T → 0` as `T → ∞`,
and hence NOT the Bessel ODE `r² K'' + r K' - (r² - ν²) K = 0` for `K` itself; those remain
F3.3b/F3.3c. Nothing here concerns the Kontorovich–Lebedev transform, the tetrahedron,
`[H1]`–`[H6]`, or Theorem 1.3 / 11.1. It is a one-dimensional toy identity only.
-/

namespace SteklovAudit.Foundations.KBesselIntegrand

open Real MeasureTheory Set
open SteklovAudit.Foundations.KIntegral

/-- The `K_{iν}` integrand. -/
noncomputable def g (ν r t : ℝ) : ℝ := exp (-r * cosh t) * cos (ν * t)

/-- Its first `r`-derivative. -/
noncomputable def gr (ν r t : ℝ) : ℝ := -cosh t * exp (-r * cosh t) * cos (ν * t)

/-- Its second `r`-derivative. -/
noncomputable def grr (ν r t : ℝ) : ℝ := cosh t ^ 2 * exp (-r * cosh t) * cos (ν * t)

/-- The boundary flux whose `t`-derivative is the Bessel operator applied to `g`. -/
noncomputable def flux (ν r t : ℝ) : ℝ :=
  ν * exp (-r * cosh t) * sin (ν * t) - r * sinh t * exp (-r * cosh t) * cos (ν * t)

theorem K_eq_integral_g (ν r : ℝ) : K ν r = ∫ t in Ioi (0 : ℝ), g ν r t := rfl

theorem hasDerivAt_g_r (ν r t : ℝ) : HasDerivAt (fun s => g ν s t) (gr ν r t) r := by
  refine ((((hasDerivAt_id' r).neg.mul_const (cosh t)).exp).mul_const (cos (ν * t))).congr_deriv ?_
  try simp only [Pi.neg_apply, Pi.mul_apply]
  unfold gr
  ring

theorem hasDerivAt_gr_r (ν r t : ℝ) : HasDerivAt (fun s => gr ν s t) (grr ν r t) r := by
  refine ((((hasDerivAt_id' r).neg.mul_const (cosh t)).exp.const_mul (-cosh t)).mul_const
    (cos (ν * t))).congr_deriv ?_
  try simp only [Pi.neg_apply, Pi.mul_apply]
  unfold grr
  ring

theorem hasDerivAt_flux (ν r t : ℝ) :
    HasDerivAt (flux ν r) (r ^ 2 * grr ν r t + r * gr ν r t - (r ^ 2 - ν ^ 2) * g ν r t) t := by
  have hE : HasDerivAt (fun x => exp (-r * cosh x)) (exp (-r * cosh t) * (-r * sinh t)) t :=
    ((Real.hasDerivAt_cosh t).const_mul (-r)).exp
  have hS : HasDerivAt (fun x => sin (ν * x)) (cos (ν * t) * (ν * 1)) t :=
    ((hasDerivAt_id' t).const_mul ν).sin
  have hC : HasDerivAt (fun x => cos (ν * x)) (-sin (ν * t) * (ν * 1)) t :=
    ((hasDerivAt_id' t).const_mul ν).cos
  have hA := (hE.const_mul ν).mul hS
  have hB := (((Real.hasDerivAt_sinh t).const_mul r).mul hE).mul hC
  refine (hA.sub hB).congr_deriv ?_
  try simp only [Pi.neg_apply, Pi.mul_apply]
  unfold grr gr g
  have hc := Real.cosh_sq_sub_sinh_sq t
  linear_combination (-(r ^ 2) * exp (-r * cosh t) * cos (ν * t)) * hc

theorem flux_zero (ν r : ℝ) : flux ν r 0 = 0 := by
  simp [flux]

theorem continuous_bessel_integrand (ν r : ℝ) :
    Continuous fun t => r ^ 2 * grr ν r t + r * gr ν r t - (r ^ 2 - ν ^ 2) * g ν r t := by
  unfold grr gr g
  fun_prop

/-- Truncated form of "the Bessel operator under the integral sign is a boundary term". -/
theorem integral_bessel_integrand (ν r T : ℝ) :
    ∫ t in (0 : ℝ)..T, (r ^ 2 * grr ν r t + r * gr ν r t - (r ^ 2 - ν ^ 2) * g ν r t) =
      flux ν r T := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_flux ν r t) ((continuous_bessel_integrand ν r).intervalIntegrable 0 T)
  rw [h, flux_zero, sub_zero]

end SteklovAudit.Foundations.KBesselIntegrand
