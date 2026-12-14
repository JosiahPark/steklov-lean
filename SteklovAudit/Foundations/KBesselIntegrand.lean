import Mathlib

/-!
# F3.3 (partial): the modified Bessel operator applied to the `K_{iν}` integrand is an exact
# `t`-derivative

Roadmap item F3.3 (Foundations), first step only. Write
`E r t = exp (-r · cosh t)` and the `K_{iν}` integrand `k ν r t = E r t · cos (ν t)`, the same
integrand as `K` in `SteklovAudit.Foundations.KIntegral` (item F3.1); this file does not import
that file and works with the integrand pointwise. It proves:

* `hasDerivAt_r` : `∂_r k = -(cosh t) · k` (at every real `r`, for fixed `ν, t`);
* `hasDerivAt_r2` : `∂_r (-(cosh t) · k) = cosh t ^ 2 · k`, so `∂_r² k = cosh t ^ 2 · k`;
* `hasDerivAt_exp_cosh` : `∂_t E = -(r · sinh t) · E`;
* `hasDerivAt_H` : with
  `H ν r t = ν · E r t · sin (ν t) - r · sinh t · E r t · cos (ν t)`,
  `∂_t H = r² · (cosh² t · k) + r · (-(cosh t) · k) - (r² - ν²) · k`.
  That is, the modified Bessel operator `r² ∂_r² + r ∂_r - (r² - ν²)`, applied to the integrand
  under the integral sign, gives an exact `t`-derivative (the two integrations by parts of the
  classical proof, done once and for all pointwise; uses `cosh² = sinh² + 1`);
* `H_zero` : `H ν r 0 = 0`.

What this file does NOT prove: differentiation of `K` under the integral sign (twice), the
limit `H ν r t → 0` as `t → ∞` for `r > 0`, the fundamental theorem of calculus on `(0, ∞)`,
and hence NOT the ODE `r² K'' + r K' - (r² - ν²) K = 0` itself. Those remaining steps keep F3.3
open. Nothing here concerns the tetrahedron, `[H1]`–`[H6]`, or Theorem 1.3 / 11.1; it is a
one-dimensional calculus identity only.
-/

namespace SteklovAudit.Foundations.KBesselIntegrand

open Real

/-- First `r`-derivative of the integrand `exp (-r cosh t) cos (ν t)`. -/
theorem hasDerivAt_r (ν r t : ℝ) :
    HasDerivAt (fun s => exp (-s * cosh t) * cos (ν * t))
      (-(cosh t) * (exp (-r * cosh t) * cos (ν * t))) r := by
  have h := ((((hasDerivAt_id' r).neg).mul_const (cosh t)).exp).mul_const (cos (ν * t))
  refine h.congr_deriv ?_
  first
    | ring
    | (beta_reduce; ring)
    | (simp only []; ring)
    | (norm_num; ring)

/-- Second `r`-derivative of the integrand: `∂_r (-(cosh t) · k) = cosh² t · k`. -/
theorem hasDerivAt_r2 (ν r t : ℝ) :
    HasDerivAt (fun s => -(cosh t) * (exp (-s * cosh t) * cos (ν * t)))
      (cosh t ^ 2 * (exp (-r * cosh t) * cos (ν * t))) r := by
  refine ((hasDerivAt_r ν r t).const_mul (-(cosh t))).congr_deriv ?_
  ring

/-- `t`-derivative of `exp (-r cosh t)`. -/
theorem hasDerivAt_exp_cosh (r t : ℝ) :
    HasDerivAt (fun u => exp (-r * cosh u)) (-(r * sinh t) * exp (-r * cosh t)) t := by
  have h := ((Real.hasDerivAt_cosh t).const_mul (-r)).exp
  refine h.congr_deriv ?_
  first
    | ring
    | (beta_reduce; ring)
    | (simp only []; ring)
    | (norm_num; ring)

/-- The modified Bessel operator applied to the integrand is the `t`-derivative of
`H ν r t = ν e^{-r cosh t} sin (ν t) - r sinh t e^{-r cosh t} cos (ν t)`. -/
theorem hasDerivAt_H (ν r t : ℝ) :
    HasDerivAt (fun u => ν * (exp (-r * cosh u) * sin (ν * u))
        - r * sinh u * exp (-r * cosh u) * cos (ν * u))
      (r ^ 2 * (cosh t ^ 2 * (exp (-r * cosh t) * cos (ν * t)))
        + r * (-(cosh t) * (exp (-r * cosh t) * cos (ν * t)))
        - (r ^ 2 - ν ^ 2) * (exp (-r * cosh t) * cos (ν * t))) t := by
  have hE := hasDerivAt_exp_cosh r t
  have hlin : HasDerivAt (fun u : ℝ => ν * u) ν t := by
    simpa using (hasDerivAt_id' t).const_mul ν
  have hsin := hlin.sin
  have hcos := hlin.cos
  have h1 := (hE.mul hsin).const_mul ν
  have h2 := (((Real.hasDerivAt_sinh t).const_mul r).mul hE).mul hcos
  have hc : cosh t ^ 2 = sinh t ^ 2 + 1 := by
    first
      | rw [Real.cosh_sq]
      | linarith [Real.cosh_sq_sub_sinh_sq t]
      | simp [Real.cosh_sq]
  refine (h1.sub h2).congr_deriv ?_
  first
    | linear_combination (-(r ^ 2 * (exp (-r * cosh t) * cos (ν * t)))) * hc
    | linear_combination (r ^ 2 * (exp (-r * cosh t) * cos (ν * t))) * hc
    | (beta_reduce;
       linear_combination (-(r ^ 2 * (exp (-r * cosh t) * cos (ν * t)))) * hc)
    | (beta_reduce;
       linear_combination (r ^ 2 * (exp (-r * cosh t) * cos (ν * t))) * hc)

/-- The boundary term at `t = 0` vanishes. -/
theorem H_zero (ν r : ℝ) :
    ν * (exp (-r * cosh 0) * sin (ν * 0)) - r * sinh 0 * exp (-r * cosh 0) * cos (ν * 0) = 0 := by
  simp

end SteklovAudit.Foundations.KBesselIntegrand
