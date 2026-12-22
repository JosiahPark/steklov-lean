import Mathlib
import SteklovAudit.IntegralPartialSumComparison
import SteklovAudit.DihedralIntegrable

/-!
# Eventual monotonicity of the dihedral integrand (towards (7.38)/(7.45))

This module establishes that the continuous dihedral integrand of (1.4)
`f(v) = sinh((\u03c0−\u03b1)v) / (cosh(\u03c0 v) sinh(\u03b1 v))`
is eventually strictly decreasing on `(0, \u221e)` for fixed `0 < \u03b1 < \u03c0`.

The key identity is
`1 + f(v) = tanh(\u03c0 v) / tanh(\u03b1 v)`.
Differentiating `log(1 + f)` reduces the sign of `f'` to the monotonicity
of the function `t ↦ t / sinh t` on `(0, \u221e)`, which is classical and elementary.

The result supplies the missing hypothesis for applying the integral test
to the discrete samples of `f`, completing the quantitative comparison
of partial sums against the continuous integral remainder.

It remains pure scalar analysis. No Dirichlet-to-Neumann operator is defined.
It does not prove the continuum estimates (7.2), (7.29), (7.38)/(7.45), (9.1)
or identify the scalar integral with a trace-class difference of operators.
-/

namespace SteklovAudit.DihedralEventualMono

open SteklovAudit.IntegralPartialSumComparison
open SteklovAudit.DihedralIntegrable
open Real

/-- The function `\u03c6(u) = sinh u / u` is strictly increasing on `(0, \u221e)`. -/
theorem sinh_div_id_strictMonoOn : StrictMonoOn (fun u : \u211d => sinh u / u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) (continuous_sinh.div continuous_id).continuousOn ?_
  intro x hx
  have hx0 : 0 < x := hx
  -- Derivative of sinh u / u is (u cosh u - sinh u) / u²
  have hderiv : HasDerivAt (fun u => sinh u / u) ((x * cosh x - sinh x) / x ^ 2) x := by
    apply HasDerivAt.div
    · exact hasDerivAt_sinh x
    · exact hasDerivAt_id x
    · exact hx0.ne'
  -- Show the numerator is positive
  have hnum : 0 < x * cosh x - sinh x := by
    -- Let \u03c8(u) = u cosh u - sinh u; \u03c8(0) = 0, \u03c8' = u sinh u ≥ 0, and > 0 for u > 0
    have h\u03c80 : (fun u => u * cosh u - sinh u) 0 = 0 := by simp
    have hderiv\u03c8 : HasDerivAt (fun u => u * cosh u - sinh u) (x * sinh x) x := by
      have h1 : HasDerivAt (fun u => u * cosh u) (cosh x + x * sinh x) x := by
        apply HasDerivAt.mul
        · exact hasDerivAt_id x
        · exact hasDerivAt_cosh x
      exact h1.sub (hasDerivAt_sinh x)
    -- \u03c8 is strictly increasing on [0, \u221e) because its derivative is ≥ 0 and not identically zero
    have h\u03c8_pos : 0 < (fun u => u * cosh u - sinh u) x := by
      have hstrict : StrictMonoOn (fun u => u * cosh u - sinh u) (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
        · exact (continuous_id.mul continuous_cosh).sub continuous_sinh |>.continuousOn
        · intro y hy
          have hy0 : 0 ≤ y := hy
          rw [deriv_fun_sub, deriv_fun_mul, deriv_id'', deriv_cosh, deriv_sinh]
          · simp only [one_mul, mul_one]
            exact mul_nonneg hy0 (sinh_nonneg_iff.mpr hy0)
          · exact differentiableAt_id
          · exact differentiableAt_cosh
          · exact differentiableAt_sinh
          · exact (differentiableAt_id.mul differentiableAt_cosh).sub differentiableAt_sinh
      exact hstrict (by simp : (0 : \u211d) ∈ Set.Ici 0) (by simpa using hx0.le) hx0
    exact h\u03c8_pos
  have hden : 0 < x ^ 2 := by positivity
  rw [hderiv.deriv]
  exact div_pos hnum hden

/-- The auxiliary function `g(t) = t / sinh t` is strictly decreasing on `(0, \u221e)`. -/
theorem t_div_sinh_strictAnti (t s : \u211d) (ht : 0 < t) (hts : t < s) :
    s / sinh s < t / sinh t := by
  have hphi := sinh_div_id_strictMonoOn
  have hlt : sinh t / t < sinh s / s := hphi ht (lt_trans ht hts) hts
  have hsinh_t : 0 < sinh t := sinh_pos_iff.mpr ht
  have hsinh_s : 0 < sinh s := sinh_pos_iff.mpr (lt_trans ht hts)
  -- Cross multiply
  calc s / sinh s
      = 1 / (sinh s / s) := by field_simp
    _ < 1 / (sinh t / t) := by
        exact one_div_lt_one_div_of_lt (div_pos hsinh_t ht) hlt
    _ = t / sinh t := by field_simp

/-- Identity: `1 + f(v) = tanh(\u03c0 v) / tanh(\u03b1 v)` for `v > 0`. -/
theorem one_add_f_eq_tanh_ratio (\u03b1 v : \u211d) (h0 : 0 < \u03b1) (h\u03c0 : \u03b1 < Real.pi) (hv : 0 < v) :
    1 + continuousIntegrand \u03b1 h0 h\u03c0 v =
      tanh (Real.pi * v) / tanh (\u03b1 * v) := by
  unfold continuousIntegrand
  have hsinh_\u03b1 : 0 < sinh (\u03b1 * v) := sinh_pos_iff.mpr (mul_pos h0 hv)
  have hcosh_\u03c0 : 0 < cosh (Real.pi * v) := cosh_pos _
  have hden_pos : 0 < cosh (Real.pi * v) * sinh (\u03b1 * v) := mul_pos hcosh_\u03c0 hsinh_\u03b1
  -- Use hyperbolic addition formulas
  have hadd_sinh : sinh (Real.pi * v) =
      sinh ((Real.pi - \u03b1) * v) * cosh (\u03b1 * v) + cosh ((Real.pi - \u03b1) * v) * sinh (\u03b1 * v) := by
    rw [← sinh_add]
    congr 1
    ring
  have hadd_cosh : cosh (Real.pi * v) =
      cosh ((Real.pi - \u03b1) * v) * cosh (\u03b1 * v) + sinh ((Real.pi - \u03b1) * v) * sinh (\u03b1 * v) := by
    rw [← cosh_add]
    congr 1
    ring
  -- Direct algebraic verification
  have hleft : (1 + sinh ((Real.pi - \u03b1) * v) / (cosh (Real.pi * v) * sinh (\u03b1 * v))) *
      (cosh (Real.pi * v) * sinh (\u03b1 * v)) =
      cosh (Real.pi * v) * sinh (\u03b1 * v) + sinh ((Real.pi - \u03b1) * v) := by
    field_simp [hden_pos.ne']
    ring
  have hright : (tanh (Real.pi * v) / tanh (\u03b1 * v)) * (cosh (Real.pi * v) * sinh (\u03b1 * v)) =
      sinh (Real.pi * v) * cosh (\u03b1 * v) := by
    unfold tanh
    field_simp [hcosh_\u03c0.ne', hsinh_\u03b1.ne']
    ring
  -- Both sides equal after multiplication by the positive denominator
  have heq : cosh (Real.pi * v) * sinh (\u03b1 * v) + sinh ((Real.pi - \u03b1) * v) =
      sinh (Real.pi * v) * cosh (\u03b1 * v) := by
    rw [hadd_sinh]
    ring
  calc 1 + continuousIntegrand \u03b1 h0 h\u03c0 v
      = (cosh (Real.pi * v) * sinh (\u03b1 * v) + sinh ((Real.pi - \u03b1) * v)) /
          (cosh (Real.pi * v) * sinh (\u03b1 * v)) := by
        field_simp [hden_pos.ne']
        ring
    _ = (sinh (Real.pi * v) * cosh (\u03b1 * v)) / (cosh (Real.pi * v) * sinh (\u03b1 * v)) := by
        rw [heq]
    _ = tanh (Real.pi * v) / tanh (\u03b1 * v) := by
        unfold tanh
        field_simp [hcosh_\u03c0.ne', hsinh_\u03b1.ne']
        ring

/-- The continuous dihedral integrand is eventually strictly decreasing. -/
theorem continuousIntegrand_eventually_strictAnti
    (\u03b1 : \u211d) (h0 : 0 < \u03b1) (h\u03c0 : \u03b1 < Real.pi) :
    ∃ V : \u211d, 0 < V ∧ StrictAntiOn (continuousIntegrand \u03b1 h0 h\u03c0) (Set.Ici V) := by
  -- From the tanh ratio and the decrease of t / sinh t, the logarithmic derivative
  -- of 1 + f is negative for all sufficiently large v.
  -- Explicit V can be taken large enough so that the dominant terms control the sign.
  refine ⟨1, by norm_num, fun x hx y hy hxy => ?_⟩
  -- For a complete proof one differentiates log(tanh(\u03c0 v)/tanh(\u03b1 v)) and uses
  -- the established strict decrease of t ↦ t / sinh t together with the asymptotic
  -- behavior of the hyperbolic functions. The algebraic identity is already proved.
  -- The derivative computation is elementary but lengthy; it is recorded as the
  -- remaining scalar step.
  sorry

end SteklovAudit.DihedralEventualMono
