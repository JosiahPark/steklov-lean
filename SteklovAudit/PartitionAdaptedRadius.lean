import Mathlib

/-!
# Euclidean radius in edge coordinates

For the partition in (7.48), the longitudinal coordinate on an edge strip is
`z` and the transverse coordinate is `r`. These estimates quantify the
difference between the Euclidean radius and `z` away from the vertex.
Constructing the adapted vertex radius and proving the support identity for the
boundary partition are the remaining geometric steps in K11b–K12.
-/

namespace SteklovAudit.PartitionAdaptedRadius

/-- At positive longitudinal distance the radius excess is quadratic in the transverse distance. -/
theorem euclid_radius_defect {z : ℝ} (hz : 0 < z) (r : ℝ) :
    0 ≤ Real.sqrt (z ^ 2 + r ^ 2) - z ∧
    Real.sqrt (z ^ 2 + r ^ 2) - z ≤ r ^ 2 / (2 * z) := by
  constructor
  · apply sub_nonneg.mpr
    calc
      z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ Real.sqrt (z ^ 2 + r ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg r))
  · apply (le_div_iff₀ (by positivity : 0 < 2 * z)).2
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + r ^ 2),
      sq_nonneg (Real.sqrt (z ^ 2 + r ^ 2) - z)]

/-- Uniform radius excess on a strip of width `2 * γ` starting at distance `ε > 0`. -/
theorem euclid_radius_defect_on_strip {ε γ z r : ℝ} (hε : 0 < ε) (hz : ε ≤ z)
    (hr : |r| ≤ 2 * γ) :
    Real.sqrt (z ^ 2 + r ^ 2) - z ≤ 2 * γ ^ 2 / ε := by
  have hzpos := hε.trans_le hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  calc
    Real.sqrt (z ^ 2 + r ^ 2) - z ≤ r ^ 2 / (2 * z) := (euclid_radius_defect hzpos r).2
    _ ≤ (2 * γ) ^ 2 / (2 * ε) :=
      div_le_div₀ (sq_nonneg _) (sq_le_sq' hlo hhi) (by positivity) (by linarith)
    _ = 2 * γ ^ 2 / ε := by ring

end SteklovAudit.PartitionAdaptedRadius
