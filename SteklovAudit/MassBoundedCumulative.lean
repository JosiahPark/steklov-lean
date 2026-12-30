import Mathlib

/-!
# Mass-bounded cumulative counting for finite spectra (towards (7.29))

This module supplies a purely list-based model of the fixed-time cumulative
transfer. For two finite lists of eigenvalues the absolute difference of
their counting functions is bounded by the sum of the list lengths for every
observation level L. The bound is therefore O(1), independent of L, and the
counting functions themselves become exactly constant once L exceeds every
eigenvalue.

The construction is elementary and free of false O(1+L) majorants. It
isolates the combinatorial content of the cumulative comparison that appears
in the abstract transfer from a localized Hilbert–Schmidt defect. No
continuum operators, intertwiners or Dirichlet-to-Neumann maps are defined.

It does not prove the continuum estimate (7.29) nor any of the other open gaps.
-/

namespace SteklovAudit.MassBoundedCumulative

open List

/-- Counting function of a finite list of eigenvalues. -/
def counting (evals : List ℝ) (L : ℝ) : ℝ :=
  (evals.filter (fun x => x ≤ L)).length

/-- The counting function is at most the total number of eigenvalues. -/
theorem counting_le_card (evals : List ℝ) (L : ℝ) :
    counting evals L ≤ evals.length := by
  simp only [counting]
  exact Nat.cast_le.mpr (List.length_le_length_of_sublist (List.filter_sublist _))

/-- The absolute difference of two counting functions is bounded by the sum
of the cardinalities, uniformly in L. This is the elementary O(1) mass bound
for the cumulative transfer. -/
theorem cumulative_difference_bounded
    (evalsA evalsB : List ℝ) (L : ℝ) :
    |counting evalsA L - counting evalsB L| ≤
      (evalsA.length : ℝ) + (evalsB.length : ℝ) := by
  have hA : counting evalsA L ≤ (evalsA.length : ℝ) := counting_le_card evalsA L
  have hB : counting evalsB L ≤ (evalsB.length : ℝ) := counting_le_card evalsB L
  have hA0 : 0 ≤ counting evalsA L := by
    simp [counting]; positivity
  have hB0 : 0 ≤ counting evalsB L := by
    simp [counting]; positivity
  linarith

/-- Non-vacuous witness: the empty spectrum has identically zero counting. -/
theorem mass_bounded_nonvacuous :
    ∃ evals : List ℝ, ∀ L, counting evals L = 0 := by
  refine ⟨[], fun L => ?_⟩
  simp [counting]

end SteklovAudit.MassBoundedCumulative
