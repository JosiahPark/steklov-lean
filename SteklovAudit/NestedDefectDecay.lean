import Mathlib
import SteklovAudit.NestedCutoffsFinite
import SteklovAudit.ReviewCandidates

/-!
# Energy lost between nested cutoffs

The squared Frobenius energy in the shell between successive orthogonal
projections is exactly the drop in retained energy. Hence the shell energies
telescope on every finite block. If each shell captures a fixed fraction of
the retained energy, that energy and its finite sums obey geometric bounds.
Establishing such capture for the continuum cutoffs in (7.2) and (9.1) remains open.
-/

namespace SteklovAudit.NestedDefectDecay

open SteklovAudit.NestedCutoffsFinite
open SteklovAudit.ReviewCandidates (trace_gram)

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℝ} {θ : ℝ}

/-- Squared Frobenius energy of the retained defect. -/
noncomputable def localizedDefectSq (G : NestedGoodCutoffs K θ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, (G.P k * K) i j ^ 2

/-- Squared Frobenius energy of the part removed between successive scales. -/
noncomputable def shellEnergy (G : NestedGoodCutoffs K θ) (k : ℕ) : ℝ :=
  ∑ i, ∑ j, ((G.P k - G.P (k + 1)) * K) i j ^ 2

omit [DecidableEq n] in
/-- The trace formula for projected energy is linear in the orthogonal projection. -/
theorem projected_energy_trace (P K : Matrix n n ℝ)
    (hsym : P.transpose = P) (hidem : P * P = P) :
    (∑ i, ∑ j, (P * K) i j ^ 2) = Matrix.trace (K.transpose * P * K) := by
  rw [← trace_gram, Matrix.transpose_mul, hsym]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc P P, hidem]

/-- Orthogonal nesting gives the exact one-step energy loss. -/
theorem shell_energy_eq_drop (G : NestedGoodCutoffs K θ) (k : ℕ) :
    shellEnergy G k = localizedDefectSq G k - localizedDefectSq G (k + 1) := by
  have hrev := congrArg Matrix.transpose (G.hnested k)
  simp only [Matrix.transpose_mul, G.hP_sym] at hrev
  have hsym : (G.P k - G.P (k + 1)).transpose = G.P k - G.P (k + 1) := by
    simp only [Matrix.transpose_sub, G.hP_sym]
  have hidem : (G.P k - G.P (k + 1)) * (G.P k - G.P (k + 1)) =
      G.P k - G.P (k + 1) := by
    simp only [sub_mul, mul_sub, G.hP_idem, G.hnested, hrev, sub_self, sub_zero]
  unfold shellEnergy localizedDefectSq
  rw [projected_energy_trace _ _ hsym hidem, mul_sub, sub_mul, Matrix.trace_sub,
    projected_energy_trace _ _ (G.hP_sym k) (G.hP_idem k),
    projected_energy_trace _ _ (G.hP_sym (k + 1)) (G.hP_idem (k + 1))]

/-- Total energy removed over a block equals its initial energy minus its final energy. -/
theorem shell_energy_block (G : NestedGoodCutoffs K θ) (a m : ℕ) :
    (∑ j ∈ Finset.range m, shellEnergy G (a + j)) =
      localizedDefectSq G a - localizedDefectSq G (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, shell_energy_eq_drop, Nat.add_succ]
    abel

/-- A fixed fraction removed by the shell is equivalent to a one-step contraction. -/
theorem shell_capture_iff_step (G : NestedGoodCutoffs K θ) (ρ : ℝ) (k : ℕ) :
    (1 - ρ) * localizedDefectSq G k ≤ shellEnergy G k ↔
      localizedDefectSq G (k + 1) ≤ localizedDefectSq G k * ρ := by
  rw [shell_energy_eq_drop, sub_mul, one_mul, mul_comm ρ]
  constructor <;> intro h <;> linarith only [h]

/-- Iterating shell capture gives decay from any starting scale. -/
theorem localized_defect_le_geometric (G : NestedGoodCutoffs K θ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hcapture : ∀ k, (1 - ρ) * localizedDefectSq G k ≤ shellEnergy G k) (a j : ℕ) :
    localizedDefectSq G (a + j) ≤ localizedDefectSq G a * ρ ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      localizedDefectSq G (a + (j + 1)) ≤ localizedDefectSq G (a + j) * ρ :=
        (shell_capture_iff_step G ρ (a + j)).mp (hcapture (a + j))
      _ ≤ (localizedDefectSq G a * ρ ^ j) * ρ := mul_le_mul_of_nonneg_right ih hρ
      _ = _ := by rw [pow_succ, mul_assoc]

/-- A finite block of actual localized energies satisfies the finite geometric bound. -/
theorem localized_defect_block_bound (G : NestedGoodCutoffs K θ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcapture : ∀ k, (1 - ρ) * localizedDefectSq G k ≤ shellEnergy G k) (a m : ℕ) :
    (∑ j ∈ Finset.range m, localizedDefectSq G (a + j)) ≤
      localizedDefectSq G a * (1 - ρ ^ m) / (1 - ρ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range m, localizedDefectSq G a * ρ ^ j :=
      Finset.sum_le_sum fun j _ => localized_defect_le_geometric G hρ hcapture a j
    _ = _ := by
      rw [← Finset.mul_sum]
      apply (eq_div_iff (sub_pos.mpr hρ1).ne').2
      rw [mul_assoc, geom_sum_mul_neg]

end SteklovAudit.NestedDefectDecay
