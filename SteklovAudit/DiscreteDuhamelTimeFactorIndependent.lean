import Mathlib

/-!
# Independent discrete Duhamel time-factor cumulative transfer (towards (7.29) from (7.2))

Self-contained discrete skeleton of the fixed-time cumulative transfer that retains
an explicit observation-time factor. On finite spectra the residual cumulative
difference is bounded by the total-mass majorant independently of L. Multiplying
by a fixed nonzero time factor |t| yields a uniform bound; relative to L the error
is eventually o(L) because the difference is eventually constant.

Does not import any module containing `sorry`. Purely finite-dimensional arithmetic.
Does not prove continuum (7.2), (7.29), (7.38)/(7.45), (9.1) or Theorem 11.1.
-/

namespace SteklovAudit.DiscreteDuhamelTimeFactorIndependent

open Finset

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

structure FiniteSpectralData where
  a : n → ℝ
  b : m → ℝ
  ha : ∀ i, 0 ≤ a i
  hb : ∀ j, 0 ≤ b j

noncomputable def localCount (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) : ℝ :=
  ∑ i, if D.a i ≤ L then q i ^ 2 else 0

noncomputable def modelCount (D : FiniteSpectralData n m) (L : ℝ) (r : m → ℝ) : ℝ :=
  ∑ j, if D.b j ≤ L then r j ^ 2 else 0

def totalMassQ (q : n → ℝ) : ℝ := ∑ i, q i ^ 2

def totalMassR (r : m → ℝ) : ℝ := ∑ j, r j ^ 2

theorem residual_diff_le_total_masses
    (D : FiniteSpectralData n m) (L : ℝ) (q : n → ℝ) (r : m → ℝ) :
    |localCount D L q - modelCount D L r| ≤ totalMassQ q + totalMassR r := by
  have h1 : localCount D L q ≤ totalMassQ q := by
    unfold localCount totalMassQ
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> try exact le_rfl
    exact sq_nonneg _
  have h2 : modelCount D L r ≤ totalMassR r := by
    unfold modelCount totalMassR
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> try exact le_rfl
    exact sq_nonneg _
  have h3 : 0 ≤ localCount D L q := by
    unfold localCount
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> exact sq_nonneg _
  have h4 : 0 ≤ modelCount D L r := by
    unfold modelCount
    apply Finset.sum_nonneg
    intro j _
    split_ifs <;> exact sq_nonneg _
  exact abs_sub_le_of_nonneg_of_le h3 h4 h1 h2

/-- Retaining the time factor: |t| times residual ≤ |t| times total mass. -/
theorem time_factor_controls_residual
    (D : FiniteSpectralData n m) (t L : ℝ) (q : n → ℝ) (r : m → ℝ) :
    |t| * |localCount D L q - modelCount D L r|
      ≤ |t| * (totalMassQ q + totalMassR r) := by
  exact mul_le_mul_of_nonneg_left (residual_diff_le_total_masses D L q r) (abs_nonneg t)

/-- For any fixed nonzero observation time the residual is eventually o(L)
    (because it is bounded by a constant). -/
theorem discrete_duhamel_eventual_oL
    (D : FiniteSpectralData n m) (q : n → ℝ) (r : m → ℝ) (t : ℝ)
    (ht : t ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀,
      |localCount D L q - modelCount D L r| ≤ ε * |L| := by
  let C := totalMassQ q + totalMassR r
  use (C + 1) / ε
  intro L hL
  have hbound : |localCount D L q - modelCount D L r| ≤ C := residual_diff_le_total_masses D L q r
  have hC : C ≤ ε * L := by
    have hpos : 0 ≤ L := by
      calc 0 ≤ (C + 1) / ε := by positivity
        _ ≤ L := hL
    calc C ≤ C + 1 := by linarith
      _ = ε * ((C + 1) / ε) := by field_simp [hε.ne']
      _ ≤ ε * L := mul_le_mul_of_nonneg_left hL (le_of_lt hε)
  exact le_trans hbound hC

/-- Non-vacuous witness. -/
theorem discrete_duhamel_nonvacuous :
    ∃ (D : FiniteSpectralData (Fin 1) (Fin 1)) (q r : Fin 1 → ℝ) (t : ℝ),
      t ≠ 0 ∧
      ∀ ε > 0, ∃ L₀, ∀ L ≥ L₀,
        |localCount D L q - modelCount D L r| ≤ ε * |L| := by
  refine ⟨{ a := fun _ => 1, b := fun _ => 1, ha := fun _ => by norm_num, hb := fun _ => by norm_num },
          fun _ => 1, fun _ => 1, 1, by norm_num, ?_⟩
  intro ε hε
  exact discrete_duhamel_eventual_oL _ _ _ _ (by norm_num) ε hε

end SteklovAudit.DiscreteDuhamelTimeFactorIndependent
