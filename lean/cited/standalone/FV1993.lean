import Mathlib

/-!
# Foster–Viswanathan (1993) One-Period Kyle Exact Bounds

Bonus formalization of the benchmark jump ratios in the one-period Gaussian Kyle
market (`tiimi/julkaisu/bet-m5/exact-sup/REPORT.md`, corrected per
`tiimi/julkaisu/bet-m5/verify-exact-sup/REPORT.md`):

`R_{i,j}^{FV} = (j + 2)² / (i (i + 1)²) - 1 / (i + 1)`.

Main results:
- `R_FV 1 0 = 1 / 2` (attained at `V₁ = S`).
- For `i ≥ 2`, `R_FV i 0 = (4 - i(i+1)) / (i(i+1)²) ≤ -2 / (i(i+1)²) < 0`.
  (In particular, the earlier draft bound `≤ -1/9` fails at `i = 8`, where
  `R_FV 8 0 = -17/162 > -1/9`.)
- For `1 ≤ j < i`, `R_FV i j ≤ 1 / 6`, attained at `(i, j) = (2, 1)`.
-/

namespace Fama.Core3.Reversal

/-- Dimensionless disclosure-reversal jump ratio in Foster–Viswanathan (1993). -/
noncomputable def R_FV (i j : ℕ) : ℝ :=
  ((j + 2 : ℝ) ^ 2) / ((i : ℝ) * ((i + 1 : ℝ) ^ 2)) - 1 / ((i + 1 : ℝ))

/-- Exit-to-zero ratio for `i = 1, j = 0`: `R_{1,0}^{FV} = 1/2`. -/
theorem R_FV_one_zero : R_FV 1 0 = 1 / 2 := by
  unfold R_FV
  norm_num

/-- Exact algebraic form for `j = 0, i ≥ 1`. -/
theorem R_FV_i_zero_eq {i : ℕ} (hi : 1 ≤ i) :
    R_FV i 0 = (4 - (i : ℝ) * ((i : ℝ) + 1)) / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hi1_pos : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  unfold R_FV
  push_cast
  field_simp [hi_pos.ne', hi1_pos.ne']
  ring

/-- Corrected upper bound for `j = 0, i ≥ 2`: `R_{i,0}^{FV} ≤ -2 / (i(i+1)²)`. -/
theorem R_FV_i_zero_le {i : ℕ} (hi : 2 ≤ i) :
    R_FV i 0 ≤ -2 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) := by
  rw [R_FV_i_zero_eq (by omega)]
  have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hden_pos : 0 < (i : ℝ) * ((i : ℝ) + 1) ^ 2 := by positivity
  apply div_le_div_of_nonneg_right _ hden_pos.le
  nlinarith

/-- Strict negativity for `j = 0, i ≥ 2`: `R_{i,0}^{FV} < 0`. -/
theorem R_FV_i_zero_neg {i : ℕ} (hi : 2 ≤ i) : R_FV i 0 < 0 := by
  have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hden_pos : 0 < (i : ℝ) * ((i : ℝ) + 1) ^ 2 := by positivity
  have hneg : -2 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hden_pos
  exact lt_of_le_of_lt (R_FV_i_zero_le hi) hneg

/-- Counterexample note: `R_{8,0}^{FV} = -17/162 > -1/9`. -/
theorem R_FV_eight_zero : R_FV 8 0 = -17 / 162 := by
  unfold R_FV
  norm_num

theorem R_FV_eight_zero_gt_neg_one_ninth : (-1 / 9 : ℝ) < R_FV 8 0 := by
  rw [R_FV_eight_zero]
  norm_num

/-- Sharp attainment for `1 ≤ j < i` at `(i, j) = (2, 1)`. -/
theorem R_FV_two_one : R_FV 2 1 = 1 / 6 := by
  unfold R_FV
  norm_num

/-- Upper bound for `1 ≤ j < i`: `R_{i,j}^{FV} ≤ 1/6`.
For `i = j + 1`, `R_{j+1,j}^{FV} = 1/((j+1)(j+2)) ≤ 1/6`;
for `i ≥ j + 2`, `R_{i,j}^{FV} ≤ 0 < 1/6`. -/
theorem R_FV_case3_le {i j : ℕ} (hj : 1 ≤ j) (hij : j < i) :
    R_FV i j ≤ 1 / 6 := by
  have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  unfold R_FV
  by_cases heq : i = j + 1
  · subst heq
    push_cast
    have h12 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [h12]
    have hj1p : (0 : ℝ) < (j : ℝ) + 1 := by linarith
    have hj2p : (0 : ℝ) < (j : ℝ) + 2 := by linarith
    have h1' : ((j : ℝ) + 2) ^ 2 / (((j : ℝ) + 1) * ((j : ℝ) + 2) ^ 2) =
        1 / ((j : ℝ) + 1) := by
      field_simp [hj2p.ne']
    have hdiff : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) ≤ 1 / 6 := by
      rw [div_sub_div _ _ hj1p.ne' hj2p.ne']
      rw [div_le_div_iff₀ (mul_pos hj1p hj2p) (by norm_num)]
      nlinarith
    linarith [h1', hdiff]
  · have hji2 : (j : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (show j + 2 ≤ i by omega)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
    have hi1p : (0 : ℝ) < (i : ℝ) + 1 := by linarith
    have hden_pos : 0 < (i : ℝ) * ((i : ℝ) + 1) ^ 2 := by positivity
    have hsq : ((j : ℝ) + 2) ^ 2 ≤ (i : ℝ) * ((i : ℝ) + 1) := by nlinarith
    have hle_zero : ((j : ℝ) + 2) ^ 2 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) - 1 / ((i : ℝ) + 1) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ hden_pos hi1p]
      nlinarith
    linarith

end Fama.Core3.Reversal
