/-
CubicInsiderCapCore: the finite algebra behind the insider cap in the precise-research
limit of the independent-signals model (theorem `ji:thm:limit`, Edition v38.0).

The limits of revenue, execution share and research bill are inputs here; they are not
derived in this file. Proved: the net payoff built from those limits equals the displayed
rational function with numerator `-6N^3 + 22N^2 - N + 1`, the numerator takes the values
39 and 34 at N = 2, 3, it is negative for every integer N >= 4, and it decreases from
N = 3 on.
-/
import Mathlib

namespace FamaV390.CubicCap

/-- The cubic of the precise-research limit. -/
def cubic (N : ℤ) : ℤ := -6 * N ^ 3 + 22 * N ^ 2 - N + 1

theorem cubic_two : cubic 2 = 39 := by norm_num [cubic]

theorem cubic_three : cubic 3 = 34 := by norm_num [cubic]

theorem cubic_four : cubic 4 = -35 := by norm_num [cubic]

theorem cubic_neg {N : ℤ} (hN : 4 ≤ N) : cubic N < 0 := by
  unfold cubic
  nlinarith [mul_nonneg (sq_nonneg N) (sub_nonneg.mpr hN)]

/-- Among integers `N >= 2`, the cubic is positive exactly at `N = 2, 3`. -/
theorem cubic_pos_iff {N : ℤ} (hN : 2 ≤ N) : 0 < cubic N ↔ N ≤ 3 := by
  constructor
  · intro h
    by_contra hc
    exact absurd (cubic_neg (N := N) (by omega)) (by omega)
  · intro h
    obtain rfl | rfl : N = 2 ∨ N = 3 := by omega
    · rw [cubic_two]; norm_num
    · rw [cubic_three]; norm_num

theorem cubic_succ_lt {N : ℤ} (hN : 3 ≤ N) : cubic (N + 1) < cubic N := by
  unfold cubic
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hN)]

/-- Limit of the execution share `ξ`. -/
noncomputable def xiLim (N : ℝ) : ℝ := 3 * (N - 1) / (4 * (2 * N - 1))

/-- Limit of the research bill `χτ`, in units of `σ√Σ`. -/
noncomputable def billLim (N : ℝ) : ℝ :=
  (N - 1) * (10 * N ^ 2 - 4 * N + 1) / (8 * N ^ 2 * (N + 1) * (2 * N - 1))

/-- Net payoff per insider in units of `σ√Σ`: `βΩ(1 - 2ξ) - χτ` with `βΩ -> 1/N`. -/
noncomputable def netLim (N : ℝ) : ℝ := 1 / N * (1 - 2 * xiLim N) - billLim N

theorem revenue_after_execution {N : ℝ} (hN : 1 ≤ N) :
    1 / N * (1 - 2 * xiLim N) = (N + 1) / (2 * N * (2 * N - 1)) := by
  have h0 : N ≠ 0 := by positivity
  have h1 : 2 * N - 1 ≠ 0 := by intro h; linarith
  have e : 1 - 2 * xiLim N = (N + 1) / (2 * (2 * N - 1)) := by
    unfold xiLim
    rw [eq_div_iff (mul_ne_zero two_ne_zero h1), sub_mul, one_mul,
      show 2 * (3 * (N - 1) / (4 * (2 * N - 1))) * (2 * (2 * N - 1))
          = 3 * (N - 1) * (4 * (2 * N - 1)) / (4 * (2 * N - 1)) by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero four_ne_zero h1)]
    ring
  rw [e, div_mul_div_comm, one_mul]
  congr 1
  ring

theorem netLim_eq {N : ℝ} (hN : 1 ≤ N) :
    netLim N = (-6 * N ^ 3 + 22 * N ^ 2 - N + 1) / (8 * N ^ 2 * (N + 1) * (2 * N - 1)) := by
  have h0 : N ≠ 0 := by positivity
  have h1 : 2 * N - 1 ≠ 0 := by intro h; linarith
  have h2 : N + 1 ≠ 0 := by positivity
  unfold netLim billLim
  rw [revenue_after_execution hN]
  field_simp
  ring

theorem netLim_eq_cubic {N : ℤ} (hN : 1 ≤ N) :
    netLim (N : ℝ) =
      (cubic N : ℝ) / (8 * (N : ℝ) ^ 2 * ((N : ℝ) + 1) * (2 * (N : ℝ) - 1)) := by
  rw [netLim_eq (by exact_mod_cast hN)]
  simp [cubic]

theorem den_pos {N : ℝ} (hN : 1 ≤ N) : 0 < 8 * N ^ 2 * (N + 1) * (2 * N - 1) := by
  have h1 : (0 : ℝ) < 2 * N - 1 := by linarith
  positivity

/-- With positive scale `σ√Σ`, the limiting net payoff is negative for four or more insiders. -/
theorem scaled_net_neg {c : ℝ} (hc : 0 < c) {N : ℤ} (hN : 4 ≤ N) : c * netLim N < 0 := by
  rw [netLim_eq_cubic (by omega)]
  have hcub : (cubic N : ℝ) < 0 := by exact_mod_cast cubic_neg hN
  exact mul_neg_of_pos_of_neg hc
    (div_neg_of_neg_of_pos hcub (den_pos (by exact_mod_cast (by omega : (1 : ℤ) ≤ N))))

theorem scaled_net_pos {c : ℝ} (hc : 0 < c) {N : ℤ} (hN : N = 2 ∨ N = 3) :
    0 < c * netLim N := by
  have h2 : 2 ≤ N := by omega
  rw [netLim_eq_cubic (by omega)]
  have hcub : (0 : ℝ) < cubic N := by
    exact_mod_cast (cubic_pos_iff h2).mpr (by omega)
  exact mul_pos hc
    (div_pos hcub (den_pos (by exact_mod_cast (by omega : (1 : ℤ) ≤ N))))

end FamaV390.CubicCap
