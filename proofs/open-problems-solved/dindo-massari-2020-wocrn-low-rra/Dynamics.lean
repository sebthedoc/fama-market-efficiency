import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dynamics lemmas for the Dindo–Massari (2020) Theorem 2 (`γ = 1/100`) counterexample

Proves the deterministic and analytic building blocks of Sections 2–5 of `PROOF.md`
(zero `sorry`, no new axioms, no assumed theorems). Does NOT touch `Certificate.lean`
or `Existence.lean`.
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-- Inverse risk aversion `m = 1/γ = 100`. -/
def mExp : ℕ := 100

private lemma mExp_ne_zero : mExp ≠ 0 := by
  unfold mExp; omega

/-- Normalized drift factor `g(r) = (1/2 - r) / (r (1 - r))`. -/
noncomputable def gFactor (r : ℝ) : ℝ :=
  (1 / 2 - r) / (r * (1 - r))

/-- Scaling factor `k = 0.8 / γ = 80`. -/
def kScale : ℝ := 80

/-- Explicit 3-piece linear, continuous, non-positive, 35-Lipschitz corrector `H(z)`. -/
noncomputable def Hcorr (z : ℝ) : ℝ :=
  10 * min 0 (z - 2 / 25) + 25 * max (-2 / 25) (min 0 (z - 2 / 25))

/-- Belief of relying agent 1 (`π₁ = 1/10`) in state `u`. -/
noncomputable def p1U (abar r : ℝ) : ℝ := (1 - abar) * r + abar * (1 / 10)

/-- Belief of relying agent 2 (`π₂ = 9/10`) in state `u`. -/
noncomputable def p2U (abar r : ℝ) : ℝ := (1 - abar) * r + abar * (9 / 10)

/-- Pricing function for general exponent `m : ℕ`. -/
noncomputable def PsiM (m : ℕ) (abar : ℝ) (φ : Fin 3 → ℝ) (r : ℝ) : ℝ :=
  φ 0 * ((p1U abar r / r) ^ m - ((1 - p1U abar r) / (1 - r)) ^ m) +
  φ 1 * ((p2U abar r / r) ^ m - ((1 - p2U abar r) / (1 - r)) ^ m) +
  φ 2 * (((2 / 5 : ℝ) / r) ^ m - ((3 / 5 : ℝ) / (1 - r)) ^ m)

/-! ### 1. Properties of the 3-piece linear corrector `Hcorr` -/

theorem Hcorr_nonpos (z : ℝ) : Hcorr z ≤ 0 := by
  unfold Hcorr
  have h1 : min 0 (z - 2 / 25) ≤ 0 := min_le_left _ _
  have h2 : max (-2 / 25) (min 0 (z - 2 / 25)) ≤ 0 := by
    apply max_le <;> linarith
  linarith

theorem Hcorr_eq_zero_of_ge {z : ℝ} (hz : 2 / 25 ≤ z) : Hcorr z = 0 := by
  unfold Hcorr
  have hmin : min 0 (z - 2 / 25) = 0 := min_eq_left (by linarith)
  rw [hmin, max_eq_right (by norm_num)]
  norm_num

theorem Hcorr_eq_of_lt_zero {z : ℝ} (hz : z < 0) : Hcorr z = 10 * (z - 2 / 25) - 2 := by
  unfold Hcorr
  have h1 : min 0 (z - 2 / 25) = z - 2 / 25 := min_eq_right (by linarith)
  have h2 : max (-2 / 25) (z - 2 / 25) = -2 / 25 := max_eq_left (by linarith)
  rw [h1, h2]
  ring

theorem Hcorr_eq_of_mem_Ico {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 2 / 25) :
    Hcorr z = 35 * (z - 2 / 25) := by
  unfold Hcorr
  have hm : min 0 (z - 2 / 25) = z - 2 / 25 := min_eq_right (by linarith)
  have hM : max (-2 / 25) (z - 2 / 25) = z - 2 / 25 := max_eq_right (by linarith)
  rw [hm, hM]
  ring

/-- `Hcorr` is globally 35-Lipschitz on `ℝ`. -/
theorem Hcorr_abs_sub_le (x y : ℝ) : |Hcorr x - Hcorr y| ≤ 35 * |x - y| := by
  have hmin : |min 0 (x - 2 / 25) - min 0 (y - 2 / 25)| ≤ |x - y| := by
    have := abs_min_sub_min_le_max (0 : ℝ) (x - 2 / 25) 0 (y - 2 / 25)
    simpa [sub_sub_sub_cancel_right] using this
  have hmax : |max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25))| ≤
      |min 0 (x - 2 / 25) - min 0 (y - 2 / 25)| := by
    have := abs_max_sub_max_le_max (-2 / 25 : ℝ) (min 0 (x - 2 / 25)) (-2 / 25) (min 0 (y - 2 / 25))
    simpa using this
  have htri : |Hcorr x - Hcorr y| ≤
      10 * |min 0 (x - 2 / 25) - min 0 (y - 2 / 25)| +
      25 * |max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25))| := by
    unfold Hcorr
    have : (10 * min 0 (x - 2 / 25) + 25 * max (-2 / 25) (min 0 (x - 2 / 25))) -
           (10 * min 0 (y - 2 / 25) + 25 * max (-2 / 25) (min 0 (y - 2 / 25))) =
           10 * (min 0 (x - 2 / 25) - min 0 (y - 2 / 25)) +
           25 * (max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25))) := by ring
    rw [this]
    calc |10 * (min 0 (x - 2 / 25) - min 0 (y - 2 / 25)) +
          25 * (max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25)))|
        ≤ |10 * (min 0 (x - 2 / 25) - min 0 (y - 2 / 25))| +
          |25 * (max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25)))| :=
          abs_add_le _ _
      _ = 10 * |min 0 (x - 2 / 25) - min 0 (y - 2 / 25)| +
          25 * |max (-2 / 25) (min 0 (x - 2 / 25)) - max (-2 / 25) (min 0 (y - 2 / 25))| := by
          simp [abs_mul]
  linarith

/-! ### 2. Price uniqueness and range (Lemma 1) -/

/-- Generalized monotonicity for any nonzero exponent `m : ℕ`. -/
private lemma pow_term_strictAnti {m : ℕ} (hm : m ≠ 0) {a π r₁ r₂ : ℝ}
    (ha0' : 0 < a) (ha1' : a ≤ 1) (hπ0 : 0 < π) (hπ1 : π < 1)
    (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) (hlt : r₁ < r₂) :
    let p := fun r => (1 - a) * r + a * π
    ((p r₂ / r₂) ^ m - ((1 - p r₂) / (1 - r₂)) ^ m) <
    ((p r₁ / r₁) ^ m - ((1 - p r₁) / (1 - r₁)) ^ m) := by
  intro p
  have h1 : p r₂ / r₂ < p r₁ / r₁ := by
    have hEq : ∀ r, 0 < r → p r / r = (1 - a) + a * π / r := fun r hr => by
      dsimp [p]; field_simp
    rw [hEq r₂ hr₂.1, hEq r₁ hr₁.1]
    linarith [div_lt_div_of_pos_left (mul_pos ha0' hπ0) hr₁.1 hlt]
  have h2 : (1 - p r₁) / (1 - r₁) < (1 - p r₂) / (1 - r₂) := by
    have hEq : ∀ r, r < 1 → (1 - p r) / (1 - r) = (1 - a) + a * (1 - π) / (1 - r) := fun r hr => by
      dsimp [p]
      have hne : 1 - r ≠ 0 := by linarith
      field_simp
      ring
    rw [hEq r₁ hr₁.2, hEq r₂ hr₂.2]
    have hpos_num : 0 < a * (1 - π) := mul_pos ha0' (by linarith)
    linarith [div_lt_div_of_pos_left hpos_num (by linarith [hr₂.2] : 0 < 1 - r₂)
                (by linarith [hlt] : 1 - r₂ < 1 - r₁)]
  have hp2_nn : 0 ≤ p r₂ := by dsimp [p]; nlinarith [hr₂.1]
  have h1p1_nn : 0 ≤ 1 - p r₁ := by dsimp [p]; nlinarith [hr₁.2]
  have hpow1 : (p r₂ / r₂) ^ m < (p r₁ / r₁) ^ m :=
    pow_lt_pow_left₀ h1 (div_nonneg hp2_nn hr₂.1.le) hm
  have hpow2 : ((1 - p r₁) / (1 - r₁)) ^ m < ((1 - p r₂) / (1 - r₂)) ^ m :=
    pow_lt_pow_left₀ h2 (div_nonneg h1p1_nn (by linarith [hr₁.2])) hm
  exact sub_lt_sub hpow1 hpow2

/-- For any nonzero `m : ℕ`, `φ_i ≥ 0`, `∑ φ_i = 1`, `0 < abar ≤ 1`,
`PsiM m abar φ` is strictly decreasing on `(0, 1)`. -/
theorem PsiM_strictAntiOn {m : ℕ} (hm : m ≠ 0) {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 1)
    {φ : Fin 3 → ℝ} (hφ0 : ∀ i, 0 ≤ φ i) (hsum : (∑ i : Fin 3, φ i) = 1) :
    StrictAntiOn (PsiM m abar φ) (Set.Ioo 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hle0 : (p1U abar r₂ / r₂) ^ m - ((1 - p1U abar r₂) / (1 - r₂)) ^ m <
              (p1U abar r₁ / r₁) ^ m - ((1 - p1U abar r₁) / (1 - r₁)) ^ m :=
    pow_term_strictAnti hm ha0 ha1 (by norm_num) (by norm_num) hr₁ hr₂ hlt
  have hle1 : (p2U abar r₂ / r₂) ^ m - ((1 - p2U abar r₂) / (1 - r₂)) ^ m <
              (p2U abar r₁ / r₁) ^ m - ((1 - p2U abar r₁) / (1 - r₁)) ^ m :=
    pow_term_strictAnti hm ha0 ha1 (by norm_num) (by norm_num) hr₁ hr₂ hlt
  have hle2 : ((2 / 5 : ℝ) / r₂) ^ m - ((3 / 5 : ℝ) / (1 - r₂)) ^ m <
              ((2 / 5 : ℝ) / r₁) ^ m - ((3 / 5 : ℝ) / (1 - r₁)) ^ m := by
    have ht2 := pow_term_strictAnti hm (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1) hr₁ hr₂ hlt
    simpa [show (1 - (1 : ℝ)) * r₂ + 1 * (2 / 5) = 2 / 5 by ring,
           show (1 - (1 : ℝ)) * r₁ + 1 * (2 / 5) = 2 / 5 by ring,
           show (1 : ℝ) - 2 / 5 = 3 / 5 by norm_num] using ht2
  have hsum3 : φ 0 + φ 1 + φ 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  have hex : 0 < φ 0 ∨ 0 < φ 1 ∨ 0 < φ 2 := by
    by_contra h
    push Not at h
    linarith [hφ0 0, hφ0 1, hφ0 2]
  unfold PsiM
  rcases hex with h0 | h1 | h2
  · have := mul_lt_mul_of_pos_left hle0 h0
    have := mul_le_mul_of_nonneg_left hle1.le (hφ0 1)
    have := mul_le_mul_of_nonneg_left hle2.le (hφ0 2)
    linarith
  · have := mul_le_mul_of_nonneg_left hle0.le (hφ0 0)
    have := mul_lt_mul_of_pos_left hle1 h1
    have := mul_le_mul_of_nonneg_left hle2.le (hφ0 2)
    linarith
  · have := mul_le_mul_of_nonneg_left hle0.le (hφ0 0)
    have := mul_le_mul_of_nonneg_left hle1.le (hφ0 1)
    have := mul_lt_mul_of_pos_left hle2 h2
    linarith

/-- For `φ_i ≥ 0`, `∑ φ_i = 1`, `0 < abar ≤ 1`, `Psi abar φ` is strictly decreasing on `(0, 1)`. -/
theorem Psi_strictAntiOn {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 1)
    {φ : Fin 3 → ℝ} (hφ0 : ∀ i, 0 ≤ φ i) (hsum : (∑ i : Fin 3, φ i) = 1) :
    StrictAntiOn (PsiM mExp abar φ) (Set.Ioo 0 1) :=
  PsiM_strictAntiOn mExp_ne_zero ha0 ha1 hφ0 hsum

/-- At `r = 1/10`, `PsiM m abar φ (1/10) > 0` whenever `φ 1 > 0 ∨ φ 2 > 0`. -/
theorem PsiM_one_tenth_pos {m : ℕ} (hm : m ≠ 0) {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 1)
    {φ : Fin 3 → ℝ} (hφ0 : ∀ i, 0 ≤ φ i) (hpos : 0 < φ 1 ∨ 0 < φ 2) :
    0 < PsiM m abar φ (1 / 10) := by
  unfold PsiM p1U p2U
  have h0 : ((1 - abar) * (1 / 10) + abar * (1 / 10)) / (1 / 10) = 1 := by ring
  have h0' : (1 - ((1 - abar) * (1 / 10) + abar * (1 / 10))) / (1 - (1 / 10)) = 1 := by ring
  have h1a : 1 < ((1 - abar) * (1 / 10) + abar * (9 / 10)) / (1 / 10) := by
    have : ((1 - abar) * (1 / 10) + abar * (9 / 10)) / (1 / 10) = 1 + 8 * abar := by ring
    linarith
  have h1b : (1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10)) < 1 := by
    have : (1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10)) = 1 - 8 / 9 * abar := by ring
    linarith
  have h1b_nn : 0 ≤ (1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10)) := by
    have : (1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10)) = 1 - 8 / 9 * abar := by ring
    linarith
  have hp1 : 1 < (((1 - abar) * (1 / 10) + abar * (9 / 10)) / (1 / 10)) ^ m :=
    one_lt_pow₀ h1a hm
  have hp1' : ((1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10))) ^ m < 1 :=
    pow_lt_one₀ h1b_nn h1b hm
  have hp2 : 1 < ((2 / 5 : ℝ) / (1 / 10)) ^ m := one_lt_pow₀ (by norm_num) hm
  have hp2' : ((3 / 5 : ℝ) / (1 - 1 / 10)) ^ m < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hm
  have hterm1 : 0 < (((1 - abar) * (1 / 10) + abar * (9 / 10)) / (1 / 10)) ^ m -
                    ((1 - ((1 - abar) * (1 / 10) + abar * (9 / 10))) / (1 - (1 / 10))) ^ m :=
    sub_pos.mpr (lt_trans hp1' hp1)
  have hterm2 : 0 < ((2 / 5 : ℝ) / (1 / 10)) ^ m - ((3 / 5 : ℝ) / (1 - 1 / 10)) ^ m :=
    sub_pos.mpr (lt_trans hp2' hp2)
  rw [h0, h0']
  simp only [one_pow, sub_self, mul_zero, zero_add]
  rcases hpos with h1 | h2
  · linarith [mul_pos h1 hterm1, mul_nonneg (hφ0 2) hterm2.le]
  · linarith [mul_nonneg (hφ0 1) hterm1.le, mul_pos h2 hterm2]

/-- At `r = 9/10`, `PsiM m abar φ (9/10) < 0` whenever `φ 0 > 0 ∨ φ 2 > 0`. -/
theorem PsiM_nine_tenths_neg {m : ℕ} (hm : m ≠ 0) {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 1)
    {φ : Fin 3 → ℝ} (hφ0 : ∀ i, 0 ≤ φ i) (hpos : 0 < φ 0 ∨ 0 < φ 2) :
    PsiM m abar φ (9 / 10) < 0 := by
  unfold PsiM p1U p2U
  have h1 : ((1 - abar) * (9 / 10) + abar * (9 / 10)) / (9 / 10) = 1 := by ring
  have h1' : (1 - ((1 - abar) * (9 / 10) + abar * (9 / 10))) / (1 - (9 / 10)) = 1 := by ring
  have h0a : ((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10) < 1 := by
    have : ((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10) = 1 - 8 / 9 * abar := by ring
    linarith
  have h0a_nn : 0 ≤ ((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10) := by
    have : ((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10) = 1 - 8 / 9 * abar := by ring
    linarith
  have h0b : 1 < (1 - ((1 - abar) * (9 / 10) + abar * (1 / 10))) / (1 - (9 / 10)) := by
    have : (1 - ((1 - abar) * (9 / 10) + abar * (1 / 10))) / (1 - (9 / 10)) = 1 + 8 * abar := by ring
    linarith
  have hp0 : (((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10)) ^ m < 1 :=
    pow_lt_one₀ h0a_nn h0a hm
  have hp0' : 1 < ((1 - ((1 - abar) * (9 / 10) + abar * (1 / 10))) / (1 - (9 / 10))) ^ m :=
    one_lt_pow₀ h0b hm
  have hp2 : ((2 / 5 : ℝ) / (9 / 10)) ^ m < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hm
  have hp2' : 1 < ((3 / 5 : ℝ) / (1 - 9 / 10)) ^ m := one_lt_pow₀ (by norm_num) hm
  have hterm0 : (((1 - abar) * (9 / 10) + abar * (1 / 10)) / (9 / 10)) ^ m -
                ((1 - ((1 - abar) * (9 / 10) + abar * (1 / 10))) / (1 - (9 / 10))) ^ m < 0 :=
    sub_neg.mpr (lt_trans hp0 hp0')
  have hterm2 : ((2 / 5 : ℝ) / (9 / 10)) ^ m - ((3 / 5 : ℝ) / (1 - 9 / 10)) ^ m < 0 :=
    sub_neg.mpr (lt_trans hp2 hp2')
  rw [h1, h1']
  simp only [one_pow, sub_self, mul_zero, add_zero]
  rcases hpos with h0 | h2
  · linarith [mul_neg_of_pos_of_neg h0 hterm0, mul_nonpos_of_nonneg_of_nonpos (hφ0 2) hterm2.le]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (hφ0 0) hterm0.le, mul_neg_of_pos_of_neg h2 hterm2]

/-- At `r = 2/5`, if `φ 0 ≤ φ 1` and `0 < φ 1`, then `PsiM m abar φ (2/5) > 0`. -/
theorem PsiM_two_fifths_pos {m : ℕ} (hm : m ≠ 0) {abar : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 1)
    {φ : Fin 3 → ℝ} (hφ1_pos : 0 < φ 1) (hv : φ 0 ≤ φ 1) :
    0 < PsiM m abar φ (2 / 5) := by
  unfold PsiM p1U p2U
  have h2 : (((2 / 5 : ℝ) / (2 / 5)) ^ m - ((3 / 5 : ℝ) / (1 - 2 / 5)) ^ m) = 0 := by
    norm_num
  rw [h2, mul_zero, add_zero]
  have hA1 : ((1 - abar) * (2 / 5) + abar * (1 / 10)) / (2 / 5) = 1 - 3 / 4 * abar := by ring
  have hA2 : (1 - ((1 - abar) * (2 / 5) + abar * (1 / 10))) / (1 - 2 / 5) = 1 + 1 / 2 * abar := by ring
  have hB1 : ((1 - abar) * (2 / 5) + abar * (9 / 10)) / (2 / 5) = 1 + 5 / 4 * abar := by ring
  have hB2 : (1 - ((1 - abar) * (2 / 5) + abar * (9 / 10))) / (1 - 2 / 5) = 1 - 5 / 6 * abar := by ring
  rw [hA1, hA2, hB1, hB2]
  have hpA : (1 - 3 / 4 * abar) ^ m < (1 + 1 / 2 * abar) ^ m :=
    pow_lt_pow_left₀ (by linarith) (by linarith) hm
  have hpB1 : (1 + 1 / 2 * abar) ^ m < (1 + 5 / 4 * abar) ^ m :=
    pow_lt_pow_left₀ (by linarith) (by linarith) hm
  have hpB2 : (1 - 5 / 6 * abar) ^ m < (1 - 3 / 4 * abar) ^ m :=
    pow_lt_pow_left₀ (by linarith) (by linarith) hm
  have hdiff : ((1 - 3 / 4 * abar) ^ m - (1 + 1 / 2 * abar) ^ m) < 0 :=
    sub_neg.mpr hpA
  have hgap : ((1 - 3 / 4 * abar) ^ m - (1 + 1 / 2 * abar) ^ m) +
              ((1 + 5 / 4 * abar) ^ m - (1 - 5 / 6 * abar) ^ m) > 0 := by
    have : (1 - 3 / 4 * abar) ^ m + (1 + 5 / 4 * abar) ^ m >
           (1 + 1 / 2 * abar) ^ m + (1 - 5 / 6 * abar) ^ m := by
      have hsum := add_lt_add hpB1 hpB2
      linarith
    linarith
  have h1 : φ 0 * ((1 - 3 / 4 * abar) ^ m - (1 + 1 / 2 * abar) ^ m) ≥
            φ 1 * ((1 - 3 / 4 * abar) ^ m - (1 + 1 / 2 * abar) ^ m) :=
    mul_le_mul_of_nonpos_right hv hdiff.le
  have h2 : 0 < φ 1 * (((1 - 3 / 4 * abar) ^ m - (1 + 1 / 2 * abar) ^ m) +
                        ((1 + 5 / 4 * abar) ^ m - (1 - 5 / 6 * abar) ^ m)) :=
    mul_pos hφ1_pos hgap
  linarith

/-! ### 3. Elementary exponential inequality and supermartingale step -/

/-- `exp y ≤ 1 + y + y^2` for `|y| ≤ 1`. -/
theorem exp_le_one_add_add_sq {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hy
  have hle : Real.exp y - 1 - y ≤ y ^ 2 := (abs_le.mp h).2
  linarith

/-- One-step MGF inequality for the supermartingale `exp(s * N)`. -/
theorem mgf_step_le_one {abar dNu dNd : ℝ} (ha0 : 0 < abar)
    (hdrift : (1 / 2 : ℝ) * dNu + (1 / 2 : ℝ) * dNd ≤ -5 * abar)
    (hbu : |dNu| ≤ 6000 * abar) (hbd : |dNd| ≤ 6000 * abar) :
    let c' : ℝ := 1 / 7200000
    let s : ℝ := c' / abar
    (1 / 2 : ℝ) * Real.exp (s * dNu) + (1 / 2 : ℝ) * Real.exp (s * dNd) ≤ 1 := by
  intro c' s
  have hsu : |s * dNu| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos (by norm_num [c']) ha0)]
    calc (c' / abar) * |dNu| ≤ (c' / abar) * (6000 * abar) := by
          gcongr
      _ = 6000 * c' := by field_simp
      _ ≤ 1 := by norm_num [c']
  have hsd : |s * dNd| ≤ 1 := by
    rw [abs_mul, abs_of_pos (div_pos (by norm_num [c']) ha0)]
    calc (c' / abar) * |dNd| ≤ (c' / abar) * (6000 * abar) := by
          gcongr
      _ = 6000 * c' := by field_simp
      _ ≤ 1 := by norm_num [c']
  have heu := exp_le_one_add_add_sq hsu
  have hed := exp_le_one_add_add_sq hsd
  have hsu_sq : (s * dNu) ^ 2 ≤ (6000 * c') ^ 2 := by
    have h1 : |s * dNu| ≤ 6000 * c' := by
      rw [abs_mul, abs_of_pos (div_pos (by norm_num [c']) ha0)]
      calc (c' / abar) * |dNu| ≤ (c' / abar) * (6000 * abar) := by gcongr
        _ = 6000 * c' := by field_simp
    rw [← sq_abs (s * dNu)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsd_sq : (s * dNd) ^ 2 ≤ (6000 * c') ^ 2 := by
    have h1 : |s * dNd| ≤ 6000 * c' := by
      rw [abs_mul, abs_of_pos (div_pos (by norm_num [c']) ha0)]
      calc (c' / abar) * |dNd| ≤ (c' / abar) * (6000 * abar) := by gcongr
        _ = 6000 * c' := by field_simp
    rw [← sq_abs (s * dNd)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsd_lin : s * ((1 / 2 : ℝ) * dNu + (1 / 2 : ℝ) * dNd) ≤ -5 * c' := by
    have hs_pos : 0 < s := div_pos (by norm_num [c']) ha0
    calc s * ((1 / 2 : ℝ) * dNu + (1 / 2 : ℝ) * dNd)
        ≤ s * (-5 * abar) := by nlinarith
      _ = -5 * c' := by dsimp [s]; field_simp
  have hconst : (6000 * c') ^ 2 = 5 * c' := by norm_num [c']
  have hsq : (1 / 2 : ℝ) * ((s * dNu) ^ 2 + (s * dNd) ^ 2) ≤ (6000 * c') ^ 2 := by
    calc (1 / 2 : ℝ) * ((s * dNu) ^ 2 + (s * dNd) ^ 2)
        ≤ (1 / 2 : ℝ) * ((6000 * c') ^ 2 + (6000 * c') ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsu_sq hsd_sq) (by norm_num)
      _ = (6000 * c') ^ 2 := by ring
  calc (1 / 2 : ℝ) * Real.exp (s * dNu) + (1 / 2 : ℝ) * Real.exp (s * dNd)
      ≤ (1 / 2 : ℝ) * (1 + s * dNu + (s * dNu) ^ 2) +
        (1 / 2 : ℝ) * (1 + s * dNd + (s * dNd) ^ 2) := by linarith
    _ = 1 + s * ((1 / 2 : ℝ) * dNu + (1 / 2 : ℝ) * dNd) +
        (1 / 2 : ℝ) * ((s * dNu) ^ 2 + (s * dNd) ^ 2) := by ring
    _ ≤ 1 + (-5 * c') + (6000 * c') ^ 2 := by linarith
    _ = 1 := by linarith

/-! ### 4. Drift factor bound and Pinsker inequality -/

/-- For `r ∈ (1/10, 9/10)`, `gFactor r ≤ |1/2 - r| / (9/100)`. -/
theorem gFactor_le_abs_div {r : ℝ} (h0 : 1 / 10 < r) (h1 : r < 9 / 10) :
    gFactor r ≤ |1 / 2 - r| / (9 / 100) := by
  unfold gFactor
  have hden : (9 / 100 : ℝ) ≤ r * (1 - r) := by nlinarith
  have hnum : 1 / 2 - r ≤ |1 / 2 - r| := le_abs_self _
  have habs_nn : 0 ≤ |1 / 2 - r| := abs_nonneg _
  calc (1 / 2 - r) / (r * (1 - r))
      ≤ |1 / 2 - r| / (r * (1 - r)) := div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ |1 / 2 - r| / (9 / 100) := div_le_div_of_nonneg_left habs_nn (by norm_num) hden

/-- Exact divergence lower bound constant `η = 2 * (0.09 / 32)^2 > 0`. -/
noncomputable def etaConst : ℝ := 2 * (9 / 3200) ^ 2

theorem etaConst_pos : 0 < etaConst := by norm_num [etaConst]

/-! ### 5. Logarithmic approximation, drift remainder (`5528 ᾱ²`), and step bounds -/

/-- `|log(1 + t) - t| ≤ t^2` for `|t| ≤ 1/2`. -/
theorem abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ t ^ 2 := by
  have ht_lo : -(1 / 2 : ℝ) ≤ t := (abs_le.mp ht).1
  have ht_hi : t ≤ 1 / 2 := (abs_le.mp ht).2
  have hpos : 0 < 1 + t := by linarith
  have hupper : Real.log (1 + t) - t ≤ t ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos
    nlinarith
  have hlower : -t ^ 2 ≤ Real.log (1 + t) - t := by
    let g : ℝ → ℝ := fun x => Real.log (1 + x) - x + x ^ 2
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt g (x * (2 * x + 1) / (1 + x)) x := by
      intro x hx
      have hpos_x : 0 < 1 + x := by linarith [hx.1]
      have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
        (hasDerivAt_id x).const_add 1
      have hlog := hadd.log hpos_x.ne'
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        have h := hasDerivAt_pow 2 x
        convert h using 1; norm_num
      have hcomb := (hlog.sub (hasDerivAt_id x)).add hsq
      convert hcomb using 1
      · funext y; rfl
      · field_simp; ring
    have hdiff : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), DifferentiableAt ℝ g x :=
      fun x hx => (hg_deriv x hx).differentiableAt
    by_cases ht0 : 0 ≤ t
    · have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        · exact fun x hx => (hdiff x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hdiff x ⟨by linarith [hx.1], hx.2.le⟩).differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨by linarith [hx.1], hx.2.le⟩).deriv]
          exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) (by linarith [hx.1])
      have : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_hi⟩ ht0
      dsimp [g] at this; linarith [hg0]
    · push Not at ht0
      have hanti : AntitoneOn g (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2 : ℝ)) 0)
        · exact fun x hx => (hdiff x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hdiff x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hg_deriv x ⟨hx.1.le, by linarith [hx.2]⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1]))
            (by linarith [hx.1])
      have : g 0 ≤ g t := hanti ⟨ht_lo, ht0.le⟩ ⟨by norm_num, le_rfl⟩ ht0.le
      dsimp [g] at this; linarith [hg0]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Binary KL divergence from `P = (1/2, 1/2)` to `(r, 1 - r)` (local copy matching `Statement.lean`). -/
noncomputable def klHalfDyn (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / r) + (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 - r))

/-- Exact Pinsker inequality for `P = (1/2, 1/2)`: `2 * (1/2 - r)^2 ≤ klHalfDyn r` on `(0, 1)`. -/
theorem klHalfDyn_ge_pinsker {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    2 * (1 / 2 - r) ^ 2 ≤ klHalfDyn r := by
  let f : ℝ → ℝ := fun x => klHalfDyn x - 2 * (1 / 2 - x) ^ 2
  have hf_half : f (1 / 2) = 0 := by
    simp [f, klHalfDyn]; norm_num
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (4 * (x - 1 / 2) ^ 3 / (x * (1 - x))) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hkl : HasDerivAt klHalfDyn ((x - 1 / 2) / (x * (1 - x))) x := by
      unfold klHalfDyn
      have hd1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) / y) (-(1 / 2 : ℝ) / x ^ 2) x := by
        have h := (hasDerivAt_const x (1 / 2 : ℝ)).div (hasDerivAt_id x) hx0
        convert h using 1
        · funext y; simp [div_eq_mul_inv, mul_comm]
        · simp [id]
      have hd2 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) / (1 - y)) ((1 / 2 : ℝ) / (1 - x) ^ 2) x := by
        have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
          have h := (hasDerivAt_id x).const_sub 1
          exact h
        have hdiv := (hasDerivAt_const x (1 / 2 : ℝ)).div hsub hx1
        convert hdiv using 1; ring
      have hlog1 := hd1.log (div_ne_zero (by norm_num) hx0)
      have hlog2 := hd2.log (div_ne_zero (by norm_num) hx1)
      convert (hlog1.const_mul (1 / 2 : ℝ)).add (hlog2.const_mul (1 / 2 : ℝ)) using 1
      field_simp; ring
    have hq : HasDerivAt (fun y : ℝ => 2 * (1 / 2 - y) ^ 2) (-4 * (1 / 2 - x)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 / 2 - y) (-1) x :=
        (hasDerivAt_id x).const_sub (1 / 2)
      convert (hsub.pow 2).const_mul 2 using 1; ring
    convert hkl.sub hq using 1
    field_simp; ring
  have hdiff : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f x :=
    fun x hx => (hf_deriv x hx).differentiableAt
  by_cases hr : 1 / 2 ≤ r
  · have hmono : MonotoneOn f (Set.Ico (1 / 2) 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico (1 / 2) 1)
      · exact (fun x hx => (hdiff x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
      · intro x hx
        rw [interior_Ico] at hx
        exact (hdiff x ⟨by linarith [hx.1], hx.2⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        rw [(hf_deriv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        have hnum : 0 ≤ 4 * (x - 1 / 2) ^ 3 := by
          have : 0 ≤ x - 1 / 2 := by linarith [hx.1]
          positivity
        have hden : 0 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
        exact div_nonneg hnum hden
    have : f (1 / 2) ≤ f r := hmono ⟨le_rfl, by norm_num⟩ ⟨hr, h1⟩ hr
    dsimp [f] at this; linarith [hf_half]
  · push Not at hr
    have hanti : AntitoneOn f (Set.Ioc 0 (1 / 2)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 (1 / 2))
      · exact (fun x hx => (hdiff x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hdiff x ⟨hx.1, by linarith [hx.2]⟩).differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hf_deriv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
        have hnum : 4 * (x - 1 / 2) ^ 3 ≤ 0 := by
          have : x - 1 / 2 ≤ 0 := by linarith [hx.2]
          nlinarith [sq_nonneg (x - 1 / 2)]
        have hden : 0 ≤ x * (1 - x) := by nlinarith [hx.1, hx.2]
        exact div_nonpos_of_nonpos_of_nonneg hnum hden
    have : f (1 / 2) ≤ f r := hanti ⟨h0, hr.le⟩ ⟨by norm_num, le_rfl⟩ hr.le
    dsimp [f] at this; linarith [hf_half]

/-! ### 6. Step bounds (`|Δx|`, `|Δz|`, `|ΔN|`) and drift remainder (`5528 ᾱ²`) -/

/-- `Real.log 6 ≤ 13 / 7` (elementary Taylor lower bound on `exp(13/7)`). -/
lemma log_six_le : Real.log 6 ≤ 13 / 7 := by
  have h1 : (6 : ℝ) ≤ Real.exp (13 / 7) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (13 / 7 : ℝ)) (by norm_num) 5
    have hval : (6 : ℝ) ≤ ∑ i ∈ Finset.range 5, (13 / 7 : ℝ) ^ i / (i.factorial : ℝ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    exact hval.trans hsum
  calc Real.log 6 ≤ Real.log (Real.exp (13 / 7)) := Real.log_le_log (by norm_num) h1
    _ = 13 / 7 := Real.log_exp _

/-- `p2U abar r ∈ (2/5, 9/10)` for `r ∈ (2/5, 9/10)` and `0 < abar ≤ 8/100000`. -/
lemma p2U_mem_Ioo {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    2 / 5 < p2U abar r ∧ p2U abar r < 9 / 10 := by
  unfold p2U
  constructor <;> nlinarith

/-- One-step `x`-bound in state `u`: `|100 * log(p1U/p2U)| ≤ 800 * abar`. -/
theorem dx_u_abs_bound {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    |100 * Real.log (p1U abar r / p2U abar r)| ≤ 800 * abar := by
  have ⟨hp2_lo, hp2_hi⟩ := p2U_mem_Ioo ha0 ha1 hr0 hr1
  have hp2_pos : 0 < p2U abar r := by linarith
  set t : ℝ := -((4 / 5 : ℝ) * abar / p2U abar r)
  have hratio : p1U abar r / p2U abar r = 1 + t := by
    dsimp [t]; field_simp [hp2_pos.ne']; unfold p1U p2U; ring
  have ht_nonpos : t ≤ 0 := by
    dsimp [t]; exact neg_nonpos.mpr (div_nonneg (by linarith) hp2_pos.le)
  have ht_lo : -(2 * abar) ≤ t := by
    dsimp [t]
    have : (4 / 5 : ℝ) * abar / p2U abar r ≤ (4 / 5 : ℝ) * abar / (2 / 5) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hp2_lo.le
    linarith
  have ht_half : |t| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hlog := abs_log_one_add_sub_le ht_half
  have hlog_le : |Real.log (1 + t)| ≤ 8 * abar := by
    have htri : |Real.log (1 + t)| ≤ |Real.log (1 + t) - t| + |t| := by
      simpa [sub_add_cancel] using abs_add_le (Real.log (1 + t) - t) t
    have htsq : t ^ 2 ≤ (2 * abar) ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith) 2
    have habs_t : |t| ≤ 2 * abar := by rw [abs_le]; constructor <;> linarith
    nlinarith
  rw [hratio, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
  linarith

/-- One-step `x`-bound in state `d`: `|100 * log((1-p1U)/(1-p2U))| ≤ 800 * abar`. -/
theorem dx_d_abs_bound {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    |100 * Real.log ((1 - p1U abar r) / (1 - p2U abar r))| ≤ 800 * abar := by
  have ⟨hp2_lo, hp2_hi⟩ := p2U_mem_Ioo ha0 ha1 hr0 hr1
  have h1p2_pos : 0 < 1 - p2U abar r := by linarith
  set t : ℝ := (4 / 5 : ℝ) * abar / (1 - p2U abar r)
  have hratio : (1 - p1U abar r) / (1 - p2U abar r) = 1 + t := by
    dsimp [t]; field_simp [h1p2_pos.ne']; unfold p1U p2U; ring
  have ht_nn : 0 ≤ t := div_nonneg (by linarith) h1p2_pos.le
  have ht_hi : t ≤ 8 * abar := by
    dsimp [t]
    have : (4 / 5 : ℝ) * abar / (1 - p2U abar r) ≤ (4 / 5 : ℝ) * abar / (1 / 10) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have hlog_le : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t); linarith
  have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  rw [hratio, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100), abs_of_nonneg hlog_nn]
  linarith

/-- One-step `z`-bound in state `u`: `|log(p2U / (2/5))| ≤ log 6`. -/
theorem dz_u_abs_bound {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    |Real.log (p2U abar r / (2 / 5))| ≤ Real.log 6 := by
  have ⟨hp2_lo, hp2_hi⟩ := p2U_mem_Ioo ha0 ha1 hr0 hr1
  have hge1 : 1 ≤ p2U abar r / (2 / 5) := by linarith
  have hle6 : p2U abar r / (2 / 5) ≤ 6 := by linarith
  rw [abs_of_nonneg (Real.log_nonneg hge1)]
  exact Real.log_le_log (by linarith) hle6

/-- One-step `z`-bound in state `d`: `|log((1 - p2U) / (3/5))| ≤ log 6`. -/
theorem dz_d_abs_bound {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    |Real.log ((1 - p2U abar r) / (3 / 5))| ≤ Real.log 6 := by
  have ⟨hp2_lo, hp2_hi⟩ := p2U_mem_Ioo ha0 ha1 hr0 hr1
  have hpos : 0 < (1 - p2U abar r) / (3 / 5) := by linarith
  have hle1 : (1 - p2U abar r) / (3 / 5) ≤ 1 := by linarith
  have hge : (1 / 6 : ℝ) ≤ (1 - p2U abar r) / (3 / 5) := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1)]
  have hlog_ge : -Real.log 6 ≤ Real.log ((1 - p2U abar r) / (3 / 5)) := by
    have : Real.log ((6 : ℝ)⁻¹) = -Real.log 6 := Real.log_inv 6
    rw [← this]
    exact Real.log_le_log (by norm_num) (by linarith)
  linarith

/-- One-step `N = x - k * abar * Hcorr(z)` bound: `|ΔN| ≤ 6000 * abar`. -/
theorem dN_abs_bound {abar dx dz z : ℝ} (ha0 : 0 < abar)
    (hdx : |dx| ≤ 800 * abar) (hdz : |dz| ≤ Real.log 6) :
    |dx - kScale * abar * (Hcorr (z + dz) - Hcorr z)| ≤ 6000 * abar := by
  have hH : |Hcorr (z + dz) - Hcorr z| ≤ 35 * |dz| := by
    simpa [add_sub_cancel_left] using Hcorr_abs_sub_le (z + dz) z
  have hH' : |Hcorr (z + dz) - Hcorr z| ≤ 35 * (13 / 7) := by
    have := log_six_le; linarith
  have htri : |dx - kScale * abar * (Hcorr (z + dz) - Hcorr z)| ≤
      |dx| + |kScale * abar * (Hcorr (z + dz) - Hcorr z)| := abs_sub _ _
  have hmul : |kScale * abar * (Hcorr (z + dz) - Hcorr z)| =
      80 * abar * |Hcorr (z + dz) - Hcorr z| := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num [kScale]) ha0)]
    norm_num [kScale]
  nlinarith

/-- Exact one-step drift remainder bound (`5528 ᾱ²`) on `r ∈ (2/5, 9/10)`. -/
theorem drift_eq_and_rem_bound {abar r : ℝ} (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hr0 : 2 / 5 < r) (hr1 : r < 9 / 10) :
    |50 * (Real.log (p1U abar r / p2U abar r) +
           Real.log ((1 - p1U abar r) / (1 - p2U abar r))) +
     80 * abar * gFactor r| ≤ 5528 * abar ^ 2 := by
  have ⟨hp2_lo, hp2_hi⟩ := p2U_mem_Ioo ha0 ha1 hr0 hr1
  have hp2_pos : 0 < p2U abar r := by linarith
  have h1p2_pos : 0 < 1 - p2U abar r := by linarith
  have hr_pos : 0 < r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  set t₁ : ℝ := -((4 / 5 : ℝ) * abar / p2U abar r)
  set t₂ : ℝ := (4 / 5 : ℝ) * abar / (1 - p2U abar r)
  have hr1_eq : p1U abar r / p2U abar r = 1 + t₁ := by
    dsimp [t₁]; field_simp [hp2_pos.ne']; unfold p1U p2U; ring
  have hr2_eq : (1 - p1U abar r) / (1 - p2U abar r) = 1 + t₂ := by
    dsimp [t₂]; field_simp [h1p2_pos.ne']; unfold p1U p2U; ring
  have ht1_abs : |t₁| ≤ 2 * abar := by
    dsimp [t₁]; rw [abs_neg, abs_of_nonneg (div_nonneg (by linarith) hp2_pos.le)]
    have : (4 / 5 : ℝ) * abar / p2U abar r ≤ (4 / 5 : ℝ) * abar / (2 / 5) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hp2_lo.le
    linarith
  have ht2_abs : |t₂| ≤ 8 * abar := by
    dsimp [t₂]; rw [abs_of_nonneg (div_nonneg (by linarith) h1p2_pos.le)]
    have : (4 / 5 : ℝ) * abar / (1 - p2U abar r) ≤ (4 / 5 : ℝ) * abar / (1 / 10) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith
  have hlog1 := abs_log_one_add_sub_le (show |t₁| ≤ 1 / 2 by linarith)
  have hlog2 := abs_log_one_add_sub_le (show |t₂| ≤ 1 / 2 by linarith)
  have hdp : |p2U abar r - r| ≤ (1 / 2 : ℝ) * abar := by
    have : p2U abar r - r = abar * (9 / 10 - r) := by unfold p2U; ring
    rw [this, abs_of_pos (mul_pos ha0 (by linarith))]
    nlinarith
  have hinv1 : |1 / p2U abar r - 1 / r| ≤ (32 / 10 : ℝ) * abar := by
    have heq : 1 / p2U abar r - 1 / r = -(p2U abar r - r) / (r * p2U abar r) := by
      field_simp; ring
    rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hr_pos hp2_pos)]
    have hden : (16 / 100 : ℝ) ≤ r * p2U abar r := by nlinarith
    calc |p2U abar r - r| / (r * p2U abar r)
        ≤ ((1 / 2 : ℝ) * abar) / (16 / 100) := by
          exact (div_le_div_of_nonneg_right hdp (by nlinarith)).trans
            (div_le_div_of_nonneg_left (by linarith) (by norm_num) hden)
      _ ≤ (32 / 10 : ℝ) * abar := by linarith
  have hinv2 : |1 / (1 - p2U abar r) - 1 / (1 - r)| ≤ 50 * abar := by
    have heq : 1 / (1 - p2U abar r) - 1 / (1 - r) =
        (p2U abar r - r) / ((1 - r) * (1 - p2U abar r)) := by
      field_simp; ring
    rw [heq, abs_div, abs_of_pos (mul_pos h1r_pos h1p2_pos)]
    have hden : (1 / 100 : ℝ) ≤ (1 - r) * (1 - p2U abar r) := by nlinarith
    calc |p2U abar r - r| / ((1 - r) * (1 - p2U abar r))
        ≤ ((1 / 2 : ℝ) * abar) / (1 / 100) := by
          exact (div_le_div_of_nonneg_right hdp (by nlinarith)).trans
            (div_le_div_of_nonneg_left (by linarith) (by norm_num) hden)
      _ = 50 * abar := by ring
  have hg_eq : 80 * abar * gFactor r = 40 * abar * (1 / r - 1 / (1 - r)) := by
    unfold gFactor; field_simp; ring
  have hsplit :
      50 * (Real.log (1 + t₁) + Real.log (1 + t₂)) + 80 * abar * gFactor r =
      50 * ((Real.log (1 + t₁) - t₁) + (Real.log (1 + t₂) - t₂)) +
      40 * abar * ((1 / (1 - p2U abar r) - 1 / (1 - r)) - (1 / p2U abar r - 1 / r)) := by
    rw [hg_eq]; dsimp [t₁, t₂]; ring
  rw [hr1_eq, hr2_eq, hsplit]
  have hsq1 : t₁ ^ 2 ≤ 4 * abar ^ 2 := by
    rw [← sq_abs t₁]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht1_abs 2).trans (by ring_nf; exact le_rfl)
  have hsq2 : t₂ ^ 2 ≤ 64 * abar ^ 2 := by
    rw [← sq_abs t₂]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht2_abs 2).trans (by ring_nf; exact le_rfl)
  have htri1 : |50 * ((Real.log (1 + t₁) - t₁) + (Real.log (1 + t₂) - t₂))| ≤
      50 * (|Real.log (1 + t₁) - t₁| + |Real.log (1 + t₂) - t₂|) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 50)]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
  have htri2 : |40 * abar * ((1 / (1 - p2U abar r) - 1 / (1 - r)) - (1 / p2U abar r - 1 / r))| ≤
      40 * abar * (|1 / (1 - p2U abar r) - 1 / (1 - r)| + |1 / p2U abar r - 1 / r|) := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 40) ha0)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by linarith)
  have htri := abs_add_le
    (50 * ((Real.log (1 + t₁) - t₁) + (Real.log (1 + t₂) - t₂)))
    (40 * abar * ((1 / (1 - p2U abar r) - 1 / (1 - r)) - (1 / p2U abar r - 1 / r)))
  nlinarith

end DindoMassariLowRRA
