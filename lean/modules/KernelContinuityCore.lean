import Mathlib

set_option autoImplicit false

namespace KernelContinuityCore

/-!
# Kernel Continuity Core (Gate 4)

Standalone Lean 4 formalization of the algebraic and analytic core of Proof Gate 4:
1. Stationary filtering/smoothing identities:
   - `2 * d_u * u = Σ + σ² * l_u² = 2 * Σ - 2 * a * u`
   - Smoothed variance floor `s_u² = τ² + u - σ² * l_u² / (2 * d_u) = τ² + Σ / (2 * d_u) > τ² > 0`
   - Exact nonnegative factorization of the future-kernel variance term in `D²`,
     yielding `D² ≥ σ² * (l_w - l_v)² / (2 * a) > 0` for `v < w`
2. Exponential Lipschitz & rate/prefactor perturbation bounds:
   - `|exp(-x) - exp(-y)| ≤ exp(-min x y) * |x - y|`
   - Integral floor corollary: `x ≥ a * r ∧ y ≥ a * r → |exp(-x) - exp(-y)| ≤ exp(-a * r) * |x - y|`
   - Rate difference bound `|d_j - d_v| ≤ α₁ * |l_j - l_v| + α₂ * (v - V_j)` and quadratic deficit bound
   - Prefactor split and squared bound on `V_s * l_t / V_t - l_v`
3. Gaussian-KL / Pinsker conversion and Cauchy–Schwarz averaging:
   - Global inequality `x - 1 - log x ≤ (x - 1)² / x` for `x > 0`
   - Gaussian KL variance-ratio + mean-shift bound under variance floor `τ² > 0`
   - Pinsker TV² bound: `TV² ≤ ((s₁² - s₂²)² / τ⁴ + (m₁ - m₂)² / τ²) / 4`
   - Finite-sample Cauchy–Schwarz / Jensen averaging for `√`
   - Combining Gate 4 kernel error with Gate 2 rigidity into `C₁ * √(δ + H⁻¹)`
4. Explicit `C₁` positivity, monotonicity, and concrete semantic witnesses.
-/

section StationaryAlgebra

/-- Drift-adjusted variance rate `A(u) = S - 2 a u`. -/
def Afun (S a u : ℝ) : ℝ := S - 2 * a * u

/-- Stationary filter gain `l_u = √A(u) / σ`. -/
noncomputable def lStat (S a σ u : ℝ) : ℝ := Real.sqrt (Afun S a u) / σ

/-- Stationary trading intensity `b_u = σ² l_u / u`. -/
noncomputable def bStat (S a σ u : ℝ) : ℝ := σ ^ 2 * lStat S a σ u / u

/-- Stationary error decay rate `d_u = a + σ² l_u² / u`. -/
noncomputable def dStat (S a σ u : ℝ) : ℝ := a + σ ^ 2 * (lStat S a σ u) ^ 2 / u

/-- Exact stationary identity (4.1): `σ² * l_u² = A(u) = S - 2 a u`. -/
lemma sigma_sq_mul_lStat_sq {S a σ u : ℝ} (hσ : σ ≠ 0) (hA : 0 ≤ Afun S a u) :
    σ ^ 2 * (lStat S a σ u) ^ 2 = Afun S a u := by
  unfold lStat
  have hs : Real.sqrt (Afun S a u) ^ 2 = Afun S a u := Real.sq_sqrt hA
  field_simp [hσ]
  exact hs

/-- Exact stationary identity (4.1): `2 * d_u * u = S + σ² * l_u²`. -/
theorem two_d_u_eq_sigma_plus_gain_sq {S a σ u : ℝ}
    (hσ : σ ≠ 0) (hu : u ≠ 0) (hA : 0 ≤ Afun S a u) :
    2 * dStat S a σ u * u = S + σ ^ 2 * (lStat S a σ u) ^ 2 := by
  have hl := sigma_sq_mul_lStat_sq hσ hA
  unfold dStat Afun at *
  field_simp [hu]
  linarith [hl]

/-- Exact smoothed variance identity (4.5): `u - σ² l_u² / (2 d_u) = S / (2 d_u)`. -/
theorem smoothed_var_identity {S a σ u : ℝ}
    (hσ : σ ≠ 0) (hu : 0 < u) (ha : 0 < a) (hA : 0 ≤ Afun S a u) :
    u - σ ^ 2 * (lStat S a σ u) ^ 2 / (2 * dStat S a σ u) = S / (2 * dStat S a σ u) := by
  have hd_pos : 0 < dStat S a σ u := by
    unfold dStat
    have hnn : 0 ≤ σ ^ 2 * (lStat S a σ u) ^ 2 / u := by positivity
    linarith
  have hid := two_d_u_eq_sigma_plus_gain_sq hσ (ne_of_gt hu) hA
  field_simp [ne_of_gt hd_pos]
  linarith [hid]

/-- Strict noise floor for the mark variance `s_u² = τ² + u - σ² l_u² / (2 d_u) > τ² > 0`. -/
theorem mark_var_gt_tau_sq {S a σ u τ : ℝ}
    (hS : 0 < S) (hσ : σ ≠ 0) (hu : 0 < u) (ha : 0 < a) (_hτ : 0 < τ) (hA : 0 ≤ Afun S a u) :
    τ ^ 2 < τ ^ 2 + (u - σ ^ 2 * (lStat S a σ u) ^ 2 / (2 * dStat S a σ u)) := by
  rw [smoothed_var_identity hσ hu ha hA]
  have hd_pos : 0 < dStat S a σ u := by
    unfold dStat
    have hnn : 0 ≤ σ ^ 2 * (lStat S a σ u) ^ 2 / u := by positivity
    linarith
  have hpos : 0 < S / (2 * dStat S a σ u) := by positivity
  linarith

/-- Exact algebraic nonnegativity of the future-kernel `L²` difference term in `D²`:
`l_w² / (2 d_w) + l_v² / (2 d_v) - 2 l_w l_v / (d_w + d_v)
  = (d_w d_v (l_w - l_v)² + (l_w d_v - l_v d_w)²) / (2 d_w d_v (d_w + d_v))`. -/
theorem future_kernel_l2_eq {lw lv dw dv : ℝ} (hdw : 0 < dw) (hdv : 0 < dv) :
    lw ^ 2 / (2 * dw) + lv ^ 2 / (2 * dv) - 2 * lw * lv / (dw + dv) =
      (dw * dv * (lw - lv) ^ 2 + (lw * dv - lv * dw) ^ 2) / (2 * dw * dv * (dw + dv)) := by
  have hsum : 0 < dw + dv := add_pos hdw hdv
  field_simp [ne_of_gt hdw, ne_of_gt hdv, ne_of_gt hsum]
  ring

/-- Nonnegativity of the future-kernel `L²` difference term. -/
theorem future_kernel_l2_nonneg {lw lv dw dv : ℝ} (hdw : 0 < dw) (hdv : 0 < dv) :
    0 ≤ lw ^ 2 / (2 * dw) + lv ^ 2 / (2 * dv) - 2 * lw * lv / (dw + dv) := by
  rw [future_kernel_l2_eq hdw hdv]
  positivity

/-- Lower bound on `D²` from the past-kernel term alone:
`D² ≥ σ² (l_w - l_v)² / (2 a)`. -/
theorem D_sq_ge_past_term {σ a lw lv dw dv : ℝ}
    (hdw : 0 < dw) (hdv : 0 < dv) :
    σ ^ 2 * (lw - lv) ^ 2 / (2 * a) ≤
      σ ^ 2 * (lw - lv) ^ 2 / (2 * a) +
        σ ^ 2 * (lw ^ 2 / (2 * dw) + lv ^ 2 / (2 * dv) - 2 * lw * lv / (dw + dv)) := by
  have hnn := future_kernel_l2_nonneg (lw := lw) (lv := lv) hdw hdv
  have hmul : 0 ≤ σ ^ 2 * (lw ^ 2 / (2 * dw) + lv ^ 2 / (2 * dv) - 2 * lw * lv / (dw + dv)) :=
    mul_nonneg (sq_nonneg σ) hnn
  linarith

/-- Strict positivity of `D²` whenever `v < w` (since `A(v) > A(w)` implies `l_v > l_w`). -/
theorem D_sq_pos_of_lt {S a σ v w : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hv : 0 < v) (hw : 0 < w)
    (hvw : v < w) (hAw : 0 ≤ Afun S a w) :
    0 < σ ^ 2 * (lStat S a σ w - lStat S a σ v) ^ 2 / (2 * a) +
        σ ^ 2 * ((lStat S a σ w) ^ 2 / (2 * dStat S a σ w) +
          (lStat S a σ v) ^ 2 / (2 * dStat S a σ v) -
          2 * lStat S a σ w * lStat S a σ v / (dStat S a σ w + dStat S a σ v)) := by
  have hdw : 0 < dStat S a σ w := by
    unfold dStat
    have : 0 ≤ σ ^ 2 * (lStat S a σ w) ^ 2 / w := by positivity
    linarith
  have hdv : 0 < dStat S a σ v := by
    unfold dStat
    have : 0 ≤ σ ^ 2 * (lStat S a σ v) ^ 2 / v := by positivity
    linarith
  have hA_lt : Afun S a w < Afun S a v := by
    unfold Afun
    nlinarith
  have hl_lt : lStat S a σ w < lStat S a σ v := by
    unfold lStat
    have hsqrt : Real.sqrt (Afun S a w) < Real.sqrt (Afun S a v) :=
      Real.sqrt_lt_sqrt hAw hA_lt
    exact div_lt_div_of_pos_right hsqrt hσ
  have hdiff_sq : 0 < (lStat S a σ w - lStat S a σ v) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hpast_pos : 0 < σ ^ 2 * (lStat S a σ w - lStat S a σ v) ^ 2 / (2 * a) := by positivity
  have hle := D_sq_ge_past_term (σ := σ) (a := a) (lw := lStat S a σ w) (lv := lStat S a σ v) hdw hdv
  linarith

end StationaryAlgebra

section ExponentialAndRateBounds

/-- Fundamental exponential Lipschitz bound:
for all real `x, y`, `|exp(-x) - exp(-y)| ≤ exp(-min x y) * |x - y|`. -/
theorem abs_exp_neg_sub_exp_neg_le (x y : ℝ) :
    |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-min x y) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h1 : x - y + 1 ≤ Real.exp (x - y) := Real.add_one_le_exp (x - y)
    have h2 : Real.exp (-x) * (x - y + 1) ≤ Real.exp (-x) * Real.exp (x - y) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-x)))
    have hprod : Real.exp (-x) * Real.exp (x - y) = Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod] at h2
    linarith
  · rw [min_eq_right hyx]
    have hexp_le : Real.exp (-x) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), abs_of_nonneg (sub_nonneg.mpr hyx)]
    have h1 : y - x + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp (y - x)
    have h2 : Real.exp (-y) * (y - x + 1) ≤ Real.exp (-y) * Real.exp (y - x) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-y)))
    have hprod : Real.exp (-y) * Real.exp (y - x) = Real.exp (-x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod] at h2
    linarith

/-- Floored exponential difference bound: if `x ≥ m` and `y ≥ m`,
then `|exp(-x) - exp(-y)| ≤ exp(-m) * |x - y|`. -/
theorem abs_exp_neg_sub_exp_neg_le_of_floor {x y m : ℝ} (hx : m ≤ x) (hy : m ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-m) * |x - y| := by
  have h1 := abs_exp_neg_sub_exp_neg_le x y
  have hm : m ≤ min x y := le_min hx hy
  have h2 : Real.exp (-min x y) ≤ Real.exp (-m) := Real.exp_le_exp.mpr (by linarith)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

/-- Algebraic splitting of the instantaneous decay rate difference `d_j - d_v`. -/
lemma rate_diff_split {a σ lj lv Vj v : ℝ} (hVj : Vj ≠ 0) (hv : v ≠ 0) :
    (a + σ ^ 2 * lj ^ 2 / Vj) - (a + σ ^ 2 * lv ^ 2 / v) =
      σ ^ 2 * ((lj ^ 2 - lv ^ 2) / Vj + lv ^ 2 * (v - Vj) / (Vj * v)) := by
  field_simp [hVj, hv]
  ring

/-- Pointwise rate difference bound:
`|d_j - d_v| ≤ α₁ * |l_j - l_v| + α₂ * (v - V_j)`. -/
theorem rate_diff_le {a σ lj lv Vj v v_under v_low L l_vlow : ℝ}
    (hvu : 0 < v_under) (hvl : 0 < v_low)
    (hVj_lo : v_under ≤ Vj) (hVj_hi : Vj ≤ v) (hv_lo : v_low ≤ v)
    (hlj_nn : 0 ≤ lj) (hlj_hi : lj ≤ L) (hlv_nn : 0 ≤ lv) (hlv_hi : lv ≤ l_vlow) :
    |(a + σ ^ 2 * lj ^ 2 / Vj) - (a + σ ^ 2 * lv ^ 2 / v)| ≤
      (σ ^ 2 * (L + l_vlow) / v_under) * |lj - lv| +
      (σ ^ 2 * l_vlow ^ 2 / (v_under * v_low)) * (v - Vj) := by
  have hVj_pos : 0 < Vj := lt_of_lt_of_le hvu hVj_lo
  have hv_pos : 0 < v := lt_of_lt_of_le hvl hv_lo
  rw [rate_diff_split (ne_of_gt hVj_pos) (ne_of_gt hv_pos)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
  have htri : |(lj ^ 2 - lv ^ 2) / Vj + lv ^ 2 * (v - Vj) / (Vj * v)| ≤
      |(lj ^ 2 - lv ^ 2) / Vj| + |lv ^ 2 * (v - Vj) / (Vj * v)| := abs_add_le _ _
  have hterm1 : |(lj ^ 2 - lv ^ 2) / Vj| ≤ (L + l_vlow) / v_under * |lj - lv| := by
    rw [abs_div, abs_of_pos hVj_pos]
    have hfac : lj ^ 2 - lv ^ 2 = (lj + lv) * (lj - lv) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hlj_nn hlv_nn)]
    have hsum_le : lj + lv ≤ L + l_vlow := add_le_add hlj_hi hlv_hi
    have h1 : (lj + lv) * |lj - lv| / Vj ≤ (L + l_vlow) * |lj - lv| / Vj :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)) (le_of_lt hVj_pos)
    have h2 : (L + l_vlow) * |lj - lv| / Vj ≤ (L + l_vlow) * |lj - lv| / v_under :=
      div_le_div_of_nonneg_left (mul_nonneg (add_nonneg (le_trans hlj_nn hlj_hi) (le_trans hlv_nn hlv_hi)) (abs_nonneg _))
        hvu hVj_lo
    calc (lj + lv) * |lj - lv| / Vj
        ≤ (L + l_vlow) * |lj - lv| / v_under := le_trans h1 h2
      _ = (L + l_vlow) / v_under * |lj - lv| := by ring
  have hterm2 : |lv ^ 2 * (v - Vj) / (Vj * v)| ≤ l_vlow ^ 2 / (v_under * v_low) * (v - Vj) := by
    have hv_sub_nn : 0 ≤ v - Vj := sub_nonneg.mpr hVj_hi
    rw [abs_of_nonneg (by positivity : 0 ≤ lv ^ 2 * (v - Vj) / (Vj * v))]
    have hlv_sq : lv ^ 2 ≤ l_vlow ^ 2 := by nlinarith
    have hprod_lo : v_under * v_low ≤ Vj * v :=
      mul_le_mul hVj_lo hv_lo (le_of_lt hvl) (le_of_lt hVj_pos)
    have h1 : lv ^ 2 * (v - Vj) / (Vj * v) ≤ l_vlow ^ 2 * (v - Vj) / (Vj * v) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlv_sq hv_sub_nn) (le_of_lt (mul_pos hVj_pos hv_pos))
    have h2 : l_vlow ^ 2 * (v - Vj) / (Vj * v) ≤ l_vlow ^ 2 * (v - Vj) / (v_under * v_low) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hv_sub_nn) (mul_pos hvu hvl) hprod_lo
    calc lv ^ 2 * (v - Vj) / (Vj * v)
        ≤ l_vlow ^ 2 * (v - Vj) / (v_under * v_low) := le_trans h1 h2
      _ = l_vlow ^ 2 / (v_under * v_low) * (v - Vj) := by ring
  have hmul : σ ^ 2 * |(lj ^ 2 - lv ^ 2) / Vj + lv ^ 2 * (v - Vj) / (Vj * v)| ≤
      σ ^ 2 * ((L + l_vlow) / v_under * |lj - lv| + l_vlow ^ 2 / (v_under * v_low) * (v - Vj)) :=
    mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hterm1 hterm2)) (sq_nonneg σ)
  calc σ ^ 2 * |(lj ^ 2 - lv ^ 2) / Vj + lv ^ 2 * (v - Vj) / (Vj * v)|
      ≤ σ ^ 2 * ((L + l_vlow) / v_under * |lj - lv| + l_vlow ^ 2 / (v_under * v_low) * (v - Vj)) := hmul
    _ = σ ^ 2 * (L + l_vlow) / v_under * |lj - lv| +
        σ ^ 2 * l_vlow ^ 2 / (v_under * v_low) * (v - Vj) := by ring

/-- Explicit rate-difference constant `C_d` from Gate 4 equation (4.10). -/
def CdConst (α₁ α₂ v_high v_under : ℝ) : ℝ :=
  max (2 * α₁ ^ 2) (2 * α₂ ^ 2 * (v_high - v_under))

/-- Squared rate-difference bound (4.10):
if `|d_diff| ≤ α₁ * |l_diff| + α₂ * g` and `0 ≤ g ≤ v_high - v_under`, then
`d_diff² ≤ C_d * (g + l_diff²)`. -/
theorem rate_diff_sq_le {d_diff l_diff g α₁ α₂ v_high v_under : ℝ}
    (hg_nn : 0 ≤ g) (hg_hi : g ≤ v_high - v_under)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hd : |d_diff| ≤ α₁ * |l_diff| + α₂ * g) :
    d_diff ^ 2 ≤ CdConst α₁ α₂ v_high v_under * (g + l_diff ^ 2) := by
  have hsq1 : d_diff ^ 2 ≤ (α₁ * |l_diff| + α₂ * g) ^ 2 := by
    have : d_diff ^ 2 = |d_diff| ^ 2 := (sq_abs d_diff).symm
    rw [this]
    have hnn : 0 ≤ α₁ * |l_diff| + α₂ * g := by positivity
    nlinarith [abs_nonneg d_diff]
  have hsq2 : (α₁ * |l_diff| + α₂ * g) ^ 2 ≤ 2 * (α₁ * |l_diff|) ^ 2 + 2 * (α₂ * g) ^ 2 := by
    nlinarith [sq_nonneg (α₁ * |l_diff| - α₂ * g)]
  have hsq_abs : (α₁ * |l_diff|) ^ 2 = α₁ ^ 2 * l_diff ^ 2 := by
    rw [mul_pow, sq_abs]
  have hg_sq : g ^ 2 ≤ (v_high - v_under) * g := by nlinarith
  have hCd1 : 2 * α₁ ^ 2 ≤ CdConst α₁ α₂ v_high v_under := le_max_left _ _
  have hCd2 : 2 * α₂ ^ 2 * (v_high - v_under) ≤ CdConst α₁ α₂ v_high v_under := le_max_right _ _
  have hstep1 : 2 * (α₁ * |l_diff|) ^ 2 + 2 * (α₂ * g) ^ 2 ≤
      2 * α₁ ^ 2 * l_diff ^ 2 + 2 * α₂ ^ 2 * (v_high - v_under) * g := by
    rw [hsq_abs]
    have : 2 * (α₂ * g) ^ 2 = 2 * α₂ ^ 2 * g ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg α₂]
  have hstep2 : 2 * α₁ ^ 2 * l_diff ^ 2 + 2 * α₂ ^ 2 * (v_high - v_under) * g ≤
      CdConst α₁ α₂ v_high v_under * l_diff ^ 2 + CdConst α₁ α₂ v_high v_under * g := by
    nlinarith [sq_nonneg l_diff]
  linarith

/-- Exact prefactor decomposition `V_s * l_t / V_t - l_v`. -/
lemma prefactor_diff_eq {Vs Vt lt lv v : ℝ} (hVt : Vt ≠ 0) :
    Vs * lt / Vt - lv =
      (Vs / Vt) * (lt - lv) + lv * ((v - Vt) - (v - Vs)) / Vt := by
  field_simp [hVt]
  ring

/-- Three-term Cauchy–Schwarz inequality `(x + y + z)² ≤ 3 * (x² + y² + z²)`. -/
lemma sq_add_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

end ExponentialAndRateBounds

section GaussianKLAndAveraging

/-- Global log inequality for Gaussian KL:
for every `x > 0`, `x - 1 - log x ≤ (x - 1)² / x`. -/
theorem sub_one_sub_log_le_sq_div {x : ℝ} (hx : 0 < x) :
    x - 1 - Real.log x ≤ (x - 1) ^ 2 / x := by
  have h1 : 1 - 1 / x ≤ Real.log x := by
    have hlog := Real.add_one_le_exp (-Real.log x)
    rw [Real.exp_neg, Real.exp_log hx] at hlog
    rw [one_div]
    linarith
  have h2 : x - 1 - Real.log x ≤ x - 2 + 1 / x := by linarith
  have h3 : x - 2 + 1 / x = (x - 1) ^ 2 / x := by
    field_simp [ne_of_gt hx]
    ring
  linarith

/-- Exact Gaussian KL bound under variance floor `s₁², s₂² ≥ τ² > 0` (Gate 4 eq. 4.12):
`½ * ((s₁²/s₂² - 1 - log(s₁²/s₂²)) + (m₁ - m₂)²/s₂²) ≤ ½ * ((s₁² - s₂²)²/τ⁴ + (m₁ - m₂)²/τ²)`. -/
theorem gaussian_kl_le {m₁ m₂ s₁sq s₂sq τ : ℝ}
    (hτ : 0 < τ) (hs₁ : τ ^ 2 ≤ s₁sq) (hs₂ : τ ^ 2 ≤ s₂sq) :
    ((s₁sq / s₂sq - 1 - Real.log (s₁sq / s₂sq)) + (m₁ - m₂) ^ 2 / s₂sq) / 2 ≤
      ((s₁sq - s₂sq) ^ 2 / τ ^ 4 + (m₁ - m₂) ^ 2 / τ ^ 2) / 2 := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hs₁_pos : 0 < s₁sq := lt_of_lt_of_le hτ2 hs₁
  have hs₂_pos : 0 < s₂sq := lt_of_lt_of_le hτ2 hs₂
  have hx_pos : 0 < s₁sq / s₂sq := div_pos hs₁_pos hs₂_pos
  have hkl_log := sub_one_sub_log_le_sq_div hx_pos
  have hratio_eq : (s₁sq / s₂sq - 1) ^ 2 / (s₁sq / s₂sq) = (s₁sq - s₂sq) ^ 2 / (s₁sq * s₂sq) := by
    field_simp [ne_of_gt hs₁_pos, ne_of_gt hs₂_pos]
  have hvar_denom : τ ^ 4 ≤ s₁sq * s₂sq := by
    have : τ ^ 4 = τ ^ 2 * τ ^ 2 := by ring
    rw [this]
    exact mul_le_mul hs₁ hs₂ (le_of_lt hτ2) (le_of_lt hs₁_pos)
  have hvar_term : (s₁sq - s₂sq) ^ 2 / (s₁sq * s₂sq) ≤ (s₁sq - s₂sq) ^ 2 / τ ^ 4 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hvar_denom
  have hmean_term : (m₁ - m₂) ^ 2 / s₂sq ≤ (m₁ - m₂) ^ 2 / τ ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) hτ2 hs₂
  linarith

/-- Pinsker TV² bound for 1D Gaussians with variance floor `τ² > 0` (Gate 4 eq. 4.12):
if `TV² ≤ KL / 2`, then `TV² ≤ ¼ * ((s₁² - s₂²)²/τ⁴ + (m₁ - m₂)²/τ²)`. -/
theorem pinsker_gaussian_tv_sq_le {tv m₁ m₂ s₁sq s₂sq τ : ℝ}
    (hτ : 0 < τ) (hs₁ : τ ^ 2 ≤ s₁sq) (hs₂ : τ ^ 2 ≤ s₂sq)
    (hpinsker : tv ^ 2 ≤ ((s₁sq / s₂sq - 1 - Real.log (s₁sq / s₂sq)) + (m₁ - m₂) ^ 2 / s₂sq) / 4) :
    tv ^ 2 ≤ ((s₁sq - s₂sq) ^ 2 / τ ^ 4 + (m₁ - m₂) ^ 2 / τ ^ 2) / 4 := by
  have hkl := gaussian_kl_le (m₁ := m₁) (m₂ := m₂) hτ hs₁ hs₂
  linarith

/-- Finite-sample Cauchy–Schwarz / Jensen inequality for square roots:
`(∑ i ∈ s, √(f i)) / s.card ≤ √((∑ i ∈ s, f i) / s.card)`. -/
theorem avg_sqrt_le_sqrt_avg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ) ≤
      Real.sqrt ((∑ i ∈ s, f i) / (s.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hcs : (∑ i ∈ s, Real.sqrt (f i)) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, Real.sqrt (f i) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq_eq : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  rw [hsq_eq] at hcs
  have hdiv : ((∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ)) ^ 2 ≤
      (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [div_pow]
    have hmul : (∑ i ∈ s, Real.sqrt (f i)) ^ 2 / (s.card : ℝ) ^ 2 ≤
        ((s.card : ℝ) * ∑ i ∈ s, f i) / (s.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hcs (by positivity)
    have hsimp : ((s.card : ℝ) * ∑ i ∈ s, f i) / (s.card : ℝ) ^ 2 =
        (∑ i ∈ s, f i) / (s.card : ℝ) := by
      field_simp [ne_of_gt hcard_pos]
    rw [hsimp] at hmul
    exact hmul
  have hlhs_nn : 0 ≤ (∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) (le_of_lt hcard_pos)
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hdiv

/-- Explicit Gate 4 constant `C₁` converting `C₁_delta * √(Δ_H + C_tail'/H)` into `C₁ * √(δ + H⁻¹)`
using Gate 2 coercivity `c * Δ_H ≤ δ + C₀ / H`. -/
noncomputable def C1Explicit (C1_delta c C0 Ctail' : ℝ) : ℝ :=
  C1_delta * Real.sqrt (max (1 / c) (C0 / c + Ctail'))

/-- Strict positivity of `C₁`. -/
theorem C1Explicit_pos {C1_delta c C0 Ctail' : ℝ}
    (hC1d : 0 < C1_delta) (hc : 0 < c) :
    0 < C1Explicit C1_delta c C0 Ctail' := by
  unfold C1Explicit
  have hmax : 0 < max (1 / c) (C0 / c + Ctail') := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  exact mul_pos hC1d (Real.sqrt_pos.mpr hmax)

/-- Monotonicity of `C₁` in `C1_delta`. -/
theorem C1Explicit_mono_C1_delta {a b c C0 Ctail' : ℝ} (hab : a ≤ b) :
    C1Explicit a c C0 Ctail' ≤ C1Explicit b c C0 Ctail' := by
  unfold C1Explicit
  exact mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)

/-- Monotonicity of `C₁` in `Ctail'`. -/
theorem C1Explicit_mono_Ctail {C1_delta c C0 t₁ t₂ : ℝ} (hC1d : 0 ≤ C1_delta) (ht : t₁ ≤ t₂) :
    C1Explicit C1_delta c C0 t₁ ≤ C1Explicit C1_delta c C0 t₂ := by
  unfold C1Explicit
  apply mul_le_mul_of_nonneg_left _ hC1d
  apply Real.sqrt_le_sqrt
  exact max_le_max_left _ (by linarith)

/-- Antitonicity of `C₁` in the Gate 2 coercivity constant `c` (smaller `c` gives larger `C₁`). -/
theorem C1Explicit_anti_c {C1_delta c₁ c₂ C0 Ctail' : ℝ}
    (hC1d : 0 ≤ C1_delta) (hc₁ : 0 < c₁) (hC0 : 0 ≤ C0) (hc : c₁ ≤ c₂) :
    C1Explicit C1_delta c₂ C0 Ctail' ≤ C1Explicit C1_delta c₁ C0 Ctail' := by
  unfold C1Explicit
  apply mul_le_mul_of_nonneg_left _ hC1d
  apply Real.sqrt_le_sqrt
  apply max_le_max
  · exact one_div_le_one_div_of_le hc₁ hc
  · have hdiv : C0 / c₂ ≤ C0 / c₁ := div_le_div_of_nonneg_left hC0 hc₁ hc
    linarith

/-- Gate 4 + Gate 2 combination theorem (eq. 4.13):
if `c * Δ_H ≤ δ + C₀ / H` with `c > 0`, `δ ≥ 0`, `H > 0`, then
`C1_delta * √(Δ_H + Ctail' / H) ≤ C1Explicit C1_delta c C0 Ctail' * √(δ + H⁻¹)`. -/
theorem tv_error_from_delta {C1_delta c C0 Ctail' ΔH δ H : ℝ}
    (hC1d : 0 ≤ C1_delta) (hc : 0 < c) (hδ : 0 ≤ δ) (hH : 0 < H)
    (hrig : c * ΔH ≤ δ + C0 / H) :
    C1_delta * Real.sqrt (ΔH + Ctail' / H) ≤
      C1Explicit C1_delta c C0 Ctail' * Real.sqrt (δ + H⁻¹) := by
  unfold C1Explicit
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC1d
  set M := max (1 / c) (C0 / c + Ctail')
  have hM_nn : 0 ≤ M := le_trans (by positivity : 0 ≤ 1 / c) (le_max_left _ _)
  rw [← Real.sqrt_mul hM_nn]
  apply Real.sqrt_le_sqrt
  have hΔ : ΔH ≤ (1 / c) * δ + (C0 / c) * H⁻¹ := by
    have := div_le_div_of_nonneg_right hrig (le_of_lt hc)
    have hlhs : c * ΔH / c = ΔH := by field_simp [ne_of_gt hc]
    have hrhs : (δ + C0 / H) / c = (1 / c) * δ + (C0 / c) * H⁻¹ := by
      field_simp [ne_of_gt hc, ne_of_gt hH]
    rw [hlhs, hrhs] at this
    exact this
  have hM1 : 1 / c ≤ M := le_max_left _ _
  have hM2 : C0 / c + Ctail' ≤ M := le_max_right _ _
  have hHinv_nn : 0 ≤ H⁻¹ := inv_nonneg.mpr (le_of_lt hH)
  have htail : ΔH + Ctail' / H ≤ (1 / c) * δ + (C0 / c + Ctail') * H⁻¹ := by
    have : Ctail' / H = Ctail' * H⁻¹ := by ring
    linarith
  nlinarith

end GaussianKLAndAveraging

section SemanticWitnesses

/-- Concrete witness for the exponential Lipschitz bound: `x = 1, y = 2`. -/
theorem witness_abs_exp_neg_sub :
    |Real.exp (-(1 : ℝ)) - Real.exp (-(2 : ℝ))| ≤ Real.exp (-(min (1 : ℝ) 2)) * |(1 : ℝ) - 2| :=
  abs_exp_neg_sub_exp_neg_le 1 2

/-- Concrete witness for `future_kernel_l2_nonneg` at `lw = 1, lv = 2, dw = 1, dv = 3`. -/
theorem witness_future_kernel_l2_exact :
    (1 : ℝ) ^ 2 / (2 * 1) + (2 : ℝ) ^ 2 / (2 * 3) - 2 * 1 * 2 / (1 + 3) = (1 : ℝ) / 6 := by
  have h := future_kernel_l2_eq (lw := 1) (lv := 2) (dw := 1) (dv := 3)
    (by norm_num) (by norm_num)
  norm_num at h ⊢

/-- Concrete witness for `C1Explicit` positivity on Witness 5 scale constants. -/
theorem witness_C1_pos :
    0 < C1Explicit (99853.900726 : ℝ) (0.15936358 : ℝ) 1 2.490150 :=
  C1Explicit_pos (by norm_num) (by norm_num)

end SemanticWitnesses

end KernelContinuityCore
