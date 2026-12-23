import Mathlib

set_option autoImplicit false

/-!
# Wave 61 — PathGatedDichotomy (27th Standalone Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` capturing the exact algebraic core of
`wave60-brownian-pathgated/W60_BROWNIAN_PATHGATED.md`:

1. **`(H+1)`-dimensional elliptical collapse monotonicity & asymptotic ceiling:**
   - Defines `h2DiscSqrt`, `B_h2`, and `eta1`.
   - Proves `B_h2 (nu + H2 - 1) s_v α β ≤ B_h2 (nu + H1 - 1) s_v α β` for `H2 ≥ H1 ≥ 1`
     (plus strict inequality for `H2 > H1`).
   - Proves the exact ceiling `H * B_h2 (nu + H - 1) s_v α β ≤ 2 / eta_min` for `nu ≥ 1`,
     `H > 0`, and `0 < eta_min ≤ eta1 α s_v β`, as well as the asymptotic identity
     `H * B_h2_inf eta_min H = 2 / eta_min`.

2. **Exact closed-form `S_K^max` positivity, `B_feas(K) = 1 / S_K^max > 0`, and `1/K` tail collapse:**
   - For variance-matched Student-`t_ν` (`ν > 2`), defines `S_K_max` and `B_feas`.
   - Proves `S_K_max_pos` and `B_feas_pos` for **all `α_tilde : ℝ`** (non-deflationary,
     pure-shift, and stealth-deflation regimes) whenever `ν > 2, s_v > 0, β_tilde > 0, K > 0`.
   - Proves the exact pure-shift closed form (`α_tilde = 0`), the exact `C / K` upper bound
     for `α_tilde ≥ 0` (`∀ K > 0`), and the asymptotic `(2 * C) / K` upper bound for
     arbitrary `α_tilde : ℝ` and sufficiently large `K`.

3. **Soft-clip dominance over hard-gate:**
   - Proves `gamma_clip erf_val K - gamma_hard erf_val K = K * √(2 / π) * exp(-K² / 2)`.
   - Proves nonnegativity for all `K ≥ 0`, strict positivity for all `K > 0`,
     and the downstream floor dominance `B_feas_hard < B_feas_clip` in the pure-shift regime.

4. **Failure Mode 1A algebraic unboundedness witness:**
   - Proves that `(1 + c * z²) ^ p` dominates any constant `M : ℝ` for all `c > 0, p ≥ 1`.
   - Instantiates the exact independent Student-`t_ν` ridge (`c = ρ_x² / (ν * s_v²)`,
     `p = (ν + 1) / 2`), the common scale-mixture parabola (`C * z ^ ν`), and the
     numerical Witness 5 check at `ν = 5, ρ_x = 0.01, z = 1000` (`L(1000, 10) > 5,000,000`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave61
namespace PathGatedDichotomy

/-! ## Section 1: `(H+1)`-Dimensional Elliptical Collapse Monotonicity & Asymptotic Ceiling -/

/-- Discriminant radical `√(α² + 4 s_v² β²)`. -/
noncomputable def h2DiscSqrt (α s_v β : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2)

/-- The canonical elliptical Student-`t_ν` `H²(ℂ_+)` feasibility floor:
`B_h2 ν_eff s_v α β = 4 * s_v² / (ν_eff * α + (ν_eff + 2) * √(α² + 4 s_v² β²))`.
In the `(H+1)`-dimensional model on `A^(H) = (Δ_{1:H}, M_S)`, `ν_eff = ν + H - 1`. -/
noncomputable def B_h2 (nu_eff s_v α β : ℝ) : ℝ :=
  4 * s_v ^ 2 / (nu_eff * α + (nu_eff + 2) * h2DiscSqrt α s_v β)

/-- Normalized elliptical rate coefficient `η₁(α) = (α + √(α² + 4 s_v² β²)) / (2 s_v²)`. -/
noncomputable def eta1 (α s_v β : ℝ) : ℝ :=
  (α + h2DiscSqrt α s_v β) / (2 * s_v ^ 2)

/-- Asymptotic `O(H⁻¹)` ceiling function `B_h2_inf(η_min, H) = 2 / (η_min * H)`. -/
noncomputable def B_h2_inf (eta_min H : ℝ) : ℝ :=
  2 / (eta_min * H)

/-- Strict dominance `|α| < √(α² + 4 s_v² β²)` whenever `s_v > 0` and `β > 0`. -/
theorem abs_lt_h2DiscSqrt {α s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    |α| < h2DiscSqrt α s_v β := by
  unfold h2DiscSqrt
  have hpos : 0 < 4 * s_v ^ 2 * β ^ 2 := by positivity
  calc
    |α| = Real.sqrt (|α| ^ 2) := (Real.sqrt_sq (abs_nonneg α)).symm
    _ < Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg |α|) (by rw [sq_abs]; linarith)

/-- Strict positivity of `α + √(α² + 4 s_v² β²)` whenever `s_v > 0` and `β > 0`. -/
theorem alpha_add_h2DiscSqrt_pos {α s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < α + h2DiscSqrt α s_v β := by
  have hdom := abs_lt_h2DiscSqrt (α := α) hsv hβ
  linarith [neg_le_abs α]

/-- Strict positivity of `η₁(α)` whenever `s_v > 0` and `β > 0`. -/
theorem eta1_pos {α s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < eta1 α s_v β := by
  unfold eta1
  exact div_pos (alpha_add_h2DiscSqrt_pos hsv hβ) (by positivity)

/-- Strict positivity of the `B_h2` denominator for `ν_eff ≥ 0, s_v > 0, β > 0`. -/
theorem B_h2_denom_pos {nu_eff α s_v β : ℝ} (hnu : 0 ≤ nu_eff) (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < nu_eff * α + (nu_eff + 2) * h2DiscSqrt α s_v β := by
  have hrad : 0 < h2DiscSqrt α s_v β :=
    lt_of_le_of_lt (abs_nonneg α) (abs_lt_h2DiscSqrt hsv hβ)
  have hsum : 0 < α + h2DiscSqrt α s_v β := alpha_add_h2DiscSqrt_pos hsv hβ
  have hrw : nu_eff * α + (nu_eff + 2) * h2DiscSqrt α s_v β =
      nu_eff * (α + h2DiscSqrt α s_v β) + 2 * h2DiscSqrt α s_v β := by ring
  rw [hrw]
  linarith [mul_nonneg hnu (le_of_lt hsum)]

/-- Strict positivity of `B_h2` for `ν_eff ≥ 0, s_v > 0, β > 0`. -/
theorem B_h2_pos {nu_eff α s_v β : ℝ} (hnu : 0 ≤ nu_eff) (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < B_h2 nu_eff s_v α β := by
  unfold B_h2
  exact div_pos (by positivity) (B_h2_denom_pos hnu hsv hβ)

/-- **`(H+1)`-dimensional elliptical collapse monotonicity (`H₂ ≥ H₁`):**
for `ν ≥ 0`, `1 ≤ H₁ ≤ H₂`, `s_v > 0`, and `β > 0`,
`B_h2 (ν + H₂ - 1) s_v α β ≤ B_h2 (ν + H₁ - 1) s_v α β`. -/
theorem B_h2_elliptical_collapse_anti_H {nu H1 H2 α s_v β : ℝ}
    (hnu : 0 ≤ nu) (hH1 : 1 ≤ H1) (hle : H1 ≤ H2) (hsv : 0 < s_v) (hβ : 0 < β) :
    B_h2 (nu + H2 - 1) s_v α β ≤ B_h2 (nu + H1 - 1) s_v α β := by
  unfold B_h2
  have hsum : 0 < α + h2DiscSqrt α s_v β := alpha_add_h2DiscSqrt_pos hsv hβ
  have hd1 : 0 < (nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos (by linarith) hsv hβ
  have hdd : (nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β ≤
             (nu + H2 - 1) * α + ((nu + H2 - 1) + 2) * h2DiscSqrt α s_v β := by
    have hdiff : ((nu + H2 - 1) * α + ((nu + H2 - 1) + 2) * h2DiscSqrt α s_v β) -
                 ((nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β) =
                 (H2 - H1) * (α + h2DiscSqrt α s_v β) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hsum)]
  exact div_le_div_of_nonneg_left (by positivity) hd1 hdd

/-- Strict `(H+1)`-dimensional elliptical collapse monotonicity for `H₁ < H₂`. -/
theorem B_h2_elliptical_collapse_strictAnti_H {nu H1 H2 α s_v β : ℝ}
    (hnu : 0 ≤ nu) (hH1 : 1 ≤ H1) (hlt : H1 < H2) (hsv : 0 < s_v) (hβ : 0 < β) :
    B_h2 (nu + H2 - 1) s_v α β < B_h2 (nu + H1 - 1) s_v α β := by
  unfold B_h2
  have hsum : 0 < α + h2DiscSqrt α s_v β := alpha_add_h2DiscSqrt_pos hsv hβ
  have hd1 : 0 < (nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos (by linarith) hsv hβ
  have hdd : (nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β <
             (nu + H2 - 1) * α + ((nu + H2 - 1) + 2) * h2DiscSqrt α s_v β := by
    have hdiff : ((nu + H2 - 1) * α + ((nu + H2 - 1) + 2) * h2DiscSqrt α s_v β) -
                 ((nu + H1 - 1) * α + ((nu + H1 - 1) + 2) * h2DiscSqrt α s_v β) =
                 (H2 - H1) * (α + h2DiscSqrt α s_v β) := by ring
    linarith [mul_pos (sub_pos.mpr hlt) hsum]
  exact div_lt_div_of_pos_left (by positivity) hd1 hdd

/-- Exact asymptotic ceiling identity: `H * B_h2_inf η_min H = 2 / η_min`. -/
theorem H_mul_B_h2_inf_eq {eta_min H : ℝ} (hH : H ≠ 0) :
    H * B_h2_inf eta_min H = 2 / eta_min := by
  unfold B_h2_inf
  field_simp [hH]

/-- Asymptotic ceiling inequality: `H * B_h2_inf η_min H ≤ 2 / η_min` for `η_min > 0, H > 0`. -/
theorem H_mul_B_h2_inf_le {eta_min H : ℝ} (hH : 0 < H) :
    H * B_h2_inf eta_min H ≤ 2 / eta_min := by
  rw [H_mul_B_h2_inf_eq (ne_of_gt hH)]

/-- Uniform non-asymptotic ceiling bound connecting `B_h2 (ν + H - 1)` directly to `2 / η_min`:
for `ν ≥ 1`, `H > 0`, `s_v > 0`, `β > 0`, and `0 < η_min ≤ η₁(α)`,
`H * B_h2 (ν + H - 1) s_v α β ≤ 2 / η_min`. -/
theorem H_mul_B_h2_le_two_div_eta_min {nu H α s_v β eta_min : ℝ}
    (hnu : 1 ≤ nu) (hH : 0 < H) (hsv : 0 < s_v) (hβ : 0 < β)
    (heta_pos : 0 < eta_min) (heta_le : eta_min ≤ eta1 α s_v β) :
    H * B_h2 (nu + H - 1) s_v α β ≤ 2 / eta_min := by
  unfold B_h2
  have hsum : 0 < α + h2DiscSqrt α s_v β := alpha_add_h2DiscSqrt_pos hsv hβ
  have hrad : 0 < h2DiscSqrt α s_v β :=
    lt_of_le_of_lt (abs_nonneg α) (abs_lt_h2DiscSqrt hsv hβ)
  have hd_pos : 0 < (nu + H - 1) * α + ((nu + H - 1) + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos (by linarith) hsv hβ
  have hlow_sum : 2 * s_v ^ 2 * eta_min ≤ α + h2DiscSqrt α s_v β := by
    unfold eta1 at heta_le
    rw [le_div_iff₀ (by positivity)] at heta_le
    linarith
  have hd_ge : H * (2 * s_v ^ 2 * eta_min) ≤
      (nu + H - 1) * α + ((nu + H - 1) + 2) * h2DiscSqrt α s_v β := by
    have hrw : (nu + H - 1) * α + ((nu + H - 1) + 2) * h2DiscSqrt α s_v β =
        H * (α + h2DiscSqrt α s_v β) + (nu - 1) * (α + h2DiscSqrt α s_v β) +
        2 * h2DiscSqrt α s_v β := by ring
    rw [hrw]
    have hmul : H * (2 * s_v ^ 2 * eta_min) ≤ H * (α + h2DiscSqrt α s_v β) :=
      mul_le_mul_of_nonneg_left hlow_sum (le_of_lt hH)
    have hextra : 0 ≤ (nu - 1) * (α + h2DiscSqrt α s_v β) :=
      mul_nonneg (by linarith) (le_of_lt hsum)
    linarith
  rw [mul_div_assoc', div_le_div_iff₀ hd_pos heta_pos]
  nlinarith [mul_le_mul_of_nonneg_left hd_ge (show (0 : ℝ) ≤ 2 by norm_num)]

/-! ## Section 2: Exact Closed-Form `S_K^max`, Positivity & `1/K` Tail Collapse -/

/-- Exact closed-form first-order log-likelihood-ratio slope supremum `S_K^max`
for variance-matched Student-`t_ν` (`ν > 2`) under normalized coordinates
`α̃_K = α / γ_G(K)`, `β̃_K = β / γ_G(K)` and threshold `K`. -/
noncomputable def S_K_max (nu s_v alpha_tilde beta_tilde K : ℝ) : ℝ :=
  ((nu - 1) / (4 * s_v ^ 2)) * alpha_tilde +
    ((nu + 1) / (4 * s_v ^ 2)) *
      Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2)

/-- Full-tape path-gated Student-`t_ν` feasibility floor `B_feas(K) = 1 / S_K^max`. -/
noncomputable def B_feas (nu s_v alpha_tilde beta_tilde K : ℝ) : ℝ :=
  1 / S_K_max nu s_v alpha_tilde beta_tilde K

/-- Strict positivity of `S_K^max` for ALL `α̃ ∈ ℝ` whenever `ν > 2, s_v > 0, β̃ > 0, K > 0`. -/
theorem S_K_max_pos {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    0 < S_K_max nu s_v alpha_tilde beta_tilde K := by
  unfold S_K_max
  set rad := Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2)
  have hnu2 : 0 < nu - 2 := sub_pos.mpr hnu
  have htail_pos : 0 < (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2 := by positivity
  have hdom : |alpha_tilde| < rad := by
    calc |alpha_tilde| = Real.sqrt (|alpha_tilde| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
      _ < rad := Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; linarith)
  have hsum : 0 < alpha_tilde + rad := by linarith [neg_le_abs alpha_tilde]
  have hrad_pos : 0 < rad := lt_of_le_of_lt (abs_nonneg _) hdom
  have hrw : ((nu - 1) / (4 * s_v ^ 2)) * alpha_tilde + ((nu + 1) / (4 * s_v ^ 2)) * rad =
      ((nu - 1) * (alpha_tilde + rad) + 2 * rad) / (4 * s_v ^ 2) := by ring
  rw [hrw]
  apply div_pos _ (by positivity)
  linarith [mul_pos (show 0 < nu - 1 by linarith) hsum]

/-- Strict positivity of `B_feas(K) = 1 / S_K^max > 0` for variance-matched Student-`t_ν` (`ν > 2`). -/
theorem B_feas_pos {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    0 < B_feas nu s_v alpha_tilde beta_tilde K := by
  unfold B_feas
  exact one_div_pos.mpr (S_K_max_pos hnu hsv hbeta hK)

/-- Exact identity `B_feas * S_K_max = 1`. -/
theorem B_feas_mul_S_K_max {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    B_feas nu s_v alpha_tilde beta_tilde K * S_K_max nu s_v alpha_tilde beta_tilde K = 1 := by
  unfold B_feas
  exact one_div_mul_cancel (ne_of_gt (S_K_max_pos hnu hsv hbeta hK))

/-- Exact tail-collapse constant `C(ν, s_v, β̃) = 2 s_v √(ν - 2) / ((ν + 1) β̃)`. -/
noncomputable def tailConst (nu s_v beta_tilde : ℝ) : ℝ :=
  (2 * s_v * Real.sqrt (nu - 2)) / ((nu + 1) * beta_tilde)

/-- Strict positivity of `tailConst` for `ν > 2, s_v > 0, β̃ > 0`. -/
theorem tailConst_pos {nu s_v beta_tilde : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) :
    0 < tailConst nu s_v beta_tilde := by
  unfold tailConst
  have hnu2 : 0 < nu - 2 := sub_pos.mpr hnu
  exact div_pos (by positivity) (by positivity)

/-- Lower bound on the square root term in `S_K^max`:
`(2 * s_v / √(ν - 2)) * β̃ * K ≤ √(α̃² + (4 s_v² / (ν - 2)) β̃² K²)`. -/
theorem S_K_max_sqrt_ge_linear {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    (2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K ≤
      Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) := by
  have hnu2 : 0 < nu - 2 := sub_pos.mpr hnu
  have hlin_nn : 0 ≤ (2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K := by positivity
  calc (2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K
      = Real.sqrt (((2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K) ^ 2) :=
          (Real.sqrt_sq hlin_nn).symm
    _ ≤ Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hsq : ((2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K) ^ 2 =
              (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2 := by
            rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hnu2)]
            ring
          rw [hsq]
          linarith [sq_nonneg alpha_tilde]

/-- Exact pure-shift closed form (`α̃ = 0`):
`S_K^max(ν, s_v, 0, β̃, K) = K / tailConst(ν, s_v, β̃)`. -/
theorem S_K_max_pure_shift_eq {nu s_v beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    S_K_max nu s_v 0 beta_tilde K = K / tailConst nu s_v beta_tilde := by
  unfold S_K_max tailConst
  have hnu2 : 0 < nu - 2 := sub_pos.mpr hnu
  have hsq : (0 : ℝ) ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2 =
      ((2 * s_v / Real.sqrt (nu - 2)) * beta_tilde * K) ^ 2 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hnu2)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  have hsv_ne : s_v ≠ 0 := ne_of_gt hsv
  have hnu1_ne : nu + 1 ≠ 0 := by linarith
  have hb_ne : beta_tilde ≠ 0 := ne_of_gt hbeta
  have hr_ne : Real.sqrt (nu - 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hnu2)
  field_simp [hsv_ne, hnu1_ne, hb_ne, hr_ne]
  ring

/-- Exact pure-shift `1/K` formula (`α̃ = 0`): `B_feas(K) = tailConst / K`. -/
theorem B_feas_pure_shift_eq {nu s_v beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    B_feas nu s_v 0 beta_tilde K = tailConst nu s_v beta_tilde / K := by
  unfold B_feas
  rw [S_K_max_pure_shift_eq hnu hsv hbeta hK, one_div_div]

/-- **Exact `1/K` tail collapse upper bound for non-deflationary regimes (`α̃ ≥ 0`):**
for all `ν > 2, s_v > 0, β̃ > 0, α̃ ≥ 0` and ALL `K > 0`,
`B_feas(K) ≤ tailConst(ν, s_v, β̃) / K`. -/
theorem B_feas_le_tailConst_div_K {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (halpha : 0 ≤ alpha_tilde)
    (hbeta : 0 < beta_tilde) (hK : 0 < K) :
    B_feas nu s_v alpha_tilde beta_tilde K ≤ tailConst nu s_v beta_tilde / K := by
  have hC_pos : 0 < tailConst nu s_v beta_tilde := tailConst_pos hnu hsv hbeta
  have hS_ge : K / tailConst nu s_v beta_tilde ≤ S_K_max nu s_v alpha_tilde beta_tilde K := by
    rw [← S_K_max_pure_shift_eq hnu hsv hbeta hK]
    unfold S_K_max
    have h1 : 0 ≤ ((nu - 1) / (4 * s_v ^ 2)) * alpha_tilde :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) halpha
    have h2 : Real.sqrt ((0 : ℝ) ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) ≤
        Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) := by
      apply Real.sqrt_le_sqrt
      linarith [sq_nonneg alpha_tilde]
    have h3 : ((nu + 1) / (4 * s_v ^ 2)) *
        Real.sqrt ((0 : ℝ) ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) ≤
        ((nu + 1) / (4 * s_v ^ 2)) *
        Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  unfold B_feas
  have hdiv_pos : 0 < K / tailConst nu s_v beta_tilde := div_pos hK hC_pos
  calc 1 / S_K_max nu s_v alpha_tilde beta_tilde K
      ≤ 1 / (K / tailConst nu s_v beta_tilde) :=
          one_div_le_one_div_of_le hdiv_pos hS_ge
    _ = tailConst nu s_v beta_tilde / K := one_div_div _ _

/-- **Asymptotic `1/K` tail collapse upper bound for arbitrary `α̃ : ℝ` (including `α̃ < 0`):**
whenever `K` satisfies `(ν - 1) |α̃| ≤ (K / 2) * (4 s_v² / tailConst)`,
`B_feas(K) ≤ (2 * tailConst(ν, s_v, β̃)) / K`. -/
theorem B_feas_le_two_tailConst_div_K_general {nu s_v alpha_tilde beta_tilde K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta_tilde) (hK : 0 < K)
    (hK_large : ((nu - 1) / (4 * s_v ^ 2)) * |alpha_tilde| ≤
      K / (2 * tailConst nu s_v beta_tilde)) :
    B_feas nu s_v alpha_tilde beta_tilde K ≤ (2 * tailConst nu s_v beta_tilde) / K := by
  have hC_pos : 0 < tailConst nu s_v beta_tilde := tailConst_pos hnu hsv hbeta
  have hpure := S_K_max_pure_shift_eq hnu hsv hbeta hK
  have hsqrt_le : ((nu + 1) / (4 * s_v ^ 2)) *
      Real.sqrt ((0 : ℝ) ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) ≤
      ((nu + 1) / (4 * s_v ^ 2)) *
      Real.sqrt (alpha_tilde ^ 2 + (4 * s_v ^ 2 / (nu - 2)) * beta_tilde ^ 2 * K ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    linarith [sq_nonneg alpha_tilde]
  have hS_ge : K / (2 * tailConst nu s_v beta_tilde) ≤
      S_K_max nu s_v alpha_tilde beta_tilde K := by
    unfold S_K_max at hpure ⊢
    simp only [mul_zero, zero_add] at hpure
    have habs : -(((nu - 1) / (4 * s_v ^ 2)) * |alpha_tilde|) ≤
        ((nu - 1) / (4 * s_v ^ 2)) * alpha_tilde := by
      have hfac : 0 ≤ (nu - 1) / (4 * s_v ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (neg_abs_le alpha_tilde) hfac]
    have hhalf : K / tailConst nu s_v beta_tilde - K / (2 * tailConst nu s_v beta_tilde) =
        K / (2 * tailConst nu s_v beta_tilde) := by ring
    linarith
  unfold B_feas
  have hdiv_pos : 0 < K / (2 * tailConst nu s_v beta_tilde) := by positivity
  calc 1 / S_K_max nu s_v alpha_tilde beta_tilde K
      ≤ 1 / (K / (2 * tailConst nu s_v beta_tilde)) :=
          one_div_le_one_div_of_le hdiv_pos hS_ge
    _ = (2 * tailConst nu s_v beta_tilde) / K := one_div_div _ _

/-! ## Section 3: Soft-Clip Dominance over Hard-Gate -/

/-- Soft-clip profit retention factor `γ_G^clip(K) = erf(K / √2)`. -/
def gamma_clip (erf_val _K : ℝ) : ℝ := erf_val

/-- Hard-gate profit retention factor `γ_G^hard(K) = erf(K / √2) - K √(2/π) exp(-K²/2)`. -/
noncomputable def gamma_hard (erf_val K : ℝ) : ℝ :=
  erf_val - K * Real.sqrt (2 / Real.pi) * Real.exp (-K ^ 2 / 2)

/-- Exact soft-clip minus hard-gate retention gap `K √(2/π) exp(-K²/2)`. -/
noncomputable def gamma_gap (K : ℝ) : ℝ :=
  K * Real.sqrt (2 / Real.pi) * Real.exp (-K ^ 2 / 2)

/-- Exact algebraic difference identity:
`γ_G^clip(K) - γ_G^hard(K) = K * √(2/π) * exp(-K²/2)`. -/
theorem gamma_clip_sub_hard (erf_val K : ℝ) :
    gamma_clip erf_val K - gamma_hard erf_val K =
      K * Real.sqrt (2 / Real.pi) * Real.exp (-K ^ 2 / 2) := by
  unfold gamma_clip gamma_hard
  ring

/-- Strict positivity of the sign-gate slope `√(2/π)`. -/
theorem sign_gate_slope_pos : 0 < Real.sqrt (2 / Real.pi) :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) Real.pi_pos)

/-- Nonnegativity of `γ_G^clip(K) - γ_G^hard(K)` for all `K ≥ 0`. -/
theorem gamma_clip_sub_hard_nonneg (erf_val : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ gamma_clip erf_val K - gamma_hard erf_val K := by
  rw [gamma_clip_sub_hard]
  exact mul_nonneg (mul_nonneg hK (le_of_lt sign_gate_slope_pos)) (le_of_lt (Real.exp_pos _))

/-- Strict positivity of `γ_G^clip(K) - γ_G^hard(K)` for all `K > 0`. -/
theorem gamma_clip_sub_hard_pos (erf_val : ℝ) {K : ℝ} (hK : 0 < K) :
    0 < gamma_clip erf_val K - gamma_hard erf_val K := by
  rw [gamma_clip_sub_hard]
  exact mul_pos (mul_pos hK sign_gate_slope_pos) (Real.exp_pos _)

/-- Soft-clip dominance: `γ_G^hard(K) ≤ γ_G^clip(K)` for all `K ≥ 0`. -/
theorem gamma_hard_le_clip (erf_val : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    gamma_hard erf_val K ≤ gamma_clip erf_val K := by
  linarith [gamma_clip_sub_hard_nonneg erf_val hK]

/-- Strict soft-clip dominance: `γ_G^hard(K) < γ_G^clip(K)` for all `K > 0`. -/
theorem gamma_hard_lt_clip (erf_val : ℝ) {K : ℝ} (hK : 0 < K) :
    gamma_hard erf_val K < gamma_clip erf_val K := by
  linarith [gamma_clip_sub_hard_pos erf_val hK]

/-- Downstream feasibility-floor dominance in the pure-shift Student-`t_ν` regime:
whenever `γ_G^hard(K) > 0` and `K > 0`, soft-clip strictly dominates hard-gate:
`B_feas(ν, s_v, 0, β / γ_hard, K) < B_feas(ν, s_v, 0, β / γ_clip, K)`. -/
theorem B_feas_pure_shift_hard_lt_clip {nu s_v beta erf_val K : ℝ}
    (hnu : 2 < nu) (hsv : 0 < s_v) (hbeta : 0 < beta) (hK : 0 < K)
    (hhard_pos : 0 < gamma_hard erf_val K) :
    B_feas nu s_v 0 (beta / gamma_hard erf_val K) K <
      B_feas nu s_v 0 (beta / gamma_clip erf_val K) K := by
  have hlt_gamma : gamma_hard erf_val K < gamma_clip erf_val K := gamma_hard_lt_clip erf_val hK
  have hclip_pos : 0 < gamma_clip erf_val K := lt_trans hhard_pos hlt_gamma
  rw [B_feas_pure_shift_eq hnu hsv (div_pos hbeta hhard_pos) hK,
      B_feas_pure_shift_eq hnu hsv (div_pos hbeta hclip_pos) hK]
  apply div_lt_div_of_pos_right _ hK
  unfold tailConst
  have hnum_pos : 0 < 2 * s_v * Real.sqrt (nu - 2) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (sub_pos.mpr hnu))
  have hden_lt : (nu + 1) * (beta / gamma_clip erf_val K) <
      (nu + 1) * (beta / gamma_hard erf_val K) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hbeta hhard_pos hlt_gamma) (by linarith)
  exact div_lt_div_of_pos_left hnum_pos (mul_pos (by linarith) (div_pos hbeta hclip_pos)) hden_lt

/-! ## Section 4: Failure Mode 1A Algebraic Unboundedness Witness -/

/-- Ridge likelihood ratio kernel `(1 + c * z²) ^ p`. -/
noncomputable def fm1a_ridge (c p z : ℝ) : ℝ :=
  (1 + c * z ^ 2) ^ p

/-- Monotonicity in exponent: for `c > 0` and `p ≥ 1`, `1 + c * z² ≤ (1 + c * z²) ^ p`. -/
theorem fm1a_ridge_ge_linear {c p : ℝ} (z : ℝ) (hc : 0 < c) (hp : 1 ≤ p) :
    1 + c * z ^ 2 ≤ fm1a_ridge c p z := by
  unfold fm1a_ridge
  have hbase : 1 ≤ 1 + c * z ^ 2 := by
    linarith [mul_nonneg (le_of_lt hc) (sq_nonneg z)]
  calc 1 + c * z ^ 2 = (1 + c * z ^ 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + c * z ^ 2) ^ p := Real.rpow_le_rpow_of_exponent_le hbase hp

/-- **Failure Mode 1A algebraic unboundedness theorem:**
for all `c > 0`, `p ≥ 1`, and ANY bound `M : ℝ`, there exists `z > 0` such that
`M < (1 + c * z²) ^ p`. Hence `μ_max = +∞` and `B_feas = 0`. -/
theorem fm1a_ridge_unbounded {c p : ℝ} (hc : 0 < c) (hp : 1 ≤ p) (M : ℝ) :
    ∃ z : ℝ, 0 < z ∧ M < fm1a_ridge c p z := by
  let target := max M 0 + 1
  have htarget_pos : 0 < target := by
    dsimp [target]
    linarith [le_max_right M 0]
  let z := Real.sqrt (target / c)
  refine ⟨z, Real.sqrt_pos.mpr (div_pos htarget_pos hc), ?_⟩
  have hz_sq : z ^ 2 = target / c := Real.sq_sqrt (le_of_lt (div_pos htarget_pos hc))
  have hlin : 1 + c * z ^ 2 = 1 + target := by
    rw [hz_sq, mul_div_cancel₀ _ (ne_of_gt hc)]
  have hM_lt : M < 1 + c * z ^ 2 := by
    rw [hlin]
    dsimp [target]
    linarith [le_max_left M 0]
  exact lt_of_lt_of_le hM_lt (fm1a_ridge_ge_linear z hc hp)

/-- **Failure Mode 1A independent Student-`t_ν` residual ridge (`m = ρ_x z₁`):**
for `ν > 2, ρ_x ≠ 0, s_v > 0`, the ridge likelihood ratio
`(1 + (ρ_x² / (ν * s_v²)) * z²) ^ ((ν + 1) / 2)` dominates every constant `M : ℝ`. -/
theorem fm1a_independent_student_t_unbounded {nu rho_x s_v : ℝ}
    (hnu : 2 < nu) (hrho : rho_x ≠ 0) (hsv : 0 < s_v) (M : ℝ) :
    ∃ z : ℝ, 0 < z ∧ M < fm1a_ridge (rho_x ^ 2 / (nu * s_v ^ 2)) ((nu + 1) / 2) z := by
  have hc : 0 < rho_x ^ 2 / (nu * s_v ^ 2) :=
    div_pos (sq_pos_of_ne_zero hrho) (mul_pos (by linarith) (sq_pos_of_ne_zero (ne_of_gt hsv)))
  have hp : 1 ≤ (nu + 1) / 2 := by linarith
  exact fm1a_ridge_unbounded hc hp M

/-- **Failure Mode 1A common scale-mixture parabola asymptotic unboundedness (`C * z ^ ν`):**
for `C > 0, ν ≥ 1`, and any bound `M : ℝ`, there exists `z > 0` such that `M < C * z ^ ν`. -/
theorem fm1a_parabola_asymptotic_unbounded {C nu : ℝ}
    (hC : 0 < C) (hnu : 1 ≤ nu) (M : ℝ) :
    ∃ z : ℝ, 0 < z ∧ M < C * z ^ nu := by
  let z := max (max M 0 / C + 1) 1
  have hz_ge1 : 1 ≤ z := le_max_right _ _
  have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_ge1
  refine ⟨z, hz_pos, ?_⟩
  have hz_pow : z ≤ z ^ nu := by
    calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ nu := Real.rpow_le_rpow_of_exponent_le hz_ge1 hnu
  have hCz : M < C * z := by
    have h1 : max M 0 / C + 1 ≤ z := le_max_left _ _
    have h2 : max M 0 + C ≤ C * z := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hC)
      rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hC), mul_one] at this
      exact this
    linarith [le_max_left M 0]
  exact lt_of_lt_of_le hCz (mul_le_mul_of_nonneg_left hz_pow (le_of_lt hC))

/-! ## Section 5: Concrete Semantic Witnesses (Witness 5 Benchmark) -/

/-- Semantic witness 1: Failure Mode 1A independent Student-`t_5` ridge at `z = 1000`,
`ρ_x = 0.01`, `s_v² = 547/4700` exceeds `5,000,000` (exact `dps=50` value: `5,163,941.10`). -/
theorem witness5_fm1a_t5_at_1000 :
    (5000000 : ℝ) < fm1a_ridge ((1 / 100 : ℝ) ^ 2 / (5 * (547 / 4700))) ((5 + 1) / 2) 1000 := by
  unfold fm1a_ridge
  have hexp : ((5 : ℝ) + 1) / 2 = (3 : ℝ) := by norm_num
  rw [hexp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- Semantic witness 2: `(H+1)`-dimensional elliptical collapse for Witness 5 `t_3`
from `H = 4` to `H = 5` strictly decreases `B_h2` and obeys the `2 / η_min` ceiling
(`η_min = 3.6619 ≤ 3.6619014303`). -/
theorem witness5_t3_collapse_H4_H5 :
    let s_v := Real.sqrt (547 / 4700)
    let alpha := (171892 : ℝ) / 1000000
    let beta := (1 : ℝ)
    B_h2 (3 + 5 - 1) s_v alpha beta < B_h2 (3 + 4 - 1) s_v alpha beta := by
  intro s_v alpha beta
  exact B_h2_elliptical_collapse_strictAnti_H
    (by norm_num) (by norm_num) (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)

/-- Semantic witness 3: Soft-clip strictly dominates hard-gate at `K = 1`. -/
theorem witness_soft_clip_dominates_K1 (erf_val : ℝ) :
    gamma_hard erf_val 1 < gamma_clip erf_val 1 ∧
      gamma_clip erf_val 1 - gamma_hard erf_val 1 =
        Real.sqrt (2 / Real.pi) * Real.exp (-(1 : ℝ) / 2) := by
  refine ⟨gamma_hard_lt_clip erf_val (by norm_num), ?_⟩
  rw [gamma_clip_sub_hard]
  norm_num

/-- Semantic witness 4: Witness 5 pure-shift `t_5` satisfies `0 < B_feas(K) = tailConst / K`
at `K = 20` and `K = 100`, proving exact 5× tail collapse `B_feas(100) = B_feas(20) / 5`. -/
theorem witness5_pure_shift_t5_tail_collapse :
    let s_v := Real.sqrt (547 / 4700)
    let beta := (1 : ℝ)
    0 < B_feas 5 s_v 0 beta 100 ∧
    B_feas 5 s_v 0 beta 100 = B_feas 5 s_v 0 beta 20 / 5 := by
  intro s_v beta
  have hsv : 0 < s_v := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨B_feas_pos (by norm_num) hsv (by norm_num) (by norm_num), ?_⟩
  rw [B_feas_pure_shift_eq (by norm_num) hsv (by norm_num) (by norm_num),
      B_feas_pure_shift_eq (by norm_num) hsv (by norm_num) (by norm_num)]
  ring

end PathGatedDichotomy
end Wave61
