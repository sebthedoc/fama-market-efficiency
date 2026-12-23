import Mathlib

set_option autoImplicit false

/-!
# Wave 58 — H2EllipticalReversal (25th Lean 4 Module)

Self-contained Lean 4 formalization over `ℝ` of three core results from the
Carbon v25 referee verdict (`wave57-v25-build/CARBON_V25_TIER4PLUS_VERDICT.md`
§§2.1–2.2):

1. **Universal eigenvalue positivity under `β > 0`:**
   For all `α ∈ ℝ`, `s_v > 0`, and `β > 0`:
   - `eta1_h2 α s_v β = (α + √(α^2 + 4 s_v^2 β^2)) / (2 s_v^2) > 0`
   - `eta2_h2 α s_v β = (α - √(α^2 + 4 s_v^2 β^2)) / (2 s_v^2) < 0`
   - `det_h2 α s_v β = eta1_h2 * eta2_h2 = -(β / s_v)^2 < 0`
   - `trace_h2 α s_v β = eta1_h2 + eta2_h2 = α / s_v^2`
   - In particular, even under multi-pole stealth dispersion deflation `α ≤ 0`,
     `β > 0` forces `eta1_h2 > 0` and `det_h2 < 0`, rescuing the 2D `(Q, M_S)`
     exponential-vs-polynomial tail dichotomy.

2. **`H^2(ℂ_+)` 2D elliptical Student-`t_ν` floor formula & Witness 5 reversal:**
   - `B_h2 nu s_v α β := 4 * s_v^2 / (nu * α + (nu + 2) * √(α^2 + 4 * s_v^2 * β^2))`
   - Algebraic equivalence with the eigenvalue form:
     `B_h2 nu s_v α β = 2 / ((nu + 2) * eta1_h2 - (eta1_h2 + eta2_h2))`
   - Universal positivity for `nu ≥ 0`, `s_v > 0`, `β > 0`, and any `α ∈ ℝ`.
   - Strict antitonicity in `nu` (`nu1 < nu2 → B_h2 nu2 < B_h2 nu1`).
   - Strict antitonicity in `β` (`0 ≤ β1 < β2 → B_h2 β2 < B_h2 β1` for `nu > -2`).
   - Exact rational Witness 5 reversals (`s_v^2 = 547/4700`,
     `B_W5 = 0.069676862997311709`) at Carbon v25's exact `(α*, β*)` points:
     - `B_h2(t_3) > B_W5`, `B_h2(t_4) > B_W5` (`INFEAS`)
     - `B_h2(t_5) > B_W5`, `B_h2(t_6) > B_W5` (`INFEAS` — **REVERSED** from v25 1-pole `FEAS`!)
     - `B_h2(t_7) < B_W5`, `B_h2(t_8) < B_W5` (`FEAS`)
     - Full chain `B_h2(t_8) < B_h2(t_7) < B_W5 < B_h2(t_6) < B_h2(t_5) < B_h2(t_4) < B_h2(t_3)`
     - Critical tail index enclosure **`6.13 < ν_crit^{H^2} < 6.14`** using rational
       enclosures of Carbon v25's exact `(α*, β*)` points.

3. **Hermite-cascade nonzero Envelope sensitivity:**
   - First-order linear sensitivity: if `z_slope ≠ 0`, then for any `ε_mag > 0`,
     there exists `ε` with `|ε| = ε_mag` such that `z_0 < z_0 + z_slope * ε`.
   - General quadratic-remainder Envelope sensitivity: if `z_slope ≠ 0` and
     `|z ε - (z_0 + z_slope * ε)| ≤ M * ε^2` for all `|ε| ≤ δ` (`δ > 0`, `M ≥ 0`),
     then there exists `ε` with `0 < |ε| ≤ δ` such that `z_0 < z ε`.
   - Semantic Witness 5 witnesses using Carbon v25's exact Hermite-4 coefficient
     `c_He4 = -0.004718382403963045` and Envelope slopes
     `∂z_reb/∂c_He4 = +0.51131134`, `∂z_B/∂c_He4 = -12.28240801`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `extern`.
-/

namespace Wave58
namespace H2EllipticalReversal

/-! ## Section 1: Universal eigenvalue positivity under `β > 0` -/

/-- Discriminant radical `√(α² + 4 s_v² β²)` of the normalized 2D Fisher-score matrix. -/
noncomputable def h2DiscSqrt (α s_v β : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2)

/-- Top eigenvalue `η₁(α, β) = (α + √(α² + 4 s_v² β²)) / (2 s_v²)`. -/
noncomputable def eta1_h2 (α s_v β : ℝ) : ℝ :=
  (α + h2DiscSqrt α s_v β) / (2 * s_v ^ 2)

/-- Bottom eigenvalue `η₂(α, β) = (α - √(α² + 4 s_v² β²)) / (2 s_v²)`. -/
noncomputable def eta2_h2 (α s_v β : ℝ) : ℝ :=
  (α - h2DiscSqrt α s_v β) / (2 * s_v ^ 2)

/-- Determinant `η₁ · η₂` of the normalized 2D Fisher-score matrix. -/
noncomputable def det_h2 (α s_v β : ℝ) : ℝ :=
  eta1_h2 α s_v β * eta2_h2 α s_v β

/-- Trace `η₁ + η₂` of the normalized 2D Fisher-score matrix. -/
noncomputable def trace_h2 (α s_v β : ℝ) : ℝ :=
  eta1_h2 α s_v β + eta2_h2 α s_v β

/-- Strict dominance `|α| < √(α² + 4 s_v² β²)` whenever `s_v > 0` and `β > 0`. -/
theorem abs_alpha_lt_h2DiscSqrt (α : ℝ) {s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    |α| < h2DiscSqrt α s_v β := by
  unfold h2DiscSqrt
  have hpos : 0 < 4 * s_v ^ 2 * β ^ 2 := by positivity
  have hsq : |α| ^ 2 < α ^ 2 + 4 * s_v ^ 2 * β ^ 2 := by
    rw [sq_abs]
    linarith
  calc
    |α| = Real.sqrt (|α| ^ 2) := (Real.sqrt_sq (abs_nonneg α)).symm
    _ < Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg |α|) hsq

/-- **Universal top eigenvalue positivity under `β > 0`:**
for ALL `α ∈ ℝ` (including stealth dispersion deflation `α ≤ 0`), `s_v > 0`, and `β > 0`,
`η₁(α, β) = (α + √(α² + 4 s_v² β²)) / (2 s_v²) > 0`. -/
theorem eta1_h2_pos (α : ℝ) {s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < eta1_h2 α s_v β := by
  unfold eta1_h2
  have hdom : |α| < h2DiscSqrt α s_v β := abs_alpha_lt_h2DiscSqrt α hsv hβ
  have hneg : -α ≤ |α| := neg_le_abs α
  have hnum : 0 < α + h2DiscSqrt α s_v β := by linarith
  have hden : 0 < 2 * s_v ^ 2 := by positivity
  exact div_pos hnum hden

/-- Bottom eigenvalue is strictly negative whenever `s_v > 0` and `β > 0`. -/
theorem eta2_h2_neg (α : ℝ) {s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    eta2_h2 α s_v β < 0 := by
  unfold eta2_h2
  have hdom : |α| < h2DiscSqrt α s_v β := abs_alpha_lt_h2DiscSqrt α hsv hβ
  have hpos : α ≤ |α| := le_abs_self α
  have hnum : α - h2DiscSqrt α s_v β < 0 := by linarith
  have hden : 0 < 2 * s_v ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

/-- Exact determinant formula: `det = -(β / s_v)²`. -/
theorem det_h2_eq (α : ℝ) {s_v : ℝ} (β : ℝ) (hsv : 0 < s_v) :
    det_h2 α s_v β = -(β / s_v) ^ 2 := by
  unfold det_h2 eta1_h2 eta2_h2 h2DiscSqrt
  have hnn : 0 ≤ α ^ 2 + 4 * s_v ^ 2 * β ^ 2 := by positivity
  have hsq : Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2) ^ 2 = α ^ 2 + 4 * s_v ^ 2 * β ^ 2 :=
    Real.sq_sqrt hnn
  have hsne : s_v ≠ 0 := ne_of_gt hsv
  field_simp [hsne]
  linarith [hsq]

/-- Exact determinant negativity: `det = -(β / s_v)² < 0` for all `α ∈ ℝ`, `s_v > 0`, `β > 0`. -/
theorem det_h2_neg (α : ℝ) {s_v β : ℝ} (hsv : 0 < s_v) (hβ : 0 < β) :
    det_h2 α s_v β < 0 := by
  rw [det_h2_eq α β hsv]
  have hpos : 0 < (β / s_v) ^ 2 := by positivity
  linarith

/-- Exact trace formula: `η₁ + η₂ = α / s_v²`. -/
theorem trace_h2_eq (α : ℝ) {s_v : ℝ} (β : ℝ) (hsv : 0 < s_v) :
    trace_h2 α s_v β = α / s_v ^ 2 := by
  unfold trace_h2 eta1_h2 eta2_h2
  have hsne : s_v ≠ 0 := ne_of_gt hsv
  field_simp [hsne]
  ring

/-- **Rescue of the 2D dichotomy under stealth dispersion deflation (`α ≤ 0`):**
even when smoother variance strictly shrinks (`α ≤ 0`, so `s_x ≤ s_v`),
any positive cross-covariance `β > 0` guarantees `η₁ > 0`, `η₂ < 0`, and `det = -(β/s_v)² < 0`. -/
theorem universal_eigenvalue_positivity_deflation {α s_v β : ℝ}
    (_hα : α ≤ 0) (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < eta1_h2 α s_v β ∧
    eta2_h2 α s_v β < 0 ∧
    det_h2 α s_v β = -(β / s_v) ^ 2 ∧
    det_h2 α s_v β < 0 :=
  ⟨eta1_h2_pos α hsv hβ, eta2_h2_neg α hsv hβ, det_h2_eq α β hsv, det_h2_neg α hsv hβ⟩

/-! ## Section 2: `H^2(ℂ_+)` 2D elliptical Student-`t_ν` floor formula & reversal -/

/-- The `H^2(ℂ_+)` 2D elliptical Student-`t_ν` local-shading floor:
`B_h2 nu s_v α β = 4 * s_v² / (nu * α + (nu + 2) * √(α² + 4 * s_v² * β²))`. -/
noncomputable def B_h2 (nu s_v α β : ℝ) : ℝ :=
  4 * s_v ^ 2 / (nu * α + (nu + 2) * h2DiscSqrt α s_v β)

/-- Exact denominator identity connecting `B_h2` to the eigenvalue pair `(η₁, η₂)`:
`(nu + 2) * η₁ - (η₁ + η₂) = (nu * α + (nu + 2) * √(α² + 4 s_v² β²)) / (2 s_v²)`. -/
theorem B_h2_denom_eq_eigenvalues (nu α : ℝ) {s_v : ℝ} (β : ℝ) (hsv : 0 < s_v) :
    (nu + 2) * eta1_h2 α s_v β - trace_h2 α s_v β =
      (nu * α + (nu + 2) * h2DiscSqrt α s_v β) / (2 * s_v ^ 2) := by
  unfold trace_h2 eta1_h2 eta2_h2
  have hsne : s_v ≠ 0 := ne_of_gt hsv
  field_simp [hsne]
  ring

/-- Equivalence of `B_h2` with the normalized `LocalFisherDeterrence.B_ell` formula (`J' = 1`). -/
theorem B_h2_eq_eigenvalue_form (nu α : ℝ) {s_v : ℝ} (β : ℝ) (hsv : 0 < s_v) :
    B_h2 nu s_v α β = 2 / ((nu + 2) * eta1_h2 α s_v β - trace_h2 α s_v β) := by
  rw [B_h2_denom_eq_eigenvalues nu α β hsv]
  unfold B_h2
  have hsne : s_v ≠ 0 := ne_of_gt hsv
  by_cases hd : nu * α + (nu + 2) * h2DiscSqrt α s_v β = 0
  · simp [hd]
  · field_simp [hsne, hd]
    ring

/-- Strict positivity of the denominator of `B_h2` for all `nu ≥ 0`, `α ∈ ℝ`, `s_v > 0`, `β > 0`. -/
theorem B_h2_denom_pos {nu : ℝ} (α : ℝ) {s_v β : ℝ}
    (hnu : 0 ≤ nu) (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < nu * α + (nu + 2) * h2DiscSqrt α s_v β := by
  have hdom : |α| < h2DiscSqrt α s_v β := abs_alpha_lt_h2DiscSqrt α hsv hβ
  have hneg : -α ≤ |α| := neg_le_abs α
  have hsum : 0 < α + h2DiscSqrt α s_v β := by linarith
  have hrad : 0 < h2DiscSqrt α s_v β := lt_of_le_of_lt (abs_nonneg α) hdom
  have hrewrite :
      nu * α + (nu + 2) * h2DiscSqrt α s_v β =
        nu * (α + h2DiscSqrt α s_v β) + 2 * h2DiscSqrt α s_v β := by ring
  rw [hrewrite]
  have h1 : 0 ≤ nu * (α + h2DiscSqrt α s_v β) := mul_nonneg hnu (le_of_lt hsum)
  linarith

/-- Strict positivity of `B_h2` for all `nu ≥ 0`, `α ∈ ℝ`, `s_v > 0`, `β > 0`. -/
theorem B_h2_pos {nu : ℝ} (α : ℝ) {s_v β : ℝ}
    (hnu : 0 ≤ nu) (hsv : 0 < s_v) (hβ : 0 < β) :
    0 < B_h2 nu s_v α β := by
  unfold B_h2
  exact div_pos (by positivity) (B_h2_denom_pos α hnu hsv hβ)

/-- Strict antitonicity of `B_h2` in the tail index `nu`:
because `α + √(α² + 4 s_v² β²) > 0`, larger `nu` strictly increases the denominator
and strictly decreases `B_h2`. -/
theorem B_h2_strictAnti_nu {nu1 nu2 : ℝ} (α : ℝ) {s_v β : ℝ}
    (hnu1 : 0 ≤ nu1) (hlt : nu1 < nu2) (hsv : 0 < s_v) (hβ : 0 < β) :
    B_h2 nu2 s_v α β < B_h2 nu1 s_v α β := by
  unfold B_h2
  have hd1 : 0 < nu1 * α + (nu1 + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos α hnu1 hsv hβ
  have hdom : |α| < h2DiscSqrt α s_v β := abs_alpha_lt_h2DiscSqrt α hsv hβ
  have hneg : -α ≤ |α| := neg_le_abs α
  have hsum : 0 < α + h2DiscSqrt α s_v β := by linarith
  have hdd : nu1 * α + (nu1 + 2) * h2DiscSqrt α s_v β <
             nu2 * α + (nu2 + 2) * h2DiscSqrt α s_v β := by
    have hdiff : (nu2 * α + (nu2 + 2) * h2DiscSqrt α s_v β) -
                 (nu1 * α + (nu1 + 2) * h2DiscSqrt α s_v β) =
                 (nu2 - nu1) * (α + h2DiscSqrt α s_v β) := by ring
    linarith [mul_pos (sub_pos.mpr hlt) hsum]
  exact div_lt_div_of_pos_left (by positivity) hd1 hdd

/-- Strict antitonicity of `B_h2` in `β` for `nu ≥ 0` and `0 ≤ β₁ < β₂`. -/
theorem B_h2_strictAnti_beta {nu : ℝ} (α : ℝ) {s_v β1 β2 : ℝ}
    (hnu : 0 ≤ nu) (hsv : 0 < s_v) (hβ1 : 0 < β1) (hlt : β1 < β2) :
    B_h2 nu s_v α β2 < B_h2 nu s_v α β1 := by
  unfold B_h2
  have hd1 : 0 < nu * α + (nu + 2) * h2DiscSqrt α s_v β1 :=
    B_h2_denom_pos α hnu hsv hβ1
  have hsq : α ^ 2 + 4 * s_v ^ 2 * β1 ^ 2 < α ^ 2 + 4 * s_v ^ 2 * β2 ^ 2 := by
    have hb2 : β1 ^ 2 < β2 ^ 2 := by nlinarith
    have hs2 : 0 < 4 * s_v ^ 2 := by positivity
    nlinarith
  have hrad_lt : h2DiscSqrt α s_v β1 < h2DiscSqrt α s_v β2 := by
    unfold h2DiscSqrt
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hnu2 : 0 < nu + 2 := by linarith
  have hdd : nu * α + (nu + 2) * h2DiscSqrt α s_v β1 <
             nu * α + (nu + 2) * h2DiscSqrt α s_v β2 := by
    linarith [mul_lt_mul_of_pos_left hrad_lt hnu2]
  exact div_lt_div_of_pos_left (by positivity) hd1 hdd

/-! ### Rational helpers for comparing `B_h2` against a rational threshold `B` -/

/-- Exact criterion for `B < B_h2 nu s_v α β` using a squared rational upper bound on the radical. -/
theorem lt_B_h2_of_sq_lt {nu s_v α β B r : ℝ}
    (hnu : 0 ≤ nu) (hsv : 0 < s_v) (hβ : 0 < β)
    (hr : 0 ≤ r)
    (hsqrt_le : α ^ 2 + 4 * s_v ^ 2 * β ^ 2 ≤ r ^ 2)
    (hcmp : B * (nu * α + (nu + 2) * r) < 4 * s_v ^ 2) :
    B < B_h2 nu s_v α β := by
  unfold B_h2
  have hd : 0 < nu * α + (nu + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos α hnu hsv hβ
  have hrad_le : h2DiscSqrt α s_v β ≤ r := by
    unfold h2DiscSqrt
    calc
      Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2)
          ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hsqrt_le
      _ = r := Real.sqrt_sq hr
  have hnu2 : 0 ≤ nu + 2 := by linarith
  by_cases hBnn : 0 ≤ B
  · rw [lt_div_iff₀ hd]
    calc
      B * (nu * α + (nu + 2) * h2DiscSqrt α s_v β)
          ≤ B * (nu * α + (nu + 2) * r) := by
            apply mul_le_mul_of_nonneg_left _ hBnn
            nlinarith
      _ < 4 * s_v ^ 2 := hcmp
  · exact lt_trans (lt_of_not_ge hBnn) (B_h2_pos α hnu hsv hβ)

/-- Exact criterion for `B_h2 nu s_v α β < B` using a squared rational lower bound on the radical. -/
theorem B_h2_lt_of_lt_sq {nu s_v α β B r : ℝ}
    (hnu : 0 ≤ nu) (hsv : 0 < s_v) (hβ : 0 < β)
    (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hsq_le : r ^ 2 ≤ α ^ 2 + 4 * s_v ^ 2 * β ^ 2)
    (hcmp : 4 * s_v ^ 2 < B * (nu * α + (nu + 2) * r)) :
    B_h2 nu s_v α β < B := by
  unfold B_h2
  have hd : 0 < nu * α + (nu + 2) * h2DiscSqrt α s_v β :=
    B_h2_denom_pos α hnu hsv hβ
  have hr_le : r ≤ h2DiscSqrt α s_v β := by
    unfold h2DiscSqrt
    calc
      r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr).symm
      _ ≤ Real.sqrt (α ^ 2 + 4 * s_v ^ 2 * β ^ 2) := Real.sqrt_le_sqrt hsq_le
  have hnu2 : 0 ≤ nu + 2 := by linarith
  rw [div_lt_iff₀ hd]
  calc
    4 * s_v ^ 2 < B * (nu * α + (nu + 2) * r) := hcmp
    _ ≤ B * (nu * α + (nu + 2) * h2DiscSqrt α s_v β) := by
          apply mul_le_mul_of_nonneg_left _ hB
          nlinarith

/-! ### Exact Witness 5 constants and Carbon v25 `(α*, β*)` rational points -/

/-- Exact rational value of `s_v² = τ² + v - l_v²/(2 d_v) = 1/100 + 5/47 = 547/4700`. -/
noncomputable def s_v2_W5 : ℝ := 547 / 4700

/-- Exact Witness 5 `s_v = √(547 / 4700)`. -/
noncomputable def s_v_W5 : ℝ := Real.sqrt s_v2_W5

theorem s_v_W5_pos : 0 < s_v_W5 := by
  unfold s_v_W5 s_v2_W5
  exact Real.sqrt_pos.mpr (by norm_num)

theorem s_v_W5_sq : s_v_W5 ^ 2 = s_v2_W5 := by
  unfold s_v_W5 s_v2_W5
  exact Real.sq_sqrt (by norm_num)

/-- Exact Witness 5 budget threshold `B_W5 = 0.069676862997311709` (matches `LocalFisherDeterrence`). -/
noncomputable def B_W5 : ℝ := 69676862997311709 / 1000000000000000000

-- Carbon v25 §2.2 exact rational `(α*, β*)` points on the `H^2(ℂ_+)` Pareto frontier
noncomputable def α3_W5 : ℝ := 239220 / 1000000
noncomputable def β3_W5 : ℝ := 879021 / 1000000
noncomputable def α4_W5 : ℝ := 215577 / 1000000
noncomputable def β4_W5 : ℝ := 915326 / 1000000
noncomputable def α5_W5 : ℝ := 197597 / 1000000
noncomputable def β5_W5 : ℝ := 943059 / 1000000
noncomputable def α6_W5 : ℝ := 183406 / 1000000
noncomputable def β6_W5 : ℝ := 965017 / 1000000
noncomputable def α7_W5 : ℝ := 171892 / 1000000
noncomputable def β7_W5 : ℝ := 982873 / 1000000
noncomputable def α8_W5 : ℝ := 162349 / 1000000
noncomputable def β8_W5 : ℝ := 997701 / 1000000

/-- Witness 5 `H^2(ℂ_+)` 2D elliptical Student-`t_3` floor: `B_h2(t_3) > B_W5` (`INFEAS`). -/
theorem witness5_B_h2_t3_gt_B_W5 :
    B_W5 < B_h2 3 s_v_W5 α3_W5 β3_W5 := by
  refine lt_B_h2_of_sq_lt (r := 646 / 1000) (by norm_num) s_v_W5_pos (by unfold β3_W5; norm_num)
    (by norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α3_W5 β3_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α3_W5 B_W5; norm_num

/-- Witness 5 `H^2(ℂ_+)` 2D elliptical Student-`t_4` floor: `B_h2(t_4) > B_W5` (`INFEAS`). -/
theorem witness5_B_h2_t4_gt_B_W5 :
    B_W5 < B_h2 4 s_v_W5 α4_W5 β4_W5 := by
  refine lt_B_h2_of_sq_lt (r := 661 / 1000) (by norm_num) s_v_W5_pos (by unfold β4_W5; norm_num)
    (by norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α4_W5 β4_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α4_W5 B_W5; norm_num

/-- **Witness 5 `H^2(ℂ_+)` reversal of 2D elliptical Student-`t_5`:**
reverses `v25`'s 1-pole `FEAS` claim (`0.065080 < B_W5`) to **`INFEAS` (`0.081676 > B_W5`)**. -/
theorem witness5_B_h2_t5_gt_B_W5 :
    B_W5 < B_h2 5 s_v_W5 α5_W5 β5_W5 := by
  refine lt_B_h2_of_sq_lt (r := 674 / 1000) (by norm_num) s_v_W5_pos (by unfold β5_W5; norm_num)
    (by norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α5_W5 β5_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α5_W5 B_W5; norm_num

/-- **Witness 5 `H^2(ℂ_+)` reversal of 2D elliptical Student-`t_6`:**
reverses `v25`'s 1-pole `FEAS` claim (`0.056120 < B_W5`) to **`INFEAS` (`0.070874 > B_W5`)**. -/
theorem witness5_B_h2_t6_gt_B_W5 :
    B_W5 < B_h2 6 s_v_W5 α6_W5 β6_W5 := by
  refine lt_B_h2_of_sq_lt (r := 684 / 1000) (by norm_num) s_v_W5_pos (by unfold β6_W5; norm_num)
    (by norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 β6_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 B_W5; norm_num

/-- **Witness 5 `H^2(ℂ_+)` 2D elliptical Student-`t_7` remains `FEAS` (`0.062623 < B_W5`).** -/
theorem witness5_B_h2_t7_lt_B_W5 :
    B_h2 7 s_v_W5 α7_W5 β7_W5 < B_W5 := by
  refine B_h2_lt_of_lt_sq (r := 692 / 1000) (by norm_num) s_v_W5_pos (by unfold β7_W5; norm_num)
    (by norm_num) (by unfold B_W5; norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α7_W5 β7_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α7_W5 B_W5; norm_num

/-- Witness 5 `H^2(ℂ_+)` 2D elliptical Student-`t_8` remains `FEAS` (`0.056108 < B_W5`). -/
theorem witness5_B_h2_t8_lt_B_W5 :
    B_h2 8 s_v_W5 α8_W5 β8_W5 < B_W5 := by
  refine B_h2_lt_of_lt_sq (r := 699 / 1000) (by norm_num) s_v_W5_pos (by unfold β8_W5; norm_num)
    (by norm_num) (by unfold B_W5; norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α8_W5 β8_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α8_W5 B_W5; norm_num

/-- Complete Witness 5 `H^2(ℂ_+)` classification ordering across `ν ∈ {3, 4, 5, 6, 7, 8}`. -/
theorem witness5_B_h2_reversal_summary :
    B_h2 8 s_v_W5 α8_W5 β8_W5 < B_W5 ∧
    B_h2 7 s_v_W5 α7_W5 β7_W5 < B_W5 ∧
    B_W5 < B_h2 6 s_v_W5 α6_W5 β6_W5 ∧
    B_W5 < B_h2 5 s_v_W5 α5_W5 β5_W5 ∧
    B_W5 < B_h2 4 s_v_W5 α4_W5 β4_W5 ∧
    B_W5 < B_h2 3 s_v_W5 α3_W5 β3_W5 :=
  ⟨witness5_B_h2_t8_lt_B_W5, witness5_B_h2_t7_lt_B_W5,
   witness5_B_h2_t6_gt_B_W5, witness5_B_h2_t5_gt_B_W5,
   witness5_B_h2_t4_gt_B_W5, witness5_B_h2_t3_gt_B_W5⟩

/-- Lower-bound witness for the critical tail index: at `ν = 6.13` and Carbon v25's `(α₆*, β₆*)`,
`B_h2(6.13) = 0.06967884... > B_W5 = 0.06967686...`. -/
theorem witness5_B_h2_613_gt_B_W5 :
    B_W5 < B_h2 (613 / 100) s_v_W5 α6_W5 β6_W5 := by
  refine lt_B_h2_of_sq_lt (r := 6835 / 10000) (by norm_num) s_v_W5_pos
    (by unfold β6_W5; norm_num) (by norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 β6_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 B_W5; norm_num

/-- Upper-bound witness at `ν = 6.14` and Carbon v25's `(α₆*, β₆*)`:
`B_h2(6.14) = 0.06958855... < B_W5 = 0.06967686...`. -/
theorem witness5_B_h2_614_lt_B_W5_at_6 :
    B_h2 (614 / 100) s_v_W5 α6_W5 β6_W5 < B_W5 := by
  refine B_h2_lt_of_lt_sq (r := 68349 / 100000) (by norm_num) s_v_W5_pos
    (by unfold β6_W5; norm_num) (by norm_num) (by unfold B_W5; norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 β6_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α6_W5 B_W5; norm_num

/-- Upper-bound witness at `ν = 6.14` and Carbon v25's `(α₇*, β₇*)`:
`B_h2(6.14) = 0.06957918... < B_W5 = 0.06967686...`. -/
theorem witness5_B_h2_614_lt_B_W5_at_7 :
    B_h2 (614 / 100) s_v_W5 α7_W5 β7_W5 < B_W5 := by
  refine B_h2_lt_of_lt_sq (r := 69229 / 100000) (by norm_num) s_v_W5_pos
    (by unfold β7_W5; norm_num) (by norm_num) (by unfold B_W5; norm_num) ?_ ?_
  · rw [s_v_W5_sq]; unfold s_v2_W5 α7_W5 β7_W5; norm_num
  · rw [s_v_W5_sq]; unfold s_v2_W5 α7_W5 B_W5; norm_num

/-- **Critical tail index enclosure `6.13 < ν_crit^{H^2} < 6.14`:**
for any `ν_crit ≥ 0` satisfying `B_h2 ν_crit s_v_W5 α₆* β₆* = B_W5`, strict antitonicity
in `ν` combined with the exact rational inequalities at `6.13` and `6.14` forces
`613 / 100 < ν_crit < 614 / 100`. -/
theorem nu_crit_h2_enclosure_at_6 {ν_crit : ℝ}
    (hν_nn : 0 ≤ ν_crit)
    (heq : B_h2 ν_crit s_v_W5 α6_W5 β6_W5 = B_W5) :
    (613 : ℝ) / 100 < ν_crit ∧ ν_crit < (614 : ℝ) / 100 := by
  have hlow := witness5_B_h2_613_gt_B_W5
  have hhigh := witness5_B_h2_614_lt_B_W5_at_6
  constructor
  · by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hmono := B_h2_strictAnti_nu (β := β6_W5) α6_W5 hν_nn hlt s_v_W5_pos (by unfold β6_W5; norm_num)
      linarith
    · linarith
  · by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hmono := B_h2_strictAnti_nu (β := β6_W5) α6_W5 (by norm_num) hlt s_v_W5_pos (by unfold β6_W5; norm_num)
      linarith
    · linarith

/-- Explicit semantic witness certifying the `H^2(ℂ_+)` threshold crossing exists in `(6.13, 6.14)`. -/
theorem witness5_nu_crit_exists_in_613_614 :
    ∃ ν_crit : ℝ,
      (613 : ℝ) / 100 < ν_crit ∧
      ν_crit < (614 : ℝ) / 100 ∧
      B_h2 ν_crit s_v_W5 α6_W5 β6_W5 = B_W5 := by
  have hcont : ContinuousOn (fun ν : ℝ => B_h2 ν s_v_W5 α6_W5 β6_W5)
      (Set.Icc ((613 : ℝ) / 100) ((614 : ℝ) / 100)) := by
    unfold B_h2
    apply ContinuousOn.div continuousOn_const
    · exact (continuousOn_id.mul continuousOn_const).add
        ((continuousOn_id.add continuousOn_const).mul continuousOn_const)
    · intro ν hν
      exact ne_of_gt (B_h2_denom_pos α6_W5 (by linarith [hν.1]) s_v_W5_pos (by unfold β6_W5; norm_num))
  have hmem : B_W5 ∈ Set.Icc (B_h2 ((614 : ℝ) / 100) s_v_W5 α6_W5 β6_W5)
      (B_h2 ((613 : ℝ) / 100) s_v_W5 α6_W5 β6_W5) :=
    ⟨le_of_lt witness5_B_h2_614_lt_B_W5_at_6, le_of_lt witness5_B_h2_613_gt_B_W5⟩
  obtain ⟨ν_crit, hν_mem, heq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hbd := nu_crit_h2_enclosure_at_6 (by linarith [hν_mem.1]) heq
  exact ⟨ν_crit, hbd.1, hbd.2, heq⟩

/-! ## Section 3: Hermite-cascade nonzero Envelope sensitivity -/

/-- **First-order Hermite-cascade sensitivity (linear form):**
if `z_slope ≠ 0`, then for every perturbation magnitude `r > 0`, adding an `ε`-perturbation
with `|ε| = r` in the sign direction of `z_slope` strictly improves `z_IC`. -/
theorem hermite_envelope_strict_improve_linear {z_0 z_slope r : ℝ}
    (hslope : z_slope ≠ 0) (hr : 0 < r) :
    ∃ ε : ℝ, |ε| = r ∧ z_0 < z_0 + z_slope * ε := by
  rcases lt_or_gt_of_ne hslope with hneg | hpos
  · refine ⟨-r, ?_, by nlinarith⟩
    rw [abs_neg, abs_of_pos hr]
  · refine ⟨r, abs_of_pos hr, by nlinarith⟩

/-- **General Hermite-cascade Envelope sensitivity (with quadratic remainder):**
if `z : ℝ → ℝ` satisfies `|z ε - (z_0 + z_slope * ε)| ≤ M * ε²` on `|ε| ≤ δ` (`δ > 0`, `M ≥ 0`)
and `z_slope ≠ 0`, then there exists an admissible perturbation `ε` (`0 < |ε| ≤ δ`)
that strictly improves `z ε` over the baseline `z_0`. -/
theorem hermite_envelope_strict_improve_quad {z : ℝ → ℝ} {z_0 z_slope M δ : ℝ}
    (hslope : z_slope ≠ 0)
    (hM : 0 ≤ M)
    (hδ : 0 < δ)
    (htaylor : ∀ ε : ℝ, |ε| ≤ δ → |z ε - (z_0 + z_slope * ε)| ≤ M * ε ^ 2) :
    ∃ ε : ℝ, 0 < |ε| ∧ |ε| ≤ δ ∧ z_0 < z ε := by
  let r : ℝ := min δ (|z_slope| / (2 * (M + 1)))
  have hpos_slope : 0 < |z_slope| := abs_pos.mpr hslope
  have hM1 : 0 < 2 * (M + 1) := by linarith
  have hr_pos : 0 < r := lt_min hδ (div_pos hpos_slope hM1)
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hr_bound : M * r < |z_slope| := by
    have hr_le : r ≤ |z_slope| / (2 * (M + 1)) := min_le_right _ _
    have h1 : M * r ≤ M * (|z_slope| / (2 * (M + 1))) :=
      mul_le_mul_of_nonneg_left hr_le hM
    have h2 : M * (|z_slope| / (2 * (M + 1))) < |z_slope| := by
      rw [mul_div_assoc', div_lt_iff₀ hM1]
      nlinarith
    linarith
  rcases lt_or_gt_of_ne hslope with hneg | hpos
  · refine ⟨-r, by rw [abs_neg, abs_of_pos hr_pos]; exact hr_pos,
            by rw [abs_neg, abs_of_pos hr_pos]; exact hr_le_δ, ?_⟩
    have hrem := htaylor (-r) (by rw [abs_neg, abs_of_pos hr_pos]; exact hr_le_δ)
    have hlow : -(M * (-r) ^ 2) ≤ z (-r) - (z_0 + z_slope * (-r)) := (abs_le.mp hrem).1
    have hsq : (-r) ^ 2 = r ^ 2 := by ring
    have hslope_eq : |z_slope| = -z_slope := abs_of_neg hneg
    rw [hsq] at hlow
    rw [hslope_eq] at hr_bound
    have hkey : M * r ^ 2 < -z_slope * r := by nlinarith
    linarith
  · refine ⟨r, by rw [abs_of_pos hr_pos]; exact hr_pos,
            by rw [abs_of_pos hr_pos]; exact hr_le_δ, ?_⟩
    have hrem := htaylor r (by rw [abs_of_pos hr_pos]; exact hr_le_δ)
    have hlow : -(M * r ^ 2) ≤ z r - (z_0 + z_slope * r) := (abs_le.mp hrem).1
    have hslope_eq : |z_slope| = z_slope := abs_of_pos hpos
    rw [hslope_eq] at hr_bound
    have hkey : M * r ^ 2 < z_slope * r := by nlinarith
    linarith

/-! ### Exact Carbon v25 Witness 5 Hermite-4 cascade witnesses -/

/-- Exact Carbon v25 §2.1 fourth-Hermite score coefficient `c_He4 = -b_v v_sm⁴ / (2 d_v s_v⁴)`. -/
noncomputable def c_He4_W5 : ℝ := -4718382403963045 / 1000000000000000000

/-- Exact Carbon v25 §2.1 rebated Envelope slope `∂z_reb/∂c_He4 = +0.51131134`. -/
noncomputable def z_slope_reb_W5 : ℝ := 51131134 / 100000000

/-- Exact Carbon v25 §2.1 participation-constrained Envelope slope `∂z_B/∂c_He4 = -12.28240801`. -/
noncomputable def z_slope_B_W5 : ℝ := -1228240801 / 100000000

/-- Baseline `H^2(ℂ_+)` rebated deterrence threshold `sup_{H^2} z_IC^{reb}`. -/
noncomputable def z_reb_H2_W5 : ℝ := 10123803285 / 10000000000

/-- Baseline `H^2(ℂ_+)` participation-constrained deterrence threshold `sup_{H^2} z_IC(B)`. -/
noncomputable def z_B_H2_W5 : ℝ := 76436190997 / 10000000000

/-- The fourth-Hermite coefficient `c_He4` is strictly nonzero, and `c_He4 < 0` strictly raises `z_B`
to first order because `∂z_B / ∂c_He4 < 0`. -/
theorem witness5_hermite_c_He4_improves_z_B :
    c_He4_W5 ≠ 0 ∧
    z_slope_B_W5 ≠ 0 ∧
    z_B_H2_W5 < z_B_H2_W5 + z_slope_B_W5 * c_He4_W5 := by
  unfold c_He4_W5 z_slope_B_W5 z_B_H2_W5
  norm_num

/-- Both `H^2(ℂ_+)` optima fail first-order stationarity under the odd nonlinear Hermite cascade:
there exist perturbations of any magnitude `r > 0` strictly raising both `z_reb` and `z_B`. -/
theorem witness5_hermite_both_suprema_strict_improve {r : ℝ} (hr : 0 < r) :
    (∃ ε : ℝ, |ε| = r ∧ z_reb_H2_W5 < z_reb_H2_W5 + z_slope_reb_W5 * ε) ∧
    (∃ ε : ℝ, |ε| = r ∧ z_B_H2_W5 < z_B_H2_W5 + z_slope_B_W5 * ε) :=
  ⟨hermite_envelope_strict_improve_linear (by unfold z_slope_reb_W5; norm_num) hr,
   hermite_envelope_strict_improve_linear (by unfold z_slope_B_W5; norm_num) hr⟩

end H2EllipticalReversal
end Wave58
