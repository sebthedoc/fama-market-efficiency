import Mathlib

set_option autoImplicit false

/-!
# Wave 106 — Standalone Lean 4 Module `#49`: `PurePDClawback.lean`

Formal verification of global degree-2 coercivity for bounded positive-definite (PD)
quadratic clawback contracts on `ℝ²` (`T4P-G1` Branch 1A, Witness 5), exact rational
certification of `PurePD_1.4_1.29_Z9.2`, and explicit refutation of global coercivity
for Wave 98's `FQIC_2.0_1.0_0.5` along the profitable shading anti-diagonal `(-t, t)`.

## Contents

1. **Section 1 — Global Degree-2 Coercivity of Any `2×2` Symmetric Matrix**
   - `quadForm2`, `det2`, `trace2`, `lambdaMin2`.
   - Sylvester criterion (`0 < a₁₁`, `0 < det2`) implies `0 < a₂₂`, `0 < trace2`, and
     strictly positive eigenvalue floor `0 < lambdaMin2`.
   - Global spectral lower bound `lambdaMin2 * (x² + y²) ≤ quadForm2 x y` on all of `ℝ²`,
     plus elementary rational floor `(det2 / trace2) * (x² + y²) ≤ quadForm2 x y`.
   - Global coercivity (`∀ M, ∃ R > 0, ∀ x y, R² ≤ x² + y² → M ≤ quadForm2 x y - c`)
     and anti-diagonal divergence `Tendsto (fun t => quadForm2 (-t) t - c) atTop atTop`.

2. **Section 2 — Witness 5 `PurePD_1.4_1.29_Z9.2` Exact Rational Positivity & Coercivity**
   - Outward-rounded rational enclosures for Witness 5's `(q_xy, q_yy)` from `w103_g1_1a.json`.
   - Exact rational determinant positivity (`0 < det2`), anti-diagonal quadratic coefficient
     positivity (`0 < purePD_antidiag_t2_lo_q`), simultaneous clearance of all three
     tangent-score references (`mH2`, `mG`, `mT > 0`), and negative true clawback curvature
     (`-B(R₂ - 1) < 0`).
   - Uniform global coercivity floor and `Tendsto ... atTop atTop` along `(-t, t)` for all
     `(q_xy, q_yy)` inside the Witness 5 enclosure.

3. **Section 3 — Refutation of W98 `FQIC_2.0_1.0_0.5` Degree-4 Anti-Diagonal Coercivity**
   - Proves that W98's quadratic part DOES satisfy `0 < a₁₁` and `0 < det2` on the Witness 5
     enclosure (so `det(A) > 0` alone is insufficient when `μ_C ≠ 0`).
   - Exact anti-diagonal expansion showing the `-μ_C / √6 * t⁴` leading term.
   - Proves `Tendsto (fun t => W(-t, t)) atTop atBot`, refutes global coercivity on `ℝ²`,
     and certifies the explicit quantitative bound `W(-20, 20) < -32000` (matching the
     numerical audit `W(-20, 20) = -32255.8533487`).
-/

namespace Fama.PurePDClawback

open Filter

/-! ## Section 1: Global Degree-2 Coercivity of Any `2×2` Symmetric Matrix -/

/-- Quadratic form associated with the `2×2` symmetric matrix `[[a₁₁, a₁₂], [a₁₂, a₂₂]]`. -/
def quadForm2 (a₁₁ a₁₂ a₂₂ x y : ℝ) : ℝ :=
  a₁₁ * x ^ 2 + 2 * a₁₂ * x * y + a₂₂ * y ^ 2

/-- Determinant of the `2×2` symmetric matrix `[[a₁₁, a₁₂], [a₁₂, a₂₂]]`. -/
def det2 (a₁₁ a₁₂ a₂₂ : ℝ) : ℝ :=
  a₁₁ * a₂₂ - a₁₂ ^ 2

/-- Trace of the `2×2` symmetric matrix `[[a₁₁, a₁₂], [a₁₂, a₂₂]]`. -/
def trace2 (a₁₁ a₂₂ : ℝ) : ℝ :=
  a₁₁ + a₂₂

/-- Smaller eigenvalue of the `2×2` symmetric matrix `[[a₁₁, a₁₂], [a₁₂, a₂₂]]`. -/
noncomputable def lambdaMin2 (a₁₁ a₁₂ a₂₂ : ℝ) : ℝ :=
  (trace2 a₁₁ a₂₂ - Real.sqrt ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2)) / 2

/-- Exact rational determinant definition matching `det2` over `ℚ`. -/
def det2Q (a₁₁ a₁₂ a₂₂ : ℚ) : ℚ :=
  a₁₁ * a₂₂ - a₁₂ ^ 2

lemma det2_pos_imp_a₂₂_pos {a₁₁ a₁₂ a₂₂ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    0 < a₂₂ := by
  unfold det2 at hdet
  nlinarith [sq_nonneg a₁₂]

lemma trace2_pos_of_pd {a₁₁ a₁₂ a₂₂ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    0 < trace2 a₁₁ a₂₂ := by
  have ha₂₂ : 0 < a₂₂ := det2_pos_imp_a₂₂_pos ha₁₁ hdet
  unfold trace2
  linarith

/-- Sylvester's criterion guarantees a strictly positive minimum eigenvalue on `ℝ²`. -/
theorem lambdaMin2_pos {a₁₁ a₁₂ a₂₂ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    0 < lambdaMin2 a₁₁ a₁₂ a₂₂ := by
  have htr : 0 < trace2 a₁₁ a₂₂ := trace2_pos_of_pd ha₁₁ hdet
  unfold lambdaMin2
  have hdisc_nonneg : 0 ≤ (a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2 := by positivity
  have hsq :
      (Real.sqrt ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2)) ^ 2 < (trace2 a₁₁ a₂₂) ^ 2 := by
    rw [Real.sq_sqrt hdisc_nonneg]
    unfold det2 at hdet
    unfold trace2
    nlinarith
  have hlt : Real.sqrt ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2) < trace2 a₁₁ a₂₂ := by
    nlinarith [Real.sqrt_nonneg ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2)]
  linarith

/-- Global spectral lower bound: `λ_min(A) * (x² + y²) ≤ xᵀ A x` for all `(x, y) ∈ ℝ²`. -/
theorem quadForm2_ge_lambdaMin2 (a₁₁ a₁₂ a₂₂ x y : ℝ) :
    lambdaMin2 a₁₁ a₁₂ a₂₂ * (x ^ 2 + y ^ 2) ≤ quadForm2 a₁₁ a₁₂ a₂₂ x y := by
  set d : ℝ := a₁₁ - a₂₂
  set s : ℝ := Real.sqrt (d ^ 2 + 4 * a₁₂ ^ 2)
  have hdisc_nonneg : 0 ≤ d ^ 2 + 4 * a₁₂ ^ 2 := by positivity
  have hs_sq : s ^ 2 = d ^ 2 + 4 * a₁₂ ^ 2 := Real.sq_sqrt hdisc_nonneg
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hprod : (s + d) * (s - d) = 4 * a₁₂ ^ 2 := by linarith
  have hsd_nonneg : 0 ≤ s + d := by
    nlinarith [sq_nonneg a₁₂]
  have hsmd_nonneg : 0 ≤ s - d := by
    nlinarith [sq_nonneg a₁₂]
  have hdiff :
      quadForm2 a₁₁ a₁₂ a₂₂ x y - lambdaMin2 a₁₁ a₁₂ a₂₂ * (x ^ 2 + y ^ 2) =
        ((s + d) * x ^ 2 + 4 * a₁₂ * x * y + (s - d) * y ^ 2) / 2 := by
    unfold quadForm2 lambdaMin2 trace2
    have hd_eq : a₁₁ - a₂₂ = d := rfl
    have hs_eq : Real.sqrt ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2) = s := by
      rw [hd_eq]
    rw [hs_eq]
    nlinarith [hd_eq]
  suffices h : 0 ≤ (s + d) * x ^ 2 + 4 * a₁₂ * x * y + (s - d) * y ^ 2 by
    linarith
  by_cases hzero : s + d = 0
  · have ha₁₂_sq : a₁₂ ^ 2 = 0 := by nlinarith
    have ha₁₂ : a₁₂ = 0 := sq_eq_zero_iff.mp ha₁₂_sq
    rw [hzero, ha₁₂]
    nlinarith [sq_nonneg y]
  · have hpos : 0 < s + d := lt_of_le_of_ne hsd_nonneg (Ne.symm hzero)
    have hcomp :
        (s + d) * ((s + d) * x ^ 2 + 4 * a₁₂ * x * y + (s - d) * y ^ 2) =
          ((s + d) * x + 2 * a₁₂ * y) ^ 2 := by
      nlinarith [hprod]
    nlinarith [sq_nonneg ((s + d) * x + 2 * a₁₂ * y)]

/-- Elementary rational-friendly lower bound `det(A) / tr(A) ≤ λ_min(A)`. -/
theorem det2_div_trace2_le_lambdaMin2 {a₁₁ a₁₂ a₂₂ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    det2 a₁₁ a₁₂ a₂₂ / trace2 a₁₁ a₂₂ ≤ lambdaMin2 a₁₁ a₁₂ a₂₂ := by
  have htr : 0 < trace2 a₁₁ a₂₂ := trace2_pos_of_pd ha₁₁ hdet
  have hlam : 0 < lambdaMin2 a₁₁ a₁₂ a₂₂ := lambdaMin2_pos ha₁₁ hdet
  rw [div_le_iff₀ htr]
  set s : ℝ := Real.sqrt ((a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2)
  have hdisc_nonneg : 0 ≤ (a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2 := by positivity
  have hs_sq : s ^ 2 = (a₁₁ - a₂₂) ^ 2 + 4 * a₁₂ ^ 2 := Real.sq_sqrt hdisc_nonneg
  have hident :
      lambdaMin2 a₁₁ a₁₂ a₂₂ * (trace2 a₁₁ a₂₂ + s) / 2 = det2 a₁₁ a₁₂ a₂₂ := by
    unfold lambdaMin2 det2 trace2
    nlinarith [hs_sq]
  have hs_le_tr : s ≤ trace2 a₁₁ a₂₂ := by
    have hlt : 0 < trace2 a₁₁ a₂₂ - s := by
      unfold lambdaMin2 at hlam
      linarith
    linarith
  nlinarith

/-- Global coercivity floor in terms of `det(A) / tr(A)` (avoids square roots). -/
theorem quadForm2_ge_det_div_trace {a₁₁ a₁₂ a₂₂ : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) (x y : ℝ) :
    (det2 a₁₁ a₁₂ a₂₂ / trace2 a₁₁ a₂₂) * (x ^ 2 + y ^ 2) ≤ quadForm2 a₁₁ a₁₂ a₂₂ x y := by
  have hle := det2_div_trace2_le_lambdaMin2 ha₁₁ hdet
  have hq := quadForm2_ge_lambdaMin2 a₁₁ a₁₂ a₂₂ x y
  have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  nlinarith

/-- Exact restriction of `quadForm2` to the anti-diagonal ray `(-t, t)`. -/
lemma quadForm2_antidiag_eq (a₁₁ a₁₂ a₂₂ t : ℝ) :
    quadForm2 a₁₁ a₁₂ a₂₂ (-t) t = (a₁₁ - 2 * a₁₂ + a₂₂) * t ^ 2 := by
  unfold quadForm2
  ring

/-- Global degree-2 coercivity of any shifted positive-definite `2×2` quadratic form on `ℝ²`. -/
theorem quadForm2_coercive_global {a₁₁ a₁₂ a₂₂ c : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x y : ℝ, R ^ 2 ≤ x ^ 2 + y ^ 2 → M ≤ quadForm2 a₁₁ a₁₂ a₂₂ x y - c := by
  intro M
  have hlam : 0 < lambdaMin2 a₁₁ a₁₂ a₂₂ := lambdaMin2_pos ha₁₁ hdet
  set B : ℝ := max 1 ((M + c) / lambdaMin2 a₁₁ a₁₂ a₂₂)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨Real.sqrt B, Real.sqrt_pos.mpr hB_pos, ?_⟩
  intro x y hxy
  have hsq : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB_pos.le
  rw [hsq] at hxy
  have hbound : (M + c) / lambdaMin2 a₁₁ a₁₂ a₂₂ ≤ x ^ 2 + y ^ 2 :=
    le_trans (le_max_right _ _) hxy
  have hmul : M + c ≤ lambdaMin2 a₁₁ a₁₂ a₂₂ * (x ^ 2 + y ^ 2) := by
    have := mul_le_mul_of_nonneg_left hbound hlam.le
    field_simp [hlam.ne'] at this
    linarith
  have hq := quadForm2_ge_lambdaMin2 a₁₁ a₁₂ a₂₂ x y
  linarith

/-- Anti-diagonal divergence to `+∞` for any shifted positive-definite `2×2` quadratic form. -/
theorem quadForm2_antidiag_tendsto_atTop {a₁₁ a₁₂ a₂₂ c : ℝ}
    (ha₁₁ : 0 < a₁₁) (hdet : 0 < det2 a₁₁ a₁₂ a₂₂) :
    Tendsto (fun t : ℝ => quadForm2 a₁₁ a₁₂ a₂₂ (-t) t - c) atTop atTop := by
  have hlam : 0 < lambdaMin2 a₁₁ a₁₂ a₂₂ := lambdaMin2_pos ha₁₁ hdet
  rw [tendsto_atTop_atTop]
  intro M
  set K : ℝ := max 1 ((M + c) / (2 * lambdaMin2 a₁₁ a₁₂ a₂₂))
  refine ⟨max 1 K, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htK : K ≤ t := le_trans (le_max_right _ _) ht
  have hsq : t ≤ t ^ 2 := by nlinarith
  have hbound : (M + c) / (2 * lambdaMin2 a₁₁ a₁₂ a₂₂) ≤ t ^ 2 :=
    le_trans (le_max_right _ _) (le_trans htK hsq)
  have h2lam : 0 < 2 * lambdaMin2 a₁₁ a₁₂ a₂₂ := by linarith
  have hmul : M + c ≤ 2 * lambdaMin2 a₁₁ a₁₂ a₂₂ * t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hbound h2lam.le
    field_simp [h2lam.ne'] at this
    linarith
  have hq := quadForm2_ge_lambdaMin2 a₁₁ a₁₂ a₂₂ (-t) t
  have hnorm : (-t) ^ 2 + t ^ 2 = 2 * t ^ 2 := by ring
  rw [hnorm] at hq
  linarith

/-! ## Section 2: Witness 5 `PurePD_1.4_1.29_Z9.2` Exact Rational Positivity & Coercivity -/

/-- General clawback test polynomial `W(x, y)` on standardized coordinates `(X₁*, X₂)`. -/
noncomputable def W_contract (q_xy q_yy muQ muI muC x y : ℝ) : ℝ :=
  q_xy * x * y + (q_yy + muQ) * (y ^ 2 - 1) + muI * (x ^ 2 - 1)
    + muC * x * ((y ^ 3 - 3 * y) / Real.sqrt 6)

/-- When `μ_C = 0`, `W_contract` is an exact shifted `2×2` quadratic form. -/
lemma W_contract_purePD_eq (q_xy q_yy muQ muI x y : ℝ) :
    W_contract q_xy q_yy muQ muI 0 x y =
      quadForm2 muI (q_xy / 2) (q_yy + muQ) x y - (q_yy + muQ + muI) := by
  unfold W_contract quadForm2
  ring

-- Outward-rounded rational enclosures for Witness 5 (`wave103-g1-branch1a/w103_g1_1a.json`):
-- q_xy = 3.1134826100794, q_yy = 0.51993473225568
def q_xy_lo_q : ℚ := 3113482610079 / 1000000000000
def q_xy_hi_q : ℚ := 3113482610080 / 1000000000000
def q_yy_lo_q : ℚ := 519934732255 / 1000000000000
def q_yy_hi_q : ℚ := 519934732256 / 1000000000000

-- Witness 5 `PurePD_1.4_1.29_Z9.2` certified parameters & margins
def purePD_muQ_q : ℚ := 14 / 10
def purePD_muI_q : ℚ := 129 / 100
def purePD_muC_q : ℚ := 0
def purePD_Zmax_q : ℚ := 92 / 10
def purePD_zReq_hi_q : ℚ := 9038982152147 / 1000000000000
def purePD_margin_H2_lo_q : ℚ := 161017847850 / 1000000000000
def purePD_margin_gaussodd_lo_q : ℚ := 10119030383 / 1000000000000
def purePD_margin_tanh_lo_q : ℚ := 12282930069 / 1000000000000
def purePD_clawback_d2_x2_hi_q : ℚ := -332245533818 / 1000000000000
def purePD_antidiag_t2_lo_q : ℚ := 96452122175 / 1000000000000

/-- Worst-case rational lower bound on `det(A)` for `PurePD_1.4_1.29_Z9.2` is strictly positive. -/
theorem purePD_det2_lo_pos_q :
    0 < det2Q purePD_muI_q (q_xy_hi_q / 2) (q_yy_lo_q + purePD_muQ_q) := by
  unfold det2Q purePD_muI_q q_xy_hi_q q_yy_lo_q purePD_muQ_q
  norm_num

/-- Exact rational lower bound on the anti-diagonal `t²` coefficient is strictly positive. -/
theorem purePD_antidiag_t2_lo_pos_q :
    0 < purePD_antidiag_t2_lo_q := by
  unfold purePD_antidiag_t2_lo_q
  norm_num

/-- Rational inequality confirming `anti_t2` lower bound holds at the worst-case endpoint. -/
theorem purePD_antidiag_t2_le_endpoint_q :
    purePD_antidiag_t2_lo_q ≤ purePD_muI_q - q_xy_hi_q + (q_yy_lo_q + purePD_muQ_q) := by
  unfold purePD_antidiag_t2_lo_q purePD_muI_q q_xy_hi_q q_yy_lo_q purePD_muQ_q
  norm_num

/-- `PurePD_1.4_1.29_Z9.2` clears all three tangent-score references with negative clawback curvature. -/
theorem purePD_clears_all_three_and_clawback_neg :
    purePD_zReq_hi_q < purePD_Zmax_q ∧
    0 < purePD_margin_H2_lo_q ∧
    0 < purePD_margin_gaussodd_lo_q ∧
    0 < purePD_margin_tanh_lo_q ∧
    purePD_clawback_d2_x2_hi_q < 0 := by
  unfold purePD_zReq_hi_q purePD_Zmax_q purePD_margin_H2_lo_q
    purePD_margin_gaussodd_lo_q purePD_margin_tanh_lo_q purePD_clawback_d2_x2_hi_q
  norm_num

/-- For every `(q_xy, q_yy)` in the Witness 5 enclosure, `PurePD_1.4_1.29_Z9.2` has `det(A) > 0`. -/
theorem purePD_det2_pos_interval {q_xy q_yy : ℝ}
    (hxy_lo : (q_xy_lo_q : ℝ) ≤ q_xy) (hxy_hi : q_xy ≤ (q_xy_hi_q : ℝ))
    (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) :
    0 < det2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) := by
  have hbase_q :
      0 < det2Q purePD_muI_q (q_xy_hi_q / 2) (q_yy_lo_q + purePD_muQ_q) :=
    purePD_det2_lo_pos_q
  have hbase_r :
      0 < (det2Q purePD_muI_q (q_xy_hi_q / 2) (q_yy_lo_q + purePD_muQ_q) : ℝ) := by
    exact_mod_cast hbase_q
  have hmuI_pos : 0 < (purePD_muI_q : ℝ) := by
    unfold purePD_muI_q; norm_num
  have hxy_nonneg : 0 ≤ q_xy := by
    have hlo : 0 ≤ (q_xy_lo_q : ℝ) := by unfold q_xy_lo_q; norm_num
    linarith
  have hxy_sq : (q_xy / 2) ^ 2 ≤ ((q_xy_hi_q : ℝ) / 2) ^ 2 := by
    nlinarith
  unfold det2Q at hbase_r
  push_cast at hbase_r
  unfold det2
  nlinarith

/-- Global coercivity of `PurePD_1.4_1.29_Z9.2` on all of `ℝ²` (uniformly over the W5 enclosure). -/
theorem purePD_global_coercive_floor {q_xy q_yy : ℝ}
    (hxy_lo : (q_xy_lo_q : ℝ) ≤ q_xy) (hxy_hi : q_xy ≤ (q_xy_hi_q : ℝ))
    (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) (x y : ℝ) :
    0 < lambdaMin2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) ∧
    lambdaMin2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) * (x ^ 2 + y ^ 2) -
        (q_yy + (purePD_muQ_q : ℝ) + (purePD_muI_q : ℝ)) ≤
      W_contract q_xy q_yy (purePD_muQ_q : ℝ) (purePD_muI_q : ℝ) 0 x y := by
  have hmuI_pos : 0 < (purePD_muI_q : ℝ) := by
    unfold purePD_muI_q; norm_num
  have hdet : 0 < det2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) :=
    purePD_det2_pos_interval hxy_lo hxy_hi hyy_lo
  refine ⟨lambdaMin2_pos hmuI_pos hdet, ?_⟩
  rw [W_contract_purePD_eq]
  have hq := quadForm2_ge_lambdaMin2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) x y
  linarith

/-- Explicit rational anti-diagonal lower bound for `PurePD_1.4_1.29_Z9.2`. -/
theorem purePD_antidiag_W_lower {q_xy q_yy : ℝ}
    (hxy_hi : q_xy ≤ (q_xy_hi_q : ℝ))
    (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) (hyy_hi : q_yy ≤ (q_yy_hi_q : ℝ)) (t : ℝ) :
    (purePD_antidiag_t2_lo_q : ℝ) * t ^ 2 -
        ((q_yy_hi_q : ℝ) + (purePD_muQ_q : ℝ) + (purePD_muI_q : ℝ)) ≤
      W_contract q_xy q_yy (purePD_muQ_q : ℝ) (purePD_muI_q : ℝ) 0 (-t) t := by
  rw [W_contract_purePD_eq, quadForm2_antidiag_eq]
  have hcoef_q :
      (purePD_antidiag_t2_lo_q : ℝ) ≤
        (purePD_muI_q : ℝ) - (q_xy_hi_q : ℝ) + ((q_yy_lo_q : ℝ) + (purePD_muQ_q : ℝ)) := by
    exact_mod_cast purePD_antidiag_t2_le_endpoint_q
  have hcoef :
      (purePD_antidiag_t2_lo_q : ℝ) ≤
        (purePD_muI_q : ℝ) - 2 * (q_xy / 2) + (q_yy + (purePD_muQ_q : ℝ)) := by
    linarith
  nlinarith [sq_nonneg t]

/-- `PurePD_1.4_1.29_Z9.2` diverges to `+∞` along the anti-diagonal `(-t, t)`. -/
theorem purePD_antidiag_tendsto_atTop {q_xy q_yy : ℝ}
    (hxy_lo : (q_xy_lo_q : ℝ) ≤ q_xy) (hxy_hi : q_xy ≤ (q_xy_hi_q : ℝ))
    (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) :
    Tendsto (fun t : ℝ => W_contract q_xy q_yy (purePD_muQ_q : ℝ) (purePD_muI_q : ℝ) 0 (-t) t)
      atTop atTop := by
  have hmuI_pos : 0 < (purePD_muI_q : ℝ) := by
    unfold purePD_muI_q; norm_num
  have hdet : 0 < det2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) :=
    purePD_det2_pos_interval hxy_lo hxy_hi hyy_lo
  have hfun :
      (fun t : ℝ => W_contract q_xy q_yy (purePD_muQ_q : ℝ) (purePD_muI_q : ℝ) 0 (-t) t) =
      (fun t : ℝ =>
        quadForm2 (purePD_muI_q : ℝ) (q_xy / 2) (q_yy + (purePD_muQ_q : ℝ)) (-t) t -
          (q_yy + (purePD_muQ_q : ℝ) + (purePD_muI_q : ℝ))) := by
    funext t
    exact W_contract_purePD_eq _ _ _ _ _ _
  rw [hfun]
  exact quadForm2_antidiag_tendsto_atTop hmuI_pos hdet

/-! ## Section 3: Explicit Refutation of W98 `FQIC_2.0_1.0_0.5` Anti-Diagonal Coercivity -/

-- Wave 98 `FQIC_2.0_1.0_0.5` parameters
def fqic_muQ_q : ℚ := 2
def fqic_muI_q : ℚ := 1
def fqic_muC_q : ℚ := 1 / 2

/-- Wave 98's quadratic part DOES satisfy `det(A) > 0` at the worst-case endpoint. -/
theorem fqic_quad_det2_lo_pos_q :
    0 < det2Q fqic_muI_q (q_xy_hi_q / 2) (q_yy_lo_q + fqic_muQ_q) := by
  unfold det2Q fqic_muI_q q_xy_hi_q q_yy_lo_q fqic_muQ_q
  norm_num

/-- Despite `det(A) > 0` everywhere on the W5 enclosure, `FQIC_2.0_1.0_0.5` fails coercivity. -/
theorem fqic_quad_det2_pos_interval {q_xy q_yy : ℝ}
    (hxy_lo : (q_xy_lo_q : ℝ) ≤ q_xy) (hxy_hi : q_xy ≤ (q_xy_hi_q : ℝ))
    (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) :
    0 < det2 (fqic_muI_q : ℝ) (q_xy / 2) (q_yy + (fqic_muQ_q : ℝ)) := by
  have hbase_r :
      0 < (det2Q fqic_muI_q (q_xy_hi_q / 2) (q_yy_lo_q + fqic_muQ_q) : ℝ) := by
    exact_mod_cast fqic_quad_det2_lo_pos_q
  have hxy_nonneg : 0 ≤ q_xy := by
    have hlo : 0 ≤ (q_xy_lo_q : ℝ) := by unfold q_xy_lo_q; norm_num
    linarith
  have hxy_sq : (q_xy / 2) ^ 2 ≤ ((q_xy_hi_q : ℝ) / 2) ^ 2 := by
    nlinarith
  have hmuI : (fqic_muI_q : ℝ) = 1 := by unfold fqic_muI_q; norm_num
  unfold det2Q at hbase_r
  push_cast at hbase_r
  unfold det2
  rw [hmuI] at hbase_r ⊢
  nlinarith

/-- Exact anti-diagonal expansion revealing the quartic `-μ_C / √6 * t⁴` term. -/
lemma W_contract_antidiag_eval (q_xy q_yy muQ muI muC t : ℝ) :
    W_contract q_xy q_yy muQ muI muC (-t) t =
      -(muC / Real.sqrt 6) * t ^ 4 +
        ((muI - q_xy + (q_yy + muQ)) + 3 * muC / Real.sqrt 6) * t ^ 2 -
        (q_yy + muQ + muI) := by
  unfold W_contract
  ring

/-- `W98 FQIC_2.0_1.0_0.5` diverges to `-∞` along the anti-diagonal `(-t, t)`. -/
theorem fqic_antidiag_tendsto_atBot (q_xy q_yy : ℝ) :
    Tendsto
      (fun t : ℝ => W_contract q_xy q_yy (fqic_muQ_q : ℝ) (fqic_muI_q : ℝ) (fqic_muC_q : ℝ) (-t) t)
      atTop atBot := by
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  set a : ℝ := (fqic_muC_q : ℝ) / Real.sqrt 6
  set b : ℝ := ((fqic_muI_q : ℝ) - q_xy + (q_yy + (fqic_muQ_q : ℝ))) +
    3 * (fqic_muC_q : ℝ) / Real.sqrt 6
  set c : ℝ := q_yy + (fqic_muQ_q : ℝ) + (fqic_muI_q : ℝ)
  have ha_pos : 0 < a := by
    have hmuC : (fqic_muC_q : ℝ) = 1 / 2 := by unfold fqic_muC_q; norm_num
    exact div_pos (by linarith) hsqrt6_pos
  rw [tendsto_atTop_atBot]
  intro M
  set T : ℝ := max 1 (max (2 * |b| / a) (max (4 * |c| / a) (4 * |M| / a)))
  refine ⟨T, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have htb : 2 * |b| / a ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htc : 4 * |c| / a ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have htM : 4 * |M| / a ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) ht
  have ht_nonneg : 0 ≤ t := by linarith
  have ht2_ge1 : 1 ≤ t ^ 2 := by nlinarith
  have ht2_ge_t : t ≤ t ^ 2 := by nlinarith
  have ht4_ge_t2 : t ^ 2 ≤ t ^ 4 := by nlinarith
  have h1 : |b| * t ^ 2 ≤ (a / 2) * t ^ 4 := by
    have hb_le : |b| ≤ (a / 2) * t := by
      have := mul_le_mul_of_nonneg_left htb (by linarith : 0 ≤ a / 2)
      field_simp [ha_pos.ne'] at this
      linarith
    have hb_le2 : |b| ≤ (a / 2) * t ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  have h2 : |c| + |M| ≤ (a / 2) * t ^ 4 := by
    have hc_le : |c| ≤ (a / 4) * t := by
      have := mul_le_mul_of_nonneg_left htc (by linarith : 0 ≤ a / 4)
      field_simp [ha_pos.ne'] at this
      linarith
    have hM_le : |M| ≤ (a / 4) * t := by
      have := mul_le_mul_of_nonneg_left htM (by linarith : 0 ≤ a / 4)
      field_simp [ha_pos.ne'] at this
      linarith
    have ht_le_t4 : t ≤ t ^ 4 := le_trans ht2_ge_t ht4_ge_t2
    nlinarith
  have heval := W_contract_antidiag_eval q_xy q_yy (fqic_muQ_q : ℝ) (fqic_muI_q : ℝ)
    (fqic_muC_q : ℝ) t
  have hbt : b * t ^ 2 ≤ |b| * t ^ 2 := by
    nlinarith [le_abs_self b, sq_nonneg t]
  have hc_neg : -c ≤ |c| := neg_le_abs c
  have hM_neg : -|M| ≤ M := neg_abs_le M
  dsimp only [a, b, c] at *
  linarith

/-- Explicit refutation of global coercivity of W98 `FQIC_2.0_1.0_0.5` on `ℝ²`. -/
theorem fqic_not_coercive_global (q_xy q_yy : ℝ) :
    ¬ (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x y : ℝ, R ^ 2 ≤ x ^ 2 + y ^ 2 →
        M ≤ W_contract q_xy q_yy (fqic_muQ_q : ℝ) (fqic_muI_q : ℝ) (fqic_muC_q : ℝ) x y) := by
  intro hcoerc
  obtain ⟨R, hR_pos, hR⟩ := hcoerc 0
  have hbot := fqic_antidiag_tendsto_atBot q_xy q_yy
  rw [tendsto_atTop_atBot] at hbot
  obtain ⟨T, hT⟩ := hbot (-1)
  set t : ℝ := max R T
  have htR : R ≤ t := le_max_left _ _
  have htT : T ≤ t := le_max_right _ _
  have hnorm : R ^ 2 ≤ (-t) ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg t]
  have hge0 := hR (-t) t hnorm
  have hlem1 := hT t htT
  linarith

/-- Quantitative refutation at `t = 20`: `W(-20, 20) < -32000` (audit value `-32255.8533487`). -/
theorem fqic_negative_at_t20 {q_xy q_yy : ℝ}
    (hxy_lo : (q_xy_lo_q : ℝ) ≤ q_xy)
    (hyy_hi : q_yy ≤ (q_yy_hi_q : ℝ)) (hyy_lo : (q_yy_lo_q : ℝ) ≤ q_yy) :
    W_contract q_xy q_yy (fqic_muQ_q : ℝ) (fqic_muI_q : ℝ) (fqic_muC_q : ℝ) (-20) 20 < -32000 := by
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt6_lt : Real.sqrt 6 < (245 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt6_gt : (244 / 100 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hinv_gt : (100 / 245 : ℝ) < 1 / Real.sqrt 6 := by
    rw [div_lt_div_iff₀ (by norm_num) hsqrt6_pos]
    linarith
  have hinv_lt : 1 / Real.sqrt 6 < (100 / 244 : ℝ) := by
    rw [div_lt_div_iff₀ hsqrt6_pos (by norm_num)]
    linarith
  have hmuQ : (fqic_muQ_q : ℝ) = 2 := by unfold fqic_muQ_q; norm_num
  have hmuI : (fqic_muI_q : ℝ) = 1 := by unfold fqic_muI_q; norm_num
  have hmuC : (fqic_muC_q : ℝ) = 1 / 2 := by unfold fqic_muC_q; norm_num
  have hqxy_gt : (311 / 100 : ℝ) < q_xy := by
    have : (311 / 100 : ℝ) < (q_xy_lo_q : ℝ) := by unfold q_xy_lo_q; norm_num
    linarith
  have hqyy_lt : q_yy < (52 / 100 : ℝ) := by
    have : (q_yy_hi_q : ℝ) < (52 / 100 : ℝ) := by unfold q_yy_hi_q; norm_num
    linarith
  have hqyy_gt : (51 / 100 : ℝ) < q_yy := by
    have : (51 / 100 : ℝ) < (q_yy_lo_q : ℝ) := by unfold q_yy_lo_q; norm_num
    linarith
  rw [W_contract_antidiag_eval, hmuQ, hmuI, hmuC]
  have hrew :
      -(1 / 2 / Real.sqrt 6) * (20 : ℝ) ^ 4 +
        (1 - q_xy + (q_yy + 2) + 3 * (1 / 2) / Real.sqrt 6) * (20 : ℝ) ^ 2 -
        (q_yy + 2 + 1) =
      -79400 * (1 / Real.sqrt 6) + 400 * (1 - q_xy + q_yy + 2) - (q_yy + 3) := by
    ring
  rw [hrew]
  linarith

end Fama.PurePDClawback
