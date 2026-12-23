/-
  AstraUnrest00352Core.lean
  Standalone Lean 4 formalization of the algebraic and analytic core of
  Astra v17's grid-free ≥ 0.00352 unrestricted single-bond proof
  (wave36-v17-build/ASTRA_V17_TIER4_VERDICT.md, Section B, Steps 1–3).

  Formalized components:
    1. Energy-controlled non-clipping & pathwise/expectation residual inequality
       across non-exceptional low-energy, non-exceptional high-energy (q ≥ 2Tz),
       and exceptional cases.
    2. Exact polynomial nonnegativity theorem for
         0.509^2 * (r^2 + x)(s^2 + x)(d_w^2 + x)
           - [(p*s + f_1*r)^2 + (f_1 - p)^2 * x](a^2 + x) ≥ 0
       for all x ≥ 0 (and d_w ≥ 1.9897) at the rational Witness 5 parameters,
       together with the four explicit coefficient lower bounds (> 0.020, > 0.09,
       > 18, > 0.25) and the transfer-norm squared bound ≤ 0.509^2.
    3. Exact numerical certification of
         z*(0.17510) - 7.507*z^2*(0.3525) / [2*(1 - 7.507*z*3.757*0.509^2)]
       showing > 0.00352 at z = 0.027 (with penalty < 0.001202) and
       > 0.001203 at z = 0.007295470542.
    4. Semantic witnesses for all three residual cases and numerical parameters.

  Toolchain: leanprover/lean4:v4.36.0
  Hygiene:   set_option autoImplicit false; zero sorry/admit/axiom/native_decide/
             unsafe/extern/sorryAx.
-/

import Mathlib

set_option autoImplicit false

namespace Wave37AstraUnrest00352

open Real Finset

/-! ## Section 1: Energy-Controlled Non-Clipping & Residual Inequality -/

/-- Normalized unrestricted single-bond forfeiture `min(C, b + z * φ_x)`. -/
def F_unrest_norm (C b z phi_x : ℝ) : ℝ :=
  min C (b + z * phi_x)

/-- Horizon-scaled unrestricted single-bond forfeiture `min(H*C, B_pos + H*z*φ_x)`. -/
def F_unrest (H C B_pos z phi_x : ℝ) : ℝ :=
  min (H * C) (B_pos + H * z * phi_x)

/-- Real-valued indicator function `1_P`. -/
def ind (P : Prop) [Decidable P] : ℝ :=
  if P then 1 else 0

/-- RHS upper bound on the normalized residual from Section B, Step 1:
    `-z * φ_r + 1_A * (z * (φ_r - φ_x) - q / (2*T)) + z * 1_exc`
    where `A := ¬isExc ∧ lowE`. -/
noncomputable def resBound
    (z T q phi_r phi_x : ℝ)
    (isExc lowE : Prop) [Decidable isExc] [Decidable lowE] : ℝ :=
  -z * phi_r +
    ind (¬isExc ∧ lowE) * (z * (phi_r - phi_x) - q / (2 * T)) +
    z * ind isExc

/-- Lower bound on `F_unrest_norm`: when `b ≤ C` and `0 ≤ z * φ_x`, the trader pays at least `b`. -/
theorem F_unrest_norm_ge_b
    {C b z phi_x : ℝ} (hb : b ≤ C) (hz : 0 ≤ z) (hphi : 0 ≤ phi_x) :
    b ≤ F_unrest_norm C b z phi_x := by
  unfold F_unrest_norm
  exact le_min hb (by nlinarith)

/-- Global upper bound on the normalized positive bump rate `0.08542 * (1/2) < 0.05 = C`. -/
theorem b_global_upper_lt_cap :
    (8542 / 100000 : ℝ) * (1 / 2) < 5 / 100 := by
  norm_num

/-- On `‖U‖₂ / √H ≥ 0.959`, the bump bound `0.08542 * (1/2 - 0.3 * uNorm^2)` is `< 0.020`. -/
theorem b_upper_of_uNorm
    {uNorm : ℝ} (hu : 959 / 1000 ≤ uNorm) :
    (8542 / 100000 : ℝ) * (1 / 2 - (3 / 10) * uNorm ^ 2) < 20 / 1000 := by
  have hu_sq : (959 / 1000 : ℝ) ^ 2 ≤ uNorm ^ 2 := by
    nlinarith
  nlinarith

/-- Margin check for Witness 5 at `C = 0.05`, `z = 0.027`: `0.020 < 0.05 - 0.027 = 0.023`. -/
theorem nonclip_margin_w5 :
    (20 / 1000 : ℝ) < 5 / 100 - 27 / 1000 := by
  norm_num

/-- Energy radius control: if `0 ≤ q < 2*T*z`, `0 < T ≤ 7.507`, `z = 0.027`, and `d_w ≥ 1.9897`,
    then `√q / d_w < 0.321 = 1.28 - 0.959`. -/
theorem energy_radius_step_lt
    {q T d_w : ℝ}
    (hT : T ≤ 7507 / 1000)
    (hq : q < 2 * T * (27 / 1000))
    (hdw : 19897 / 10000 ≤ d_w) :
    Real.sqrt q / d_w < 321 / 1000 := by
  have hdw_pos : 0 < d_w := by linarith
  have hq_lt : q < (321 / 1000 * d_w) ^ 2 := by
    have h1 : 2 * T * (27 / 1000 : ℝ) ≤ 2 * (7507 / 1000) * (27 / 1000) := by nlinarith
    have h2 : (321 / 1000 * (19897 / 10000 : ℝ)) ^ 2 ≤ (321 / 1000 * d_w) ^ 2 := by nlinarith
    have h3 : (2 * (7507 / 1000) * (27 / 1000) : ℝ) <
        (321 / 1000 * (19897 / 10000 : ℝ)) ^ 2 := by norm_num
    linarith
  have hsqrt_lt : Real.sqrt q < 321 / 1000 * d_w := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hq_lt
  exact (div_lt_iff₀ hdw_pos).mpr hsqrt_lt

/-- Energy-controlled non-clipping on non-exceptional low-energy paths (Witness 5):
    `‖U^r‖₂/√H ≥ 1.28`, `‖U^r‖₂/√H - ‖U‖₂/√H ≤ √q/d_w`, `0 ≤ q < 2Tz`, `T ≤ 7.507`,
    `d_w ≥ 1.9897`, `z = 0.027`, `0 ≤ φ_x ≤ 1`, and `b ≤ 0.08542*(1/2 - 0.3*uNorm^2)`
    imply `uNorm > 0.959`, `b < 0.020`, `b + z*φ_x < C`, and no clipping occurs. -/
theorem non_clipping_of_low_energy
    {uRef uNorm q T d_w b phi_x : ℝ}
    (huRef : 128 / 100 ≤ uRef)
    (htri : uRef - uNorm ≤ Real.sqrt q / d_w)
    (hT : T ≤ 7507 / 1000)
    (hq : q < 2 * T * (27 / 1000))
    (hdw : 19897 / 10000 ≤ d_w)
    (hphi1 : phi_x ≤ 1)
    (hb : b ≤ (8542 / 100000) * (1 / 2 - (3 / 10) * uNorm ^ 2)) :
    959 / 1000 < uNorm ∧
      b < 20 / 1000 ∧
      b + (27 / 1000) * phi_x < 5 / 100 ∧
      F_unrest_norm (5 / 100) b (27 / 1000) phi_x = b + (27 / 1000) * phi_x := by
  have hstep : Real.sqrt q / d_w < 321 / 1000 :=
    energy_radius_step_lt hT hq hdw
  have hu : 959 / 1000 < uNorm := by linarith
  have hb_lt : b < 20 / 1000 := lt_of_le_of_lt hb (b_upper_of_uNorm (le_of_lt hu))
  have hsum_lt : b + (27 / 1000) * phi_x < 5 / 100 := by nlinarith
  have hnoclip : F_unrest_norm (5 / 100) b (27 / 1000) phi_x = b + (27 / 1000) * phi_x := by
    unfold F_unrest_norm
    exact min_eq_right (le_of_lt hsum_lt)
  exact ⟨hu, hb_lt, hsum_lt, hnoclip⟩

/-- Case 1 (non-exceptional, low-energy): exact equality when clipping does not occur. -/
theorem residual_case_nonexc_low
    {C b z T q phi_r phi_x : ℝ}
    {isExc lowE : Prop} [Decidable isExc] [Decidable lowE]
    (hExc : ¬isExc) (hLow : lowE)
    (hnoclip : b + z * phi_x ≤ C) :
    b - F_unrest_norm C b z phi_x - q / (2 * T) =
      resBound z T q phi_r phi_x isExc lowE := by
  unfold F_unrest_norm resBound ind
  rw [min_eq_right hnoclip]
  simp [hExc, hLow]
  ring

/-- Case 2 (non-exceptional, high-energy `q ≥ 2*T*z`): energy cost alone covers `z * φ_r`. -/
theorem residual_case_nonexc_high
    {C b z T q phi_r phi_x : ℝ}
    {isExc lowE : Prop} [Decidable isExc] [Decidable lowE]
    (hExc : ¬isExc) (hHigh : ¬lowE)
    (hb : b ≤ C) (hz : 0 ≤ z) (hT : 0 < T)
    (hq : 2 * T * z ≤ q)
    (hphi_x0 : 0 ≤ phi_x) (hphi_r1 : phi_r ≤ 1) :
    b - F_unrest_norm C b z phi_x - q / (2 * T) ≤
      resBound z T q phi_r phi_x isExc lowE := by
  have hf_ge : b ≤ F_unrest_norm C b z phi_x := F_unrest_norm_ge_b hb hz hphi_x0
  have hq_div : z ≤ q / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hzphi : z * phi_r ≤ z := by nlinarith
  unfold resBound ind
  simp [hExc, hHigh]
  linarith

/-- Case 3 (exceptional, whether low- or high-energy): loss relative to `-z * φ_r` is at most `z`. -/
theorem residual_case_exceptional
    {C b z T q phi_r phi_x : ℝ}
    {isExc lowE : Prop} [Decidable isExc] [Decidable lowE]
    (hExc : isExc)
    (hb : b ≤ C) (hz : 0 ≤ z) (hT : 0 < T)
    (hq0 : 0 ≤ q) (hphi_x0 : 0 ≤ phi_x) (hphi_r1 : phi_r ≤ 1) :
    b - F_unrest_norm C b z phi_x - q / (2 * T) ≤
      resBound z T q phi_r phi_x isExc lowE := by
  have hf_ge : b ≤ F_unrest_norm C b z phi_x := F_unrest_norm_ge_b hb hz hphi_x0
  have hq_nonneg : 0 ≤ q / (2 * T) := div_nonneg hq0 (by positivity)
  have hgap : 0 ≤ z * (1 - phi_r) := by nlinarith
  unfold resBound ind
  simp [hExc]
  linarith

/-- Unified pathwise residual inequality covering all three cases
    (non-exceptional low-energy, non-exceptional high-energy `q ≥ 2Tz`, and exceptional). -/
theorem residual_pathwise_le
    {C b z T q phi_r phi_x : ℝ}
    {isExc : Prop} [Decidable isExc]
    (hb : b ≤ C) (hz : 0 ≤ z) (hT : 0 < T)
    (hq0 : 0 ≤ q) (hphi_x0 : 0 ≤ phi_x) (hphi_r1 : phi_r ≤ 1)
    (hnoclip_A : ¬isExc → q < 2 * T * z → b + z * phi_x ≤ C) :
    b - F_unrest_norm C b z phi_x - q / (2 * T) ≤
      resBound z T q phi_r phi_x isExc (q < 2 * T * z) := by
  by_cases hExc : isExc
  · exact residual_case_exceptional hExc hb hz hT hq0 hphi_x0 hphi_r1
  · by_cases hLow : q < 2 * T * z
    · exact le_of_eq (residual_case_nonexc_low hExc hLow (hnoclip_A hExc hLow))
    · have hq : 2 * T * z ≤ q := le_of_not_gt hLow
      exact residual_case_nonexc_high hExc hLow hb hz hT hq hphi_x0 hphi_r1

/-- Horizon-scaled (`H > 0`) version of the pathwise residual inequality. -/
theorem residual_pathwise_scaled_le
    {H C B_pos z T q phi_r phi_x : ℝ}
    {isExc : Prop} [Decidable isExc]
    (hH : 0 < H)
    (hB : B_pos ≤ H * C) (hz : 0 ≤ z) (hT : 0 < T)
    (hq0 : 0 ≤ q) (hphi_x0 : 0 ≤ phi_x) (hphi_r1 : phi_r ≤ 1)
    (hnoclip_A : ¬isExc → q < 2 * T * z → B_pos + H * z * phi_x ≤ H * C) :
    B_pos - F_unrest H C B_pos z phi_x - H * q / (2 * T) ≤
      H * resBound z T q phi_r phi_x isExc (q < 2 * T * z) := by
  have hb : B_pos / H ≤ C := (div_le_iff₀ hH).mpr (by linarith)
  have hnoclip_norm : ¬isExc → q < 2 * T * z → B_pos / H + z * phi_x ≤ C := by
    intro hExc hLow
    have h1 := hnoclip_A hExc hLow
    have h2 : (B_pos + H * z * phi_x) / H ≤ C := (div_le_iff₀ hH).mpr (by linarith)
    have h3 : B_pos / H + z * phi_x = (B_pos + H * z * phi_x) / H := by
      field_simp [ne_of_gt hH]
    linarith
  have hnorm :=
    residual_pathwise_le (isExc := isExc) (phi_r := phi_r) hb hz hT hq0 hphi_x0 hphi_r1 hnoclip_norm
  have hmul : H * (B_pos / H - F_unrest_norm C (B_pos / H) z phi_x - q / (2 * T)) ≤
      H * resBound z T q phi_r phi_x isExc (q < 2 * T * z) :=
    mul_le_mul_of_nonneg_left hnorm (le_of_lt hH)
  have hF_eq : H * F_unrest_norm C (B_pos / H) z phi_x = F_unrest H C B_pos z phi_x := by
    unfold F_unrest_norm F_unrest
    rw [mul_min_of_nonneg _ _ (le_of_lt hH)]
    congr 1
    field_simp [ne_of_gt hH]
  have hLHS :
      H * (B_pos / H - F_unrest_norm C (B_pos / H) z phi_x - q / (2 * T)) =
        B_pos - F_unrest H C B_pos z phi_x - H * q / (2 * T) := by
    rw [mul_sub, mul_sub, hF_eq]
    field_simp [ne_of_gt hH]
  linarith

/-- Expectation residual inequality over any finite probability space `(Ω, w)`:
    `E[b - F_unrest_norm - q/(2T)] ≤ -z E[φ_r] + E[1_A (z(φ_r - φ_x) - q/(2T))] + z E[1_exc]`. -/
theorem residual_expectation_le
    {Ω : Type*} [Fintype Ω]
    (w b q phi_r phi_x : Ω → ℝ)
    (isExc : Ω → Prop) [DecidablePred isExc]
    (C z T : ℝ)
    (hw_nonneg : ∀ ω, 0 ≤ w ω)
    (hb : ∀ ω, b ω ≤ C)
    (hz : 0 ≤ z) (hT : 0 < T)
    (hq0 : ∀ ω, 0 ≤ q ω)
    (hphi_x0 : ∀ ω, 0 ≤ phi_x ω)
    (hphi_r1 : ∀ ω, phi_r ω ≤ 1)
    (hnoclip_A : ∀ ω, ¬isExc ω → q ω < 2 * T * z → b ω + z * phi_x ω ≤ C) :
    (∑ ω : Ω, w ω * (b ω - F_unrest_norm C (b ω) z (phi_x ω) - q ω / (2 * T))) ≤
      -z * (∑ ω : Ω, w ω * phi_r ω) +
      (∑ ω : Ω, w ω *
        (ind (¬isExc ω ∧ q ω < 2 * T * z) * (z * (phi_r ω - phi_x ω) - q ω / (2 * T)))) +
      z * (∑ ω : Ω, w ω * ind (isExc ω)) := by
  have hsum :
      (∑ ω : Ω, w ω * (b ω - F_unrest_norm C (b ω) z (phi_x ω) - q ω / (2 * T))) ≤
        ∑ ω : Ω, w ω * resBound z T (q ω) (phi_r ω) (phi_x ω) (isExc ω) (q ω < 2 * T * z) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left
      (residual_pathwise_le (hb ω) hz hT (hq0 ω) (hphi_x0 ω) (hphi_r1 ω) (hnoclip_A ω))
      (hw_nonneg ω)
  have hrhs :
      (∑ ω : Ω, w ω * resBound z T (q ω) (phi_r ω) (phi_x ω) (isExc ω) (q ω < 2 * T * z)) =
        -z * (∑ ω : Ω, w ω * phi_r ω) +
        (∑ ω : Ω, w ω *
          (ind (¬isExc ω ∧ q ω < 2 * T * z) * (z * (phi_r ω - phi_x ω) - q ω / (2 * T)))) +
        z * (∑ ω : Ω, w ω * ind (isExc ω)) := by
    unfold resBound
    have hsplit : ∀ ω : Ω,
        w ω * (-z * phi_r ω +
          ind (¬isExc ω ∧ q ω < 2 * T * z) * (z * (phi_r ω - phi_x ω) - q ω / (2 * T)) +
          z * ind (isExc ω)) =
        (-z) * (w ω * phi_r ω) +
        w ω * (ind (¬isExc ω ∧ q ω < 2 * T * z) * (z * (phi_r ω - phi_x ω) - q ω / (2 * T))) +
        z * (w ω * ind (isExc ω)) := by
      intro ω; ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith


/-! ## Section 2: Exact Polynomial Nonnegativity (Witness 5, Section B Step 2) -/

/-- Rational Witness 5 fixed-filter parameters from Section B, Step 2. -/
noncomputable def L_w5   : ℝ := 509 / 1000
noncomputable def p_w5   : ℝ := 9846 / 10000
noncomputable def f1_w5  : ℝ := 10671 / 10000
noncomputable def r_w5   : ℝ := 3040 / 10000
noncomputable def s_w5   : ℝ := 81244 / 10000
noncomputable def a_w5   : ℝ := 3 / 10
noncomputable def dw0_w5 : ℝ := 19897 / 10000

/-- Polynomial numerator of `L^2 - |H(iω)|^2` in `x = ω^2`:
    `L^2 * (r^2 + x)(s^2 + x)(d_w^2 + x) - [(p*s + f_1*r)^2 + (f_1 - p)^2 * x](a^2 + x)`. -/
def polyDiff (p f1 r s a d_w L x : ℝ) : ℝ :=
  L ^ 2 * (r ^ 2 + x) * (s ^ 2 + x) * (d_w ^ 2 + x) -
    ((p * s + f1 * r) ^ 2 + (f1 - p) ^ 2 * x) * (a ^ 2 + x)

/-- Exact cubic expansion coefficients of `polyDiff` at Witness 5 parameters with `d_w = 1.9897`. -/
noncomputable def c0_w5 : ℝ :=
  L_w5 ^ 2 * (r_w5 ^ 2 * s_w5 ^ 2 * dw0_w5 ^ 2) - (p_w5 * s_w5 + f1_w5 * r_w5) ^ 2 * a_w5 ^ 2

noncomputable def c1_w5 : ℝ :=
  L_w5 ^ 2 * (r_w5 ^ 2 * s_w5 ^ 2 + r_w5 ^ 2 * dw0_w5 ^ 2 + s_w5 ^ 2 * dw0_w5 ^ 2) -
    ((p_w5 * s_w5 + f1_w5 * r_w5) ^ 2 + (f1_w5 - p_w5) ^ 2 * a_w5 ^ 2)

noncomputable def c2_w5 : ℝ :=
  L_w5 ^ 2 * (r_w5 ^ 2 + s_w5 ^ 2 + dw0_w5 ^ 2) - (f1_w5 - p_w5) ^ 2

noncomputable def c3_w5 : ℝ := L_w5 ^ 2

/-- Algebraic identity equating `polyDiff` at Witness 5 (`d_w = 1.9897`) to its cubic expansion. -/
theorem polyDiff_w5_expansion (x : ℝ) :
    polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 dw0_w5 L_w5 x =
      c0_w5 + c1_w5 * x + c2_w5 * x ^ 2 + c3_w5 * x ^ 3 := by
  unfold polyDiff c0_w5 c1_w5 c2_w5 c3_w5
  ring

/-- The four cubic coefficients strictly exceed `.020`, `.09`, `18`, and `.25`, respectively. -/
theorem w5_coeff_bounds :
    20 / 1000 < c0_w5 ∧
      9 / 100 < c1_w5 ∧
      18 < c2_w5 ∧
      25 / 100 < c3_w5 := by
  unfold c0_w5 c1_w5 c2_w5 c3_w5 L_w5 p_w5 f1_w5 r_w5 s_w5 a_w5 dw0_w5
  norm_num

/-- Strict positivity of `polyDiff` at `d_w = 1.9897` for all `x ≥ 0`. -/
theorem polyDiff_w5_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 < polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 dw0_w5 L_w5 x := by
  rw [polyDiff_w5_expansion]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := w5_coeff_bounds
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  nlinarith

/-- Nonnegativity (in fact strict positivity) of `polyDiff` for all `d_w ≥ 1.9897` and `x ≥ 0`. -/
theorem polyDiff_w5_nonneg_of_dw_ge
    {d_w x : ℝ} (hdw : dw0_w5 ≤ d_w) (hx : 0 ≤ x) :
    0 ≤ polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 d_w L_w5 x := by
  have hbase : 0 < polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 dw0_w5 L_w5 x :=
    polyDiff_w5_pos_of_nonneg hx
  have hdw0_nonneg : 0 ≤ dw0_w5 := by unfold dw0_w5; norm_num
  have hsq : dw0_w5 ^ 2 ≤ d_w ^ 2 := by nlinarith
  have hfactor : 0 ≤ L_w5 ^ 2 * (r_w5 ^ 2 + x) * (s_w5 ^ 2 + x) := by positivity
  have hmono :
      polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 dw0_w5 L_w5 x ≤
        polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 d_w L_w5 x := by
    unfold polyDiff
    nlinarith
  linarith

/-- Rational transfer-norm squared bound `|H(iω)|^2 ≤ 0.509^2` for all `ω : ℝ` and `d_w ≥ 1.9897`. -/
theorem transferNormSq_w5_le
    {d_w ω : ℝ} (hdw : dw0_w5 ≤ d_w) :
    ((p_w5 * s_w5 + f1_w5 * r_w5) ^ 2 + (f1_w5 - p_w5) ^ 2 * ω ^ 2) * (a_w5 ^ 2 + ω ^ 2) /
      ((r_w5 ^ 2 + ω ^ 2) * (s_w5 ^ 2 + ω ^ 2) * (d_w ^ 2 + ω ^ 2)) ≤ L_w5 ^ 2 := by
  have hr_pos : 0 < r_w5 ^ 2 + ω ^ 2 := by
    have : 0 < r_w5 ^ 2 := by unfold r_w5; norm_num
    nlinarith [sq_nonneg ω]
  have hs_pos : 0 < s_w5 ^ 2 + ω ^ 2 := by
    have : 0 < s_w5 ^ 2 := by unfold s_w5; norm_num
    nlinarith [sq_nonneg ω]
  have hd_pos : 0 < d_w ^ 2 + ω ^ 2 := by
    have : 0 < d_w ^ 2 := by
      have : 0 < dw0_w5 := by unfold dw0_w5; norm_num
      nlinarith
    nlinarith [sq_nonneg ω]
  have hden_pos : 0 < (r_w5 ^ 2 + ω ^ 2) * (s_w5 ^ 2 + ω ^ 2) * (d_w ^ 2 + ω ^ 2) :=
    mul_pos (mul_pos hr_pos hs_pos) hd_pos
  rw [div_le_iff₀ hden_pos]
  have hpoly := polyDiff_w5_nonneg_of_dw_ge hdw (sq_nonneg ω)
  unfold polyDiff at hpoly
  linarith


/-! ## Section 3: Exact Numerical Certification (Section B, Step 3) -/

/-- Denominator `1 - 7.507 * z * 3.757 * 0.509^2`. -/
noncomputable def certDenom (z : ℝ) : ℝ :=
  1 - (7507 / 1000) * z * (3757 / 1000) * (509 / 1000) ^ 2

/-- Quadratic penalty term `7.507 * z^2 * 0.3525 / [2 * (1 - 7.507 * z * 3.757 * 0.509^2)]`. -/
noncomputable def certPenalty (z : ℝ) : ℝ :=
  (7507 / 1000) * z ^ 2 * (3525 / 10000) / (2 * certDenom z)

/-- Uniform reduction lower bound from Section B, Step 3. -/
noncomputable def certBound (z : ℝ) : ℝ :=
  z * (17510 / 100000) - certPenalty z

/-- Denominator is strictly positive at `z = 0.027`. -/
theorem certDenom_pos_z027 : 0 < certDenom (27 / 1000) := by
  unfold certDenom
  norm_num

/-- Penalty is strictly below `0.001202` at `z = 0.027`. -/
theorem certPenalty_lt_z027 : certPenalty (27 / 1000) < 1202 / 1000000 := by
  unfold certPenalty certDenom
  norm_num

/-- Main certification at `z = 0.027`: uniform reduction bound strictly exceeds `0.00352`. -/
theorem certBound_gt_00352_at_z027 : 352 / 100000 < certBound (27 / 1000) := by
  unfold certBound certPenalty certDenom
  norm_num

/-- Denominator is strictly positive at the original slack `z = 0.007295470542`. -/
theorem certDenom_pos_zSlack : 0 < certDenom (7295470542 / 1000000000000) := by
  unfold certDenom
  norm_num

/-- Main certification at `z = 0.007295470542`: uniform reduction bound strictly exceeds `0.001203`. -/
theorem certBound_gt_001203_at_zSlack :
    1203 / 1000000 < certBound (7295470542 / 1000000000000) := by
  unfold certBound certPenalty certDenom
  norm_num


/-! ## Section 4: Semantic Witnesses -/

/-- Witness instantiating all three cases of `residual_pathwise_le` on concrete Witness 5
    numbers (`C = 0.05`, `z = 0.027`, `T = 7.507`). -/
theorem witness_three_residual_cases :
    -- Case 1: non-exceptional low-energy (q = 0.1 < 2*T*z = 0.405378, b = 0.019, phi_x = 0.5)
    (19 / 1000 - F_unrest_norm (5 / 100) (19 / 1000) (27 / 1000) (1 / 2) -
        (1 / 10) / (2 * (7507 / 1000)) =
      resBound (27 / 1000) (7507 / 1000) (1 / 10) (4 / 10) (1 / 2) False True) ∧
    -- Case 2: non-exceptional high-energy (q = 0.5 ≥ 2*T*z = 0.405378, b = 0.04, phi_x = 0.8)
    (40 / 1000 - F_unrest_norm (5 / 100) (40 / 1000) (27 / 1000) (8 / 10) -
        (5 / 10) / (2 * (7507 / 1000)) ≤
      resBound (27 / 1000) (7507 / 1000) (5 / 10) (9 / 10) (8 / 10) False False) ∧
    -- Case 3: exceptional (isExc = True, low-energy q = 0.05, b = 0.04, phi_r = 0.9)
    (40 / 1000 - F_unrest_norm (5 / 100) (40 / 1000) (27 / 1000) (8 / 10) -
        (5 / 100) / (2 * (7507 / 1000)) ≤
      resBound (27 / 1000) (7507 / 1000) (5 / 100) (9 / 10) (8 / 10) True True) := by
  refine ⟨?_, ?_, ?_⟩
  · exact residual_case_nonexc_low (by decide) (by decide) (by norm_num)
  · exact residual_case_nonexc_high (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact residual_case_exceptional (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness instantiating `polyDiff_w5_nonneg_of_dw_ge` at exact Witness 5 `d_w = 1.989763914614`
    and frequencies `ω = 0` and `ω = 1`. -/
theorem witness_polyDiff_w5 :
    0 ≤ polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 (1989763914614 / 1000000000000) L_w5 0 ∧
      0 ≤ polyDiff p_w5 f1_w5 r_w5 s_w5 a_w5 (1989763914614 / 1000000000000) L_w5 1 := by
  have hdw : dw0_w5 ≤ 1989763914614 / 1000000000000 := by unfold dw0_w5; norm_num
  exact ⟨polyDiff_w5_nonneg_of_dw_ge hdw (by norm_num),
    polyDiff_w5_nonneg_of_dw_ge hdw (by norm_num)⟩

/-- Combined witness packaging both numerical certifications. -/
theorem witness_certifications :
    0 < certDenom (27 / 1000) ∧
      certPenalty (27 / 1000) < 1202 / 1000000 ∧
      352 / 100000 < certBound (27 / 1000) ∧
      0 < certDenom (7295470542 / 1000000000000) ∧
      1203 / 1000000 < certBound (7295470542 / 1000000000000) :=
  ⟨certDenom_pos_z027, certPenalty_lt_z027, certBound_gt_00352_at_z027,
    certDenom_pos_zSlack, certBound_gt_001203_at_zSlack⟩

/-! ## Section 5: Axiom Audit -/

#print axioms b_global_upper_lt_cap
#print axioms b_upper_of_uNorm
#print axioms nonclip_margin_w5
#print axioms energy_radius_step_lt
#print axioms non_clipping_of_low_energy
#print axioms residual_case_nonexc_low
#print axioms residual_case_nonexc_high
#print axioms residual_case_exceptional
#print axioms residual_pathwise_le
#print axioms residual_pathwise_scaled_le
#print axioms residual_expectation_le
#print axioms polyDiff_w5_expansion
#print axioms w5_coeff_bounds
#print axioms polyDiff_w5_pos_of_nonneg
#print axioms polyDiff_w5_nonneg_of_dw_ge
#print axioms transferNormSq_w5_le
#print axioms certDenom_pos_z027
#print axioms certPenalty_lt_z027
#print axioms certBound_gt_00352_at_z027
#print axioms certDenom_pos_zSlack
#print axioms certBound_gt_001203_at_zSlack
#print axioms witness_three_residual_cases
#print axioms witness_polyDiff_w5
#print axioms witness_certifications

end Wave37AstraUnrest00352
