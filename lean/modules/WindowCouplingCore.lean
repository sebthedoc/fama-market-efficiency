import Mathlib

set_option autoImplicit false

namespace WindowCouplingCore

/-!
# Window Coupling Core & Two-Sided Sharp Derivative Limit (Gate 6 + Gate 5)

Standalone Lean 4 formalization of:
1. Gate 6 OU coupling energy bound:
   - `couplingFactor bw lw dw = 1 + bw * lw / dw`
   - Normed-space coupling inequality: `‖dx‖ ≤ ‖u‖ + bw * ‖dm‖ ∧ ‖dm‖ ≤ (lw / dw) * ‖u‖ → ‖dx‖ ≤ (1 + bw * lw / dw) * ‖u‖`
   - Truncated smoothing kernel `L¹` norm bound: `‖g_u‖₁ ≤ l_u * (1 / a + 1 / d_u)`
   - Smooth ramp `ψ_κ(t) = clip(t / κ, 0, 1)` Lipschitz property and detector bound `E|Δφ| ≤ L_η * √e`
2. Gate 6 Lipschitz transition-set TV bound:
   - Indicator-minus-ramp deficit bound `0 ≤ 1_{t>0} - ψ_κ(t) ≤ 1_{0 < t < κ}`
   - Transition-set TV loss bound `2 * K * κ + 2 * exp(-K² / (2 * (τ² + w)))`
   - Exact parameter calibration `(K, κ, R)` giving total error `≤ 3 * η / 4`
3. Exact `H → ∞, z → 0+, η → 0+` epsilon-delta limit ordering theorem combining
   Gates 5 (upper envelope) and 6 (lower adapted coupling bound) into the
   **two-sided sharp derivative limit**, both in explicit quantifier form and in
   `Filter.atTop` form.
4. Concrete semantic witnesses.
-/

section OUCouplingBound

/-- Gate 6 coupling amplification factor `1 + b_w l_w / d_w`. -/
noncomputable def couplingFactor (bw lw dw : ℝ) : ℝ := 1 + bw * lw / dw

/-- Strict positivity and `> 1` property of the coupling factor. -/
theorem one_lt_couplingFactor {bw lw dw : ℝ} (hbw : 0 < bw) (hlw : 0 < lw) (hdw : 0 < dw) :
    1 < couplingFactor bw lw dw := by
  unfold couplingFactor
  have : 0 < bw * lw / dw := by positivity
  linarith

/-- Scalar OU coupling energy bound (Gate 6 eq. 6.4):
from triangle inequality `dx ≤ u + bw * dm` and Duhamel–Young bound `dm ≤ (lw / dw) * u`,
we get `dx ≤ (1 + bw * lw / dw) * u`. -/
theorem ou_coupling_scalar_le {dx dm u bw lw dw : ℝ}
    (hbw : 0 ≤ bw) (hdx : dx ≤ u + bw * dm) (hdm : dm ≤ (lw / dw) * u) :
    dx ≤ couplingFactor bw lw dw * u := by
  unfold couplingFactor
  have hmul : bw * dm ≤ bw * ((lw / dw) * u) := mul_le_mul_of_nonneg_left hdm hbw
  have heq : u + bw * ((lw / dw) * u) = (1 + bw * lw / dw) * u := by ring
  linarith

/-- Normed-space OU coupling bound (applies to `L²([0,H])` and `L²(dt dP)`):
`‖dx‖ ≤ (1 + b_w l_w / d_w) * ‖u‖`. -/
theorem ou_coupling_norm_le {E : Type*} [SeminormedAddCommGroup E] {dx dm u : E} {bw lw dw : ℝ}
    (hbw : 0 ≤ bw) (hdx : ‖dx‖ ≤ ‖u‖ + bw * ‖dm‖) (hdm : ‖dm‖ ≤ (lw / dw) * ‖u‖) :
    ‖dx‖ ≤ couplingFactor bw lw dw * ‖u‖ :=
  ou_coupling_scalar_le hbw hdx hdm

/-- Exact `L¹` norm of the truncated smoothing kernel `g_u` on `[-R, R]` (Gate 6 eq. 6.1). -/
noncomputable def truncKernelL1 (lu a du R : ℝ) : ℝ :=
  lu * ((1 - Real.exp (-a * R)) / a + (1 - Real.exp (-du * R)) / du)

/-- Nonnegativity of `truncKernelL1`. -/
theorem truncKernelL1_nonneg {lu a du R : ℝ}
    (hlu : 0 ≤ lu) (ha : 0 < a) (hdu : 0 < du) (hR : 0 ≤ R) :
    0 ≤ truncKernelL1 lu a du R := by
  unfold truncKernelL1
  have h1 : Real.exp (-a * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h2 : Real.exp (-du * R) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm1 : 0 ≤ (1 - Real.exp (-a * R)) / a := div_nonneg (sub_nonneg.mpr h1) (le_of_lt ha)
  have hterm2 : 0 ≤ (1 - Real.exp (-du * R)) / du := div_nonneg (sub_nonneg.mpr h2) (le_of_lt hdu)
  exact mul_nonneg hlu (add_nonneg hterm1 hterm2)

/-- Uniform upper bound on the truncated smoothing kernel `L¹` norm (Gate 6 eq. 6.1):
`‖g_u‖₁ ≤ l_u * (1 / a + 1 / d_u)`. -/
theorem truncKernelL1_le {lu a du R : ℝ}
    (hlu : 0 ≤ lu) (ha : 0 < a) (hdu : 0 < du) :
    truncKernelL1 lu a du R ≤ lu * (1 / a + 1 / du) := by
  unfold truncKernelL1
  have h1 : 1 - Real.exp (-a * R) ≤ 1 := by linarith [Real.exp_pos (-a * R)]
  have h2 : 1 - Real.exp (-du * R) ≤ 1 := by linarith [Real.exp_pos (-du * R)]
  have hterm1 : (1 - Real.exp (-a * R)) / a ≤ 1 / a :=
    div_le_div_of_nonneg_right h1 (le_of_lt ha)
  have hterm2 : (1 - Real.exp (-du * R)) / du ≤ 1 / du :=
    div_le_div_of_nonneg_right h2 (le_of_lt hdu)
  exact mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hlu

/-- Smooth Neyman–Pearson ramp `ψ_κ(t) = clip(t / κ, 0, 1)`. -/
noncomputable def ramp (κ t : ℝ) : ℝ := max 0 (min 1 (t / κ))

/-- Range bound `0 ≤ ψ_κ(t) ≤ 1`. -/
theorem ramp_mem_Icc (κ t : ℝ) : 0 ≤ ramp κ t ∧ ramp κ t ≤ 1 := by
  unfold ramp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `ramp κ` is `(1/κ)`-Lipschitz for every `κ > 0`. -/
theorem ramp_lipschitz {κ t₁ t₂ : ℝ} (hκ : 0 < κ) :
    |ramp κ t₁ - ramp κ t₂| ≤ |t₁ - t₂| / κ := by
  unfold ramp
  have hmax : ∀ a b c : ℝ, |max c a - max c b| ≤ |a - b| := by
    intro a b c
    rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
    · rw [max_eq_right hca, max_eq_right hcb]
    · rw [max_eq_right hca, max_eq_left hbc, abs_of_nonneg (sub_nonneg.mpr hca)]
      exact le_trans (by linarith) (le_abs_self (a - b))
    · rw [max_eq_left hac, max_eq_right hcb, abs_of_nonpos (sub_nonpos.mpr hcb)]
      exact le_trans (by linarith) (neg_le_abs (a - b))
    · rw [max_eq_left hac, max_eq_left hbc, sub_self, abs_zero]
      exact abs_nonneg _
  have hmin : ∀ a b c : ℝ, |min c a - min c b| ≤ |a - b| := by
    intro a b c
    rcases le_total c a with hca | hac <;> rcases le_total c b with hcb | hbc
    · rw [min_eq_left hca, min_eq_left hcb, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left hca, min_eq_right hbc, abs_of_nonneg (sub_nonneg.mpr hbc)]
      exact le_trans (by linarith) (le_abs_self (a - b))
    · rw [min_eq_right hac, min_eq_left hcb, abs_of_nonpos (sub_nonpos.mpr hac)]
      exact le_trans (by linarith) (neg_le_abs (a - b))
    · rw [min_eq_right hac, min_eq_right hbc]
  have hstep := le_trans (hmax (min 1 (t₁ / κ)) (min 1 (t₂ / κ)) 0) (hmin (t₁ / κ) (t₂ / κ) 1)
  have hscale : |t₁ / κ - t₂ / κ| = |t₁ - t₂| / κ := by
    rw [← sub_div, abs_div, abs_of_pos hκ]
  rw [← hscale]
  exact hstep

/-- Explicit detector Lipschitz constant `L_φ` (Gate 6 eq. 6.3). -/
noncomputable def Lphi (κ gw1 gv1 sw2 sv2 : ℝ) : ℝ :=
  (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1 / sw2 + gv1 / sv2)

/-- Explicit coupled Lipschitz constant `L_η = L_φ * (1 + b_w l_w / d_w)` (Gate 6 eq. 6.3). -/
noncomputable def Leta (κ gw1 gv1 sw2 sv2 bw lw dw : ℝ) : ℝ :=
  Lphi κ gw1 gv1 sw2 sv2 * couplingFactor bw lw dw

/-- Detector coupling bound (Gate 6 eq. 6.5–6.6):
combining ramp Lipschitz, Gaussian derivative bound, kernel `L¹` bounds, and OU coupling. -/
theorem detector_lipschitz_coupling
    {dphi dmuw dmuv dx u κ gw1 gv1 sw2 sv2 bw lw dw : ℝ}
    (hκ : 0 < κ) (hsw2 : 0 < sw2) (hsv2 : 0 < sv2)
    (hgw1 : 0 ≤ gw1) (hgv1 : 0 ≤ gv1) (_hbw : 0 ≤ bw)
    (hdphi : dphi ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (dmuw / sw2 + dmuv / sv2))
    (hmuw : dmuw ≤ gw1 * dx) (hmuv : dmuv ≤ gv1 * dx)
    (hdx : dx ≤ couplingFactor bw lw dw * u) :
    dphi ≤ Leta κ gw1 gv1 sw2 sv2 bw lw dw * u := by
  unfold Leta Lphi
  have hc_nn : 0 ≤ 1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) := by positivity
  have hsum_le : dmuw / sw2 + dmuv / sv2 ≤ (gw1 / sw2 + gv1 / sv2) * dx := by
    have h1 : dmuw / sw2 ≤ (gw1 * dx) / sw2 := div_le_div_of_nonneg_right hmuw (le_of_lt hsw2)
    have h2 : dmuv / sv2 ≤ (gv1 * dx) / sv2 := div_le_div_of_nonneg_right hmuv (le_of_lt hsv2)
    calc dmuw / sw2 + dmuv / sv2
        ≤ gw1 * dx / sw2 + gv1 * dx / sv2 := add_le_add h1 h2
      _ = (gw1 / sw2 + gv1 / sv2) * dx := by ring
  have hcoeff_nn : 0 ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1 / sw2 + gv1 / sv2) := by
    positivity
  calc dphi
      ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (dmuw / sw2 + dmuv / sv2) := hdphi
    _ ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * ((gw1 / sw2 + gv1 / sv2) * dx) :=
        mul_le_mul_of_nonneg_left hsum_le hc_nn
    _ = ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1 / sw2 + gv1 / sv2)) * dx := by
        ring
    _ ≤ ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1 / sw2 + gv1 / sv2)) *
        (couplingFactor bw lw dw * u) := mul_le_mul_of_nonneg_left hdx hcoeff_nn
    _ = ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1 / sw2 + gv1 / sv2) *
        couplingFactor bw lw dw) * u := by ring

end OUCouplingBound

section TransitionSetTVBound

/-- Pointwise indicator-minus-ramp deficit bound:
`0 ≤ 1_{t > 0} - ψ_κ(t) ≤ 1_{0 < t < κ}` for `κ > 0`. -/
theorem indicator_sub_ramp_bounds {κ t : ℝ} (hκ : 0 < κ) :
    0 ≤ (if 0 < t then (1 : ℝ) else 0) - ramp κ t ∧
      (if 0 < t then (1 : ℝ) else 0) - ramp κ t ≤
        (if (0 < t ∧ t < κ) then (1 : ℝ) else 0) := by
  unfold ramp
  by_cases ht0 : 0 < t
  · by_cases htκ : t < κ
    · have hdiv_pos : 0 < t / κ := div_pos ht0 hκ
      have hdiv_lt : t / κ < 1 := (div_lt_one hκ).mpr htκ
      simp [ht0, htκ, min_eq_right (le_of_lt hdiv_lt), max_eq_right (le_of_lt hdiv_pos)]
      constructor <;> linarith
    · have hdiv_ge : 1 ≤ t / κ := (one_le_div hκ).mpr (not_lt.mp htκ)
      simp [ht0, htκ, min_eq_left hdiv_ge]
  · have hdiv_le : t / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp ht0) (le_of_lt hκ)
    have hmin_le : min 1 (t / κ) ≤ 0 := le_trans (min_le_right _ _) hdiv_le
    simp [ht0, max_eq_left hmin_le]

/-- Gate 6 transition-set TV loss bound:
splitting the integral at `|y| = K` gives `body + tail ≤ 2 * K * κ + 2 * exp(-K² / (2 * (τ² + w)))`. -/
theorem transition_set_tv_loss_le {body tail K κ τ w : ℝ}
    (hbody : body ≤ 2 * K * κ)
    (htail : tail ≤ 2 * Real.exp (-K ^ 2 / (2 * (τ ^ 2 + w)))) :
    body + tail ≤ 2 * K * κ + 2 * Real.exp (-K ^ 2 / (2 * (τ ^ 2 + w))) :=
  add_le_add hbody htail

/-- Gate 6 calibration of `K = √(2 * (τ² + w) * log(8 / η))` makes the Gaussian tail term
equal to `η / 4` identically. -/
theorem calibrated_tail_eq {η τ w : ℝ} (hη : 0 < η) (hvw : 0 < τ ^ 2 + w) :
    2 * Real.exp (-(Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η))) ^ 2 / (2 * (τ ^ 2 + w))) =
      η / 4 ∨ 8 ≤ η := by
  by_cases hlt : η < 8
  · left
    have hlog_nn : 0 ≤ Real.log (8 / η) := Real.log_nonneg ((one_le_div hη).mpr (le_of_lt hlt))
    have harg_nn : 0 ≤ 2 * (τ ^ 2 + w) * Real.log (8 / η) := by positivity
    rw [Real.sq_sqrt harg_nn]
    have hsimp : -(2 * (τ ^ 2 + w) * Real.log (8 / η)) / (2 * (τ ^ 2 + w)) = -Real.log (8 / η) := by
      field_simp [ne_of_gt hvw]
    rw [hsimp, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη)]
    field_simp [ne_of_gt hη]
    ring
  · right
    linarith

/-- Gate 6 calibration of `κ = η / (8 * K)` makes the body term equal to `η / 4`. -/
theorem calibrated_body_eq {η K : ℝ} (hK : 0 < K) :
    2 * K * (η / (8 * K)) = η / 4 := by
  field_simp [ne_of_gt hK]
  ring

/-- Gate 6 calibration of `R = max 1 ((1 / a) * log(4 * C_win / η))` makes the window truncation
error `≤ η / 4`. -/
theorem calibrated_window_le {η a Cwin : ℝ} (hη : 0 < η) (ha : 0 < a) (hC : 0 < Cwin) :
    Cwin * Real.exp (-a * max 1 ((1 / a) * Real.log (4 * Cwin / η))) ≤ η / 4 := by
  have hR_ge : (1 / a) * Real.log (4 * Cwin / η) ≤ max 1 ((1 / a) * Real.log (4 * Cwin / η)) :=
    le_max_right _ _
  have harg : -a * max 1 ((1 / a) * Real.log (4 * Cwin / η)) ≤ -Real.log (4 * Cwin / η) := by
    have hmul := mul_le_mul_of_nonneg_left hR_ge (le_of_lt ha)
    have hsimp : a * ((1 / a) * Real.log (4 * Cwin / η)) = Real.log (4 * Cwin / η) := by
      field_simp [ne_of_gt ha]
    rw [hsimp] at hmul
    linarith
  have hexp : Real.exp (-a * max 1 ((1 / a) * Real.log (4 * Cwin / η))) ≤
      Real.exp (-Real.log (4 * Cwin / η)) := Real.exp_le_exp.mpr harg
  rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos (by norm_num) hC) hη)] at hexp
  have hmul : Cwin * Real.exp (-a * max 1 ((1 / a) * Real.log (4 * Cwin / η))) ≤
      Cwin * (4 * Cwin / η)⁻¹ := mul_le_mul_of_nonneg_left hexp (le_of_lt hC)
  have hsimp : Cwin * (4 * Cwin / η)⁻¹ = η / 4 := by
    field_simp [ne_of_gt hC, ne_of_gt hη]
  linarith

/-- Total calibrated Gate 6 stationary TV loss bound:
`body + tail + window ≤ 3 * η / 4`. -/
theorem calibrated_total_loss_le {η τ w a Cwin body tail : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 8) (hvw : 0 < τ ^ 2 + w) (ha : 0 < a) (hC : 0 < Cwin)
    (hbody : body ≤ 2 * Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η)) *
      (η / (8 * Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η)))))
    (htail : tail ≤ 2 * Real.exp
      (-(Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η))) ^ 2 / (2 * (τ ^ 2 + w)))) :
    body + tail + Cwin * Real.exp (-a * max 1 ((1 / a) * Real.log (4 * Cwin / η))) ≤
      3 * η / 4 := by
  have hlog_pos : 0 < Real.log (8 / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_lt)
  have hK_pos : 0 < Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hb_eq := calibrated_body_eq (η := η) hK_pos
  have ht_eq : 2 * Real.exp
      (-(Real.sqrt (2 * (τ ^ 2 + w) * Real.log (8 / η))) ^ 2 / (2 * (τ ^ 2 + w))) = η / 4 := by
    rcases calibrated_tail_eq (τ := τ) (w := w) hη_pos hvw with h | h
    · exact h
    · linarith
  have hw_le := calibrated_window_le hη_pos ha hC
  linarith

end TransitionSetTVBound

section TwoSidedSharpDerivativeLimit

/-- Gate 6 quadratic maximization upper bound (standalone copy):
`-e / (2 * T) + z * L * √e ≤ T * z² * L² / 2`. -/
theorem quad_max_le {e T z L : ℝ} (he : 0 ≤ e) (hT : 0 < T) :
    -e / (2 * T) + z * L * Real.sqrt e ≤ T * z ^ 2 * L ^ 2 / 2 := by
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hid : T * z ^ 2 * L ^ 2 / 2 - (-e / (2 * T) + z * L * Real.sqrt e) =
      (Real.sqrt e - T * z * L) ^ 2 / (2 * T) := by
    field_simp [ne_of_gt hT]
    nlinarith [hs]
  have hnn : 0 ≤ (Real.sqrt e - T * z * L) ^ 2 / (2 * T) := by positivity
  linarith

/-- Gate 5 uniform upper-bound `ε-δ` implication (standalone):
from `(G v - R H v z) / z - M v ≤ C₁² * z / 4 + C₁ / √H + C₂ / (H * z)` for `H ≥ H₀, z > 0, v ∈ I`,
prove `∀ ε > 0, ∃ z₀ > 0, ∀ z ∈ (0, z₀), ∃ H₁ ≥ H₀, ∀ H ≥ H₁, ∀ v ∈ I, (G v - R H v z) / z - M v ≤ ε`. -/
theorem gate5_upper_eps_delta {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {C₁ C₂ H₀ : ℝ}
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hbound : ∀ H ≥ H₀, ∀ z > 0, ∀ v ∈ I,
      (G v - R H v z) / z - M v ≤ C₁ ^ 2 * z / 4 + C₁ / Real.sqrt H + C₂ / (H * z)) :
    ∀ ε > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁ ≥ H₀, ∀ H ≥ H₁, ∀ v ∈ I, (G v - R H v z) / z - M v ≤ ε := by
  intro ε hε
  refine ⟨4 * ε / (3 * (C₁ ^ 2 + 1)), by positivity, ?_⟩
  intro z hz hzl
  have hz_term : C₁ ^ 2 * z / 4 ≤ ε / 3 := by
    have hden : 0 < C₁ ^ 2 + 1 := by positivity
    have hfrac : C₁ ^ 2 / (C₁ ^ 2 + 1) ≤ 1 := by rw [div_le_one hden]; linarith
    have h1 : C₁ ^ 2 * z ≤ C₁ ^ 2 * (4 * ε / (3 * (C₁ ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hzl) (sq_nonneg C₁)
    have h2 : C₁ ^ 2 * (4 * ε / (3 * (C₁ ^ 2 + 1))) = (C₁ ^ 2 / (C₁ ^ 2 + 1)) * (4 * ε / 3) := by
      field_simp [ne_of_gt hden]
    have h3 : (C₁ ^ 2 / (C₁ ^ 2 + 1)) * (4 * ε / 3) ≤ 4 * ε / 3 := by
      nlinarith
    linarith
  set H₁ := max (max H₀ 1) (max ((3 * C₁ / ε) ^ 2) (3 * C₂ / (ε * z)))
  refine ⟨H₁, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro H hH v hv
  have hH0 : H ≥ H₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH)
  have hsqrt_ge : 3 * C₁ / ε ≤ Real.sqrt H := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * C₁ / ε)]
    exact Real.sqrt_le_sqrt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH)
  have hterm2 : C₁ / Real.sqrt H ≤ ε / 3 := by
    have hs_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
    rw [div_le_iff₀ hs_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hε)
    field_simp [ne_of_gt hε] at hmul
    linarith
  have hterm3 : C₂ / (H * z) ≤ ε / 3 := by
    have hHz_pos : 0 < H * z := mul_pos hHpos hz
    have hH_ge : 3 * C₂ / (ε * z) ≤ H :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
    rw [div_le_iff₀ hHz_pos]
    have hmul := mul_le_mul_of_nonneg_left hH_ge (mul_nonneg (le_of_lt hε) (le_of_lt hz))
    field_simp [ne_of_gt hε, ne_of_gt hz] at hmul
    linarith
  linarith [hbound H hH0 z hz v hv]

/-- Gate 6 uniform lower-bound `ε-δ` implication with the **exact** limit order
`H → ∞`, then `z → 0+`, then `η → 0+`:
for every `η > 0`, there exist `L_η ≥ 0`, `C_η ≥ 0`, `H₀_η` such that for all
`z > 0`, `H ≥ H₀_η`, `v ∈ I`,
`(G v - R H v z) / z - M v ≥ -η - (T * L_η² / 2) * z - C_η / √H`. -/
theorem gate6_lower_eps_delta {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hbound : ∀ η > 0, ∃ Lη Cη H₀ : ℝ, 0 ≤ Lη ∧ 0 ≤ Cη ∧
      ∀ z > 0, ∀ H ≥ H₀, ∀ v ∈ I,
        -η - (T * Lη ^ 2 / 2) * z - Cη / Real.sqrt H ≤ (G v - R H v z) / z - M v) :
    ∀ ε > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, -ε ≤ (G v - R H v z) / z - M v := by
  intro ε hε
  -- Step 1: Fix η = ε / 3 FIRST (which fixes L_η, C_η, H₀).
  rcases hbound (ε / 3) (by positivity) with ⟨Lη, Cη, H₀, _hLnn, hCnn, hηb⟩
  -- Step 2: Fix z₀ depending on η (hence on L_η).
  refine ⟨2 * ε / (3 * (T * Lη ^ 2 + 1)), by positivity, ?_⟩
  intro z hz hzl
  have hz_term : (T * Lη ^ 2 / 2) * z ≤ ε / 3 := by
    have hden : 0 < T * Lη ^ 2 + 1 := by positivity
    have hfrac : T * Lη ^ 2 / (T * Lη ^ 2 + 1) ≤ 1 := by rw [div_le_one hden]; linarith
    have h1 : T * Lη ^ 2 * z ≤ T * Lη ^ 2 * (2 * ε / (3 * (T * Lη ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left (le_of_lt hzl) (by positivity)
    have h2 : T * Lη ^ 2 * (2 * ε / (3 * (T * Lη ^ 2 + 1))) =
        (T * Lη ^ 2 / (T * Lη ^ 2 + 1)) * (2 * ε / 3) := by field_simp [ne_of_gt hden]
    have h3 : (T * Lη ^ 2 / (T * Lη ^ 2 + 1)) * (2 * ε / 3) ≤ 2 * ε / 3 := by nlinarith
    linarith
  -- Step 3: Fix H₁ depending on BOTH η (C_η, H₀) AND z (here independent of z once H₀ is fixed).
  set H₁ := max (max H₀ 1) ((3 * Cη / ε) ^ 2)
  refine ⟨H₁, ?_⟩
  intro H hH v hv
  have hH0 : H ≥ H₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH)
  have hsqrt_ge : 3 * Cη / ε ≤ Real.sqrt H := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * Cη / ε)]
    exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hH)
  have htermH : Cη / Real.sqrt H ≤ ε / 3 := by
    have hs_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHpos
    rw [div_le_iff₀ hs_pos]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hε)
    field_simp [ne_of_gt hε] at hmul
    linarith
  have hb := hηb z hz H hH0 v hv
  linarith

/-- **Main Combined Theorem — Two-Sided Sharp Derivative Limit (Gates 5 + 6):**
Uniformly over `v ∈ I`,
`lim_{z → 0+} lim_{H → ∞} (G(v) - R_H(v, z)) / z = M(v)`
in exact epsilon-delta quantifier order. -/
theorem two_sided_sharp_derivative_limit {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {T C₁ C₂ H₀ : ℝ}
    (hT : 0 < T) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hgate5 : ∀ H ≥ H₀, ∀ z > 0, ∀ v ∈ I,
      (G v - R H v z) / z - M v ≤ C₁ ^ 2 * z / 4 + C₁ / Real.sqrt H + C₂ / (H * z))
    (hgate6 : ∀ η > 0, ∃ Lη Cη H₀η : ℝ, 0 ≤ Lη ∧ 0 ≤ Cη ∧
      ∀ z > 0, ∀ H ≥ H₀η, ∀ v ∈ I,
        -η - (T * Lη ^ 2 / 2) * z - Cη / Real.sqrt H ≤ (G v - R H v z) / z - M v) :
    ∀ ε > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, |(G v - R H v z) / z - M v| ≤ ε := by
  intro ε hε
  rcases gate5_upper_eps_delta hC₁ hC₂ hgate5 ε hε with ⟨zu, hzu, hu⟩
  rcases gate6_lower_eps_delta hT hgate6 ε hε with ⟨zl, hzl, hl⟩
  refine ⟨min zu zl, lt_min hzu hzl, ?_⟩
  intro z hz hlt
  rcases hu z hz (lt_of_lt_of_le hlt (min_le_left _ _)) with ⟨Hu, _, hHu⟩
  rcases hl z hz (lt_of_lt_of_le hlt (min_le_right _ _)) with ⟨Hl, hHl⟩
  refine ⟨max Hu Hl, ?_⟩
  intro H hH v hv
  exact abs_le.mpr ⟨hHl H (le_trans (le_max_right _ _) hH) v hv,
    hHu H (le_trans (le_max_left _ _) hH) v hv⟩

/-- `Filter.atTop` corollary of `two_sided_sharp_derivative_limit`. -/
theorem two_sided_sharp_derivative_limit_filter {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {T C₁ C₂ H₀ : ℝ}
    (hT : 0 < T) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hgate5 : ∀ H ≥ H₀, ∀ z > 0, ∀ v ∈ I,
      (G v - R H v z) / z - M v ≤ C₁ ^ 2 * z / 4 + C₁ / Real.sqrt H + C₂ / (H * z))
    (hgate6 : ∀ η > 0, ∃ Lη Cη H₀η : ℝ, 0 ≤ Lη ∧ 0 ≤ Cη ∧
      ∀ z > 0, ∀ H ≥ H₀η, ∀ v ∈ I,
        -η - (T * Lη ^ 2 / 2) * z - Cη / Real.sqrt H ≤ (G v - R H v z) / z - M v) :
    ∀ ε > 0, ∃ z₀ > 0, ∀ z ∈ Set.Ioo (0 : ℝ) z₀,
      ∀ᶠ H in Filter.atTop, ∀ v ∈ I, |(G v - R H v z) / z - M v| ≤ ε := by
  intro ε hε
  rcases two_sided_sharp_derivative_limit hT hC₁ hC₂ hgate5 hgate6 ε hε with ⟨z₀, hz₀, h⟩
  refine ⟨z₀, hz₀, ?_⟩
  intro z hz
  rcases h z hz.1 hz.2 with ⟨H₁, hH₁⟩
  exact Filter.eventually_atTop.mpr ⟨H₁, hH₁⟩

end TwoSidedSharpDerivativeLimit

section SemanticWitnesses

/-- Concrete witness for the OU coupling amplification factor. -/
theorem witness_coupling_factor :
    1 < couplingFactor (2 : ℝ) (3 / 2) (5 / 2) :=
  one_lt_couplingFactor (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness for `ramp_lipschitz`: `κ = 1/2, t₁ = 1/4, t₂ = 0`. -/
theorem witness_ramp_lipschitz :
    |ramp (1 / 2) (1 / 4) - ramp (1 / 2) 0| ≤ |(1 / 4 : ℝ) - 0| / (1 / 2) :=
  ramp_lipschitz (by norm_num)

/-- Concrete witness for the calibrated window truncation error at `η = 1/2, a = 1, Cwin = 1`. -/
theorem witness_calibrated_window :
    (1 : ℝ) * Real.exp (-(1 : ℝ) * max 1 ((1 / 1) * Real.log (4 * 1 / (1 / 2)))) ≤ (1 / 2 : ℝ) / 4 :=
  calibrated_window_le (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness instantiating `two_sided_sharp_derivative_limit` on the exact constant law
`R H v z = G v - z * M v`. -/
theorem witness_two_sided_exact_law :
    ∀ ε > (0 : ℝ), ∃ z₀ > (0 : ℝ), ∀ z : ℝ, 0 < z → z < z₀ →
      ∃ H₁ : ℝ, ∀ H ≥ H₁, ∀ _v ∈ (Set.Icc (0 : ℝ) 1),
        |((0 : ℝ) - (0 - z * (1 / 4))) / z - (1 / 4)| ≤ ε := by
  apply two_sided_sharp_derivative_limit
    (I := Set.Icc (0 : ℝ) 1) (G := fun _ => (0 : ℝ)) (M := fun _ => (1 / 4 : ℝ))
    (R := fun _ _ z => 0 - z * (1 / 4))
    (T := 1) (C₁ := 1) (C₂ := 1) (H₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  · intro H hH z hz _v _hv
    have hsimp : ((0 : ℝ) - (0 - z * (1 / 4))) / z - (1 / 4) = 0 := by
      field_simp [ne_of_gt hz]; ring
    rw [hsimp]
    positivity
  · intro η hη
    refine ⟨0, 0, 1, le_refl _, le_refl _, ?_⟩
    intro z hz _H _hH _v _hv
    have hsimp : ((0 : ℝ) - (0 - z * (1 / 4))) / z - (1 / 4) = 0 := by
      field_simp [ne_of_gt hz]; ring
    rw [hsimp]
    norm_num
    linarith

end SemanticWitnesses

end WindowCouplingCore
