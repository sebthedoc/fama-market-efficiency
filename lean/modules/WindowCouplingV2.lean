import Mathlib

set_option autoImplicit false

namespace WindowCouplingV2

/-!
# Window Coupling V2 — Closed Gate 6 & Two-Sided Sharp Derivative Limit (Carbon F03)

Standalone Lean 4 formalization superseding `WindowCouplingCore.lean` (Wave 34) and
incorporating the Wave 37 Gate 6 closures and Astra v18 three-decimal Witness 5
certificates:

1. **OU coupling energy bound & uniform-in-`R` full `L¹` kernel norms:**
   - `couplingFactor bw lw dw = 1 + bw * lw / dw`
   - Scalar and normed-space OU coupling inequalities
   - `fullKernelL1 lu a du = lu * (1 / a + 1 / du)` and uniform truncation bound
     `truncKernelL1 lu a du R ≤ fullKernelL1 lu a du`
   - Smooth Neyman–Pearson ramp `ψ_κ(t) = clip(t / κ, 0, 1)` Lipschitz bound
   - Uniform-in-`R` detector Lipschitz constant `Leta_full`

2. **Valid transition-set TV tail variances (replacing the refuted `2 * (τ² + w)` denominator):**
   - Uncentered unconditional tail variance `uncenteredTailVar Σ a τ = Σ / (2 * a) + τ²`
     (with strict separation `τ² + w < Σ / (2 * a) + τ²` when `2 * a * w = Σ - σ² * l_w²`)
   - Centered conditional tail variance `s_w²`
   - Calibrated `K` and `κ` giving `body ≤ η / 4` and `tail ≤ η / 4` in both modes

3. **Wave 37 same-stationary-`Q` window transfer bound:**
   - `windowTailConst σ l_u a d_u = σ * l_u * √(1 / (2 * a) + 1 / (2 * d_u))`
   - Itô-isometry variance bound and Jensen/Cauchy–Schwarz MAE bound `≤ t_u * exp(-a * R)`
   - Explicit transfer bound
     `2 * exp(-a * R) * (t_w / s_w² + t_v_sup / s_v_inf²) / (κ * √(2 * π * e)) ≤ η / 4`
   - Non-circular explicit radius `calibratedWindowR` and monotonicity in `R`
   - Total calibrated stationary loss `body + tail + window ≤ 3 * η / 4`

4. **Gate 6 transient coupling algebraic decay bounds:**
   - Constant-slope `b_w` reference Lyapunov equilibrium `2 * d_w * w = Σ + σ² * l_w²`
     and exact decay `U(t) - w = (v₀ - w) * exp(-2 * d_w * t)` (rate `d_w > a` for state/drift)
   - Obedient SDE coupling (slope `σ² * l_v / V_t`): coefficient perturbation `O(exp(-2 * a * t))`
     and variation-of-constants decay at rate `a`
   - Bounded Lipschitz transient horizon average `≤ (2 * R * B_inf + C_ψ / a) / H`

5. **Exact three-decimal outward-rounded Witness 5 certificates (`η = 0.05`):**
   - Centered: `(R = 40.071, L = 5160.915)`
   - Uncentered: `(R = 43.169, L = 13073.502)`
   with unconditional Lean proofs of the transcendental bounds `√(2 * π * e)`, `log 160`,
   `exp(12.0213)`, and `exp(12.9507)`.

6. **Two-sided sharp derivative limit (Gates 5 + 6):**
   - Exact quantifier order `H → ∞`, then `z → 0+`, then `η → 0+`
   - Both explicit `ε-δ` form and `Filter.atTop` form (`two_sided_sharp_derivative_limit_filter`).

7. **Concrete semantic witnesses.**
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

/-- Scalar OU coupling energy bound:
from `dx ≤ u + b_w * dm` and `dm ≤ (l_w / d_w) * u`, we get `dx ≤ (1 + b_w l_w / d_w) * u`. -/
theorem ou_coupling_scalar_le {dx dm u bw lw dw : ℝ}
    (hbw : 0 ≤ bw) (hdx : dx ≤ u + bw * dm) (hdm : dm ≤ (lw / dw) * u) :
    dx ≤ couplingFactor bw lw dw * u := by
  unfold couplingFactor
  have hmul : bw * dm ≤ bw * ((lw / dw) * u) := mul_le_mul_of_nonneg_left hdm hbw
  have heq : u + bw * ((lw / dw) * u) = (1 + bw * lw / dw) * u := by ring
  linarith

/-- Normed-space OU coupling bound: `‖dx‖ ≤ (1 + b_w l_w / d_w) * ‖u‖`. -/
theorem ou_coupling_norm_le {E : Type*} [SeminormedAddCommGroup E] {dx dm u : E} {bw lw dw : ℝ}
    (hbw : 0 ≤ bw) (hdx : ‖dx‖ ≤ ‖u‖ + bw * ‖dm‖) (hdm : ‖dm‖ ≤ (lw / dw) * ‖u‖) :
    ‖dx‖ ≤ couplingFactor bw lw dw * ‖u‖ :=
  ou_coupling_scalar_le hbw hdx hdm

/-- Full `L¹(ℝ)` norm of the stationary smoothing kernel `g_u`: `l_u * (1 / a + 1 / d_u)`. -/
noncomputable def fullKernelL1 (lu a du : ℝ) : ℝ :=
  lu * (1 / a + 1 / du)

/-- Nonnegativity of `fullKernelL1`. -/
theorem fullKernelL1_nonneg {lu a du : ℝ} (hlu : 0 ≤ lu) (ha : 0 < a) (hdu : 0 < du) :
    0 ≤ fullKernelL1 lu a du := by
  unfold fullKernelL1
  positivity

/-- Exact `L¹` norm of the truncated smoothing kernel `g_u` on `[-R, R]`. -/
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

/-- Uniform-in-`R` upper bound: `‖g_u · 1_{[-R,R]}‖₁ ≤ ‖g_u‖_{L¹(ℝ)}`. -/
theorem truncKernelL1_le_fullKernelL1 {lu a du R : ℝ}
    (hlu : 0 ≤ lu) (ha : 0 < a) (hdu : 0 < du) :
    truncKernelL1 lu a du R ≤ fullKernelL1 lu a du := by
  unfold truncKernelL1 fullKernelL1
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

/-- `ramp κ` is `(1 / κ)`-Lipschitz for every `κ > 0`. -/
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

/-- Uniform-in-`R` detector Lipschitz constant `L_φ` using full `L¹` kernel norms. -/
noncomputable def Lphi_full (κ gw1_full gv1_full sw2 sv2 : ℝ) : ℝ :=
  (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw1_full / sw2 + gv1_full / sv2)

/-- Uniform-in-`R` coupled Lipschitz constant `L_η = L_φ * (1 + b_w l_w / d_w)`. -/
noncomputable def Leta_full (κ gw1_full gv1_full sw2 sv2 bw lw dw : ℝ) : ℝ :=
  Lphi_full κ gw1_full gv1_full sw2 sv2 * couplingFactor bw lw dw

/-- Compact wrapper for `Leta_full` taking the pre-summed term `S_g = ‖g_w‖₁/s_w² + sup_I ‖g_v‖₁/s_v²`
and coupling factor `cf = 1 + b_w l_w / d_w`. -/
noncomputable def Leta_sum (κ S_g cf : ℝ) : ℝ :=
  S_g * cf / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))

theorem Leta_full_eq_Leta_sum (κ gw1_full gv1_full sw2 sv2 bw lw dw : ℝ) :
    Leta_full κ gw1_full gv1_full sw2 sv2 bw lw dw =
      Leta_sum κ (gw1_full / sw2 + gv1_full / sv2) (couplingFactor bw lw dw) := by
  unfold Leta_full Lphi_full Leta_sum
  ring

/-- Uniform-in-`R` detector coupling bound using full `L¹` kernel norms. -/
theorem detector_lipschitz_coupling_uniform
    {dphi dmuw dmuv dx u κ gw_trunc gv_trunc gw_full gv_full sw2 sv2 bw lw dw : ℝ}
    (hκ : 0 < κ) (hsw2 : 0 < sw2) (hsv2 : 0 < sv2)
    (hgw_full : 0 ≤ gw_full) (hgv_full : 0 ≤ gv_full) (hdx_nn : 0 ≤ dx)
    (hgw_le : gw_trunc ≤ gw_full) (hgv_le : gv_trunc ≤ gv_full)
    (hdphi : dphi ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (dmuw / sw2 + dmuv / sv2))
    (hmuw : dmuw ≤ gw_trunc * dx) (hmuv : dmuv ≤ gv_trunc * dx)
    (hdx : dx ≤ couplingFactor bw lw dw * u) :
    dphi ≤ Leta_full κ gw_full gv_full sw2 sv2 bw lw dw * u := by
  unfold Leta_full Lphi_full
  have hc_nn : 0 ≤ 1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) := by positivity
  have hmuw' : dmuw ≤ gw_full * dx := le_trans hmuw (mul_le_mul_of_nonneg_right hgw_le hdx_nn)
  have hmuv' : dmuv ≤ gv_full * dx := le_trans hmuv (mul_le_mul_of_nonneg_right hgv_le hdx_nn)
  have hsum_le : dmuw / sw2 + dmuv / sv2 ≤ (gw_full / sw2 + gv_full / sv2) * dx := by
    have h1 : dmuw / sw2 ≤ (gw_full * dx) / sw2 := div_le_div_of_nonneg_right hmuw' (le_of_lt hsw2)
    have h2 : dmuv / sv2 ≤ (gv_full * dx) / sv2 := div_le_div_of_nonneg_right hmuv' (le_of_lt hsv2)
    calc dmuw / sw2 + dmuv / sv2
        ≤ gw_full * dx / sw2 + gv_full * dx / sv2 := add_le_add h1 h2
      _ = (gw_full / sw2 + gv_full / sv2) * dx := by ring
  have hcoeff_nn : 0 ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) *
      (gw_full / sw2 + gv_full / sv2) := by positivity
  calc dphi
      ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (dmuw / sw2 + dmuv / sv2) := hdphi
    _ ≤ (1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * ((gw_full / sw2 + gv_full / sv2) * dx) :=
        mul_le_mul_of_nonneg_left hsum_le hc_nn
    _ = ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw_full / sw2 + gv_full / sv2)) * dx := by
        ring
    _ ≤ ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw_full / sw2 + gv_full / sv2)) *
        (couplingFactor bw lw dw * u) := mul_le_mul_of_nonneg_left hdx hcoeff_nn
    _ = ((1 / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))) * (gw_full / sw2 + gv_full / sv2) *
        couplingFactor bw lw dw) * u := by ring

end OUCouplingBound

section TransitionSetTVBound

/-- Valid **uncentered** unconditional tail variance of `Y_S = μ_S + τ ζ` in stationarity:
`Var(Y_S) = Σ / (2 * a) + τ²`. -/
noncomputable def uncenteredTailVar (Sigma a tau : ℝ) : ℝ :=
  Sigma / (2 * a) + tau ^ 2

/-- Positivity of the uncentered tail variance. -/
theorem uncenteredTailVar_pos {Sigma a tau : ℝ} (hSigma : 0 < Sigma) (ha : 0 < a) :
    0 < uncenteredTailVar Sigma a tau := by
  unfold uncenteredTailVar
  positivity

/-- Exact separation between the valid uncentered tail variance `Σ / (2 * a) + τ²`
and the conditional filtering quantity `τ² + w`: when `2 * a * w = Σ - σ² * l_w²`
with `a > 0`, `σ > 0`, `l_w > 0`, we have `τ² + w < Σ / (2 * a) + τ²`. -/
theorem uncenteredTailVar_gt_tau_sq_add_w {Sigma a sigma lw w tau : ℝ}
    (ha : 0 < a) (hsigma : 0 < sigma) (hlw : 0 < lw)
    (hstat : 2 * a * w = Sigma - sigma ^ 2 * lw ^ 2) :
    tau ^ 2 + w < uncenteredTailVar Sigma a tau := by
  unfold uncenteredTailVar
  have hgain : 0 < sigma ^ 2 * lw ^ 2 := by positivity
  have hlt : w < Sigma / (2 * a) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * a)]
    linarith
  linarith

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

/-- General transition-set TV loss bound for any valid positive tail variance `vTail`. -/
theorem transition_set_tv_loss_le {body tail K κ vTail : ℝ}
    (hbody : body ≤ 2 * K * κ)
    (htail : tail ≤ 2 * Real.exp (-K ^ 2 / (2 * vTail))) :
    body + tail ≤ 2 * K * κ + 2 * Real.exp (-K ^ 2 / (2 * vTail)) :=
  add_le_add hbody htail

/-- Valid **uncentered** transition-set TV loss bound using `Σ / (2 * a) + τ²`. -/
theorem transition_set_tv_loss_uncentered {body tail K κ Sigma a tau : ℝ}
    (hbody : body ≤ 2 * K * κ)
    (htail : tail ≤ 2 * Real.exp (-K ^ 2 / (2 * uncenteredTailVar Sigma a tau))) :
    body + tail ≤ 2 * K * κ + 2 * Real.exp (-K ^ 2 / (2 * (Sigma / (2 * a) + tau ^ 2))) := by
  exact transition_set_tv_loss_le hbody htail

/-- Valid **centered** transition-set TV loss bound using `s_w²`. -/
theorem transition_set_tv_loss_centered {body tail K κ sw2 : ℝ}
    (hbody : body ≤ 2 * K * κ)
    (htail : tail ≤ 2 * Real.exp (-K ^ 2 / (2 * sw2))) :
    body + tail ≤ 2 * K * κ + 2 * Real.exp (-K ^ 2 / (2 * sw2)) :=
  transition_set_tv_loss_le hbody htail

/-- General calibration `K = √(2 * vTail * log(8 / η))` sets the Gaussian tail term to `η / 4`. -/
theorem calibrated_tail_eq {η vTail : ℝ} (hη : 0 < η) (hη_lt : η < 8) (hv : 0 < vTail) :
    2 * Real.exp (-(Real.sqrt (2 * vTail * Real.log (8 / η))) ^ 2 / (2 * vTail)) = η / 4 := by
  have hlog_nn : 0 ≤ Real.log (8 / η) := Real.log_nonneg ((one_le_div hη).mpr (le_of_lt hη_lt))
  have harg_nn : 0 ≤ 2 * vTail * Real.log (8 / η) := by positivity
  rw [Real.sq_sqrt harg_nn]
  have hsimp : -(2 * vTail * Real.log (8 / η)) / (2 * vTail) = -Real.log (8 / η) := by
    field_simp [ne_of_gt hv]
  rw [hsimp, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hη)]
  field_simp [ne_of_gt hη]
  ring

/-- Calibrated **uncentered** Gaussian tail term using `Σ / (2 * a) + τ²`. -/
theorem calibrated_tail_uncentered_eq {η Sigma a tau : ℝ}
    (hη : 0 < η) (hη_lt : η < 8) (hSigma : 0 < Sigma) (ha : 0 < a) :
    2 * Real.exp (-(Real.sqrt (2 * uncenteredTailVar Sigma a tau * Real.log (8 / η))) ^ 2 /
      (2 * uncenteredTailVar Sigma a tau)) = η / 4 :=
  calibrated_tail_eq hη hη_lt (uncenteredTailVar_pos hSigma ha)

/-- Calibrated **centered** Gaussian tail term using `s_w²`. -/
theorem calibrated_tail_centered_eq {η sw2 : ℝ}
    (hη : 0 < η) (hη_lt : η < 8) (hsw2 : 0 < sw2) :
    2 * Real.exp (-(Real.sqrt (2 * sw2 * Real.log (8 / η))) ^ 2 / (2 * sw2)) = η / 4 :=
  calibrated_tail_eq hη hη_lt hsw2

/-- Gate 6 calibration of `κ = η / (8 * K)` makes the body term equal to `η / 4`. -/
theorem calibrated_body_eq {η K : ℝ} (hK : 0 < K) :
    2 * K * (η / (8 * K)) = η / 4 := by
  field_simp [ne_of_gt hK]
  ring

/-- Calibrated body + tail loss bound `≤ η / 2` for any valid tail variance `vTail > 0`. -/
theorem calibrated_body_tail_le {η vTail body tail : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 8) (hv : 0 < vTail)
    (hbody : body ≤ 2 * Real.sqrt (2 * vTail * Real.log (8 / η)) *
      (η / (8 * Real.sqrt (2 * vTail * Real.log (8 / η)))))
    (htail : tail ≤ 2 * Real.exp
      (-(Real.sqrt (2 * vTail * Real.log (8 / η))) ^ 2 / (2 * vTail))) :
    body + tail ≤ η / 2 := by
  have hlog_pos : 0 < Real.log (8 / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_lt)
  have hK_pos : 0 < Real.sqrt (2 * vTail * Real.log (8 / η)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hb_eq := calibrated_body_eq (η := η) hK_pos
  have ht_eq := calibrated_tail_eq hη_pos hη_lt hv
  linarith

end TransitionSetTVBound

section SameStationaryQWindowTransfer

/-- Wave 37 window-tail RMS constant `t_u = σ * l_u * √(1 / (2 * a) + 1 / (2 * d_u))`. -/
noncomputable def windowTailConst (sigma lu a du : ℝ) : ℝ :=
  sigma * lu * Real.sqrt (1 / (2 * a) + 1 / (2 * du))

/-- Nonnegativity of `windowTailConst`. -/
theorem windowTailConst_nonneg {sigma lu a du : ℝ}
    (hsigma : 0 ≤ sigma) (hlu : 0 ≤ lu) :
    0 ≤ windowTailConst sigma lu a du := by
  unfold windowTailConst
  positivity

/-- Itô-isometry variance bound for the truncated vs full predictor on the same stationary `Q`:
because `d_u ≥ a > 0`,
`σ² * l_u² * (exp(-2*a*R) / (2*a) + exp(-2*d_u*R) / (2*d_u)) ≤ t_u² * exp(-2*a*R)`. -/
theorem window_pred_var_le {sigma lu a du R : ℝ}
    (ha : 0 < a) (hdu : a ≤ du) (hR : 0 ≤ R) :
    sigma ^ 2 * lu ^ 2 * (Real.exp (-2 * a * R) / (2 * a) + Real.exp (-2 * du * R) / (2 * du)) ≤
      (windowTailConst sigma lu a du) ^ 2 * Real.exp (-2 * a * R) := by
  unfold windowTailConst
  have hdu_pos : 0 < du := lt_of_lt_of_le ha hdu
  have hexp_le : Real.exp (-2 * du * R) ≤ Real.exp (-2 * a * R) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hdiv_le : Real.exp (-2 * du * R) / (2 * du) ≤ Real.exp (-2 * a * R) / (2 * du) :=
    div_le_div_of_nonneg_right hexp_le (by positivity)
  have hsum_le :
      Real.exp (-2 * a * R) / (2 * a) + Real.exp (-2 * du * R) / (2 * du) ≤
        (1 / (2 * a) + 1 / (2 * du)) * Real.exp (-2 * a * R) := by
    calc Real.exp (-2 * a * R) / (2 * a) + Real.exp (-2 * du * R) / (2 * du)
        ≤ Real.exp (-2 * a * R) / (2 * a) + Real.exp (-2 * a * R) / (2 * du) :=
          add_le_add (le_refl _) hdiv_le
      _ = (1 / (2 * a) + 1 / (2 * du)) * Real.exp (-2 * a * R) := by ring
  have hsq :
      (sigma * lu * Real.sqrt (1 / (2 * a) + 1 / (2 * du))) ^ 2 =
        sigma ^ 2 * lu ^ 2 * (1 / (2 * a) + 1 / (2 * du)) := by
    have hnn : 0 ≤ 1 / (2 * a) + 1 / (2 * du) := by positivity
    rw [mul_pow, mul_pow, Real.sq_sqrt hnn]
  rw [hsq]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ sigma ^ 2 * lu ^ 2)
  linarith

/-- Jensen / Cauchy–Schwarz mean-absolute-error bound on the same stationary `Q`:
from `mae² ≤ var` and `var ≤ t_u² * exp(-2*a*R)`, we get `mae ≤ t_u * exp(-a*R)`. -/
theorem window_pred_mae_le {mae var sigma lu a du R : ℝ}
    (hsigma : 0 ≤ sigma) (hlu : 0 ≤ lu)
    (hvar_le : var ≤ (windowTailConst sigma lu a du) ^ 2 * Real.exp (-2 * a * R))
    (hcs : mae ^ 2 ≤ var) :
    mae ≤ windowTailConst sigma lu a du * Real.exp (-a * R) := by
  have hrhs_nn : 0 ≤ windowTailConst sigma lu a du * Real.exp (-a * R) :=
    mul_nonneg (windowTailConst_nonneg hsigma hlu) (le_of_lt (Real.exp_pos _))
  have hsq_eq : (windowTailConst sigma lu a du * Real.exp (-a * R)) ^ 2 =
      (windowTailConst sigma lu a du) ^ 2 * Real.exp (-2 * a * R) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hmae_sq : mae ^ 2 ≤ (windowTailConst sigma lu a du * Real.exp (-a * R)) ^ 2 := by
    linarith [hcs, hvar_le, hsq_eq]
  nlinarith [sq_nonneg (mae - windowTailConst sigma lu a du * Real.exp (-a * R))]

/-- Wave 37 same-stationary-`Q` window transfer bound (eq. 6.6):
`2 * exp(-a * R) * (t_w / s_w² + t_v_sup / s_v_inf²) / (κ * √(2 * π * e))`. -/
noncomputable def windowTransferBound (a R kappa tw sw2 tv_sup sv_inf2 : ℝ) : ℝ :=
  2 * Real.exp (-a * R) * (tw / sw2 + tv_sup / sv_inf2) /
    (kappa * Real.sqrt (2 * Real.pi * Real.exp 1))

/-- Compact wrapper taking the pre-summed term `S = t_w / s_w² + sup_I(t_v / s_v²)`. -/
noncomputable def windowTransferBoundSum (a R kappa S : ℝ) : ℝ :=
  2 * Real.exp (-a * R) * S / (kappa * Real.sqrt (2 * Real.pi * Real.exp 1))

theorem windowTransferBound_eq_sum (a R kappa tw sw2 tv_sup sv_inf2 : ℝ) :
    windowTransferBound a R kappa tw sw2 tv_sup sv_inf2 =
      windowTransferBoundSum a R kappa (tw / sw2 + tv_sup / sv_inf2) := rfl

/-- Monotonicity: enlarging `R` can only decrease `windowTransferBound`. -/
theorem windowTransferBound_anti_R {a R₁ R₂ kappa tw sw2 tv_sup sv_inf2 : ℝ}
    (ha : 0 < a) (hκ : 0 < kappa) (hS : 0 ≤ tw / sw2 + tv_sup / sv_inf2) (hR : R₁ ≤ R₂) :
    windowTransferBound a R₂ kappa tw sw2 tv_sup sv_inf2 ≤
      windowTransferBound a R₁ kappa tw sw2 tv_sup sv_inf2 := by
  unfold windowTransferBound
  have hden_pos : 0 < kappa * Real.sqrt (2 * Real.pi * Real.exp 1) := by positivity
  have hexp : Real.exp (-a * R₂) ≤ Real.exp (-a * R₁) := Real.exp_le_exp.mpr (by nlinarith)
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  nlinarith

/-- Explicit non-circular valid window radius (Wave 37 eq. 6.7):
`R = max 1 ((1 / a) * log(8 * (t_w / s_w² + t_v_sup / s_v_inf²) / (η * κ * √(2 * π * e))))`. -/
noncomputable def calibratedWindowR (η a kappa tw sw2 tv_sup sv_inf2 : ℝ) : ℝ :=
  max 1 ((1 / a) * Real.log (8 * (tw / sw2 + tv_sup / sv_inf2) /
    (η * kappa * Real.sqrt (2 * Real.pi * Real.exp 1))))

/-- Wave 37 eq. 6.6–6.7: at `calibratedWindowR`, the same-stationary-`Q` window transfer bound
is at most `η / 4`. -/
theorem calibrated_window_transfer_le {η a kappa tw sw2 tv_sup sv_inf2 : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hκ : 0 < kappa) (hS : 0 < tw / sw2 + tv_sup / sv_inf2) :
    windowTransferBound a (calibratedWindowR η a kappa tw sw2 tv_sup sv_inf2)
      kappa tw sw2 tv_sup sv_inf2 ≤ η / 4 := by
  unfold windowTransferBound calibratedWindowR
  set c0 := Real.sqrt (2 * Real.pi * Real.exp 1)
  have hc0_pos : 0 < c0 := by positivity
  set S := tw / sw2 + tv_sup / sv_inf2
  have harg_pos : 0 < 8 * S / (η * kappa * c0) := by positivity
  have hR_ge : (1 / a) * Real.log (8 * S / (η * kappa * c0)) ≤
      max 1 ((1 / a) * Real.log (8 * S / (η * kappa * c0))) := le_max_right _ _
  have hexp_arg : -a * max 1 ((1 / a) * Real.log (8 * S / (η * kappa * c0))) ≤
      -Real.log (8 * S / (η * kappa * c0)) := by
    have hmul := mul_le_mul_of_nonneg_left hR_ge (le_of_lt ha)
    have hsimp : a * ((1 / a) * Real.log (8 * S / (η * kappa * c0))) =
        Real.log (8 * S / (η * kappa * c0)) := by field_simp [ne_of_gt ha]
    rw [hsimp] at hmul
    linarith
  have hexp : Real.exp (-a * max 1 ((1 / a) * Real.log (8 * S / (η * kappa * c0)))) ≤
      (8 * S / (η * kappa * c0))⁻¹ := by
    calc Real.exp (-a * max 1 ((1 / a) * Real.log (8 * S / (η * kappa * c0))))
        ≤ Real.exp (-Real.log (8 * S / (η * kappa * c0))) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (Real.log (8 * S / (η * kappa * c0))))⁻¹ := Real.exp_neg _
      _ = (8 * S / (η * kappa * c0))⁻¹ := by rw [Real.exp_log harg_pos]
  have hden_pos : 0 < kappa * c0 := mul_pos hκ hc0_pos
  have hstep : 2 * Real.exp (-a * max 1 ((1 / a) * Real.log (8 * S / (η * kappa * c0)))) * S /
      (kappa * c0) ≤ 2 * (8 * S / (η * kappa * c0))⁻¹ * S / (kappa * c0) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
    nlinarith
  have hsimp : 2 * (8 * S / (η * kappa * c0))⁻¹ * S / (kappa * c0) = η / 4 := by
    field_simp [ne_of_gt hη, ne_of_gt hκ, ne_of_gt hc0_pos, ne_of_gt hS]
    ring
  linarith

/-- Any radius `R ≥ calibratedWindowR` satisfies the same-stationary-`Q` transfer bound `≤ η / 4`. -/
theorem calibrated_window_transfer_of_ge {η a R kappa tw sw2 tv_sup sv_inf2 : ℝ}
    (hη : 0 < η) (ha : 0 < a) (hκ : 0 < kappa) (hS : 0 < tw / sw2 + tv_sup / sv_inf2)
    (hR : calibratedWindowR η a kappa tw sw2 tv_sup sv_inf2 ≤ R) :
    windowTransferBound a R kappa tw sw2 tv_sup sv_inf2 ≤ η / 4 :=
  le_trans (windowTransferBound_anti_R ha hκ (le_of_lt hS) hR)
    (calibrated_window_transfer_le hη ha hκ hS)

/-- Direct sufficiency criterion for an explicit `R` certificate:
`8 * S / (η * κ * √(2 * π * e)) ≤ exp(a * R)` implies `windowTransferBoundSum a R κ S ≤ η / 4`. -/
theorem window_transfer_sum_le_of_exp {η a R kappa S : ℝ}
    (hη : 0 < η) (hκ : 0 < kappa)
    (hbound : 8 * S / (η * kappa * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤ Real.exp (a * R)) :
    windowTransferBoundSum a R kappa S ≤ η / 4 := by
  unfold windowTransferBoundSum
  set c0 := Real.sqrt (2 * Real.pi * Real.exp 1)
  have hc0_pos : 0 < c0 := by positivity
  have hden_pos : 0 < kappa * c0 := mul_pos hκ hc0_pos
  have hηden_pos : 0 < η * kappa * c0 := by positivity
  have hexp_pos : 0 < Real.exp (a * R) := Real.exp_pos _
  have hmul : 8 * S ≤ Real.exp (a * R) * (η * kappa * c0) := (div_le_iff₀ hηden_pos).mp hbound
  rw [div_le_iff₀ hden_pos]
  have hneg : Real.exp (-a * R) = (Real.exp (a * R))⁻¹ := by
    have : -a * R = -(a * R) := by ring
    rw [this, Real.exp_neg]
  rw [hneg]
  have hmul' : 2 * (Real.exp (a * R))⁻¹ * S * Real.exp (a * R) ≤
      η / 4 * (kappa * c0) * Real.exp (a * R) := by
    have hsimp : 2 * (Real.exp (a * R))⁻¹ * S * Real.exp (a * R) = 2 * S := by
      field_simp [ne_of_gt hexp_pos]
    rw [hsimp]
    linarith
  exact le_of_mul_le_mul_right hmul' hexp_pos

/-- Total calibrated Gate 6 stationary loss bound combining a valid tail variance `vTail`
(either uncentered `Σ / (2 * a) + τ²` or centered `s_w²`) with the Wave 37 same-stationary-`Q`
window transfer bound: `body + tail + winLoss ≤ 3 * η / 4`. -/
theorem calibrated_total_loss_sameQ_le
    {η vTail a tw sw2 tv_sup sv_inf2 body tail winLoss : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 8) (hv : 0 < vTail)
    (ha : 0 < a) (hS : 0 < tw / sw2 + tv_sup / sv_inf2)
    (hbody : body ≤ 2 * Real.sqrt (2 * vTail * Real.log (8 / η)) *
      (η / (8 * Real.sqrt (2 * vTail * Real.log (8 / η)))))
    (htail : tail ≤ 2 * Real.exp
      (-(Real.sqrt (2 * vTail * Real.log (8 / η))) ^ 2 / (2 * vTail)))
    (hwin : winLoss ≤ windowTransferBound a
      (calibratedWindowR η a (η / (8 * Real.sqrt (2 * vTail * Real.log (8 / η))))
        tw sw2 tv_sup sv_inf2)
      (η / (8 * Real.sqrt (2 * vTail * Real.log (8 / η))))
      tw sw2 tv_sup sv_inf2) :
    body + tail + winLoss ≤ 3 * η / 4 := by
  have hlog_pos : 0 < Real.log (8 / η) := Real.log_pos ((one_lt_div hη_pos).mpr hη_lt)
  have hK_pos : 0 < Real.sqrt (2 * vTail * Real.log (8 / η)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hκ_pos : 0 < η / (8 * Real.sqrt (2 * vTail * Real.log (8 / η))) := by positivity
  have hbt := calibrated_body_tail_le hη_pos hη_lt hv hbody htail
  have hw := calibrated_window_transfer_le hη_pos ha hκ_pos hS
  linarith

end SameStationaryQWindowTransfer

section TransientCouplingDecay

/-- Gate 6 constant-slope `b_w` reference Lyapunov equilibrium (Wave 37 eq. 6.9):
with `b_w = σ² * l_w / w`, `d_w = a + l_w * b_w`, and `2 * a * w = Σ - σ² * l_w²`,
we have `2 * d_w * w = Σ + σ² * l_w²` (exact equilibrium of `U' = -2 * d_w * U + Σ + σ² * l_w²`). -/
theorem lyapunov_eq_of_steady {Sigma a sigma lw bw dw w : ℝ}
    (hw : w ≠ 0)
    (hbw : bw = sigma ^ 2 * lw / w)
    (hdw : dw = a + lw * bw)
    (hstat : 2 * a * w = Sigma - sigma ^ 2 * lw ^ 2) :
    2 * dw * w = Sigma + sigma ^ 2 * lw ^ 2 := by
  rw [hdw, hbw]
  field_simp [hw]
  linarith

/-- Constant-slope `b_w` reference variance decays at rate `2 * d_w` (strictly faster than `2 * a`):
for `U_t = w + (v₀ - w) * exp(-2 * d_w * t)`, we have `|U_t - w| = |v₀ - w| * exp(-2 * d_w * t)`
and `|U_t - w| ≤ |v₀ - w| * exp(-2 * a * t)` whenever `d_w ≥ a` and `t ≥ 0`. -/
theorem const_slope_var_decay {v0 w a dw t : ℝ} (hdu : a ≤ dw) (ht : 0 ≤ t) :
    |(w + (v0 - w) * Real.exp (-2 * dw * t)) - w| = |v0 - w| * Real.exp (-2 * dw * t) ∧
      |(w + (v0 - w) * Real.exp (-2 * dw * t)) - w| ≤ |v0 - w| * Real.exp (-2 * a * t) := by
  have hdiff : (w + (v0 - w) * Real.exp (-2 * dw * t)) - w = (v0 - w) * Real.exp (-2 * dw * t) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine ⟨rfl, ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

/-- Constant-slope `b_w` error process coupling decays at rate `d_w ≥ a`. -/
theorem const_slope_error_decay {d0 a dw t : ℝ} (hd0 : 0 ≤ d0) (hdu : a ≤ dw) (ht : 0 ≤ t) :
    Real.exp (-dw * t) * d0 ≤ Real.exp (-a * t) * d0 :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hd0

/-- Constant-slope `b_w` window drift coupling decays at rate `d_w ≥ a` on `[s - R, s + R]` (`s ≥ R`). -/
theorem const_slope_drift_decay {gw1 bw d0 a dw s R : ℝ}
    (hgw : 0 ≤ gw1) (hbw : 0 ≤ bw) (hd0 : 0 ≤ d0) (hdu : a ≤ dw) (hsR : R ≤ s) :
    gw1 * bw * Real.exp (-dw * (s - R)) * d0 ≤ gw1 * bw * Real.exp (-a * (s - R)) * d0 := by
  have hexp : Real.exp (-dw * (s - R)) ≤ Real.exp (-a * (s - R)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hfac : 0 ≤ gw1 * bw * d0 := by positivity
  calc gw1 * bw * Real.exp (-dw * (s - R)) * d0
      = (gw1 * bw * d0) * Real.exp (-dw * (s - R)) := by ring
    _ ≤ (gw1 * bw * d0) * Real.exp (-a * (s - R)) := mul_le_mul_of_nonneg_left hexp hfac
    _ = gw1 * bw * Real.exp (-a * (s - R)) * d0 := by ring

/-- Obedient SDE coupling (slope `σ² * l_v / V_t`) rate perturbation bound (Wave 37 eq. 6.11):
when `V_t = v + (v₀ - v) * exp(-2 * a * t)` with `0 < v₀ ≤ V_t ≤ v`,
`0 ≤ d_v(t) - d_v ≤ (σ² * l_v² * (v - v₀) / (v * v₀)) * exp(-2 * a * t)`. -/
theorem obedient_rate_diff_le {a sigma lv v0 v Vt t : ℝ}
    (hv0 : 0 < v0) (hv0_le : v0 ≤ Vt) (hVt_le : Vt ≤ v)
    (hVt_eq : Vt = v + (v0 - v) * Real.exp (-2 * a * t)) :
    0 ≤ (a + sigma ^ 2 * lv ^ 2 / Vt) - (a + sigma ^ 2 * lv ^ 2 / v) ∧
      (a + sigma ^ 2 * lv ^ 2 / Vt) - (a + sigma ^ 2 * lv ^ 2 / v) ≤
        (sigma ^ 2 * lv ^ 2 * (v - v0) / (v * v0)) * Real.exp (-2 * a * t) := by
  have hVt_pos : 0 < Vt := lt_of_lt_of_le hv0 hv0_le
  have hv_pos : 0 < v := lt_of_lt_of_le hVt_pos hVt_le
  have hvv_eq : v - Vt = (v - v0) * Real.exp (-2 * a * t) := by linarith
  have hid : (a + sigma ^ 2 * lv ^ 2 / Vt) - (a + sigma ^ 2 * lv ^ 2 / v) =
      sigma ^ 2 * lv ^ 2 * (v - Vt) / (v * Vt) := by
    field_simp [ne_of_gt hVt_pos, ne_of_gt hv_pos]
    ring
  rw [hid, hvv_eq]
  have hvv0_nn : 0 ≤ v - v0 := by linarith
  constructor
  · positivity
  · have hden_le : v * v0 ≤ v * Vt := mul_le_mul_of_nonneg_left hv0_le (le_of_lt hv_pos)
    have hnum_nn : 0 ≤ sigma ^ 2 * lv ^ 2 * ((v - v0) * Real.exp (-2 * a * t)) := by positivity
    calc sigma ^ 2 * lv ^ 2 * ((v - v0) * Real.exp (-2 * a * t)) / (v * Vt)
        ≤ sigma ^ 2 * lv ^ 2 * ((v - v0) * Real.exp (-2 * a * t)) / (v * v0) :=
          div_le_div_of_nonneg_left hnum_nn (by positivity) hden_le
      _ = (sigma ^ 2 * lv ^ 2 * (v - v0) / (v * v0)) * Real.exp (-2 * a * t) := by ring

/-- Variation-of-constants integral bound (Wave 37 eq. 6.12):
for `0 < a`, `2 * a < d_v`, `0 ≤ t`,
`(exp(-2 * a * t) - exp(-d_v * t)) / (d_v - 2 * a) ≤ exp(-a * t) / (d_v - 2 * a)`. -/
theorem voc_kernel_integral_le {a dv t : ℝ} (ha : 0 < a) (hdv : 2 * a < dv) (ht : 0 ≤ t) :
    (Real.exp (-2 * a * t) - Real.exp (-dv * t)) / (dv - 2 * a) ≤
      Real.exp (-a * t) / (dv - 2 * a) := by
  have hden_pos : 0 < dv - 2 * a := by linarith
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have h1 : Real.exp (-2 * a * t) ≤ Real.exp (-a * t) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : 0 < Real.exp (-dv * t) := Real.exp_pos _
  linarith

/-- Obedient SDE coupling algebraic decay bound (rate `a`, Wave 37 eq. 6.12):
combining the initial transient `exp(-d_v * t) * d₀` and the variation-of-constants forcing term
yields `≤ (d₀ + C_coef * √v / (d_v - 2 * a)) * exp(-a * t)`. -/
theorem obedient_error_decay_le {d0 Ccoef v a dv t : ℝ}
    (hd0 : 0 ≤ d0) (hC : 0 ≤ Ccoef) (ha : 0 < a) (hdv : 2 * a < dv) (ht : 0 ≤ t) :
    Real.exp (-dv * t) * d0 +
        Ccoef * Real.sqrt v * ((Real.exp (-2 * a * t) - Real.exp (-dv * t)) / (dv - 2 * a)) ≤
      (d0 + Ccoef * Real.sqrt v / (dv - 2 * a)) * Real.exp (-a * t) := by
  have h1 : Real.exp (-dv * t) * d0 ≤ Real.exp (-a * t) * d0 :=
    const_slope_error_decay hd0 (by linarith) ht
  have hvoc := voc_kernel_integral_le ha hdv ht
  have h2 : Ccoef * Real.sqrt v * ((Real.exp (-2 * a * t) - Real.exp (-dv * t)) / (dv - 2 * a)) ≤
      Ccoef * Real.sqrt v * (Real.exp (-a * t) / (dv - 2 * a)) :=
    mul_le_mul_of_nonneg_left hvoc (by positivity)
  have heq : Real.exp (-a * t) * d0 + Ccoef * Real.sqrt v * (Real.exp (-a * t) / (dv - 2 * a)) =
      (d0 + Ccoef * Real.sqrt v / (dv - 2 * a)) * Real.exp (-a * t) := by ring
  linarith

/-- Bounded Lipschitz transient cost averaged over `S ~ Unif[0, H]` (Wave 37 eq. 6.13):
`(2 * R / H) * B_inf + (C_ψ / H) * ((1 - exp(-a * (H - 2 * R))) / a) ≤ (2 * R * B_inf + C_ψ / a) / H`. -/
theorem bounded_lip_transient_avg_le {H R a Binf Cpsi : ℝ}
    (hH : 0 < H) (ha : 0 < a) (hC : 0 ≤ Cpsi) :
    (2 * R / H) * Binf + (Cpsi / H) * ((1 - Real.exp (-a * (H - 2 * R))) / a) ≤
      (2 * R * Binf + Cpsi / a) / H := by
  have hexp_pos : 0 < Real.exp (-a * (H - 2 * R)) := Real.exp_pos _
  have hterm : (1 - Real.exp (-a * (H - 2 * R))) / a ≤ 1 / a :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt ha)
  have hmul : (Cpsi / H) * ((1 - Real.exp (-a * (H - 2 * R))) / a) ≤ (Cpsi / H) * (1 / a) :=
    mul_le_mul_of_nonneg_left hterm (by positivity)
  have heq : (2 * R / H) * Binf + (Cpsi / H) * (1 / a) = (2 * R * Binf + Cpsi / a) / H := by
    field_simp [ne_of_gt hH, ne_of_gt ha]
  linarith

end TransientCouplingDecay

section Witness5Certificates

/-- Unconditional lower bound `4.13273135 < √(2 * π * e)`. -/
theorem sqrt_two_pi_e_gt : (413273135 / 100000000 : ℝ) < Real.sqrt (2 * Real.pi * Real.exp 1) := by
  have hpi : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hprod : (413273135 / 100000000 : ℝ) ^ 2 < 2 * Real.pi * Real.exp 1 := by
    nlinarith
  exact (Real.lt_sqrt (by norm_num)).mpr hprod

/-- Unconditional upper bound `log 160 < 5.07517382` proved from `exp(1) > 2.7182818283`
and the truncated exponential series at `x = 0.07517382`. -/
theorem log_160_lt : Real.log 160 < (507517382 / 100000000 : ℝ) := by
  have hpos : (0 : ℝ) < 160 := by norm_num
  refine (Real.log_lt_iff_lt_exp hpos).mpr ?_
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h5 : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hx_nn : (0 : ℝ) ≤ 7517382 / 100000000 := by norm_num
  have hsum : ∑ i ∈ Finset.range 6, (7517382 / 100000000 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (7517382 / 100000000) := Real.sum_le_exp_of_nonneg hx_nn 6
  have hsplit : Real.exp (507517382 / 100000000) = Real.exp 5 * Real.exp (7517382 / 100000000) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  have hsum_val : (107807152 / 100000000 : ℝ) <
      ∑ i ∈ Finset.range 6, (7517382 / 100000000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : (107807152 / 100000000 : ℝ) < Real.exp (7517382 / 100000000) :=
    lt_of_lt_of_le hsum_val hsum
  nlinarith

/-- Unconditional lower bound `166250 < exp(0.3 * 40.071)` for the centered Witness 5 certificate. -/
theorem exp_centered_R_gt : (166250 : ℝ) < Real.exp ((3 / 10) * (40071 / 1000)) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h12 : (2.7182818283 : ℝ) ^ 12 < Real.exp 12 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hx_nn : (0 : ℝ) ≤ 213 / 10000 := by norm_num
  have hsum : ∑ i ∈ Finset.range 4, (213 / 10000 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (213 / 10000) := Real.sum_le_exp_of_nonneg hx_nn 4
  have hsplit : Real.exp ((3 / 10) * (40071 / 1000)) = Real.exp 12 * Real.exp (213 / 10000) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  have hsum_val : (1021528 / 1000000 : ℝ) <
      ∑ i ∈ Finset.range 4, (213 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : (1021528 / 1000000 : ℝ) < Real.exp (213 / 10000) :=
    lt_of_lt_of_le hsum_val hsum
  nlinarith

/-- Unconditional lower bound `421100 < exp(0.3 * 43.169)` for the uncentered Witness 5 certificate. -/
theorem exp_uncentered_R_gt : (421100 : ℝ) < Real.exp ((3 / 10) * (43169 / 1000)) := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h12 : (2.7182818283 : ℝ) ^ 12 < Real.exp 12 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
  have hx_nn : (0 : ℝ) ≤ 9507 / 10000 := by norm_num
  have hsum : ∑ i ∈ Finset.range 9, (9507 / 10000 : ℝ) ^ i / (i.factorial : ℝ) ≤
      Real.exp (9507 / 10000) := Real.sum_le_exp_of_nonneg hx_nn 9
  have hsplit : Real.exp ((3 / 10) * (43169 / 1000)) = Real.exp 12 * Real.exp (9507 / 10000) := by
    rw [← Real.exp_add]
    norm_num
  rw [hsplit]
  have hsum_val : (258750 / 100000 : ℝ) <
      ∑ i ∈ Finset.range 9, (9507 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hfrac : (258750 / 100000 : ℝ) < Real.exp (9507 / 10000) :=
    lt_of_lt_of_le hsum_val hsum
  nlinarith

/-- **Witness 5 Centered Certificate** (`ASTRA_V18_TIER4_VERDICT.md`, `η = 0.05`, `a = 0.3`):
outward-rounded `(R = 40.071, L = 5160.915)` satisfies both the same-stationary-`Q`
window transfer bound `≤ η / 4 = 0.0125` and the uniform-in-`R` Lipschitz cap `L_η ≤ 5160.915`. -/
theorem witness5_centered_certificate
    {sw2 S_tw_tv S_g cf : ℝ}
    (hsw2_pos : 0 < sw2)
    (hsw2_hi : sw2 ≤ 261286093 / 1000000000)
    (hStw_hi : S_tw_tv ≤ 16476743 / 1000000)
    (_hSg_nn : 0 ≤ S_g) (hSg_hi : S_g ≤ 442644159 / 10000000)
    (hcf_nn : 0 ≤ cf) (hcf_hi : cf ≤ 184922835 / 100000000) :
    let η : ℝ := 5 / 100
    let K : ℝ := Real.sqrt (2 * sw2 * Real.log (8 / η))
    let κ : ℝ := η / (8 * K)
    windowTransferBoundSum (3 / 10) (40071 / 1000) κ S_tw_tv ≤ η / 4 ∧
      Leta_sum κ S_g cf ≤ 5160915 / 1000 := by
  intro η K κ
  have h8η : 8 / η = (160 : ℝ) := by norm_num [η]
  have hlog_pos : 0 < Real.log (8 / η) := by rw [h8η]; exact Real.log_pos (by norm_num)
  have hlog_lt : Real.log (8 / η) < 507517382 / 100000000 := by rw [h8η]; exact log_160_lt
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK_hi : K ≤ 162854066 / 100000000 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    nlinarith
  have hκ_pos : 0 < κ := by positivity
  have hκ_lo : (5 / 100) / (8 * (162854066 / 100000000)) ≤ κ := by
    change (5 / 100) / (8 * (162854066 / 100000000)) ≤ (5 / 100) / (8 * K)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hc0_lo : (413273135 / 100000000 : ℝ) < Real.sqrt (2 * Real.pi * Real.exp 1) :=
    sqrt_two_pi_e_gt
  have hc0_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := lt_trans (by norm_num) hc0_lo
  constructor
  · apply window_transfer_sum_le_of_exp (by norm_num [η]) hκ_pos
    have hden_lo : η * ((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000) ≤
        η * κ * Real.sqrt (2 * Real.pi * Real.exp 1) := by
      have h1 : η * ((5 / 100) / (8 * (162854066 / 100000000))) ≤ η * κ :=
        mul_le_mul_of_nonneg_left hκ_lo (by norm_num [η])
      exact mul_le_mul h1 (le_of_lt hc0_lo) (by norm_num) (by positivity)
    have hfrac : 8 * S_tw_tv / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
        8 * (16476743 / 1000000) /
          (η * ((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000)) := by
      calc 8 * S_tw_tv / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1))
          ≤ 8 * (16476743 / 1000000) / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 8 * (16476743 / 1000000) /
            (η * ((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [η]) hden_lo
    have hnum : 8 * (16476743 / 1000000) /
        (η * ((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000)) ≤
        (166250 : ℝ) := by norm_num [η]
    exact le_trans hfrac (le_trans hnum (le_of_lt exp_centered_R_gt))
  · unfold Leta_sum
    have hden_lo : ((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000) ≤
        κ * Real.sqrt (2 * Real.pi * Real.exp 1) :=
      mul_le_mul hκ_lo (le_of_lt hc0_lo) (by norm_num) (le_of_lt hκ_pos)
    have hprod_hi : S_g * cf ≤ (442644159 / 10000000) * (184922835 / 100000000) :=
      mul_le_mul hSg_hi hcf_hi hcf_nn (by norm_num)
    have hfrac : S_g * cf / (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
        (442644159 / 10000000) * (184922835 / 100000000) /
          (((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000)) := by
      calc S_g * cf / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))
          ≤ (442644159 / 10000000) * (184922835 / 100000000) /
              (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_right hprod_hi (by positivity)
        _ ≤ (442644159 / 10000000) * (184922835 / 100000000) /
              (((5 / 100) / (8 * (162854066 / 100000000))) * (413273135 / 100000000)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lo
    exact le_trans hfrac (by norm_num)

/-- **Witness 5 Uncentered Certificate** (`ASTRA_V18_TIER4_VERDICT.md`, `η = 0.05`, `a = 0.3`,
`Σ = 1.0`, `τ = 0.1`): outward-rounded `(R = 43.169, L = 13073.502)` satisfies both the
same-stationary-`Q` window transfer bound `≤ η / 4 = 0.0125` and the uniform-in-`R`
Lipschitz cap `L_η ≤ 13073.502`, using the valid uncentered variance `Σ / (2 * a) + τ² = 1006 / 600`. -/
theorem witness5_uncentered_certificate
    {S_tw_tv S_g cf : ℝ}
    (hStw_hi : S_tw_tv ≤ 16476743 / 1000000)
    (_hSg_nn : 0 ≤ S_g) (hSg_hi : S_g ≤ 442644159 / 10000000)
    (hcf_nn : 0 ≤ cf) (hcf_hi : cf ≤ 184922835 / 100000000) :
    let η : ℝ := 5 / 100
    let vTail : ℝ := uncenteredTailVar 1 (3 / 10) (1 / 10)
    let K : ℝ := Real.sqrt (2 * vTail * Real.log (8 / η))
    let κ : ℝ := η / (8 * K)
    windowTransferBoundSum (3 / 10) (43169 / 1000) κ S_tw_tv ≤ η / 4 ∧
      Leta_sum κ S_g cf ≤ 13073502 / 1000 := by
  intro η vTail K κ
  have hvTail_eq : vTail = (1006 / 600 : ℝ) := by
    change uncenteredTailVar 1 (3 / 10) (1 / 10) = 1006 / 600
    unfold uncenteredTailVar
    norm_num
  have h8η : 8 / η = (160 : ℝ) := by norm_num [η]
  have hlog_pos : 0 < Real.log (8 / η) := by rw [h8η]; exact Real.log_pos (by norm_num)
  have hlog_lt : Real.log (8 / η) < 507517382 / 100000000 := by rw [h8η]; exact log_160_lt
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by rw [hvTail_eq]; positivity)
  have hK_hi : K ≤ 412537872 / 100000000 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num, ?_⟩
    rw [hvTail_eq]
    nlinarith
  have hκ_pos : 0 < κ := by positivity
  have hκ_lo : (5 / 100) / (8 * (412537872 / 100000000)) ≤ κ := by
    change (5 / 100) / (8 * (412537872 / 100000000)) ≤ (5 / 100) / (8 * K)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hc0_lo : (413273135 / 100000000 : ℝ) < Real.sqrt (2 * Real.pi * Real.exp 1) :=
    sqrt_two_pi_e_gt
  have hc0_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) := lt_trans (by norm_num) hc0_lo
  constructor
  · apply window_transfer_sum_le_of_exp (by norm_num [η]) hκ_pos
    have hden_lo : η * ((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000) ≤
        η * κ * Real.sqrt (2 * Real.pi * Real.exp 1) := by
      have h1 : η * ((5 / 100) / (8 * (412537872 / 100000000))) ≤ η * κ :=
        mul_le_mul_of_nonneg_left hκ_lo (by norm_num [η])
      exact mul_le_mul h1 (le_of_lt hc0_lo) (by norm_num) (by positivity)
    have hfrac : 8 * S_tw_tv / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
        8 * (16476743 / 1000000) /
          (η * ((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000)) := by
      calc 8 * S_tw_tv / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1))
          ≤ 8 * (16476743 / 1000000) / (η * κ * Real.sqrt (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 8 * (16476743 / 1000000) /
            (η * ((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num [η]) hden_lo
    have hnum : 8 * (16476743 / 1000000) /
        (η * ((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000)) ≤
        (421100 : ℝ) := by norm_num [η]
    exact le_trans hfrac (le_trans hnum (le_of_lt exp_uncentered_R_gt))
  · unfold Leta_sum
    have hden_lo : ((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000) ≤
        κ * Real.sqrt (2 * Real.pi * Real.exp 1) :=
      mul_le_mul hκ_lo (le_of_lt hc0_lo) (by norm_num) (le_of_lt hκ_pos)
    have hprod_hi : S_g * cf ≤ (442644159 / 10000000) * (184922835 / 100000000) :=
      mul_le_mul hSg_hi hcf_hi hcf_nn (by norm_num)
    have hfrac : S_g * cf / (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) ≤
        (442644159 / 10000000) * (184922835 / 100000000) /
          (((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000)) := by
      calc S_g * cf / (κ * Real.sqrt (2 * Real.pi * Real.exp 1))
          ≤ (442644159 / 10000000) * (184922835 / 100000000) /
              (κ * Real.sqrt (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_right hprod_hi (by positivity)
        _ ≤ (442644159 / 10000000) * (184922835 / 100000000) /
              (((5 / 100) / (8 * (412537872 / 100000000))) * (413273135 / 100000000)) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_lo
    exact le_trans hfrac (by norm_num)

end Witness5Certificates

section TwoSidedSharpDerivativeLimit

/-- Gate 6 quadratic maximization upper bound:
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

/-- Gate 5 uniform upper-bound `ε-δ` implication. -/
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
    have h3 : (C₁ ^ 2 / (C₁ ^ 2 + 1)) * (4 * ε / 3) ≤ 4 * ε / 3 := by nlinarith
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

/-- Gate 6 uniform lower-bound `ε-δ` implication with the exact limit order
`H → ∞`, then `z → 0+`, then `η → 0+`. -/
theorem gate6_lower_eps_delta {α : Type*} {I : Set α}
    {G M : α → ℝ} {R : ℝ → α → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hbound : ∀ η > 0, ∃ Lη Cη H₀ : ℝ, 0 ≤ Lη ∧ 0 ≤ Cη ∧
      ∀ z > 0, ∀ H ≥ H₀, ∀ v ∈ I,
        -η - (T * Lη ^ 2 / 2) * z - Cη / Real.sqrt H ≤ (G v - R H v z) / z - M v) :
    ∀ ε > 0, ∃ z₀ > 0, ∀ z, 0 < z → z < z₀ →
      ∃ H₁, ∀ H ≥ H₁, ∀ v ∈ I, -ε ≤ (G v - R H v z) / z - M v := by
  intro ε hε
  rcases hbound (ε / 3) (by positivity) with ⟨Lη, Cη, H₀, _hLnn, hCnn, hηb⟩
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
`lim_{z → 0+} lim_{H → ∞} (G(v) - R_H(v, z)) / z = M(v)` in exact `ε-δ` quantifier order. -/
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

/-- Concrete witness showing the strict gap between the valid uncentered variance
`Σ / (2 * a) + τ²` and the conditional quantity `τ² + w`. -/
theorem witness_uncentered_vs_w_gap :
    (1 / 10 : ℝ) ^ 2 + (1 : ℝ) < uncenteredTailVar 1 (3 / 10) (1 / 10) :=
  uncenteredTailVar_gt_tau_sq_add_w (sigma := 1) (lw := Real.sqrt (2 / 5))
    (by norm_num) (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    (by rw [Real.sq_sqrt (by norm_num)]; norm_num)

/-- Concrete witness for the Wave 37 same-stationary-`Q` window transfer bound. -/
theorem witness_calibrated_window_transfer :
    windowTransferBound (3 / 10)
      (calibratedWindowR (1 / 20) (3 / 10) (1 / 250) 1 (1 / 4) 1 (1 / 10))
      (1 / 250) 1 (1 / 4) 1 (1 / 10) ≤ (1 / 20) / 4 :=
  calibrated_window_transfer_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness for constant-slope `b_w` variance decay (rate `d_w > a`). -/
theorem witness_const_slope_var_decay :
    |((2 / 5 : ℝ) + ((1 / 5 : ℝ) - (2 / 5)) * Real.exp (-2 * 2 * 1)) - (2 / 5)| ≤
      |(1 / 5 : ℝ) - (2 / 5)| * Real.exp (-2 * (3 / 10) * 1) :=
  (const_slope_var_decay (by norm_num) (by norm_num)).2

/-- Concrete witness for obedient SDE variation-of-constants decay (rate `a`). -/
theorem witness_obedient_voc_decay :
    Real.exp (-4 * 1) * (1 / 2) +
        1 * Real.sqrt (1 / 5) * ((Real.exp (-2 * (3 / 10) * 1) - Real.exp (-4 * 1)) / (4 - 2 * (3 / 10))) ≤
      ((1 / 2) + 1 * Real.sqrt (1 / 5) / (4 - 2 * (3 / 10))) * Real.exp (-(3 / 10) * 1) :=
  obedient_error_decay_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete witness instantiating `two_sided_sharp_derivative_limit_filter` on the exact constant law
`R H v z = G v - z * M v`. -/
theorem witness_two_sided_exact_law :
    ∀ ε > (0 : ℝ), ∃ z₀ > (0 : ℝ), ∀ z ∈ Set.Ioo (0 : ℝ) z₀,
      ∀ᶠ (_H : ℝ) in Filter.atTop, ∀ _v ∈ (Set.Icc (0 : ℝ) 1),
        |((0 : ℝ) - (0 - z * (1 / 4))) / z - (1 / 4)| ≤ ε := by
  apply two_sided_sharp_derivative_limit_filter
    (I := Set.Icc (0 : ℝ) 1) (G := fun _ => (0 : ℝ)) (M := fun _ => (1 / 4 : ℝ))
    (R := fun _ _ z => 0 - z * (1 / 4))
    (T := 1) (C₁ := 1) (C₂ := 1) (H₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  · intro _H _hH z hz _v _hv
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

end WindowCouplingV2
