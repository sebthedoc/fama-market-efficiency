/-
  TightFiniteZCore.lean
  Standalone Lean 4 formalization of the algebraic and analytic cores of Wave 35's
  two Tier-4 results on Witness 5:
    1. wave35-tight-finite-z  (W35_TIGHT_FINITE_Z_REPORT.md)
    2. wave35-unrest-minimax  (W35_UNREST_MINIMAX_REPORT.md)

  Toolchain: leanprover/lean4:v4.36.0
  Hygiene:   autoImplicit false; zero sorry/admit/axiom/native_decide/unsafe/extern.
-/

import Mathlib

set_option autoImplicit false

namespace Wave36TightFiniteZ

open Real Complex

/-! ## Section 1: Exact Pathwise Domination Lemma (`F_clip`) -/

/-- Joint bounded forfeiture `F_clip(C) = min(H*C, max(B,0) + H*C*phi)`. -/
def F_clip (H C B phi : ℝ) : ℝ :=
  min (H * C) (max B 0 + H * C * phi)

/-- Scaled split forfeiture `F_alpha = alpha*max(B,0) + H*(C - alpha*c_flow)*phi`. -/
def F_alpha (H C B c_flow phi alpha : ℝ) : ℝ :=
  alpha * max B 0 + H * (C - alpha * c_flow) * phi

/-- Lower feasibility bound: `0 ≤ F_clip(C)`. -/
theorem F_clip_nonneg {H C B phi : ℝ}
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hphi0 : 0 ≤ phi) :
    0 ≤ F_clip H C B phi := by
  unfold F_clip
  refine le_min ?_ ?_
  · exact mul_nonneg hH hC
  · exact add_nonneg (le_max_right B 0) (mul_nonneg (mul_nonneg hH hC) hphi0)

/-- Upper feasibility bound: `F_clip(C) ≤ H*C`. -/
theorem F_clip_le_cap (H C B phi : ℝ) :
    F_clip H C B phi ≤ H * C :=
  min_le_left _ _

/-- Obedient funding upper bound: `F_clip(C) ≤ max(B,0) + H*C*phi`. -/
theorem F_clip_le_sum (H C B phi : ℝ) :
    F_clip H C B phi ≤ max B 0 + H * C * phi :=
  min_le_right _ _

/-- Simultaneous pathwise domination over all scaled splits `alpha ∈ [0, 1]`. -/
theorem F_alpha_le_F_clip {H C B c_flow phi alpha : ℝ}
    (hH : 0 ≤ H) (hcflow : c_flow ≤ C) (hB : max B 0 ≤ H * c_flow)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    F_alpha H C B c_flow phi alpha ≤ F_clip H C B phi := by
  have hBC : max B 0 ≤ H * C := hB.trans (mul_le_mul_of_nonneg_left hcflow hH)
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hHC0 : 0 ≤ H * C := hB0.trans hBC
  have hmid :
      F_alpha H C B c_flow phi alpha ≤ phi * (H * C) + (1 - phi) * max B 0 := by
    unfold F_alpha
    have h1 : 0 ≤ (1 - alpha) * (1 - phi) * max B 0 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hphi1)) hB0
    have h2 : 0 ≤ alpha * phi * (H * c_flow - max B 0) :=
      mul_nonneg (mul_nonneg ha0 hphi0) (sub_nonneg.mpr hB)
    nlinarith
  unfold F_clip
  refine le_min ?_ ?_
  · have : phi * (H * C) + (1 - phi) * max B 0 ≤ H * C := by
      nlinarith
    exact hmid.trans this
  · have : phi * (H * C) + (1 - phi) * max B 0 ≤ max B 0 + H * C * phi := by
      nlinarith
    exact hmid.trans this

/-- Exact residual charge inequality:
    `B - F_clip(C) ≤ (1 - alpha)*B - H*(C - alpha*c_flow)*phi` for all `alpha ∈ [0, 1]`. -/
theorem residual_charge_le {H C B c_flow phi alpha : ℝ}
    (hH : 0 ≤ H) (hcflow : c_flow ≤ C) (hB : max B 0 ≤ H * c_flow)
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    B - F_clip H C B phi ≤ (1 - alpha) * B - H * (C - alpha * c_flow) * phi := by
  by_cases hBnonneg : 0 ≤ B
  · have hdom := F_alpha_le_F_clip hH hcflow hB hphi0 hphi1 ha0 ha1
    unfold F_alpha at hdom
    rw [max_eq_left hBnonneg] at hdom
    linarith
  · push Not at hBnonneg
    have hmax : max B 0 = 0 := max_eq_right hBnonneg.le
    have hHC0 : 0 ≤ H * C := by
      have : 0 ≤ H * c_flow := by linarith [hB, hmax]
      exact this.trans (mul_le_mul_of_nonneg_left hcflow hH)
    have hclip : F_clip H C B phi = H * C * phi := by
      unfold F_clip
      rw [hmax, zero_add]
      exact min_eq_right (by nlinarith)
    have hcflow0 : 0 ≤ H * c_flow := by linarith [hB, hmax]
    rw [hclip]
    have h1 : alpha * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 hBnonneg.le
    have h2 : 0 ≤ alpha * (H * c_flow) * phi :=
      mul_nonneg (mul_nonneg ha0 hcflow0) hphi0
    nlinarith

/-- Pointwise algebraic identity underlying Lemma 1 (`C_c = 1` exact energy bound):
    for `delta_dot = -d_w * delta + l_w * u` and `d_w = a + b_w * l_w`,
    `(u - b_w * delta)^2 = u^2 - (2 * b_w / l_w) * delta * delta_dot
                          - (b_w * (2 * a + b_w * l_w) / l_w) * delta^2`. -/
theorem exact_energy_pointwise_identity {a b_w l_w d_w u delta delta_dot : ℝ}
    (hlw : l_w ≠ 0) (hdw : d_w = a + b_w * l_w)
    (hode : delta_dot = -d_w * delta + l_w * u) :
    (u - b_w * delta) ^ 2 =
      u ^ 2 - (2 * b_w / l_w) * (delta * delta_dot)
        - (b_w * (2 * a + b_w * l_w) / l_w) * delta ^ 2 := by
  subst hdw hode
  field_simp [hlw]
  ring

/-- Pointwise non-positivity of the dissipation term in Lemma 1 when `a, b_w ≥ 0, l_w > 0`. -/
theorem exact_energy_dissipation_nonneg {a b_w l_w delta : ℝ}
    (ha : 0 ≤ a) (hbw : 0 ≤ b_w) (hlw : 0 < l_w) :
    0 ≤ (b_w * (2 * a + b_w * l_w) / l_w) * delta ^ 2 := by
  refine mul_nonneg ?_ (sq_nonneg delta)
  exact div_nonneg (mul_nonneg hbw (add_nonneg (by linarith) (mul_nonneg hbw hlw.le))) hlw.le

/-! ## Section 2: Exact Plancherel `H_∞` Transfer Bound Formula -/

/-- Squared magnitude of the transfer function `(a + iω) / (d_w + iω)`. -/
noncomputable def transferSq (a d_w ω : ℝ) : ℝ :=
  (a ^ 2 + ω ^ 2) / (d_w ^ 2 + ω ^ 2)

/-- Exact squared modulus of the complex ratio `(a + iω) / (d_w + iω)`. -/
theorem transfer_normSq_eq (a d_w ω : ℝ) :
    Complex.normSq (((a : ℂ) + (ω : ℂ) * Complex.I) / ((d_w : ℂ) + (ω : ℂ) * Complex.I)) =
      transferSq a d_w ω := by
  unfold transferSq
  rw [map_div₀]
  have hnum : Complex.normSq ((a : ℂ) + (ω : ℂ) * Complex.I) = a ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have hden : Complex.normSq ((d_w : ℂ) + (ω : ℂ) * Complex.I) = d_w ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [hnum, hden]

/-- Non-negativity of `transferSq`. -/
theorem transferSq_nonneg (a d_w ω : ℝ) : 0 ≤ transferSq a d_w ω := by
  unfold transferSq
  positivity

/-- Uniform `H_∞` contraction: `|a + iω|^2 / |d_w + iω|^2 ≤ 1` for `d_w ≥ a > 0`. -/
theorem transferSq_le_one {a d_w ω : ℝ} (ha : 0 < a) (had : a ≤ d_w) :
    transferSq a d_w ω ≤ 1 := by
  unfold transferSq
  have hden : 0 < d_w ^ 2 + ω ^ 2 := by nlinarith
  rw [div_le_one hden]
  nlinarith

/-- Complex norm form of the uniform `H_∞` contraction. -/
theorem transfer_normSq_le_one {a d_w ω : ℝ} (ha : 0 < a) (had : a ≤ d_w) :
    Complex.normSq (((a : ℂ) + (ω : ℂ) * Complex.I) / ((d_w : ℂ) + (ω : ℂ) * Complex.I)) ≤ 1 := by
  rw [transfer_normSq_eq]
  exact transferSq_le_one ha had

/-- Transfer function `H_v(ω)` after the `(a + iω)` pole cancellation. -/
noncomputable def H_v (l_v a d_v d_w ω : ℝ) : ℂ :=
  ((l_v * (a + d_v) : ℝ) : ℂ) /
    (((d_w : ℂ) + (ω : ℂ) * Complex.I) * ((d_v : ℂ) - (ω : ℂ) * Complex.I))

/-- Exact pole-cancellation identity for `g_v * (a + iω) / (d_w + iω)`. -/
theorem H_v_pole_cancellation {l_v a d_v d_w ω : ℝ} (ha : 0 < a) :
    (((l_v * (a + d_v) : ℝ) : ℂ) /
        (((a : ℂ) + (ω : ℂ) * Complex.I) * ((d_v : ℂ) - (ω : ℂ) * Complex.I))) *
      (((a : ℂ) + (ω : ℂ) * Complex.I) / ((d_w : ℂ) + (ω : ℂ) * Complex.I)) =
      H_v l_v a d_v d_w ω := by
  unfold H_v
  have hne : (a : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  field_simp [hne]

/-- Exact squared modulus of `H_v(ω)`. -/
theorem H_v_normSq_eq (l_v a d_v d_w ω : ℝ) :
    Complex.normSq (H_v l_v a d_v d_w ω) =
      (l_v * (a + d_v)) ^ 2 / ((d_w ^ 2 + ω ^ 2) * (d_v ^ 2 + ω ^ 2)) := by
  unfold H_v
  rw [map_div₀, map_mul]
  have hnum : Complex.normSq ((l_v * (a + d_v) : ℝ) : ℂ) = (l_v * (a + d_v)) ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have h1 : Complex.normSq ((d_w : ℂ) + (ω : ℂ) * Complex.I) = d_w ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply, sq]
  have h2 : Complex.normSq ((d_v : ℂ) - (ω : ℂ) * Complex.I) = d_v ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [hnum, h1, h2]

/-- Peak norm formula: `‖H_v(ω)‖ ≤ l_v * (a + d_v) / (d_w * d_v)` for all `ω ∈ ℝ`. -/
theorem H_v_norm_le_peak {l_v a d_v d_w ω : ℝ}
    (hlv : 0 ≤ l_v) (ha : 0 ≤ a) (hdv : 0 < d_v) (hdw : 0 < d_w) :
    ‖H_v l_v a d_v d_w ω‖ ≤ l_v * (a + d_v) / (d_w * d_v) := by
  have hpeak_nonneg : 0 ≤ l_v * (a + d_v) / (d_w * d_v) := by positivity
  have hsq : ‖H_v l_v a d_v d_w ω‖ ^ 2 ≤ (l_v * (a + d_v) / (d_w * d_v)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, H_v_normSq_eq, div_pow, mul_pow]
    have hden0 : 0 < (d_w * d_v) ^ 2 := by positivity
    have hdenω : (d_w * d_v) ^ 2 ≤ (d_w ^ 2 + ω ^ 2) * (d_v ^ 2 + ω ^ 2) := by
      nlinarith [sq_nonneg d_w, sq_nonneg d_v, sq_nonneg ω]
    exact div_le_div_of_nonneg_left (by positivity) hden0 hdenω
  exact le_of_sq_le_sq hsq hpeak_nonneg

/-- Exact attainment of the peak norm at `ω = 0`. -/
theorem H_v_norm_zero {l_v a d_v d_w : ℝ}
    (hlv : 0 ≤ l_v) (ha : 0 ≤ a) (hdv : 0 < d_v) (hdw : 0 < d_w) :
    ‖H_v l_v a d_v d_w 0‖ = l_v * (a + d_v) / (d_w * d_v) := by
  have hpeak_nonneg : 0 ≤ l_v * (a + d_v) / (d_w * d_v) := by positivity
  have hsq : ‖H_v l_v a d_v d_w 0‖ ^ 2 = (l_v * (a + d_v) / (d_w * d_v)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, H_v_normSq_eq]
    simp [div_pow, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg (H_v l_v a d_v d_w 0)) hpeak_nonneg).mp hsq

/-! ## Section 3: Smooth Gaussian Bump `φ(d) = 1 - exp(-γ d²)` -/

/-- Globally bounded smooth Gaussian bump detector `φ(d) = 1 - exp(-γ d²)`. -/
noncomputable def phi (γ d : ℝ) : ℝ :=
  1 - Real.exp (-γ * d ^ 2)

/-- First derivative of `φ`: `φ'(d) = 2 γ d exp(-γ d²)`. -/
noncomputable def phiDeriv (γ d : ℝ) : ℝ :=
  2 * γ * d * Real.exp (-γ * d ^ 2)

/-- Second derivative of `φ`: `φ''(d) = 2 γ (1 - 2 γ d²) exp(-γ d²)`. -/
noncomputable def phiDeriv2 (γ d : ℝ) : ℝ :=
  2 * γ * (1 - 2 * γ * d ^ 2) * Real.exp (-γ * d ^ 2)

/-- Lower curvature constant `M₂⁻ = 4 γ exp(-3/2)`. -/
noncomputable def M2_minus (γ : ℝ) : ℝ :=
  4 * γ * Real.exp (-(3 : ℝ) / 2)

/-- `0 ≤ φ(d)` for `γ ≥ 0`. -/
theorem phi_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (d : ℝ) : 0 ≤ phi γ d := by
  unfold phi
  have : Real.exp (-γ * d ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg d])
  linarith

/-- `φ(d) < 1` for all `γ, d ∈ ℝ`. -/
theorem phi_lt_one (γ d : ℝ) : phi γ d < 1 := by
  unfold phi
  linarith [Real.exp_pos (-γ * d ^ 2)]

/-- `φ(d) ≤ 1` for all `γ, d ∈ ℝ`. -/
theorem phi_le_one (γ d : ℝ) : phi γ d ≤ 1 :=
  (phi_lt_one γ d).le

/-- Exact derivative `HasDerivAt (phi γ) (phiDeriv γ d) d`. -/
theorem hasDerivAt_phi (γ d : ℝ) : HasDerivAt (phi γ) (phiDeriv γ d) d := by
  unfold phi phiDeriv
  have h1 : HasDerivAt (fun x : ℝ => -γ * x ^ 2) (-γ * (2 * d)) d := by
    simpa [pow_one] using (hasDerivAt_pow 2 d).const_mul (-γ)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-γ * x ^ 2))
      (Real.exp (-γ * d ^ 2) * (-γ * (2 * d))) d := h1.exp
  have h3 := (hasDerivAt_const d (1 : ℝ)).sub h2
  convert h3 using 1
  ring

/-- Exact second derivative `HasDerivAt (phiDeriv γ) (phiDeriv2 γ d) d`. -/
theorem hasDerivAt_phiDeriv (γ d : ℝ) : HasDerivAt (phiDeriv γ) (phiDeriv2 γ d) d := by
  unfold phiDeriv phiDeriv2
  have hlin : HasDerivAt (fun x : ℝ => 2 * γ * x) (2 * γ) d := by
    simpa using (hasDerivAt_id d).const_mul (2 * γ)
  have harg : HasDerivAt (fun x : ℝ => -γ * x ^ 2) (-γ * (2 * d)) d := by
    simpa [pow_one] using (hasDerivAt_pow 2 d).const_mul (-γ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-γ * x ^ 2))
      (Real.exp (-γ * d ^ 2) * (-γ * (2 * d))) d := harg.exp
  convert hlin.mul hexp using 1
  ring

/-- Elementary sharp bound: `t * exp(1 - t) ≤ 1` for all `t ∈ ℝ`. -/
theorem mul_exp_one_sub_le_one (t : ℝ) : t * Real.exp (1 - t) ≤ 1 := by
  have h := Real.add_one_le_exp (t - 1)
  have hpos : 0 < Real.exp (1 - t) := Real.exp_pos (1 - t)
  have hmul : t * Real.exp (1 - t) ≤ Real.exp (t - 1) * Real.exp (1 - t) := by
    nlinarith
  have hcancel : Real.exp (t - 1) * Real.exp (1 - t) = 1 := by
    rw [← Real.exp_add]
    have : t - 1 + (1 - t) = 0 := by ring
    rw [this, Real.exp_zero]
  linarith

/-- Global first-derivative bound: `|φ'(d)| ≤ sqrt(2 γ / e)` for all `d ∈ ℝ` and `γ > 0`. -/
theorem abs_phiDeriv_le {γ : ℝ} (hγ : 0 < γ) (d : ℝ) :
    |phiDeriv γ d| ≤ Real.sqrt (2 * γ / Real.exp 1) := by
  have hrhs_nonneg : 0 ≤ Real.sqrt (2 * γ / Real.exp 1) := Real.sqrt_nonneg _
  have hsq : |phiDeriv γ d| ^ 2 ≤ (Real.sqrt (2 * γ / Real.exp 1)) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    unfold phiDeriv
    have hkey := mul_exp_one_sub_le_one (2 * γ * d ^ 2)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hscaled :
        (2 * γ * d ^ 2) * Real.exp (1 - 2 * γ * d ^ 2) * (2 * γ) ≤ 2 * γ := by
      nlinarith
    have hrew :
        (2 * γ * d * Real.exp (-γ * d ^ 2)) ^ 2 * Real.exp 1 =
          (2 * γ * d ^ 2) * Real.exp (1 - 2 * γ * d ^ 2) * (2 * γ) := by
      have he : Real.exp (-γ * d ^ 2) ^ 2 * Real.exp 1 = Real.exp (1 - 2 * γ * d ^ 2) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        (2 * γ * d * Real.exp (-γ * d ^ 2)) ^ 2 * Real.exp 1
            = (2 * γ * d) ^ 2 * (Real.exp (-γ * d ^ 2) ^ 2 * Real.exp 1) := by ring
        _ = (2 * γ * d) ^ 2 * Real.exp (1 - 2 * γ * d ^ 2) := by rw [he]
        _ = (2 * γ * d ^ 2) * Real.exp (1 - 2 * γ * d ^ 2) * (2 * γ) := by ring
    exact (le_div_iff₀ hexp_pos).mpr (by linarith)
  exact le_of_sq_le_sq hsq hrhs_nonneg

/-- Sharpness witness for the first-derivative bound: attained at `d = 1 / sqrt(2 γ)`. -/
theorem phiDeriv_attained {γ : ℝ} (hγ : 0 < γ) :
    phiDeriv γ (1 / Real.sqrt (2 * γ)) = Real.sqrt (2 * γ / Real.exp 1) := by
  unfold phiDeriv
  have hsq : (1 / Real.sqrt (2 * γ)) ^ 2 = 1 / (2 * γ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have harg : -γ * (1 / Real.sqrt (2 * γ)) ^ 2 = -(1 / 2 : ℝ) := by
    rw [hsq]
    field_simp [hγ.ne']
  rw [harg]
  have h1 : 2 * γ * (1 / Real.sqrt (2 * γ)) = Real.sqrt (2 * γ) := by
    have hpos : 0 < Real.sqrt (2 * γ) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    exact (Real.sq_sqrt (by positivity)).symm
  have h2 : Real.exp (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.exp 1) := by
    have hsq_e : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = (1 / Real.sqrt (Real.exp 1)) ^ 2 := by
      rw [sq, ← Real.exp_add, div_pow, one_pow, Real.sq_sqrt (Real.exp_pos 1).le]
      have : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by ring
      rw [this, Real.exp_neg, one_div]
    exact (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp hsq_e
  rw [h1, h2, Real.sqrt_div (by positivity)]
  ring

/-- Global lower second-derivative bound: `φ''(d) ≥ -4 γ exp(-3/2)` for all `d ∈ ℝ`, `γ > 0`. -/
theorem phiDeriv2_ge {γ : ℝ} (hγ : 0 < γ) (d : ℝ) :
    -M2_minus γ ≤ phiDeriv2 γ d := by
  unfold M2_minus phiDeriv2
  have hkey := mul_exp_one_sub_le_one (γ * d ^ 2 - 1 / 2)
  have hexp_eq :
      Real.exp (-γ * d ^ 2) =
        Real.exp (1 - (γ * d ^ 2 - 1 / 2)) * Real.exp (-(3 : ℝ) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_pos : 0 < Real.exp (-(3 : ℝ) / 2) := Real.exp_pos _
  have hcoef :
      (2 * γ * d ^ 2 - 1) * Real.exp (-γ * d ^ 2) ≤ 2 * Real.exp (-(3 : ℝ) / 2) := by
    rw [hexp_eq]
    have : (2 * γ * d ^ 2 - 1) = 2 * (γ * d ^ 2 - 1 / 2) := by ring
    rw [this]
    nlinarith
  nlinarith

/-- Sharpness witness for the second-derivative bound: attained at `d = sqrt(3 / (2 γ))`. -/
theorem phiDeriv2_attained {γ : ℝ} (hγ : 0 < γ) :
    phiDeriv2 γ (Real.sqrt (3 / (2 * γ))) = -M2_minus γ := by
  unfold phiDeriv2 M2_minus
  have hsq : (Real.sqrt (3 / (2 * γ))) ^ 2 = 3 / (2 * γ) :=
    Real.sq_sqrt (by positivity)
  rw [hsq]
  have h1 : 1 - 2 * γ * (3 / (2 * γ)) = -2 := by
    field_simp [hγ.ne']
    ring
  have h2 : -γ * (3 / (2 * γ)) = -(3 : ℝ) / 2 := by
    field_simp [hγ.ne']
  rw [h1, h2]
  ring

/-! ## Section 4: Exact 2nd-Order Taylor Finite-`z` Penalty & Positivity Criterion -/

/-- Exact 2nd-order Taylor inequality for the Gaussian bump (no independence required):
    `φ(d) - φ(d - Δ) ≤ φ'(d) * Δ + (M₂⁻ / 2) * Δ²` for all `d, Δ ∈ ℝ` and `γ > 0`. -/
theorem phi_taylor_upper {γ : ℝ} (hγ : 0 < γ) (d Δ : ℝ) :
    phi γ d - phi γ (d - Δ) ≤ phiDeriv γ d * Δ + (M2_minus γ / 2) * Δ ^ 2 := by
  let g : ℝ → ℝ := fun x =>
    phi γ x - phi γ d - phiDeriv γ d * (x - d) + (M2_minus γ / 2) * (x - d) ^ 2
  let g' : ℝ → ℝ := fun x =>
    phiDeriv γ x - phiDeriv γ d + M2_minus γ * (x - d)
  let g'' : ℝ → ℝ := fun x =>
    phiDeriv2 γ x + M2_minus γ
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hphi := hasDerivAt_phi γ x
    have hsub1 : HasDerivAt (fun y : ℝ => phi γ y - phi γ d) (phiDeriv γ x) x :=
      hphi.sub_const (phi γ d)
    have hlin : HasDerivAt (fun y : ℝ => phiDeriv γ d * (y - d)) (phiDeriv γ d) x := by
      simpa using ((hasDerivAt_id x).sub_const d).const_mul (phiDeriv γ d)
    have hquad : HasDerivAt (fun y : ℝ => (M2_minus γ / 2) * (y - d) ^ 2)
        (M2_minus γ * (x - d)) x := by
      have hsq : HasDerivAt (fun y : ℝ => (y - d) ^ 2) (2 * (x - d)) x := by
        have h := ((hasDerivAt_id x).sub_const d).mul ((hasDerivAt_id x).sub_const d)
        convert h using 1
        · funext y; dsimp [Pi.mul_apply, id]; ring
        · dsimp [id]; ring
      convert hsq.const_mul (M2_minus γ / 2) using 1
      ring
    exact (hsub1.sub hlin).add hquad
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (g'' x) x := by
    intro x
    have hp := (hasDerivAt_phiDeriv γ x).sub_const (phiDeriv γ d)
    have hl : HasDerivAt (fun y : ℝ => M2_minus γ * (y - d)) (M2_minus γ) x := by
      simpa using ((hasDerivAt_id x).sub_const d).const_mul (M2_minus γ)
    exact hp.add hl
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt) ?_
    intro x
    rw [(hg'_deriv x).deriv]
    show 0 ≤ phiDeriv2 γ x + M2_minus γ
    linarith [phiDeriv2_ge hγ x]
  have hg'_d : g' d = 0 := by simp [g']
  have hg_d : g d = 0 := by simp [g]
  have hnonneg : 0 ≤ g (d - Δ) := by
    by_cases hΔ : 0 ≤ Δ
    · have hanti : AntitoneOn g (Set.Iic d) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic d)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hg_deriv x).deriv]
        have hx' : x ≤ d := interior_subset hx
        linarith [hg'_mono hx', hg'_d]
      have hmem : d - Δ ∈ Set.Iic d := by
        show d - Δ ≤ d; linarith
      have hdmem : d ∈ Set.Iic d := Set.mem_Iic.mpr le_rfl
      calc
        0 = g d := hg_d.symm
        _ ≤ g (d - Δ) := hanti hmem hdmem hmem
    · push Not at hΔ
      have hmono : MonotoneOn g (Set.Ici d) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici d)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        rw [(hg_deriv x).deriv]
        have hx' : d ≤ x := interior_subset hx
        linarith [hg'_mono hx', hg'_d]
      have hmem : d - Δ ∈ Set.Ici d := by
        show d ≤ d - Δ; linarith
      have hdmem : d ∈ Set.Ici d := Set.mem_Ici.mpr le_rfl
      calc
        0 = g d := hg_d.symm
        _ ≤ g (d - Δ) := hmono hdmem hmem hmem
  dsimp [g] at hnonneg
  nlinarith

/-- Exact MVT quadratic maximization bound:
    `-e / (2T) + z L √e ≤ T L² z² / 2` for all `e ≥ 0`. -/
theorem mvt_penalty_le {T L z e : ℝ} (hT : 0 < T) (he : 0 ≤ e) :
    -e / (2 * T) + z * L * Real.sqrt e ≤ T * L ^ 2 * z ^ 2 / 2 := by
  have hsq_e : Real.sqrt e ^ 2 = e := Real.sq_sqrt he
  have hdiff : 0 ≤ (Real.sqrt e - T * L * z) ^ 2 / (2 * T) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid :
      T * L ^ 2 * z ^ 2 / 2 - (-e / (2 * T) + z * L * Real.sqrt e) =
        (Real.sqrt e - T * L * z) ^ 2 / (2 * T) := by
    field_simp [hT.ne']
    nlinarith [hsq_e]
  linarith

/-- Exact attainment of the MVT penalty at `e = (T L z)²`. -/
theorem mvt_penalty_attained {T L z : ℝ} (hT : 0 < T) (hL : 0 ≤ L) (hz : 0 ≤ z) :
    -(T * L * z) ^ 2 / (2 * T) + z * L * Real.sqrt ((T * L * z) ^ 2) =
      T * L ^ 2 * z ^ 2 / 2 := by
  rw [Real.sqrt_sq (by positivity)]
  field_simp [hT.ne']
  ring

/-- Closed-form 2nd-order Taylor finite-`z` penalty. -/
noncomputable def taylorPenalty (T L_rms z M2 H_norm : ℝ) : ℝ :=
  T * L_rms ^ 2 * z ^ 2 / (2 * (1 - T * z * M2 * H_norm ^ 2))

/-- Exact 2nd-order Taylor quadratic maximization bound (all `e ≥ 0`):
    under `T * z * M2 * H_norm² < 1`,
    `-(1/(2T) - z M2 H_norm² / 2) e + z L_rms √e ≤ taylorPenalty T L_rms z M2 H_norm`. -/
theorem taylor_penalty_le {T L_rms z M2 H_norm e : ℝ}
    (hT : 0 < T) (hstab : T * z * M2 * H_norm ^ 2 < 1) (he : 0 ≤ e) :
    -(1 / (2 * T) - z * M2 * H_norm ^ 2 / 2) * e + z * L_rms * Real.sqrt e ≤
      taylorPenalty T L_rms z M2 H_norm := by
  unfold taylorPenalty
  set c : ℝ := 1 - T * z * M2 * H_norm ^ 2 with hc_def
  have hc : 0 < c := by linarith
  set s : ℝ := Real.sqrt e
  have he_eq : e = s ^ 2 := (Real.sq_sqrt he).symm
  rw [he_eq]
  have hdiff : 0 ≤ (c * s - T * L_rms * z) ^ 2 / (2 * T * c) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hid :
      T * L_rms ^ 2 * z ^ 2 / (2 * c) -
        (-(1 / (2 * T) - z * M2 * H_norm ^ 2 / 2) * s ^ 2 + z * L_rms * s) =
        (c * s - T * L_rms * z) ^ 2 / (2 * T * c) := by
    field_simp [hT.ne', hc.ne']
    rw [hc_def]
    ring
  linarith

/-- Exact attainment of the 2nd-order Taylor penalty at `e = (T L_rms z / (1 - T z M2 H_norm²))²`. -/
theorem taylor_penalty_attained {T L_rms z M2 H_norm : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L_rms) (hz : 0 ≤ z) (hstab : T * z * M2 * H_norm ^ 2 < 1) :
    -(1 / (2 * T) - z * M2 * H_norm ^ 2 / 2) *
        (T * L_rms * z / (1 - T * z * M2 * H_norm ^ 2)) ^ 2 +
      z * L_rms * Real.sqrt ((T * L_rms * z / (1 - T * z * M2 * H_norm ^ 2)) ^ 2) =
      taylorPenalty T L_rms z M2 H_norm := by
  unfold taylorPenalty
  set c : ℝ := 1 - T * z * M2 * H_norm ^ 2 with hc_def
  have hc : 0 < c := by linarith
  have hsq : Real.sqrt ((T * L_rms * z / c) ^ 2) = T * L_rms * z / c :=
    Real.sqrt_sq (by positivity)
  rw [hsq]
  field_simp [hT.ne', hc.ne']
  rw [hc_def]
  ring

/-- Strict positivity criterion for the finite-`z` Taylor net lower bound:
    `z * adv - taylorPenalty > 0` iff `2 * adv * (1 - T z M2 H_norm²) > T L_rms² z`. -/
theorem strict_positivity_criterion {T L_rms z M2 H_norm adv : ℝ}
    (_hT : 0 < T) (hz : 0 < z) (hstab : T * z * M2 * H_norm ^ 2 < 1)
    (hcrit : T * L_rms ^ 2 * z < 2 * adv * (1 - T * z * M2 * H_norm ^ 2)) :
    0 < z * adv - taylorPenalty T L_rms z M2 H_norm := by
  unfold taylorPenalty
  have hc : 0 < 1 - T * z * M2 * H_norm ^ 2 := by linarith
  have hden : 0 < 2 * (1 - T * z * M2 * H_norm ^ 2) := by linarith
  rw [sub_pos, div_lt_iff₀ hden]
  nlinarith

/-- Uniform positive enforcement margin over every deviation energy `e ≥ 0`. -/
theorem uniform_positive_margin {T L_rms z M2 H_norm adv e : ℝ}
    (hT : 0 < T) (hz : 0 < z) (hstab : T * z * M2 * H_norm ^ 2 < 1)
    (hcrit : T * L_rms ^ 2 * z < 2 * adv * (1 - T * z * M2 * H_norm ^ 2))
    (he : 0 ≤ e) :
    0 < z * adv + e / (2 * T) - z * (L_rms * Real.sqrt e + M2 * H_norm ^ 2 * e / 2) := by
  have hpen := taylor_penalty_le (L_rms := L_rms) hT hstab he
  have hpos := strict_positivity_criterion hT hz hstab hcrit
  have hrew :
      z * adv + e / (2 * T) - z * (L_rms * Real.sqrt e + M2 * H_norm ^ 2 * e / 2) =
        z * adv - (-(1 / (2 * T) - z * M2 * H_norm ^ 2 / 2) * e + z * L_rms * Real.sqrt e) := by
    ring
  linarith

/-! ## Section 5: Unrestricted Two-Regime Converse Crossover -/

/-- Critical collateral budget `C_crit = γ* / (1 - M)`. -/
noncomputable def C_crit (γ_star M : ℝ) : ℝ :=
  γ_star / (1 - M)

/-- Drift regime binds for `C ≤ C_crit`: `C - γ* ≤ C * M`. -/
theorem converse_drift_binds {γ_star M C : ℝ} (hM : M < 1) (hC : C ≤ C_crit γ_star M) :
    C - γ_star ≤ C * M := by
  unfold C_crit at hC
  have h1 : 0 < 1 - M := sub_pos.mpr hM
  rw [le_div_iff₀ h1] at hC
  linarith

/-- Mark regime binds for `C ≥ C_crit`: `C * M ≤ C - γ*`. -/
theorem converse_mark_binds {γ_star M C : ℝ} (hM : M < 1) (hC : C_crit γ_star M ≤ C) :
    C * M ≤ C - γ_star := by
  unfold C_crit at hC
  have h1 : 0 < 1 - M := sub_pos.mpr hM
  rw [div_le_iff₀ h1] at hC
  linarith

/-- Exact crossover equality at `C = C_crit`: `C_crit * M = C_crit - γ*`. -/
theorem converse_crossover_eq {γ_star M : ℝ} (hM : M < 1) :
    C_crit γ_star M * M = C_crit γ_star M - γ_star := by
  unfold C_crit
  have h1 : (1 - M : ℝ) ≠ 0 := (sub_pos.mpr hM).ne'
  field_simp [h1]
  ring

/-! ## Section 6: Semantic Witnesses (Concrete Non-Vacuity Checks) -/

/-- Witness 1a: `F_clip` domination & residual bound (positive `B`). -/
theorem witness_F_clip_pos :
    F_alpha 100 (1 / 20) 1 (1 / 50) (1 / 2) (1 / 2) ≤ F_clip 100 (1 / 20) 1 (1 / 2) ∧
    1 - F_clip 100 (1 / 20) 1 (1 / 2) ≤
      (1 - (1 / 2)) * 1 - 100 * ((1 / 20) - (1 / 2) * (1 / 50)) * (1 / 2) := by
  constructor
  · exact F_alpha_le_F_clip (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact residual_charge_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 1b: `F_clip` residual bound (negative `B`). -/
theorem witness_F_clip_neg :
    (-1) - F_clip 100 (1 / 20) (-1) (1 / 2) ≤
      (1 - (1 / 2)) * (-1) - 100 * ((1 / 20) - (1 / 2) * (1 / 50)) * (1 / 2) :=
  residual_charge_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 2: Transfer contraction & peak norm attainment at `a = 3/10, d_w = 2, d_v = 1, l_v = 1`. -/
theorem witness_transfer_and_peak :
    transferSq (3 / 10) 2 1 ≤ 1 ∧
    ‖H_v 1 (3 / 10) 1 2 0‖ = 1 * ((3 / 10) + 1) / (2 * 1) := by
  constructor
  · exact transferSq_le_one (by norm_num) (by norm_num)
  · exact H_v_norm_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 3: Smooth bump derivative sharpness witnesses at `γ = 4`. -/
theorem witness_bump_sharpness :
    phiDeriv 4 (1 / Real.sqrt (2 * 4)) = Real.sqrt (2 * 4 / Real.exp 1) ∧
    phiDeriv2 4 (Real.sqrt (3 / (2 * 4))) = -M2_minus 4 :=
  ⟨phiDeriv_attained (by norm_num), phiDeriv2_attained (by norm_num)⟩

/-- Witness 4: Strict positivity witness mirroring Witness 5 parameters. -/
theorem witness_strict_positivity :
    0 < (7 / 1000 : ℝ) * (19 / 100) - taylorPenalty (15 / 2) (3 / 5) (7 / 1000) 1 (1 / 2) :=
  strict_positivity_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 5: Two-regime crossover witness at `M = 1/4, γ* = 3/1000`. -/
theorem witness_crossover :
    C_crit (3 / 1000) (1 / 4) = 4 / 1000 ∧
    C_crit (3 / 1000) (1 / 4) * (1 / 4) = C_crit (3 / 1000) (1 / 4) - 3 / 1000 :=
  ⟨by unfold C_crit; norm_num, converse_crossover_eq (by norm_num)⟩

/-! ## Section 7: Axiom Audit -/

#print axioms F_clip_nonneg
#print axioms F_clip_le_cap
#print axioms F_clip_le_sum
#print axioms F_alpha_le_F_clip
#print axioms residual_charge_le
#print axioms exact_energy_pointwise_identity
#print axioms exact_energy_dissipation_nonneg
#print axioms transfer_normSq_eq
#print axioms transferSq_le_one
#print axioms transfer_normSq_le_one
#print axioms H_v_pole_cancellation
#print axioms H_v_normSq_eq
#print axioms H_v_norm_le_peak
#print axioms H_v_norm_zero
#print axioms phi_nonneg
#print axioms phi_lt_one
#print axioms phi_le_one
#print axioms hasDerivAt_phi
#print axioms hasDerivAt_phiDeriv
#print axioms mul_exp_one_sub_le_one
#print axioms abs_phiDeriv_le
#print axioms phiDeriv_attained
#print axioms phiDeriv2_ge
#print axioms phiDeriv2_attained
#print axioms phi_taylor_upper
#print axioms mvt_penalty_le
#print axioms mvt_penalty_attained
#print axioms taylor_penalty_le
#print axioms taylor_penalty_attained
#print axioms strict_positivity_criterion
#print axioms uniform_positive_margin
#print axioms converse_drift_binds
#print axioms converse_mark_binds
#print axioms converse_crossover_eq
#print axioms witness_F_clip_pos
#print axioms witness_F_clip_neg
#print axioms witness_transfer_and_peak
#print axioms witness_bump_sharpness
#print axioms witness_strict_positivity
#print axioms witness_crossover

end Wave36TightFiniteZ
