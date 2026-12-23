import Mathlib

set_option autoImplicit false

namespace PublicChargeCore

/-!
# Public Charge Identity Core

Standalone Lean 4 formalization of the algebraic and analytic core of the public-charge identity:
1. OU payoff definitions (`A`, `l`, `b`, `J`, `h`) and the fixed-`T` optimality
   condition `b_w + l_w * b_w^2 / (2 * a) = T`.
2. Coefficient identities:
   - `1 - 2 * h * l_w = b_w / T`
   - `2 * a * h = b_w^2 / (2 * T)`
   - `h * (Sig + σ^2 * l_w^2) - k * T = J(w)`
3. Scalar completion-of-squares identity for the OU payoff integrand, together with
   its zero-strategy (`x = 0`) and deterministic-drift specializations.
4. Positive-part pathwise cap lemma:
   `B = c * (σ^2 * H / 2 - S_nonneg) → max B 0 ≤ c * σ^2 * H / 2`.
5. Expectation bound on `B_H^+` from `E[B_H] = 0` and `E[B_H^2] ≤ ...`, and
   residual charge / regret inequalities under explicitly supplied stochastic
   identities.
6. Exact rational semantic witnesses.
-/

section Definitions

/-- Drift-adjusted signal variance `A(u) = Sig - 2 * a * u`. -/
def A (Sig a u : ℝ) : ℝ :=
  Sig - 2 * a * u

/-- Filter gain `l_u = √(A(u)) / σ`. -/
noncomputable def gain (Sig a σ u : ℝ) : ℝ :=
  Real.sqrt (A Sig a u) / σ

/-- Sloped response coefficient `b_u = σ^2 * l_u / u`. -/
noncomputable def slope (Sig a σ u : ℝ) : ℝ :=
  σ ^ 2 * gain Sig a σ u / u

/-- Fixed-`T` steady-state payoff `J(u) = σ * √(A(u)) - σ^2 * A(u) / (2 * T * u) - k * T`. -/
noncomputable def J (Sig a σ k T u : ℝ) : ℝ :=
  σ * Real.sqrt (A Sig a u) - σ ^ 2 * A Sig a u / (2 * T * u) - k * T

/-- Quadratic test weight `h = b_w^2 / (4 * a * T)`. -/
noncomputable def hWeight (bw a T : ℝ) : ℝ :=
  bw ^ 2 / (4 * a * T)

/-- Positive part `x^+ = max x 0`. -/
def posPart (x : ℝ) : ℝ :=
  max x 0

end Definitions

section BasicLemmas

lemma A_eq_sigma_sq_gain_sq {Sig a σ u : ℝ} (hσ : σ ≠ 0) (hA : 0 ≤ A Sig a u) :
    A Sig a u = σ ^ 2 * (gain Sig a σ u) ^ 2 := by
  unfold gain
  have hsq : Real.sqrt (A Sig a u) ^ 2 = A Sig a u := Real.sq_sqrt hA
  field_simp [hσ]
  exact hsq.symm

lemma sigma_sq_gain_eq {Sig a σ u : ℝ} (hσ : σ ≠ 0) :
    σ ^ 2 * gain Sig a σ u = σ * Real.sqrt (A Sig a u) := by
  unfold gain
  field_simp [hσ]

lemma hWeight_nonneg {bw a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    0 ≤ hWeight bw a T := by
  unfold hWeight
  positivity

end BasicLemmas

section CoefficientIdentities

/-- First coefficient identity: `1 - 2 * h * l_w = b_w / T`. -/
theorem coeff_linear_eq {bw lw a T : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0)
    (hopt : bw + lw * bw ^ 2 / (2 * a) = T) :
    1 - 2 * hWeight bw a T * lw = bw / T := by
  unfold hWeight
  have hopt' : 2 * a * bw + lw * bw ^ 2 = 2 * a * T := by
    have h2a : (2 * a : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ha
    field_simp [h2a] at hopt
    linarith
  have h4aT : (4 * a * T : ℝ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hT
  field_simp [h4aT, hT]
  linarith

/-- Second coefficient identity: `2 * a * h = b_w^2 / (2 * T)`. -/
theorem coeff_quad_eq {bw a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    2 * a * hWeight bw a T = bw ^ 2 / (2 * T) := by
  unfold hWeight
  field_simp [ha, hT]
  ring

/-- Third coefficient identity:
`h * (Sig + σ^2 * l_w^2) - k * T = J(w)` under the fixed-`T` optimality condition. -/
theorem coeff_const_eq_J {Sig a σ k T w : ℝ}
    (ha : a ≠ 0) (hσ : σ ≠ 0) (hT : T ≠ 0) (hw : w ≠ 0)
    (hA : 0 ≤ A Sig a w)
    (hopt : slope Sig a σ w + gain Sig a σ w * (slope Sig a σ w) ^ 2 / (2 * a) = T) :
    hWeight (slope Sig a σ w) a T * (Sig + σ ^ 2 * (gain Sig a σ w) ^ 2) - k * T =
      J Sig a σ k T w := by
  set lw := gain Sig a σ w
  set bw := slope Sig a σ w
  have hAeq : A Sig a w = σ ^ 2 * lw ^ 2 := A_eq_sigma_sq_gain_sq hσ hA
  have hSig : Sig + σ ^ 2 * lw ^ 2 = 2 * σ ^ 2 * lw ^ 2 + 2 * a * w := by
    have hAdef : A Sig a w = Sig - 2 * a * w := rfl
    linarith
  have hbw_w : bw * w = σ ^ 2 * lw := by
    show slope Sig a σ w * w = σ ^ 2 * lw
    unfold slope
    field_simp [hw]
    rfl
  have hopt' : 2 * a * bw + lw * bw ^ 2 = 2 * a * T := by
    have h2a : (2 * a : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ha
    field_simp [h2a] at hopt
    linarith
  have hterm : hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) =
      σ ^ 2 * lw - σ ^ 2 * lw * bw / (2 * T) := by
    unfold hWeight
    rw [hSig]
    have h4aT : (4 * a * T : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hT
    have h2T : (2 * T : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hT
    field_simp [h4aT, h2T]
    have h1 : bw ^ 2 * 2 ^ 2 * (σ ^ 2 * lw ^ 2 + a * w) =
        4 * σ ^ 2 * lw * (lw * bw ^ 2) + 4 * a * bw * (bw * w) := by ring
    rw [h1, hbw_w]
    rw [show lw * bw ^ 2 = 2 * a * T - 2 * a * bw by linarith]
    ring
  have hJ : J Sig a σ k T w = σ ^ 2 * lw - σ ^ 2 * lw * bw / (2 * T) - k * T := by
    unfold J
    rw [← sigma_sq_gain_eq hσ]
    have hnum : σ ^ 2 * A Sig a w / (2 * T * w) = σ ^ 2 * lw * bw / (2 * T) := by
      rw [hAeq]
      show σ ^ 2 * (σ ^ 2 * lw ^ 2) / (2 * T * w) = σ ^ 2 * lw * (σ ^ 2 * lw / w) / (2 * T)
      field_simp [hT, hw]
    rw [hnum]
  rw [hterm, hJ]

/-- Equivalent form of the third identity using explicit `bw`, `lw`. -/
theorem coeff_const_eq_direct {Sig a σ k T w bw lw : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0) (hw : w ≠ 0)
    (hlw : lw = gain Sig a σ w) (hbw : bw = slope Sig a σ w)
    (hσ : σ ≠ 0) (hA : 0 ≤ A Sig a w)
    (hopt : bw + lw * bw ^ 2 / (2 * a) = T) :
    hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) - k * T = J Sig a σ k T w := by
  subst hlw
  subst hbw
  exact coeff_const_eq_J ha hσ hT hw hA hopt

end CoefficientIdentities

section CompletionOfSquares

/-- Scalar completion-of-squares identity for the OU payoff integrand.
Under the three coefficient identities `1 - 2 h l_w = b_w / T` and `2 a h = b_w^2 / (2 T)`,
every `(x, y)` satisfies the exact algebraic decomposition. -/
theorem ou_scalar_square_identity {Sig a σ k T bw lw x y : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0)
    (hopt : bw + lw * bw ^ 2 / (2 * a) = T) :
    x * y - x ^ 2 / (2 * T) - k * T =
      (hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) - k * T)
        - hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2 - 2 * a * y ^ 2 - 2 * lw * x * y)
        - (x - bw * y) ^ 2 / (2 * T) := by
  have h1 : 1 - 2 * hWeight bw a T * lw = bw / T := coeff_linear_eq ha hT hopt
  have h2 : 2 * a * hWeight bw a T = bw ^ 2 / (2 * T) := coeff_quad_eq ha hT
  have h2T : (2 * T : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hT
  field_simp [h2T]
  have h1' : 2 * T * (1 - 2 * hWeight bw a T * lw) = 2 * bw := by
    rw [h1]; field_simp [hT]
  have h2' : 2 * T * (2 * a * hWeight bw a T) = bw ^ 2 := by
    rw [h2]; field_simp [hT]
  have hgoal :
      x * (y * 2 * T - x) - 2 * T ^ 2 * k -
        (2 * T *
            (hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) - T * k -
              hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2 - y ^ 2 * 2 * a - x * y * 2 * lw)) -
          (x - y * bw) ^ 2) =
      x * y * (2 * T * (1 - 2 * hWeight bw a T * lw) - 2 * bw) -
        y ^ 2 * (2 * T * (2 * a * hWeight bw a T) - bw ^ 2) := by ring
  rw [h1', h2'] at hgoal
  linarith

/-- Full scalar completion-of-squares identity with `J(w)` on the RHS. -/
theorem ou_scalar_square_identity_J {Sig a σ k T w x y : ℝ}
    (ha : a ≠ 0) (hσ : σ ≠ 0) (hT : T ≠ 0) (hw : w ≠ 0)
    (hA : 0 ≤ A Sig a w)
    (hopt : slope Sig a σ w + gain Sig a σ w * (slope Sig a σ w) ^ 2 / (2 * a) = T) :
    x * y - x ^ 2 / (2 * T) - k * T =
      J Sig a σ k T w
        - hWeight (slope Sig a σ w) a T *
            (Sig + σ ^ 2 * (gain Sig a σ w) ^ 2 - 2 * a * y ^ 2 -
              2 * gain Sig a σ w * x * y)
        - (x - slope Sig a σ w * y) ^ 2 / (2 * T) := by
  rw [← coeff_const_eq_J ha hσ hT hw hA hopt]
  exact ou_scalar_square_identity ha hT hopt

/-- Zero-strategy check (`x = 0`): the completion-of-squares identity reduces cleanly. -/
theorem ou_scalar_square_zero_strategy {Sig a σ k T bw lw y : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0)
    (hopt : bw + lw * bw ^ 2 / (2 * a) = T) :
    -k * T =
      (hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) - k * T)
        - hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2 - 2 * a * y ^ 2)
        - (bw * y) ^ 2 / (2 * T) := by
  have h := ou_scalar_square_identity (Sig := Sig) (σ := σ) (k := k) (x := 0) (y := y) ha hT hopt
  simpa using h

/-- Deterministic-drift check: adding a posted-price wedge `(m - p) * x` preserves
the exact square decomposition for every deterministic drift `d` and noise realization. -/
theorem ou_scalar_square_with_price_wedge {Sig a σ k T bw lw x y m p : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0)
    (hopt : bw + lw * bw ^ 2 / (2 * a) = T) :
    x * (y + m - p) - x ^ 2 / (2 * T) - k * T =
      (hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2) - k * T)
        - hWeight bw a T * (Sig + σ ^ 2 * lw ^ 2 - 2 * a * y ^ 2 - 2 * lw * x * y)
        - (x - bw * y) ^ 2 / (2 * T)
        + (m - p) * x := by
  have h := ou_scalar_square_identity (Sig := Sig) (σ := σ) (k := k) (x := x) (y := y) ha hT hopt
  linarith

end CompletionOfSquares

section PositivePartCap

/-- Positive-part pathwise cap lemma:
if `B = c * (σ^2 * H / 2 - S_nonneg)` with `c ≥ 0` and `S_nonneg ≥ 0`,
then `max B 0 ≤ c * σ^2 * H / 2`. -/
theorem posPart_cap_of_nonneg {B c σ H S_nonneg : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hS : 0 ≤ S_nonneg)
    (hB : B = c * (σ ^ 2 * H / 2 - S_nonneg)) :
    posPart B ≤ c * σ ^ 2 * H / 2 := by
  unfold posPart
  apply max_le
  · rw [hB]
    have hprod : 0 ≤ c * S_nonneg := mul_nonneg hc hS
    nlinarith
  · positivity

/-- Pathwise cap specialized to `B_H = (l_v - l_w) * (σ^2 * H / 2 - U_H^2 / 2 - a * int_U_sq)`. -/
theorem public_charge_pathwise_cap {lv lw σ H a U_H int_U_sq : ℝ}
    (hl : lw ≤ lv) (ha : 0 ≤ a) (hH : 0 ≤ H) (hI : 0 ≤ int_U_sq) :
    posPart ((lv - lw) * (σ ^ 2 * H / 2 - U_H ^ 2 / 2 - a * int_U_sq)) ≤
      (lv - lw) * σ ^ 2 * H / 2 := by
  have hB : (lv - lw) * (σ ^ 2 * H / 2 - U_H ^ 2 / 2 - a * int_U_sq) =
      (lv - lw) * (σ ^ 2 * H / 2 - (U_H ^ 2 / 2 + a * int_U_sq)) := by ring
  exact posPart_cap_of_nonneg (sub_nonneg.mpr hl) hH (by positivity) hB

/-- Under `E[B] = 0` and `E[B^2] ≤ V`, if `posPart` satisfies the exact identity
`E_pos = (E_abs + E_B) / 2` and Cauchy-Schwarz `E_abs^2 ≤ E_sq`, then
`E_pos ≤ √V / 2`. -/
theorem expected_posPart_le_half_sqrt {E_pos E_abs E_B E_sq V : ℝ}
    (hzero : E_B = 0)
    (hpos_eq : E_pos = (E_abs + E_B) / 2)
    (habs_nn : 0 ≤ E_abs)
    (hcs : E_abs ^ 2 ≤ E_sq)
    (hV : E_sq ≤ V) :
    E_pos ≤ Real.sqrt V / 2 := by
  have hle : E_abs ≤ Real.sqrt V := by
    rw [← Real.sqrt_sq habs_nn]
    exact Real.sqrt_le_sqrt (le_trans hcs hV)
  rw [hpos_eq, hzero]
  linarith

/-- Specialized expectation bound for the public-charge bound:
`E[B_H^+] ≤ (l_v - l_w) * σ^2 * √(H / (2 * a))`. -/
theorem expected_charge_obedient_bound {E_pos E_abs E_B E_sq lv lw σ H a : ℝ}
    (hl : lw ≤ lv) (_ha : 0 < a) (_hH : 0 ≤ H)
    (hzero : E_B = 0)
    (hpos_eq : E_pos = (E_abs + E_B) / 2)
    (habs_nn : 0 ≤ E_abs)
    (hcs : E_abs ^ 2 ≤ E_sq)
    (hvar : E_sq ≤ ((lv - lw) * σ ^ 2) ^ 2 * (H / (2 * a))) :
    E_pos ≤ (lv - lw) * σ ^ 2 * Real.sqrt (H / (2 * a)) := by
  have hhalf := expected_posPart_le_half_sqrt hzero hpos_eq habs_nn hcs hvar
  have hcoeff_nn : 0 ≤ (lv - lw) * σ ^ 2 := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg σ)
  have hsqrt : Real.sqrt (((lv - lw) * σ ^ 2) ^ 2 * (H / (2 * a))) =
      (lv - lw) * σ ^ 2 * Real.sqrt (H / (2 * a)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nn]
  rw [hsqrt] at hhalf
  have hnn : 0 ≤ (lv - lw) * σ ^ 2 * Real.sqrt (H / (2 * a)) :=
    mul_nonneg hcoeff_nn (Real.sqrt_nonneg _)
  linarith

end PositivePartCap

section ResidualChargeInequality

/-- Pointwise/expected residual charge inequality under explicitly supplied stochastic
identities (conclusion). -/
theorem residual_charge_inequality
    {Pi_x Pi_0 H J_w J_v h Ey0_sq EyH_sq T E_quad E_B E_F_dev E_F_0 E_slack : ℝ}
    (hh : 0 ≤ h) (hT : 0 < T) (hEyH : 0 ≤ EyH_sq) (hEquad : 0 ≤ E_quad)
    (hPi_x : Pi_x = H * J_w + h * (Ey0_sq - EyH_sq) - E_quad / (2 * T) + E_B)
    (hcharge_dom : E_B ≤ E_F_dev)
    (hPi_0 : H * J_v - E_slack ≤ Pi_0) :
    Pi_x - Pi_0 - E_F_dev + E_F_0 ≤
      H * (J_w - J_v) + h * Ey0_sq + E_slack + E_F_0 := by
  have hquad_nn : 0 ≤ E_quad / (2 * T) := div_nonneg hEquad (by positivity)
  have hEyH_term : 0 ≤ h * EyH_sq := mul_nonneg hh hEyH
  linarith

/-- Per-time rate form of the residual charge inequality for `H > 0`. -/
theorem residual_charge_rate_bound
    {Pi_x Pi_0 H J_w J_v h Ey0_sq T E_quad EyH_sq E_B E_F_dev E_F_0 E_slack C_0 : ℝ}
    (hH : 0 < H) (hh : 0 ≤ h) (hT : 0 < T) (hEyH : 0 ≤ EyH_sq) (hEquad : 0 ≤ E_quad)
    (hPi_x : Pi_x = H * J_w + h * (Ey0_sq - EyH_sq) - E_quad / (2 * T) + E_B)
    (hcharge_dom : E_B ≤ E_F_dev)
    (hPi_0 : H * J_v - E_slack ≤ Pi_0)
    (hF0_bound : E_F_0 ≤ C_0 * Real.sqrt H) :
    (Pi_x - Pi_0 - E_F_dev + E_F_0) / H ≤
      (J_w - J_v) + (h * Ey0_sq + E_slack) / H + C_0 / Real.sqrt H := by
  have htot := residual_charge_inequality (E_F_0 := E_F_0) hh hT hEyH hEquad hPi_x hcharge_dom hPi_0
  have htot' : Pi_x - Pi_0 - E_F_dev + E_F_0 ≤
      H * (J_w - J_v) + (h * Ey0_sq + E_slack) + C_0 * Real.sqrt H := by linarith
  have hdiv : (Pi_x - Pi_0 - E_F_dev + E_F_0) / H ≤
      (H * (J_w - J_v) + (h * Ey0_sq + E_slack) + C_0 * Real.sqrt H) / H :=
    div_le_div_of_nonneg_right htot' (le_of_lt hH)
  have hrhs : (H * (J_w - J_v) + (h * Ey0_sq + E_slack) + C_0 * Real.sqrt H) / H =
      (J_w - J_v) + (h * Ey0_sq + E_slack) / H + C_0 / Real.sqrt H := by
    have hs : Real.sqrt H ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hH)
    have hsq : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt (le_of_lt hH)
    have hCterm : C_0 * Real.sqrt H / H = C_0 / Real.sqrt H := by
      rw [div_eq_div_iff (ne_of_gt hH) hs]
      rw [mul_assoc, hsq]
    calc (H * (J_w - J_v) + (h * Ey0_sq + E_slack) + C_0 * Real.sqrt H) / H
        = H * (J_w - J_v) / H + (h * Ey0_sq + E_slack) / H + C_0 * Real.sqrt H / H := by ring
      _ = (J_w - J_v) + (h * Ey0_sq + E_slack) / H + C_0 / Real.sqrt H := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt hH), hCterm]
  linarith

end ResidualChargeInequality

section SemanticWitnesses

/-- Concrete rational witness for the three coefficient identities:
`a = 1/2, σ = 1, w = 1/2, Sig = 3/2 → A = 1, l_w = 1, b_w = 2, T = 6, h = 1/3, k = 1/12`.
Then `b_w + l_w * b_w^2 / (2 * a) = 2 + 4 = 6 = T`, and `J(w) = 1 - 1/6 - 1/2 = 1/3`. -/
theorem witness_coeff_identities :
    1 - 2 * hWeight 2 (1 / 2) 6 * 1 = (2 : ℝ) / 6 ∧
    2 * (1 / 2 : ℝ) * hWeight 2 (1 / 2) 6 = (2 : ℝ) ^ 2 / (2 * 6) ∧
    hWeight 2 (1 / 2) 6 * ((3 / 2 : ℝ) + 1 ^ 2 * 1 ^ 2) - (1 / 12 : ℝ) * 6 =
      J (3 / 2) (1 / 2) 1 (1 / 12) 6 (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact coeff_linear_eq (by norm_num) (by norm_num) (by norm_num)
  · exact coeff_quad_eq (by norm_num) (by norm_num)
  · have hA : A (3 / 2) (1 / 2) (1 / 2) = 1 := by unfold A; norm_num
    have hgain : gain (3 / 2) (1 / 2) 1 (1 / 2) = 1 := by
      unfold gain; rw [hA]; norm_num
    have hslope : slope (3 / 2) (1 / 2) 1 (1 / 2) = 2 := by
      unfold slope; rw [hgain]; norm_num
    exact coeff_const_eq_direct (by norm_num) (by norm_num) (by norm_num)
      hgain.symm hslope.symm (by norm_num) (by rw [hA]; norm_num) (by norm_num)

/-- Concrete positive-part cap witness: `lv - lw = 1/4, σ = 1, H = 10, a = 1/2, U_H = 1, int_U_sq = 2`. -/
theorem witness_posPart_cap :
    posPart ((1 / 4 : ℝ) * (1 ^ 2 * 10 / 2 - 1 ^ 2 / 2 - (1 / 2) * 2)) ≤ (5 : ℝ) / 4 := by
  have h := public_charge_pathwise_cap (lv := 5 / 4) (lw := 1) (σ := 1) (H := 10)
    (a := 1 / 2) (U_H := 1) (int_U_sq := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end SemanticWitnesses

end PublicChargeCore
