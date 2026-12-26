import KV.Dictionary2
import KV.Rates

/-!
# The printed limits, and the limits of `F'(w) w` and `F''(w) w²`

From `IsX X` and `IsW X w`: `isSolution`, `limits` and `derivLimits` for `q = qOf w`, `F = FOf X w`.
-/

open Set Filter Topology Asymptotics

set_option linter.unusedSectionVars false

noncomputable section

namespace KV

namespace Params
variable {p : Params} {X w : ℝ → ℝ}

/-! ### The function `G` of the print -/

lemma z_pos (p : Params) : 0 < p.z := by
  have := p.α_pos; have := p.S_pos; have := sub_pos.mpr p.r_lt_ρ
  unfold z; positivity

lemma G_anti (p : Params) {x y : ℝ} (hx : 0 < x) (h : x < y) : p.G y < p.G x := by
  have hr := p.r_pos; have hd := sub_pos.mpr p.r_lt_ρ; have hz := p.z_pos
  have hy := hx.trans h
  have h1 : p.r * x / (p.ρ - p.r) + 1 < p.r * y / (p.ρ - p.r) + 1 := by gcongr
  have h2 : x / p.z < y / p.z := by gcongr
  have h3 : x / p.z * (p.r * x / (p.ρ - p.r) + 1) < y / p.z * (p.r * y / (p.ρ - p.r) + 1) :=
    mul_lt_mul'' h2 h1 (by positivity) (by positivity)
  unfold G; linarith

/-- `G` has a positive root. -/
lemma exists_rootG (p : Params) : ∃ K, 0 < K ∧ p.G K = 0 := by
  have hr := p.r_pos; have hd := sub_pos.mpr p.r_lt_ρ; have hz := p.z_pos
  have hc : ContinuousOn p.G (Icc 0 1) := by unfold G; fun_prop
  have h1 : p.G 1 ≤ 0 := by
    have : 0 < 1 / p.z * (p.r * 1 / (p.ρ - p.r) + 1) := by positivity
    unfold G; linarith
  have h0 : p.G 0 = 1 := by unfold G; simp
  obtain ⟨K, hK, hK0⟩ := intermediate_value_Icc' zero_le_one hc ⟨h1, by rw [h0]; norm_num⟩
  refine ⟨K, lt_of_le_of_ne hK.1 ?_, hK0⟩
  rintro rfl
  rw [h0] at hK0; norm_num at hK0

lemma Q0_eq (p : Params) : p.Q0 = -(p.z * (p.ρ - p.r) / p.γ ^ 2) * p.G p.γ := by
  have h1 := p.γ_pos.ne'; have h2 := (sub_pos.mpr p.r_lt_ρ).ne'; have h3 := p.z_pos.ne'
  have h4 : p.α ^ 2 * p.S / 2 = p.z * (p.ρ - p.r) := by unfold z; field_simp
  unfold Q0 G
  rw [h4]; field_simp; ring

lemma Q0_pos (p : Params) {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (h : K < p.γ) : 0 < p.Q0 := by
  have := p.G_anti hK h
  rw [hG] at this
  have h1 := p.z_pos; have h2 := sub_pos.mpr p.r_lt_ρ; have h3 := p.γ_pos
  rw [p.Q0_eq, neg_mul]
  have : 0 < p.z * (p.ρ - p.r) / p.γ ^ 2 := by positivity
  nlinarith

section
variable (hw : p.IsW X w)
include hw

/-- `R` has a positive limit at `+∞`. -/
lemma R_top : ∃ a, 0 < a ∧ Tendsto (Rfun w) atTop (𝓝 a) := by
  obtain ⟨K, hK, hG⟩ := p.exists_rootG
  rcases lt_or_ge p.γ K with h | h
  · exact ⟨K, hK, hw.R_top_small K hK hG h⟩
  · exact ⟨p.γ, p.γ_pos, hw.R_top_ge K hK hG h⟩

/-- `Q = 1/T` has a limit at `+∞`. -/
lemma Tinv_top : ∃ a, Tendsto (fun y => (p.Tfun w y)⁻¹) atTop (𝓝 a) := by
  obtain ⟨K, hK, hG⟩ := p.exists_rootG
  rcases le_or_gt p.γ K with h | h
  · exact ⟨0, (hw.T_top_le K hK hG h).inv_tendsto_atTop⟩
  · exact ⟨_, (hw.T_top_large K hK hG h).inv₀ (one_div_pos.mpr (p.Q0_pos hK hG h)).ne'⟩

lemma A_zero : ∃ a, 0 < a ∧ Tendsto (fun v => p.A (p.qOf w) v * v) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a, ha, h⟩ := R_top hw
  exact ⟨a, ha, tendsto_zero hw (h.congr fun y => by
    rw [A_eq hw (hw.w_pos y), inv_w hw]; unfold Rfun; ring)⟩

lemma A_mul' (y : ℝ) : p.A (p.qOf w) (w y) * w y = Rfun w y := by
  rw [A_eq hw (hw.w_pos y), inv_w hw]; unfold Rfun; ring

lemma qT (y : ℝ) : p.qOf w (w y) = p.Tfun w y ^ p.γ := by
  unfold qOf Tfun
  rw [inv_w hw, Real.mul_rpow (Real.exp_pos _).le (hw.w_pos y).le, ← Real.exp_mul,
    div_mul_cancel₀ _ p.γ_pos.ne']

lemma q_top' : Tendsto (p.qOf w) atTop (𝓝 ((1 / p.QInf) ^ p.γ)) := by
  refine tendsto_top hw ?_
  simp only [qT hw]
  exact hw.T_bot.rpow_const (Or.inr p.γ_pos.le)

variable (hX : p.IsX X)
include hX

omit hw hX in
lemma bInf_eq (p : Params) :
    -p.α * p.bInf = Real.log p.r + (p.α * p.m + p.ρbar - p.r) / p.r := by
  have h1 := p.r_pos.ne'; have h2 := p.α_pos.ne'
  unfold bInf c0; field_simp; ring

omit hw hX in
lemma ZInf_eq (p : Params) : p.α * p.ZInf = p.z * (p.ρ - p.r) / p.r := by
  have h1 := p.r_pos.ne'; have h2 := (sub_pos.mpr p.r_lt_ρ).ne'
  unfold ZInf z; field_simp

omit hw hX in
lemma exp_split (p : Params) (w : ℝ → ℝ) (y : ℝ) :
    w y = Real.exp (-y / p.γ) * p.Tfun w y := by
  unfold Tfun
  rw [← mul_assoc, ← Real.exp_add, show -y / p.γ + y / p.γ = 0 by ring, Real.exp_zero, one_mul]

lemma F_form (y : ℝ) : p.FOf X w (w y) = -p.α * p.bInf - p.α * (X y - p.X0 y)
    + p.α * (w y - Real.exp (-y / p.γ) / p.QInf) := by
  have := p.α_pos.ne'
  unfold FOf X0; rw [inv_w hw]; field_simp; ring

lemma F_zero' : Tendsto (p.FOf X w) (𝓝[>] 0)
    (𝓝 (Real.log p.r + (p.α * p.m + p.ρbar - p.r - p.z * (p.ρ - p.r)) / p.r)) := by
  refine tendsto_zero hw ?_
  simp only [F_form hw hX]
  have h1 := (hX.Z_top.const_mul p.α).const_sub (-p.α * p.bInf)
  have h2 := (hw.w_top.sub ((ZSol.tendsto_exp_top p).div_const p.QInf)).const_mul p.α
  have h3 := h1.add h2
  refine h3.trans (le_of_eq ?_)
  congr 1
  rw [bInf_eq, ZInf_eq]; ring

/-- `e^{-y/γ} f → 0` for `f = O(e^{m y})`, `m > 1/γ`. -/
lemma exp_mul_small {f : ℝ → ℝ} {m : ℝ} (hm : 1 / p.γ < m)
    (hf : f =O[atBot] fun y => Real.exp (m * y)) :
    Tendsto (fun y => Real.exp (-y / p.γ) * f y) atBot (𝓝 0) := by
  have h1 := (isBigO_refl (fun y => Real.exp (-y / p.γ)) atBot).mul hf
  refine h1.trans_tendsto ?_
  have h2 : Tendsto (fun y => Real.exp ((m - 1 / p.γ) * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))
  refine h2.congr fun y => ?_
  rw [← Real.exp_add]; congr 1; ring

lemma F_top' : Tendsto (p.FOf X w) atTop
    (𝓝 (Real.log p.r + (p.α * p.m + p.ρbar - p.r) / p.r)) := by
  refine tendsto_top hw ?_
  simp only [F_form hw hX]
  obtain ⟨m, hm, h0, -, -⟩ := T_rates hw hX
  have h1 := (hX.Z_bot.const_mul p.α).const_sub (-p.α * p.bInf)
  have h2 := (exp_mul_small hw hX hm h0).const_mul p.α
  have h3 := h1.add h2
  have e : -p.α * p.bInf - p.α * 0 + p.α * 0
      = Real.log p.r + (p.α * p.m + p.ρbar - p.r) / p.r := by rw [← bInf_eq]; ring
  rw [e] at h3
  refine h3.congr fun y => ?_
  conv_rhs => rw [exp_split p w y]
  ring

/-- `(q, F)` is a solution in the sense of the print. -/
theorem isSolution : p.IsSolution (p.qOf w) (p.FOf X w) where
  q_pos := fun _ hv => p.qOf_pos (inv w) hv
  q_smooth := qOf_smooth hw hX
  F_smooth := FOf_smooth hw hX
  den_ne := fun _ hv => (den_pos hw hX hv).ne'
  eq26 := fun _ hv => eq26 hw hX hv
  eq27 := fun _ hv => eq27 hw hX hv
  A_zero := A_zero hw
  q_top := ⟨_, Real.rpow_pos_of_pos (one_div_pos.mpr p.QInf_pos) _, q_top' hw⟩
  F_zero := ⟨_, F_zero' hw hX⟩
  F_top := ⟨_, F_top' hw hX⟩

/-- The printed limits. -/
theorem limits : p.Limits (p.qOf w) (p.FOf X w) where
  A_top := tendsto_top hw (hw.R_bot.congr fun y => (A_mul' hw y).symm)
  q_top := q_top' hw
  small := fun K hK hG h => by
    refine ⟨tendsto_zero hw ((hw.R_top_small K hK hG h).congr fun y => (A_mul' hw y).symm),
      tendsto_zero hw ?_⟩
    simp only [qT hw]
    exact (tendsto_rpow_atTop p.γ_pos).comp (hw.T_top_le K hK hG h.le)
  large := fun K hK hG h => by
    have h1 := one_div_pos.mpr (p.Q0_pos hK hG h)
    refine ⟨tendsto_zero hw ((hw.R_top_ge K hK hG h.le).congr fun y => (A_mul' hw y).symm),
      (1 / p.Q0) ^ p.γ, Real.rpow_pos_of_pos h1 _, tendsto_zero hw ?_⟩
    simp only [qT hw]
    exact (hw.T_top_large K hK hG h).rpow_const (Or.inr p.γ_pos.le)
  F_zero := F_zero' hw hX
  F_top := F_top' hw hX

/-! ### The limits of `F'(w) w` and `F''(w) w²` -/

lemma dF_form (y : ℝ) : deriv (p.FOf X w) (w y) * w y
    = Rfun w y * (1 - p.α * -deriv X y) + p.α * w y := by
  have h := (hw.w'_neg y).ne
  rw [dF_eq hw hX (hw.w_pos y), inv_w hw]
  unfold Rfun; field_simp; ring

lemma F'_zero : Tendsto (fun v => deriv (p.FOf X w) v * v) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero hw (g := fun v => deriv (p.FOf X w) v * v) ?_
  simp only [dF_form hw hX]
  obtain ⟨a, -, ha⟩ := R_top hw
  have h := (ha.mul ((hX.X'_top.const_mul p.α).const_sub 1)).add (hw.w_top.const_mul p.α)
  have e : a * (1 - p.α * (1 / p.α)) + p.α * 0 = 0 := by
    rw [mul_one_div_cancel p.α_pos.ne']; ring
  rwa [e] at h

lemma T_pos (y : ℝ) : 0 < p.Tfun w y := mul_pos (Real.exp_pos _) (hw.w_pos y)

lemma w1_form (y : ℝ) : deriv w y = Real.exp (-y / p.γ) * (p.T1 w y - p.Tfun w y / p.γ) := by
  have he : Real.exp (-y / p.γ) * Real.exp (y / p.γ) = 1 := by
    rw [← Real.exp_add, show -y / p.γ + y / p.γ = 0 by ring, Real.exp_zero]
  unfold T1 Tfun
  linear_combination -(deriv w y) * he

lemma w2_form (y : ℝ) : deriv (deriv w) y + deriv w y / p.γ
    = Real.exp (-y / p.γ) * (p.T2 w y - p.T1 w y / p.γ) := by
  have he : Real.exp (-y / p.γ) * Real.exp (y / p.γ) = 1 := by
    rw [← Real.exp_add, show -y / p.γ + y / p.γ = 0 by ring, Real.exp_zero]
  unfold T1 T2
  linear_combination -(deriv (deriv w) y + deriv w y / p.γ) * he

lemma F'_top : Tendsto (fun v => deriv (p.FOf X w) v * v) atTop (𝓝 0) := by
  refine tendsto_top hw (g := fun v => deriv (p.FOf X w) v * v) ?_
  simp only [dF_form hw hX]
  obtain ⟨m, hm, h0, h1, -⟩ := T_rates hw hX
  have t0 := exp_mul_small hw hX hm h0
  have t1 := exp_mul_small hw hX hm h1
  have h := ((hw.R_bot.mul (t0.sub (t1.const_mul (p.γ)))).const_mul (p.α / p.γ)).add
    ((hw.R_bot.mul (Z1_bot hX)).const_mul p.α)
  have e : p.α / p.γ * (p.γ * (0 - p.γ * 0)) + p.α * (p.γ * 0) = 0 := by ring
  rw [e] at h
  -- the coefficient of the first term is `1/Q_∞`-free: use `R (T/γ - T') = T`
  refine h.congr fun y => ?_
  have hg := p.γ_pos.ne'; have hQ := p.QInf_pos.ne'; have ha := p.α_pos.ne'
  have hn := (hw.w'_neg y).ne
  have hR : Rfun w y * (p.Tfun w y / p.γ - p.T1 w y) = p.Tfun w y := by
    unfold Rfun
    rw [w1_form hw hX y]
    have h2 : p.T1 w y - p.Tfun w y / p.γ ≠ 0 := by
      intro h0
      apply hn; rw [w1_form hw hX y, h0, mul_zero]
    have h3 := (Real.exp_pos (-y / p.γ)).ne'
    rw [exp_split p w y]
    have h5 : p.Tfun w y / p.γ - p.T1 w y = -(p.T1 w y - p.Tfun w y / p.γ) := by ring
    rw [h5]
    generalize p.T1 w y - p.Tfun w y / p.γ = D at h2 ⊢
    field_simp
  unfold Z1
  have hP0 : p.P0 y = Real.exp (-y / p.γ) / (p.γ * p.QInf) + 1 / p.α := rfl
  have hw0 := exp_split p w y
  rw [hP0]
  linear_combination (p.α * Real.exp (-y / p.γ)) * hR - p.α * hw0
    + Rfun w y * (mul_one_div_cancel ha)
    - p.α * Rfun w y * Real.exp (-y / p.γ) * p.T1 w y * (mul_inv_cancel₀ hg)

lemma F''_zero : Tendsto (fun v => deriv (deriv (p.FOf X w)) v * v ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hz := p.z_pos.ne'; have hd := (sub_pos.mpr p.r_lt_ρ).ne'
  obtain ⟨a, -, ha⟩ := A_zero hw
  obtain ⟨b, hb⟩ := Tinv_top hw
  have hid : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hF := F_zero' hw hX
  have hF' := F'_zero hw hX
  have hQ : Tendsto (fun v => (p.qOf w v) ^ (-1 / p.γ)) (𝓝[>] 0) (𝓝 b) := by
    refine tendsto_zero hw (g := fun v => (p.qOf w v) ^ (-1 / p.γ)) (hb.congr fun y => ?_)
    rw [q_rpow hw (hw.w_pos y), inv_w hw]
    unfold Tfun
    rw [mul_inv, ← Real.exp_neg, neg_div]; rfl
  have h1 := ((((hid.const_mul p.α).add ha).sub hF').pow 2).div_const p.z
  have h2 := ((((((hF.const_mul p.r).sub_const (p.r * Real.log p.r)).sub_const
    (p.α * p.m)).add_const p.ρ).sub_const p.ρbar).div_const (p.ρ - p.r)).sub_const 1
  have h3 := ((hQ.sub_const p.r).div_const (p.ρ - p.r)).mul hF'
  have h4 := ha.mul (((hid.const_mul (2 * p.α)).add ha).sub (hF'.const_mul 2))
  have h5 := (h1.mul (h2.add h3)).add h4
  have e : (p.α * 0 + a - 0) ^ 2 / p.z * ((p.r * (Real.log p.r + (p.α * p.m + p.ρbar - p.r
      - p.z * (p.ρ - p.r)) / p.r) - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / (p.ρ - p.r) - 1
      + (b - p.r) / (p.ρ - p.r) * 0) + a * (2 * p.α * 0 + a - 2 * 0) = 0 := by
    have := p.r_pos.ne'
    field_simp; ring
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : (0:ℝ) < v := hv
  have h27 := eq27 hw hX hv'
  have hden := (den_pos hw hX hv').ne'
  unfold Eq27 at h27
  set D := p.α + p.A (p.qOf w) v - deriv (p.FOf X w) v with hD
  set N := deriv (deriv (p.FOf X w)) v - p.A (p.qOf w) v
    * (2 * p.α + p.A (p.qOf w) v - 2 * deriv (p.FOf X w) v) with hN
  have h6 : p.z * N / D ^ 2 = (p.r * p.FOf X w v - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar)
      / (p.ρ - p.r) + ((p.qOf w v) ^ (-1 / p.γ) - p.r) / (p.ρ - p.r) * deriv (p.FOf X w) v * v - 1 := by
    linarith
  have h7 : N = D ^ 2 / p.z * ((p.r * p.FOf X w v - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar)
      / (p.ρ - p.r) + ((p.qOf w v) ^ (-1 / p.γ) - p.r) / (p.ρ - p.r) * deriv (p.FOf X w) v * v - 1) := by
    rw [← h6]; field_simp
  have h8 : deriv (deriv (p.FOf X w)) v = N + p.A (p.qOf w) v
      * (2 * p.α + p.A (p.qOf w) v - 2 * deriv (p.FOf X w) v) := by rw [hN]; ring
  rw [h8, h7, hD]
  ring

lemma ddF_form (y : ℝ) : deriv (deriv (p.FOf X w)) (w y) * w y ^ 2
    = Rfun w y ^ 2 * (-p.α * deriv (deriv X) y
        + (1 + p.α * deriv X y) * (deriv (deriv w) y / deriv w y)) := by
  have h := (hw.w'_neg y).ne
  rw [ddF_eq hw hX (hw.w_pos y), inv_w hw]
  unfold Rfun; field_simp; ring

lemma F''_top : Tendsto (fun v => deriv (deriv (p.FOf X w)) v * v ^ 2) atTop (𝓝 0) := by
  refine tendsto_top hw (g := fun v => deriv (deriv (p.FOf X w)) v * v ^ 2) ?_
  simp only [ddF_form hw hX]
  have hg := p.γ_pos.ne'; have hQ := p.QInf_pos.ne'; have ha := p.α_pos.ne'
  obtain ⟨m, hm, h0, h1, h2⟩ := T_rates hw hX
  have t1 := exp_mul_small hw hX hm h1
  have t2 := exp_mul_small hw hX hm h2
  have hm0 : 0 < m := (one_div_pos.mpr p.γ_pos).trans hm
  have hsm : Tendsto (fun y => Real.exp (m * y)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm0)
  have s1 := h1.trans_tendsto hsm
  have s2 := h2.trans_tendsto hsm
  have hD : Tendsto (fun y => (p.T1 w y - p.Tfun w y / p.γ)⁻¹) atBot
      (𝓝 (0 - 1 / p.QInf / p.γ)⁻¹) := by
    refine (s1.sub (hw.T_bot.div_const p.γ)).inv₀ ?_
    rw [zero_sub, neg_ne_zero]; positivity
  -- `w''/w' + 1/γ`
  have k1 := (s2.sub (s1.div_const p.γ)).mul hD
  have k2 := (t2.sub (t1.div_const p.γ)).mul hD
  have h := (hw.R_bot.pow 2).mul ((((Z2_bot hX).const_mul (-p.α)).sub
    (k2.const_mul (p.α / (p.γ * p.QInf)))).add (((Z1_bot hX).const_mul p.α).mul
      (k1.sub_const (1 / p.γ))))
  have e : p.γ ^ 2 * (-p.α * 0 - p.α / (p.γ * p.QInf) * ((0 - 0 / p.γ) * (0 - 1 / p.QInf / p.γ)⁻¹)
      + p.α * 0 * ((0 - 0 / p.γ) * (0 - 1 / p.QInf / p.γ)⁻¹ - 1 / p.γ)) = 0 := by ring
  rw [e] at h
  refine h.congr fun y => ?_
  have hn := (hw.w'_neg y).ne
  have hE := (Real.exp_pos (-y / p.γ)).ne'
  have hD0 : p.T1 w y - p.Tfun w y / p.γ ≠ 0 := by
    intro h0; apply hn; rw [w1_form hw hX y, h0, mul_zero]
  have q1 : deriv (deriv w) y / deriv w y
      = (p.T2 w y - p.T1 w y / p.γ) * (p.T1 w y - p.Tfun w y / p.γ)⁻¹ - 1 / p.γ := by
    have h3 := w2_form hw hX y
    have h4 : deriv (deriv w) y / deriv w y
        = (deriv (deriv w) y + deriv w y / p.γ) / deriv w y - 1 / p.γ := by field_simp; ring
    rw [h4, h3, w1_form hw hX y, mul_div_mul_left _ _ hE, div_eq_mul_inv]
  have hP0 : p.P0 y = Real.exp (-y / p.γ) / (p.γ * p.QInf) + 1 / p.α := rfl
  have hdP0 : p.dP0 y = -(Real.exp (-y / p.γ) / (p.γ ^ 2 * p.QInf)) := rfl
  rw [q1]
  unfold Z1 Z2
  rw [hP0, hdP0]
  set I := (p.T1 w y - p.Tfun w y / p.γ)⁻¹
  field_simp
  ring

/-- The further condition of the print. -/
theorem derivLimits : DerivLimits (p.FOf X w) :=
  ⟨F'_zero hw hX, F'_top hw hX, F''_zero hw hX, F''_top hw hX⟩

end

end Params

end KV

#print axioms KV.Params.isSolution
#print axioms KV.Params.limits
#print axioms KV.Params.derivLimits
