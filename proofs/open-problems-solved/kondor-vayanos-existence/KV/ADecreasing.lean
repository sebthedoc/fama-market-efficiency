import KV.Ends
import KV.WCoef
import KV.TwoPoint
import KV.Calc

/-!
# `A` is strictly decreasing for `γ ≤ 1`

`A' < 0` at `v = w y` says `w'' y > 0`. For `γ < 1`, `N = -(w + w')` has `N' ≤ 0` by the two-point
lemma, so `N ≥ 0`, and `w'' = N + w - N' > 0`. For `γ = 1`, `w = e^{-y}/ρ`.
-/

open Filter Topology Set

noncomputable section

namespace KV
namespace Params
variable {p : Params} {X w : ℝ → ℝ}

/-- `E = e^{-y/γ}`. -/
lemma dE (p : Params) (y : ℝ) :
    HasDerivAt (fun y => Real.exp (-y / p.γ)) (-(Real.exp (-y / p.γ) / p.γ)) y := by
  refine ((hasDerivAt_neg y).div_const p.γ).exp.congr_deriv ?_
  ring

/-- The numerator of `w'' + w' = num / b`. -/
def num (p : Params) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  p.r * w y - (p.ρ - p.r) * deriv w y - Real.exp (-y / p.γ)

section
variable (hX : p.IsX X) (hw : p.IsW X w)
include hw

lemma hasDerivAt_w1 (y : ℝ) : HasDerivAt w (deriv w y) y :=
  (hw.smooth.differentiable (by norm_num) y).hasDerivAt

lemma num_deriv (y : ℝ) : HasDerivAt (p.num w)
    (p.r * deriv w y - (p.ρ - p.r) * deriv (deriv w) y + Real.exp (-y / p.γ) / p.γ) y := by
  refine ((((hasDerivAt_w1 hw y).const_mul p.r).sub
    ((hasDerivAt_dw hw y).const_mul (p.ρ - p.r))).sub (p.dE y)).congr_deriv ?_
  ring

include hX

lemma w2_eq (y : ℝ) : deriv (deriv w) y + deriv w y = p.num w y / p.bfun X y := by
  have hb := (hX.b_pos y).ne'
  have := hw.eqW y
  unfold EqW at this
  rw [eq_div_iff hb]
  unfold num
  linarith

/-- The derivative of `num / b` at a zero of `num`. -/
lemma num_div (y : ℝ) (h0 : p.num w y = 0) : HasDerivAt (fun y => p.num w y / p.bfun X y)
    ((p.r * deriv w y - (p.ρ - p.r) * deriv (deriv w) y + Real.exp (-y / p.γ) / p.γ)
      / p.bfun X y) y := by
  have hb := (hX.b_pos y).ne'
  have h1 := (hX.b_cd.differentiable (by norm_num) y).hasDerivAt
  refine ((num_deriv hw y).div h1 hb).congr_deriv ?_
  rw [h0]; field_simp; ring

/-- `N = -(w + w')` and its derivative. -/
lemma dN (y : ℝ) : HasDerivAt (fun y => -(w y + deriv w y)) (-(p.num w y / p.bfun X y)) y := by
  refine ((hasDerivAt_w1 hw y).add (hasDerivAt_dw hw y)).neg.congr_deriv ?_
  rw [← w2_eq hX hw y]; ring

/-- `N''` at a critical point of `N`. -/
lemma ddN {y : ℝ} (h0 : p.num w y = 0) : HasDerivAt (fun y => -(p.num w y / p.bfun X y))
    ((p.r * -(w y + deriv w y) - (1 / p.γ - 1) * Real.exp (-y / p.γ)) / p.bfun X y) y := by
  refine (num_div hX hw y h0).neg.congr_deriv ?_
  have h1 := w2_eq hX hw y
  rw [h0, zero_div] at h1
  have h2 : deriv (deriv w) y = -deriv w y := by linarith
  have h3 : Real.exp (-y / p.γ) = p.r * w y - (p.ρ - p.r) * deriv w y := by
    unfold num at h0; linarith
  rw [h2, ← neg_div]
  congr 1
  linear_combination -h3

omit hw in
lemma num_zero {y : ℝ} (h : -(p.num w y / p.bfun X y) = 0) : p.num w y = 0 :=
  (div_eq_zero_iff.mp (neg_eq_zero.mp h)).resolve_right (hX.b_pos y).ne'

lemma w2_pos_lt (hγ1 : p.γ < 1) (y : ℝ) : 0 < deriv (deriv w) y := by
  have hγ := p.γ_pos
  have hr := p.r_pos
  have g : 0 < 1 / p.γ - 1 := by rw [sub_pos, lt_div_iff₀ hγ]; linarith
  have form : ∀ y, w y * ((Rfun w y)⁻¹ - 1) = -(w y + deriv w y) := fun y => by
    have h1 := (hw.w_pos y).ne'
    have h2 := (hw.w'_neg y).ne
    unfold Rfun; field_simp; ring
  have bot : Tendsto (fun y => -(w y + deriv w y)) atBot atTop := by
    refine (hw.w_bot.atTop_mul_pos (C := p.γ⁻¹ - 1) (by rwa [one_div] at g)
      ((hw.R_bot.inv₀ hγ.ne').sub_const 1)).congr form
  have top : Tendsto (fun y => -(w y + deriv w y)) atTop (𝓝 0) := by
    obtain ⟨a, ha, hR⟩ : ∃ a, 0 < a ∧ Tendsto (Rfun w) atTop (𝓝 a) := by
      obtain ⟨K, hK, hG⟩ := p.exists_rootG
      rcases lt_or_ge p.γ K with h | h
      · exact ⟨K, hK, hw.R_top_small K hK hG h⟩
      · exact ⟨p.γ, hγ, hw.R_top_ge K hK hG h⟩
    have := hw.w_top.mul ((hR.inv₀ ha.ne').sub_const 1)
    rw [zero_mul] at this
    exact this.congr form
  have anti : StrictAnti fun y => (1 / p.γ - 1) * Real.exp (-y / p.γ) / p.r := by
    intro a b hab
    have : Real.exp (-b / p.γ) < Real.exp (-a / p.γ) :=
      Real.exp_lt_exp.mpr (by gcongr)
    simp only
    gcongr
  have hN : ∀ y, -(p.num w y / p.bfun X y) ≤ 0 := by
    intro y
    have h1 := deriv_nonpos_of_level (fun y => (dN hX hw y).differentiableAt) anti ?_ ?_
      (left_of_atTop bot) (right_of_tendsto top fun y => by positivity) y
    · rwa [(dN hX hw y).deriv] at h1
    · intro y hy
      by_contra hc
      push Not at hc
      rw [lt_div_iff₀ hr] at hc
      have h0 := hy.hasDerivAt_eq_zero (dN hX hw y)
      exact not_isLocalMin (Eventually.of_forall (dN hX hw)) h0
        (ddN hX hw (num_zero hX h0)) (div_neg_of_neg_of_pos (by linarith) (hX.b_pos y)) hy
    · intro y hy
      by_contra hc
      push Not at hc
      rw [div_lt_iff₀ hr] at hc
      have h0 := hy.hasDerivAt_eq_zero (dN hX hw y)
      exact not_isLocalMax (Eventually.of_forall (dN hX hw)) h0
        (ddN hX hw (num_zero hX h0)) (div_pos (by linarith) (hX.b_pos y)) hy
  have hA : Antitone fun y => -(w y + deriv w y) :=
    antitone_of_deriv_nonpos (fun y => (dN hX hw y).differentiableAt)
      fun y => by rw [(dN hX hw y).deriv]; exact hN y
  have h1 : 0 ≤ -(w y + deriv w y) := hA.le_of_tendsto top y
  have h2 := hN y
  have h3 := w2_eq hX hw y
  linarith [hw.w_pos y]

/-- For `γ = 1`: `w + w' = 0` and `ρ w = e^{-y}`. -/
lemma gamma_one (h1 : p.γ = 1) (y : ℝ) : p.Tfun w y = 1 / p.ρ := by
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  have hQ : p.QInf = p.ρ := by unfold QInf; rw [h1]; ring
  have hQ0 : p.Q0 = p.ρ := by unfold Q0; rw [h1]; ring
  have tb := hw.T_bot
  rw [hQ] at tb
  have tt : Tendsto (p.Tfun w) atTop (𝓝 (1 / p.ρ)) := by
    obtain ⟨K, hK, hG⟩ := p.exists_rootG
    have hK1 : K < p.γ := by
      by_contra hc
      push Not at hc
      have hz := p.z_pos
      have hd : 0 < p.ρ - p.r := sub_pos.mpr p.r_lt_ρ
      have hr := p.r_pos
      have : 0 < K / p.z * (p.r * K / (p.ρ - p.r) + 1) := by positivity
      unfold G at hG
      linarith
    have := hw.T_top_large K hK hG hK1
    rwa [hQ0] at this
  have dT : ∀ y, HasDerivAt (p.Tfun w) (Real.exp y * (w y + deriv w y)) y := fun y => by
    have e : p.Tfun w = fun y => Real.exp y * w y := by funext y; unfold Tfun; rw [h1, div_one]
    rw [e]
    exact ((Real.hasDerivAt_exp y).mul (hasDerivAt_w1 hw y)).congr_deriv (by ring)
  have ddT : ∀ y, w y + deriv w y = 0 → HasDerivAt (fun y => Real.exp y * (w y + deriv w y))
      ((p.ρ * p.Tfun w y - 1) / p.bfun X y) y := fun y h0 => by
    refine ((Real.hasDerivAt_exp y).mul
      ((hasDerivAt_w1 hw y).add (hasDerivAt_dw hw y))).congr_deriv ?_
    have h2 := w2_eq hX hw y
    simp only [Pi.add_apply]
    rw [h0, add_comm (deriv w y), h2, mul_zero, zero_add, ← mul_div_assoc]
    congr 1
    unfold num Tfun
    have h3 : deriv w y = -w y := by linarith
    have h4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, h3, div_one, div_one]
    linear_combination -h4
  have cont : Continuous (p.Tfun w) := continuous_iff_continuousAt.mpr fun y => (dT y).continuousAt
  have crit : ∀ {m}, Real.exp m * (w m + deriv w m) = 0 → w m + deriv w m = 0 := fun h =>
    (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
  apply le_antisymm
  · by_contra hc
    push Not at hc
    obtain ⟨a, ha1, ha2⟩ := ((tb.eventually (gt_mem_nhds hc)).and (eventually_lt_atBot y)).exists
    obtain ⟨b, hb1, hb2⟩ := ((tt.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop y)).exists
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, ha2.le, hb2.le⟩ cont.continuousOn
    have h2 : p.Tfun w y ≤ p.Tfun w m := hmax ⟨ha2.le, hb2.le⟩
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have hl := hmax.isLocalMax (Icc_mem_nhds hma hmb)
    have h0 := hl.hasDerivAt_eq_zero (dT m)
    have h3 := hc.trans_le h2
    rw [div_lt_iff₀ hρ] at h3
    exact not_isLocalMax (Eventually.of_forall dT) h0 (ddT m (crit h0))
      (div_pos (by linarith) (hX.b_pos m)) hl
  · by_contra hc
    push Not at hc
    obtain ⟨a, ha1, ha2⟩ := ((tb.eventually (lt_mem_nhds hc)).and (eventually_lt_atBot y)).exists
    obtain ⟨b, hb1, hb2⟩ := ((tt.eventually (lt_mem_nhds hc)).and (eventually_gt_atTop y)).exists
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, ha2.le, hb2.le⟩ cont.continuousOn
    have h2 : p.Tfun w m ≤ p.Tfun w y := hmin ⟨ha2.le, hb2.le⟩
    have hma : a < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have hl := hmin.isLocalMin (Icc_mem_nhds hma hmb)
    have h0 := hl.hasDerivAt_eq_zero (dT m)
    have h3 := h2.trans_lt hc
    rw [lt_div_iff₀ hρ] at h3
    exact not_isLocalMin (Eventually.of_forall dT) h0 (ddT m (crit h0))
      (div_neg_of_neg_of_pos (by linarith) (hX.b_pos m)) hl

/-- For `γ = 1`: `R = 1`. -/
lemma gamma_one_w1 (h1 : p.γ = 1) (y : ℝ) : deriv w y = -w y := by
  have hf : w = fun y => 1 / p.ρ * Real.exp (-y) := by
    funext y
    have := gamma_one hX hw h1 y
    unfold Tfun at this
    rw [h1, div_one] at this
    rw [← this, mul_right_comm, ← Real.exp_add]; simp
  have h2 : HasDerivAt w (1 / p.ρ * (Real.exp (-y) * -1)) y := by
    conv => arg 1; rw [hf]
    exact ((hasDerivAt_neg y).exp).const_mul _
  rw [h2.deriv, congrFun hf y]; ring

lemma w2_pos_one (h1 : p.γ = 1) (y : ℝ) : 0 < deriv (deriv w) y := by
  have e : deriv w = fun y => -w y := funext (gamma_one_w1 hX hw h1)
  have : deriv (deriv w) y = w y := by
    conv_lhs => arg 1; rw [e]
    have h2 : deriv (fun y => -w y) y = _ := (hasDerivAt_w1 hw y).neg.deriv
    rw [h2, gamma_one_w1 hX hw h1 y]; ring
  rw [this]; exact hw.w_pos y

theorem w2_pos (h : p.γ ≤ 1) (y : ℝ) : 0 < deriv (deriv w) y := by
  rcases lt_or_eq_of_le h with h | h
  · exact w2_pos_lt hX hw h y
  · exact w2_pos_one hX hw h y

/-- `A` is strictly decreasing for `γ ≤ 1`. -/
theorem A_strictAnti (h : p.γ ≤ 1) : StrictAntiOn (p.A (p.qOf w)) (Ioi 0) := by
  have hm : StrictMono (deriv w) := strictMono_of_deriv_pos (w2_pos hX hw h)
  intro a ha b hb hab
  rw [A_eq hw ha, A_eq hw hb]
  have h1 := hm (inv_lt hw hb (by rw [w_inv hw ha]; exact hab) : inv w b < inv w a)
  have h2 := hw.w'_neg (inv w a)
  have h3 := hw.w'_neg (inv w b)
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_neg_of_lt h2 h1

end

end Params
end KV

#print axioms KV.Params.A_strictAnti
