import KV.Interface
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The coefficient `b(y) = S / (2 X'(y)²)` of equation (W), from `IsX`
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X : ℝ → ℝ}

/-- `b(+∞) = α² S / 2`. -/
noncomputable def binf (p : Params) : ℝ := p.α ^ 2 * p.S / 2

lemma binf_pos : 0 < p.binf := by
  have := p.α_pos; have := p.S_pos; unfold binf; positivity

namespace IsX
variable (h : p.IsX X)
include h

lemma dX_cd : ContDiff ℝ 2 (deriv X) := by
  have := h.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv] at this
  exact this.2.2

lemma P_pos (y : ℝ) : 0 < -deriv X y := neg_pos.mpr (h.X'_neg y)

lemma P_anti : StrictAnti fun y => -deriv X y := by
  have h1 : StrictMono (deriv X) := strictMono_of_deriv_pos h.X''_pos
  intro x y hxy
  exact neg_lt_neg (h1 hxy)

lemma P_gt (y : ℝ) : 1 / p.α < -deriv X y := by
  have h1 : 1 / p.α ≤ -deriv X (y + 1) := by
    refine le_of_tendsto h.X'_top ?_
    filter_upwards [eventually_ge_atTop (y + 1)] with z hz
    exact h.P_anti.antitone hz
  exact h1.trans_lt (h.P_anti (by linarith))

lemma b_pos (y : ℝ) : 0 < p.bfun X y := by
  have := h.P_pos y; have := p.S_pos; unfold bfun; positivity

lemma b_mono : StrictMono (p.bfun X) := by
  intro x y hxy
  have h1 := h.P_pos y
  have h2 : -deriv X y < -deriv X x := h.P_anti hxy
  have h3 := p.S_pos
  unfold bfun
  gcongr

lemma b_lt (y : ℝ) : p.bfun X y < p.binf := by
  have h1 := h.P_gt y
  have h2 := p.S_pos
  have h3 : 0 < 1 / p.α := one_div_pos.mpr p.α_pos
  have e : p.binf = p.S / (2 * (1 / p.α) ^ 2) := by
    have := p.α_pos.ne'; unfold binf; field_simp
  rw [e]; unfold bfun
  gcongr

lemma b_bot : Tendsto (p.bfun X) atBot (𝓝 0) := by
  have h1 : Tendsto (fun y => 2 * (-deriv X y) ^ 2) atBot atTop :=
    ((tendsto_pow_atTop (two_ne_zero)).comp h.X'_bot).const_mul_atTop two_pos
  exact h1.const_div_atTop p.S

lemma b_top : Tendsto (p.bfun X) atTop (𝓝 p.binf) := by
  have e : p.binf = p.S / (2 * (1 / p.α) ^ 2) := by
    have := p.α_pos.ne'; unfold binf; field_simp
  have h3 : 0 < 1 / p.α := one_div_pos.mpr p.α_pos
  rw [e]
  exact tendsto_const_nhds.div ((h.X'_top.pow 2).const_mul 2) (by positivity)

lemma b_cd : ContDiff ℝ 2 (p.bfun X) := by
  unfold bfun
  exact contDiff_const.div (contDiff_const.mul (h.dX_cd.neg.pow 2))
    fun y => by have := h.P_pos y; positivity

lemma b_cont : Continuous (p.bfun X) := h.b_cd.continuous

lemma b_bdd {c : ℝ} (hc : 0 < c) : ∀ᶠ y in atBot, p.bfun X y < c := h.b_bot.eventually (gt_mem_nhds hc)

end IsX
end Params
end KV
