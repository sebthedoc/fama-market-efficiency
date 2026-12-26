import KV.ExistX2
import KV.ExistX4
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Rates at `y → -∞`

One lemma on equations `b g' = f - c g` with `b > 0`, `c ≥ c₀ > 0`: if `g` is the derivative of a
function with a finite limit at `-∞`, then `g` is as small as `f`. It gives `Z'' → 0` and
`T', T'' = O(e^{m y})` with some `m > 1/γ`.
-/

open Set Filter Topology Asymptotics

set_option linter.unusedSectionVars false

noncomputable section

namespace KV

/-- The derivative of a function with a finite limit at `-∞` is not bounded away from `0` there. -/
lemma not_persist {H g : ℝ → ℝ} {l : ℝ} (hH : ∀ y, HasDerivAt H (g y) y)
    (hl : Tendsto H atBot (𝓝 l)) {η a : ℝ} (hη : 0 < η) (h : ∀ y, y ≤ a → η ≤ g y) : False := by
  obtain ⟨N, hN⟩ := eventually_atBot.mp (hl.eventually (lt_mem_nhds (sub_one_lt l)))
  obtain ⟨t, ht, h1⟩ := exists_lt_left (a := min a N) hη (fun t _ => hH t)
    (fun t ht => h t (ht.trans (min_le_left _ _))) (l - 1)
  linarith [hN t (ht.trans (min_le_right _ _))]

/-- One-sided comparison. -/
lemma sp_core {H g gd ψ : ℝ → ℝ} {l Y : ℝ} (hH : ∀ y, HasDerivAt H (g y) y)
    (hl : Tendsto H atBot (𝓝 l)) (hg : ∀ y, HasDerivAt g (gd y) y)
    (hψ : Monotone ψ) (hψ0 : ∀ y, 0 < ψ y) (key : ∀ y, y ≤ Y → ψ y ≤ g y → gd y < 0) :
    ∀ y, y ≤ Y → g y ≤ ψ y := by
  intro y₁ hy₁
  by_contra hc
  push Not at hc
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  have pos := stay_pos_left (G := fun t => g t - ψ y₁) (a := y₁)
    (hcont.sub continuous_const).continuousOn (by linarith) (fun m hm h0 _ =>
      ⟨_, key m (hm.le.trans hy₁) (by linarith [hψ hm.le]), (hg m).sub_const _⟩)
  exact not_persist hH hl (hψ0 y₁) fun y hy => by linarith [pos y hy]

/-- Two-sided version for `b g' = f - c g`. -/
lemma sp_two {H g gd ψ b c f : ℝ → ℝ} {l Y c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : ∀ y, HasDerivAt H (g y) y)
    (hl : Tendsto H atBot (𝓝 l)) (hg : ∀ y, HasDerivAt g (gd y) y)
    (hψ : Monotone ψ) (hψ0 : ∀ y, 0 < ψ y)
    (h : ∀ y, y ≤ Y → 0 < b y ∧ b y * gd y = f y - c y * g y ∧ c₀ ≤ c y ∧ |f y| < c₀ * ψ y) :
    ∀ y, y ≤ Y → |g y| ≤ ψ y := by
  intro y hy
  have h1 := sp_core hH hl hg hψ hψ0 (Y := Y) (fun y hy h2 => by
    obtain ⟨hb, he, hc, hf⟩ := h y hy
    have e1 : c₀ * ψ y ≤ c y * g y :=
      mul_le_mul hc h2 (hψ0 y).le (hc₀.le.trans hc)
    have e2 : b y * gd y < 0 := by linarith [le_abs_self (f y)]
    exact (pos_iff_neg_of_mul_neg e2).mp hb) y hy
  have h2 := sp_core (H := fun y => -H y) (g := fun y => -g y) (gd := fun y => -gd y)
    (fun y => (hH y).neg) hl.neg (fun y => (hg y).neg) hψ hψ0 (Y := Y) (fun y hy h2 => by
    obtain ⟨hb, he, hc, hf⟩ := h y hy
    have e1 : c₀ * ψ y ≤ c y * (-g y) :=
      mul_le_mul hc h2 (hψ0 y).le (hc₀.le.trans hc)
    have e2 : b y * (-gd y) < 0 := by linarith [neg_abs_le (f y)]
    exact (pos_iff_neg_of_mul_neg e2).mp hb) y hy
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma sp_tendsto {H g gd b c f : ℝ → ℝ} {l c₀ : ℝ} (hc₀ : 0 < c₀)
    (hH : ∀ y, HasDerivAt H (g y) y) (hl : Tendsto H atBot (𝓝 l))
    (hg : ∀ y, HasDerivAt g (gd y) y) (hb : ∀ y, 0 < b y)
    (he : ∀ y, b y * gd y = f y - c y * g y) (hc : ∀ᶠ y in atBot, c₀ ≤ c y)
    (hf : Tendsto f atBot (𝓝 0)) : Tendsto g atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ y in atBot, |f y| < c₀ * (ε / 2) := by
    refine (hf.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < c₀ * (ε / 2)))).mono
      fun y hy => ?_
    rwa [Real.dist_eq, sub_zero] at hy
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (hc.and h1)
  filter_upwards [eventually_le_atBot Y] with y hy
  have := sp_two (ψ := fun _ => ε / 2) hc₀ hH hl hg monotone_const (fun _ => half_pos hε)
    (fun y hy => ⟨hb y, he y, (hY y hy).1, (hY y hy).2⟩) y hy
  rw [Real.dist_eq, sub_zero]
  linarith

lemma sp_bigO {H g gd b c f : ℝ → ℝ} {l c₀ m : ℝ} (hc₀ : 0 < c₀) (hm : 0 < m)
    (hH : ∀ y, HasDerivAt H (g y) y) (hl : Tendsto H atBot (𝓝 l))
    (hg : ∀ y, HasDerivAt g (gd y) y) (hb : ∀ y, 0 < b y)
    (he : ∀ y, b y * gd y = f y - c y * g y) (hc : ∀ᶠ y in atBot, c₀ ≤ c y)
    (hf : f =O[atBot] fun y => Real.exp (m * y)) : g =O[atBot] fun y => Real.exp (m * y) := by
  obtain ⟨C, hCp, hC⟩ := hf.exists_pos
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (hc.and hC.bound)
  have hK : 0 < C / c₀ + 1 := by positivity
  refine IsBigO.of_bound (C / c₀ + 1) ?_
  filter_upwards [eventually_le_atBot Y] with y hy
  have := sp_two (ψ := fun y => (C / c₀ + 1) * Real.exp (m * y)) hc₀ hH hl hg
    (fun x y h => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hm.le)) hK.le)
    (fun y => mul_pos hK (Real.exp_pos _))
    (fun y hy => ⟨hb y, he y, (hY y hy).1, by
      have h1 := (hY y hy).2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
      have h2 : c₀ * ((C / c₀ + 1) * Real.exp (m * y))
          = C * Real.exp (m * y) + c₀ * Real.exp (m * y) := by field_simp
      rw [h2]
      linarith [mul_pos hc₀ (Real.exp_pos (m * y))]⟩) y hy
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

namespace Params
variable {p : Params} {X w : ℝ → ℝ}

/-! ### Derivatives of `X` and `b`, and `Z'' → 0` -/

/-- `b' = S X'' / (-X')³`. -/
def bd (p : Params) (X : ℝ → ℝ) (y : ℝ) : ℝ := p.S * deriv (deriv X) y / (-deriv X y) ^ 3

/-- `Z' = X' + P₀`, `Z'' = X'' + P₀'`. -/
def Z1 (p : Params) (X : ℝ → ℝ) (y : ℝ) : ℝ := deriv X y + p.P0 y
def Z2 (p : Params) (X : ℝ → ℝ) (y : ℝ) : ℝ := deriv (deriv X) y + p.dP0 y

section X
variable (hX : p.IsX X)
include hX

lemma dX1 (y : ℝ) : HasDerivAt X (deriv X y) y :=
  (hX.smooth.differentiable (by norm_num) y).hasDerivAt

lemma smooth1 : ContDiff ℝ 2 (deriv X) := by
  have h := hX.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at h
  exact (contDiff_succ_iff_deriv.mp h).2.2

lemma smooth2 : ContDiff ℝ 1 (deriv (deriv X)) := by
  have h := smooth1 hX
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h
  exact (contDiff_succ_iff_deriv.mp h).2.2

lemma dX2 (y : ℝ) : HasDerivAt (deriv X) (deriv (deriv X) y) y :=
  ((smooth1 hX).differentiable (by norm_num) y).hasDerivAt

lemma dX3 (y : ℝ) : HasDerivAt (deriv (deriv X)) (deriv (deriv (deriv X)) y) y :=
  ((smooth2 hX).differentiable (by norm_num) y).hasDerivAt

lemma P_pos' (y : ℝ) : 0 < -deriv X y := by linarith [hX.X'_neg y]

lemma b_pos (y : ℝ) : 0 < p.bfun X y := by
  have := p.S_pos; have := P_pos' hX y
  unfold bfun; positivity

lemma bd_pos (y : ℝ) : 0 < p.bd X y := by
  have := p.S_pos; have := P_pos' hX y; have := hX.X''_pos y
  unfold bd; positivity

lemma bder (y : ℝ) : HasDerivAt (p.bfun X) (p.bd X y) y := by
  have hP := (P_pos' hX y).ne'
  have h := (hasDerivAt_const y p.S).div (((dX2 hX y).neg.pow 2).const_mul 2)
    (by simp only [Pi.pow_apply, Pi.neg_apply]; positivity)
  refine h.congr_deriv ?_
  have hP' := (hX.X'_neg y).ne
  unfold bd
  simp only [Pi.pow_apply, Pi.neg_apply]
  field_simp; ring

lemma Z1_bot : Tendsto (p.Z1 X) atBot (𝓝 0) := by
  refine hX.Z'_bot.congr fun y => ?_
  unfold Z1; ring

lemma P_inv_bot : Tendsto (fun y => (-deriv X y)⁻¹) atBot (𝓝 0) := hX.X'_bot.inv_tendsto_atTop

lemma b_bot : Tendsto (p.bfun X) atBot (𝓝 0) := by
  have := ((P_inv_bot hX).pow 2).const_mul (p.S / 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
  refine this.congr fun y => ?_
  have := (P_pos' hX y).ne'
  unfold bfun; field_simp

/-- `b P → 0`. -/
lemma bP_bot : Tendsto (fun y => p.bfun X y * -deriv X y) atBot (𝓝 0) := by
  have := (P_inv_bot hX).const_mul (p.S / 2)
  rw [mul_zero] at this
  refine this.congr fun y => ?_
  have := (P_pos' hX y).ne'
  unfold bfun; field_simp

/-- `P₀'/P → -1/γ`. -/
lemma dP0P_bot : Tendsto (fun y => p.dP0 y * (-deriv X y)⁻¹) atBot (𝓝 (-1 / p.γ)) := by
  have h1 := (Z1_bot hX).mul (P_inv_bot hX)
  have h2 := (P_inv_bot hX).const_mul (1 / p.α)
  have h3 := (((h1.const_add 1).sub h2).neg).div_const p.γ
  have e : -(1 + (0:ℝ) * 0 - 1 / p.α * 0) / p.γ = -1 / p.γ := by ring
  rw [e] at h3
  refine h3.congr fun y => ?_
  have := (hX.X'_neg y).ne; have := p.γ_pos.ne'; have := p.α_pos.ne'
  rw [p.dP0_eq]; unfold Z1; field_simp; ring

lemma eqX' (y : ℝ) : p.bfun X y * (deriv (deriv X) y - deriv X y)
    + (p.ρ - p.r) * deriv X y - p.r * X y + p.Csrc y = 0 := by
  have h := hX.eqX y
  unfold EqX at h
  have hP := (hX.X'_neg y).ne
  have : p.bfun X y * (deriv (deriv X) y - deriv X y)
      = p.S / 2 * (deriv (deriv X) y - deriv X y) / (deriv X y) ^ 2 := by
    unfold bfun; field_simp
  rw [this]; exact h

lemma dCsrc (y : ℝ) : HasDerivAt p.Csrc (-(Real.exp (-y / p.γ) / p.γ) - p.r / p.α) y := by
  have := ((p.hasDerivAt_exp_γ y).sub ((hasDerivAt_id y).const_mul (p.r / p.α))).add_const p.c0
  refine this.congr_deriv ?_
  ring

lemma ddP0 (y : ℝ) : HasDerivAt p.dP0 (-(p.dP0 y) / p.γ) y := by
  have h := ((p.hasDerivAt_exp_γ y).div_const (p.γ ^ 2 * p.QInf)).neg
  refine h.congr_deriv ?_
  unfold dP0; ring

lemma dZ1 (y : ℝ) : HasDerivAt (p.Z1 X) (p.Z2 X y) y := (dX2 hX y).add (p.hasDerivAt_P0 y)
lemma dZ2 (y : ℝ) :
    HasDerivAt (p.Z2 X) (deriv (deriv (deriv X)) y + -(p.dP0 y) / p.γ) y :=
  (dX3 hX y).add (ddP0 hX y)

/-- `Z'' → 0` at `-∞`. -/
lemma Z2_bot : Tendsto (p.Z2 X) atBot (𝓝 0) := by
  have hd := sub_pos.mpr p.r_lt_ρ
  refine sp_tendsto (c₀ := (p.ρ - p.r) / 2) (half_pos hd) (dZ1 hX) (Z1_bot hX) (dZ2 hX) (b_pos hX)
    (c := fun y => p.ρ - p.r - p.bfun X y + p.bd X y
      + 2 * p.bfun X y * (-deriv X y - p.dP0 y) * (-deriv X y)⁻¹)
    (f := fun y => p.bfun X y * -deriv X y * (p.dP0 y * (-deriv X y)⁻¹) * (-1 / p.γ - 1)
      + p.r * p.Z1 X y + 2 * (p.bfun X y * -deriv X y) * (p.dP0 y * (-deriv X y)⁻¹)
        * (1 - p.dP0 y * (-deriv X y)⁻¹)) (fun y => ?_) ?_ ?_
  · have hP := (P_pos' hX y).ne'
    -- differentiate the equation
    have h1 := ((((bder hX y).mul ((dX3 hX y).sub (dX2 hX y))).add
      ((dX2 hX y).const_mul (p.ρ - p.r))).sub ((dX1 hX y).const_mul p.r)).add (dCsrc hX y)
    have h2 := h1.unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => eqX' hX y))
    have h3 : -(Real.exp (-y / p.γ) / p.γ) - p.r / p.α + p.r * p.P0 y
        - (p.ρ - p.r) * p.dP0 y = 0 := by
      have a1 := p.γ_pos.ne'; have a2 := p.QInf_pos.ne'; have a3 := p.α_pos.ne'
      have h5 : p.γ * p.QInf = p.r * p.γ + (p.ρ - p.r) := by unfold QInf; field_simp
      unfold P0 dP0
      field_simp
      linear_combination (-(Real.exp (-(y / p.γ))) * p.α) * h5
    have h4 : p.bd X y = 2 * p.bfun X y * deriv (deriv X) y * (-deriv X y)⁻¹ := by
      unfold bd bfun; field_simp
    simp only [Pi.sub_apply] at h2
    have h5 : -deriv X y * (-deriv X y)⁻¹ = 1 := mul_inv_cancel₀ hP
    set I := (-deriv X y)⁻¹
    unfold Z2 Z1
    rw [h4] at h2 ⊢
    linear_combination h2 - h3 + (p.bfun X y * p.dP0 y * (1 / p.γ + 1)
      + 2 * p.bfun X y * p.dP0 y ^ 2 * I) * h5
  · filter_upwards [(b_bot hX).eventually (gt_mem_nhds (half_pos hd))] with y hy
    have h1 := bd_pos hX y; have h2 := b_pos hX y; have h3 := P_pos' hX y
    have h4 : 0 < -deriv X y - p.dP0 y := by linarith [p.dP0_neg y]
    have h5 : 0 < (-deriv X y)⁻¹ := inv_pos.mpr h3
    have : 0 < 2 * p.bfun X y * (-deriv X y - p.dP0 y) * (-deriv X y)⁻¹ := by positivity
    linarith
  · have t := dP0P_bot hX
    have := (((bP_bot hX).mul t).mul_const (-1 / p.γ - 1)).add ((Z1_bot hX).const_mul p.r) |>.add
      ((((bP_bot hX).const_mul 2).mul t).mul (t.const_sub 1))
    simpa using this

/-- `b' ≤ (4/γ) b` near `-∞`. -/
lemma bd_le : ∀ᶠ y in atBot, p.bd X y ≤ 4 / p.γ * p.bfun X y := by
  have hg := p.γ_pos
  have h1 := ((Z2_bot hX).mul (P_inv_bot hX)).sub (dP0P_bot hX)
  have e : (0:ℝ) * 0 - -1 / p.γ = 1 / p.γ := by ring
  rw [e] at h1
  have h2 : 1 / p.γ < 2 / p.γ := by gcongr; norm_num
  filter_upwards [h1.eventually (gt_mem_nhds h2)] with y hy
  have hP := (P_pos' hX y).ne'
  have h4 : p.bd X y = 2 * p.bfun X y
      * (p.Z2 X y * (-deriv X y)⁻¹ - p.dP0 y * (-deriv X y)⁻¹) := by
    unfold bd bfun Z2; field_simp; ring
  rw [h4]
  have := mul_le_mul_of_nonneg_left hy.le (by linarith [b_pos hX y] : 0 ≤ 2 * p.bfun X y)
  calc _ ≤ _ := this
    _ = _ := by ring

lemma b_O {m : ℝ} (hm : m ≤ 2 / p.γ) : p.bfun X =O[atBot] fun y => Real.exp (m * y) := by
  obtain ⟨C, hC, h⟩ := hX.b_rate
  refine IsBigO.of_bound C ?_
  filter_upwards [h, eventually_le_atBot 0] with y hy hy0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos (b_pos hX y)]
  refine hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le)
  have := mul_le_mul_of_nonpos_right hm hy0
  calc 2 * y / p.γ = 2 / p.γ * y := by ring
    _ ≤ _ := this

lemma bd_O {m : ℝ} (hm : m ≤ 2 / p.γ) : p.bd X =O[atBot] fun y => Real.exp (m * y) := by
  refine IsBigO.trans (IsBigO.of_bound (4 / p.γ) ?_) (b_O hX hm)
  filter_upwards [bd_le hX] with y hy
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (b_pos hX y), abs_of_pos (bd_pos hX y)]

end X

/-! ### The function `T` -/

/-- `T', T'', T'''`. -/
def T1 (p : Params) (w : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (y / p.γ) * (deriv w y + w y / p.γ)
def T2 (p : Params) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (y / p.γ) * (deriv (deriv w) y + 2 * deriv w y / p.γ + w y / p.γ ^ 2)
def T3 (p : Params) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (y / p.γ) * (deriv (deriv (deriv w)) y + 3 * deriv (deriv w) y / p.γ
    + 3 * deriv w y / p.γ ^ 2 + w y / p.γ ^ 3)

section W
variable (hw : p.IsW X w)
include hw

lemma dw1 (y : ℝ) : HasDerivAt w (deriv w y) y :=
  (hw.smooth.differentiable (by norm_num) y).hasDerivAt

lemma wsmooth1 : ContDiff ℝ 2 (deriv w) := by
  have h := hw.smooth
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num] at h
  exact (contDiff_succ_iff_deriv.mp h).2.2

lemma dw2 (y : ℝ) : HasDerivAt (deriv w) (deriv (deriv w) y) y :=
  ((wsmooth1 hw).differentiable (by norm_num) y).hasDerivAt

lemma dw3 (y : ℝ) : HasDerivAt (deriv (deriv w)) (deriv (deriv (deriv w)) y) y := by
  have h := wsmooth1 hw
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h
  exact ((contDiff_succ_iff_deriv.mp h).2.2.differentiable (by norm_num) y).hasDerivAt

omit hw in
lemma dexp (p : Params) (y : ℝ) :
    HasDerivAt (fun y => Real.exp (y / p.γ)) (Real.exp (y / p.γ) * (1 / p.γ)) y :=
  ((hasDerivAt_id y).div_const p.γ).exp

lemma dT (y : ℝ) : HasDerivAt (p.Tfun w) (p.T1 w y) y := by
  refine ((dexp p y).mul (dw1 hw y)).congr_deriv ?_
  unfold T1; ring

lemma dT1 (y : ℝ) : HasDerivAt (p.T1 w) (p.T2 w y) y := by
  refine ((dexp p y).mul ((dw2 hw y).add ((dw1 hw y).div_const p.γ))).congr_deriv ?_
  unfold T2; simp only [Pi.add_apply]; ring

lemma dT2 (y : ℝ) : HasDerivAt (p.T2 w) (p.T3 w y) y := by
  refine ((dexp p y).mul (((dw3 hw y).add (((dw2 hw y).const_mul 2).div_const p.γ)).add
    ((dw1 hw y).div_const (p.γ ^ 2)))).congr_deriv ?_
  unfold T3; simp only [Pi.add_apply]; ring

/-- The equation of `T`. -/
lemma eqT (y : ℝ) : p.bfun X y * (p.T2 w y + (1 - 2 / p.γ) * p.T1 w y)
    + (p.ρ - p.r) * p.T1 w y - p.kappa X y * p.Tfun w y + 1 = 0 := by
  have h := hw.eqW y
  unfold EqW at h
  have he : Real.exp (y / p.γ) * Real.exp (-y / p.γ) = 1 := by
    rw [← Real.exp_add, show y / p.γ + -y / p.γ = 0 by ring, Real.exp_zero]
  unfold T2 T1 kappa Tfun
  have hgi : p.γ * p.γ⁻¹ = 1 := mul_inv_cancel₀ p.γ_pos.ne'
  linear_combination (Real.exp (y / p.γ)) * h - he
    - p.bfun X y * Real.exp (y / p.γ) * w y * p.γ⁻¹ * hgi

omit hw in
/-- An admissible exponent. -/
lemma exists_m (p : Params) : ∃ m, 1 / p.γ < m ∧ m ≤ 2 / p.γ ∧ (p.ρ - p.r) * m < p.QInf := by
  have hg := p.γ_pos; have hd := sub_pos.mpr p.r_lt_ρ; have hr := p.r_pos
  have h1 : 1 / p.γ < min (2 / p.γ) (p.r / (p.ρ - p.r) + 1 / p.γ) :=
    lt_min (by gcongr; norm_num) (by linarith [div_pos hr hd])
  obtain ⟨m, h2, h3⟩ := exists_between h1
  refine ⟨m, h2, (h3.trans_le (min_le_left _ _)).le, ?_⟩
  have := mul_lt_mul_of_pos_left (h3.trans_le (min_le_right _ _)) hd
  calc _ < _ := this
    _ = p.QInf := by unfold QInf; field_simp

variable (hX : p.IsX X)
include hX

omit hw in
lemma dkappa (y : ℝ) : HasDerivAt (p.kappa X) (p.bd X y * (p.γ - 1) / p.γ ^ 2) y :=
  (((bder hX y).mul_const (p.γ - 1)).div_const (p.γ ^ 2)).const_add _

omit hw in
lemma kappa_bot : Tendsto (p.kappa X) atBot (𝓝 p.QInf) := by
  have := (((b_bot hX).mul_const (p.γ - 1)).div_const (p.γ ^ 2)).const_add p.QInf
  rw [zero_mul, zero_div, add_zero] at this
  exact this

/-- One side of the barrier for `T - 1/Q_∞`. -/
lemma barrier {m s : ℝ} (hm1 : 1 / p.γ < m) (hm2 : m ≤ 2 / p.γ) (hm3 : (p.ρ - p.r) * m < p.QInf)
    (hs : |s| = 1) : ∃ c Y, ∀ y, y ≤ Y →
      0 ≤ c * Real.exp (m * y) + s * (p.Tfun w y - 1 / p.QInf) := by
  have hg := p.γ_pos; have hQ := p.QInf_pos
  have hm : 0 < m := (one_div_pos.mpr hg).trans hm1
  set d := (p.QInf - (p.ρ - p.r) * m) / 2 with hd
  have hdp : 0 < d := by linarith
  set σ := (p.γ - 1) / p.γ ^ 2 with hσ
  have t1 : Tendsto (fun y => p.bfun X y * (m ^ 2 + (1 - 2 / p.γ) * m - σ)) atBot (𝓝 0) := by
    simpa using (b_bot hX).mul_const (m ^ 2 + (1 - 2 / p.γ) * m - σ)
  obtain ⟨C, hC, hb⟩ := (b_O hX hm2).exists_pos
  obtain ⟨Y, hY⟩ := eventually_atBot.mp ((t1.eventually (gt_mem_nhds hdp)).and
    (((kappa_bot hX).eventually (lt_mem_nhds hQ)).and hb.bound))
  set c := (C * |σ| / p.QInf + 1) / d + |p.Tfun w Y - 1 / p.QInf| / Real.exp (m * Y) with hc
  have hc1 : (C * |σ| / p.QInf + 1) / d ≤ c := le_add_of_nonneg_right (by positivity)
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc1
  refine ⟨c, Y, ?_⟩
  set v : ℝ → ℝ := fun y => c * Real.exp (m * y) + s * (p.Tfun w y - 1 / p.QInf) with hv
  set v1 : ℝ → ℝ := fun y => c * (Real.exp (m * y) * m) + s * p.T1 w y with hv1
  have de : ∀ y, HasDerivAt (fun y => Real.exp (m * y)) (Real.exp (m * y) * m) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul m).exp
  have dv : ∀ y, HasDerivAt v (v1 y) y := fun y =>
    ((de y).const_mul c).add (((dT hw y).sub_const _).const_mul s)
  have dv1 : ∀ y, HasDerivAt v1 (c * (Real.exp (m * y) * m * m) + s * p.T2 w y) y := fun y =>
    (((de y).mul_const m).const_mul c).add ((dT1 hw y).const_mul s)
  have vbot : Tendsto v atBot (𝓝 0) := by
    have h1 : Tendsto (fun y => Real.exp (m * y)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm)
    have h2 := (h1.const_mul c).add ((hw.T_bot.sub_const (1 / p.QInf)).const_mul s)
    rw [mul_zero, sub_self, mul_zero, add_zero] at h2
    exact h2
  have hvY : 0 ≤ v Y := by
    have h1 : |p.Tfun w Y - 1 / p.QInf| ≤ c * Real.exp (m * Y) := by
      have := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by positivity : 0 ≤ (C * |σ| / p.QInf + 1) / d)
        (a := |p.Tfun w Y - 1 / p.QInf| / Real.exp (m * Y))) (Real.exp_pos (m * Y)).le
      rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at this
    have h2 : |s * (p.Tfun w Y - 1 / p.QInf)| = |p.Tfun w Y - 1 / p.QInf| := by
      rw [abs_mul, hs, one_mul]
    have h3 := neg_abs_le (s * (p.Tfun w Y - 1 / p.QInf))
    simp only [hv]; linarith
  intro y₁ hy₁
  by_contra hneg
  push Not at hneg
  change v y₁ < 0 at hneg
  obtain ⟨a, ha1, ha2⟩ := ((vbot.eventually (lt_mem_nhds hneg)).and
    (eventually_le_atBot y₁)).exists
  obtain ⟨n, hn, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y₁, ha2, hy₁⟩
    (fun t _ => (dv t).continuousAt.continuousWithinAt : ContinuousOn v (Icc a Y))
  have hn1 : v n ≤ v y₁ := hmin ⟨ha2, hy₁⟩
  have hna : a < n := lt_of_le_of_ne hn.1 (by rintro rfl; linarith)
  have hnY : n < Y := lt_of_le_of_ne hn.2 (by rintro rfl; linarith)
  have hloc : IsLocalMin v n := hmin.isLocalMin (Icc_mem_nhds hna hnY)
  have hz := hloc.hasDerivAt_eq_zero (dv n)
  refine not_isLocalMin (Eventually.of_forall dv) hz (dv1 n) ?_ hloc
  obtain ⟨k1, k2, k3⟩ := hY n hnY.le
  have hbn := b_pos hX n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_pos hbn] at k3
  set e := Real.exp (m * n) with he
  have hep : 0 < e := Real.exp_pos _
  have hT := eqT hw n
  have hk : p.kappa X n = p.QInf + p.bfun X n * σ := by unfold kappa QInf; rw [hσ]; ring
  -- the value of the second derivative
  have id1 : p.bfun X n * (c * (e * m * m) + s * p.T2 w n)
      = c * e * (p.bfun X n * (m ^ 2 + (1 - 2 / p.γ) * m - σ) - 2 * d)
        + s * (p.bfun X n * σ / p.QInf) + p.kappa X n * v n := by
    have hz' : c * (e * m) + s * p.T1 w n = 0 := hz
    have hd2 : 2 * d = p.QInf - (p.ρ - p.r) * m := by rw [hd]; ring
    have hQ1 : p.QInf * (1 / p.QInf) = 1 := mul_one_div_cancel hQ.ne'
    rw [hd2]
    simp only [hv]
    rw [← he]
    rw [hk] at hT ⊢
    linear_combination s * hT - (p.bfun X n * (1 - 2 / p.γ) + (p.ρ - p.r)) * hz' + s * hQ1
  have a1 : c * e * (p.bfun X n * (m ^ 2 + (1 - 2 / p.γ) * m - σ) - 2 * d) ≤ -(c * e * d) := by
    have := mul_le_mul_of_nonneg_left k1.le (mul_pos hc0 hep).le
    linarith
  have a2 : s * (p.bfun X n * σ / p.QInf) ≤ C * |σ| / p.QInf * e := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs, one_mul, abs_div, abs_mul, abs_of_pos hbn, abs_of_pos hQ]
    calc p.bfun X n * |σ| / p.QInf ≤ C * e * |σ| / p.QInf := by gcongr
      _ = _ := by ring
  have a3 : (C * |σ| / p.QInf + 1) * e ≤ c * e * d := by
    have := mul_le_mul_of_nonneg_right hc1 (mul_pos hdp hep).le
    calc _ = (C * |σ| / p.QInf + 1) / d * (d * e) := by field_simp
      _ ≤ _ := this
      _ = _ := by ring
  have a4 : p.kappa X n * v n < 0 := mul_neg_of_pos_of_neg k2 (by linarith)
  have : p.bfun X n * (c * (e * m * m) + s * p.T2 w n) < 0 := by
    rw [id1]; linarith
  exact (pos_iff_neg_of_mul_neg this).mp hbn

/-- The rates of `T`, for one exponent `m > 1/γ`. -/
theorem T_rates : ∃ m, 1 / p.γ < m ∧
    ((fun y => p.Tfun w y - 1 / p.QInf) =O[atBot] fun y => Real.exp (m * y)) ∧
    (p.T1 w =O[atBot] fun y => Real.exp (m * y)) ∧
    (p.T2 w =O[atBot] fun y => Real.exp (m * y)) := by
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_m p
  have hd := sub_pos.mpr p.r_lt_ρ
  have hm : 0 < m := (one_div_pos.mpr p.γ_pos).trans hm1
  have h0 : (fun y => p.Tfun w y - 1 / p.QInf) =O[atBot] fun y => Real.exp (m * y) := by
    obtain ⟨c, Y, h1⟩ := barrier hw hX hm1 hm2 hm3 (s := 1) (by simp)
    obtain ⟨c', Y', h2⟩ := barrier hw hX hm1 hm2 hm3 (s := -1) (by simp)
    refine IsBigO.of_bound (max c c') ?_
    filter_upwards [eventually_le_atBot Y, eventually_le_atBot Y'] with y hy hy'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_le]
    have e1 := mul_le_mul_of_nonneg_right (le_max_left c c') (Real.exp_pos (m * y)).le
    have e2 := mul_le_mul_of_nonneg_right (le_max_right c c') (Real.exp_pos (m * y)).le
    constructor <;> linarith [h1 y hy, h2 y hy']
  have o1 : p.kappa X =O[atBot] fun _ => (1:ℝ) := (kappa_bot hX).isBigO_one ℝ
  have oT : p.Tfun w =O[atBot] fun _ => (1:ℝ) := hw.T_bot.isBigO_one ℝ
  have ob := b_O hX hm2
  have obd := bd_O hX hm2
  have hbsmall : ∀ᶠ y in atBot, -((p.ρ - p.r) / 2) < p.bfun X y * (1 - 2 / p.γ) := by
    have := (b_bot hX).mul_const (1 - 2 / p.γ)
    rw [zero_mul] at this
    exact this.eventually (lt_mem_nhds (by linarith))
  -- `T'`
  have h1 : p.T1 w =O[atBot] fun y => Real.exp (m * y) := by
    refine sp_bigO (c₀ := (p.ρ - p.r) / 2) (half_pos hd) hm (dT hw) hw.T_bot (dT1 hw) (b_pos hX)
      (c := fun y => p.ρ - p.r + p.bfun X y * (1 - 2 / p.γ))
      (f := fun y => p.kappa X y * (p.Tfun w y - 1 / p.QInf)
        + p.bfun X y * ((p.γ - 1) / p.γ ^ 2 / p.QInf)) (fun y => ?_) ?_ ?_
    · have hT := eqT hw y
      have hQ1 : p.QInf * (1 / p.QInf) = 1 := mul_one_div_cancel p.QInf_pos.ne'
      have hk : p.kappa X y = p.QInf + p.bfun X y * ((p.γ - 1) / p.γ ^ 2) := by
        unfold kappa QInf; ring
      rw [hk] at hT ⊢
      linear_combination hT + hQ1
    · exact hbsmall.mono fun y hy => by linarith
    · refine IsBigO.add ?_ ?_
      · simpa using o1.mul h0
      · simpa using ob.mul (isBigO_refl (fun _ => (p.γ - 1) / p.γ ^ 2 / p.QInf) atBot |>.trans
          (isBigO_const_const _ (one_ne_zero (α := ℝ)) atBot))
  have hT10 : Tendsto (p.T1 w) atBot (𝓝 0) :=
    h1.trans_tendsto (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hm))
  have oT1 : p.T1 w =O[atBot] fun _ => (1:ℝ) := hT10.isBigO_one ℝ
  have oc : ∀ a : ℝ, (fun _ : ℝ => a) =O[atBot] fun _ => (1:ℝ) := fun a =>
    isBigO_const_const _ one_ne_zero _
  refine ⟨m, hm1, h0, h1, ?_⟩
  -- `T''`
  refine sp_bigO (c₀ := (p.ρ - p.r) / 2) (half_pos hd) hm (dT1 hw) hT10 (dT2 hw) (b_pos hX)
    (c := fun y => p.ρ - p.r + p.bfun X y * (1 - 2 / p.γ) + p.bd X y)
    (f := fun y => p.kappa X y * p.T1 w y + p.bd X y * ((p.γ - 1) / p.γ ^ 2 * p.Tfun w y)
      - p.bd X y * ((1 - 2 / p.γ) * p.T1 w y)) (fun y => ?_) ?_ ?_
  · have h2 := ((((bder hX y).mul ((dT2 hw y).add ((dT1 hw y).const_mul (1 - 2 / p.γ)))).add
      ((dT1 hw y).const_mul (p.ρ - p.r))).sub ((dkappa hX y).mul (dT hw y))).add_const 1
    have h3 := h2.unique ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => eqT hw y))
    simp only [Pi.add_apply] at h3
    linear_combination h3
  · exact hbsmall.mono fun y hy => by linarith [bd_pos hX y]
  · refine (IsBigO.add ?_ ?_).sub ?_
    · simpa using o1.mul h1
    · simpa using obd.mul ((oc ((p.γ - 1) / p.γ ^ 2)).mul oT)
    · simpa using obd.mul ((oc (1 - 2 / p.γ)).mul oT1)

end W

end Params

end KV
