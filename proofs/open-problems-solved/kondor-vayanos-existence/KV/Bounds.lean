import KV.ExistWT
import KV.TwoPoint

/-!
# `R = -w/w'` lies strictly between 1 and `γ`, for every solution `WSol`

In terms of `v = w'`: for `γ < 1`, `-w/γ < v < -w`; for `γ > 1`, `-w < v < -w/γ`. In both cases `w' < 0`.
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

/-- `w''` as a function of `w, w'`. -/
noncomputable def a2 (p : Params) (X w v : ℝ → ℝ) (y : ℝ) : ℝ :=
  -v y + (p.r * w y - (p.ρ - p.r) * v y - p.Esrc y) / p.bfun X y

/-- `b'`. -/
noncomputable def db (p : Params) (X : ℝ → ℝ) (y : ℝ) : ℝ :=
  p.S * deriv (deriv X) y / (-deriv X y) ^ 3

lemma db_pos (hX : p.IsX X) (y : ℝ) : 0 < p.db X y := by
  have := hX.P_pos y; have := hX.X''_pos y; have := p.S_pos; unfold db; positivity

lemma hasDerivAt_b (hX : p.IsX X) (y : ℝ) : HasDerivAt (p.bfun X) (p.db X y) y := by
  have hP := (hX.P_pos y).ne'
  have h1 : HasDerivAt (deriv X) (deriv (deriv X) y) y :=
    (hX.dX_cd.differentiable (by norm_num) y).hasDerivAt
  have h2 := (hasDerivAt_const y p.S).div ((h1.neg.pow 2).const_mul 2)
    (by simpa using hP)
  refine h2.congr_deriv ?_
  have hP' : deriv X y ≠ 0 := (hX.X'_neg y).ne
  unfold db
  simp only [Pi.neg_apply, Pi.pow_apply]
  field_simp
  ring

lemma hasDerivAt_E (y : ℝ) : HasDerivAt p.Esrc (-(1 / p.γ) * p.Esrc y) y := by
  have h : p.Esrc = fun y => Real.exp (-(1 / p.γ) * y) := funext Esrc_eq
  rw [h]; exact hasDerivAt_ex _ _

lemma LSol.d2 (H : p.LSol X p.Esrc w v) (y : ℝ) : HasDerivAt v (p.a2 X w v y) y := H.dv y

/-- `w'''`. -/
lemma LSol.d3 (hX : p.IsX X) (H : p.LSol X p.Esrc w v) (y : ℝ) :
    HasDerivAt (p.a2 X w v) (-p.a2 X w v y + (p.r * v y - (p.ρ - p.r) * p.a2 X w v y
      + 1 / p.γ * p.Esrc y) / p.bfun X y
      - (p.a2 X w v y + v y) * p.db X y / p.bfun X y) y := by
  have hb := (hX.b_pos y).ne'
  have h1 := (((H.dw y).const_mul p.r).sub ((H.d2 y).const_mul (p.ρ - p.r))).sub (p.hasDerivAt_E y)
  have h2 := (H.d2 y).neg.add (h1.div (hasDerivAt_b hX y) hb)
  refine h2.congr_deriv ?_
  have e : p.a2 X w v y + v y = (p.r * w y - (p.ρ - p.r) * v y - p.Esrc y) / p.bfun X y := by
    unfold a2; ring
  rw [e]
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- `Q = e^{-y/γ}/w`. -/
noncomputable def Qf (p : Params) (w : ℝ → ℝ) (y : ℝ) : ℝ := p.Esrc y / w y

lemma Qf_eq (y : ℝ) : p.Qf w y = (p.Tfun w y)⁻¹ := by
  unfold Qf Tfun Esrc
  rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]; congr 2; ring

namespace WSol
variable (hX : p.IsX X) (h : p.WSol X w v)
include hX h

theorem T_bot : Tendsto (p.Tfun w) atBot (𝓝 (1 / p.QInf)) := by
  have hγ := p.γ_pos; have hr := p.r_pos; have hd := p.dr_pos
  obtain ⟨δ, h0, h1⟩ := _root_.exists_between
    (show 0 < min (1 / p.γ) (p.r / (p.ρ - p.r)) by positivity)
  have h2 := lt_min_iff.mp h1
  obtain ⟨C, Y, hC, hr⟩ := h.rate hX h0 h2.1 (by have := h2.2; rw [lt_div_iff₀ hd] at this; linarith)
  have l := (exp_bot (show 0 < δ + 1 / p.γ by positivity)).const_mul C
  rw [mul_zero] at l
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y => dist_nonneg)
    ((eventually_le_atBot Y).mono fun y hy => ?_) l
  have e : p.Tfun w y - 1 / p.QInf = Real.exp (1 / p.γ * y) * (w y - p.Esrc y / p.QInf) := by
    have : Real.exp (1 / p.γ * y) * p.Esrc y = 1 := by
      rw [Esrc_eq, ← Real.exp_add, show 1 / p.γ * y + -(1 / p.γ) * y = 0 by ring, Real.exp_zero]
    rw [Tfun_eq]; linear_combination (1 / p.QInf) * this
  rw [Real.dist_eq, e, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ Real.exp (1 / p.γ * y) * (C * Real.exp (δ * y)) := by gcongr; exact hr y hy
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

lemma Q_bot : Tendsto (p.Qf w) atBot (𝓝 p.QInf) := by
  have := (h.T_bot hX).inv₀ (one_div_pos.mpr p.QInf_pos').ne'
  rw [one_div, inv_inv] at this
  exact this.congr fun y => (Qf_eq y).symm

lemma dQ (y : ℝ) : HasDerivAt (p.Qf w) (-(p.Qf w y / w y) * (v y + w y / p.γ)) y := by
  have hw := (h.pos hX y).ne'
  refine ((p.hasDerivAt_E y).div (h.sol.dw y) hw).congr_deriv ?_
  unfold Qf; field_simp; ring

lemma Q_pos (y : ℝ) : 0 < p.Qf w y := div_pos (p.Esrc_pos y) (h.pos hX y)

/-- Second derivative of `Q` at a critical point. -/
lemma ddQ {y : ℝ} (h0 : v y + w y / p.γ = 0) :
    HasDerivAt (fun y => -(p.Qf w y / w y) * (v y + w y / p.γ))
      (p.Qf w y / p.bfun X y * (p.Qf w y - p.kappa X y)) y := by
  have hw := (h.pos hX y).ne'
  have hb := (hX.b_pos y).ne'
  have hγ := p.γ_pos.ne'
  have h1 := ((h.dQ hX y).div (h.sol.dw y) hw).neg.mul
    ((h.sol.d2 y).add ((h.sol.dw y).div_const p.γ))
  refine h1.congr_deriv ?_
  have hv : v y = -(w y / p.γ) := by linarith
  simp only [Pi.neg_apply, Pi.div_apply, Pi.add_apply]
  rw [h0, mul_zero, zero_add]
  unfold kappa a2 Qf
  rw [hv]
  field_simp
  ring

lemma Q_min {y : ℝ} (hm : IsLocalMin (p.Qf w) y) : p.kappa X y ≤ p.Qf w y := by
  by_contra hn; push Not at hn
  have hQ := h.Q_pos hX y
  have h1 := hm.hasDerivAt_eq_zero (h.dQ hX y)
  have h0 : v y + w y / p.γ = 0 := (mul_eq_zero.mp h1).resolve_left
    (neg_ne_zero.mpr (div_pos hQ (h.pos hX y)).ne')
  exact not_isLocalMin (Eventually.of_forall (h.dQ hX)) h1 (h.ddQ hX h0)
    (mul_neg_of_pos_of_neg (div_pos hQ (hX.b_pos y)) (by linarith)) hm

lemma Q_max {y : ℝ} (hm : IsLocalMax (p.Qf w) y) : p.Qf w y ≤ p.kappa X y := by
  by_contra hn; push Not at hn
  have hQ := h.Q_pos hX y
  have h1 := hm.hasDerivAt_eq_zero (h.dQ hX y)
  have h0 : v y + w y / p.γ = 0 := (mul_eq_zero.mp h1).resolve_left
    (neg_ne_zero.mpr (div_pos hQ (h.pos hX y)).ne')
  exact not_isLocalMax (Eventually.of_forall (h.dQ hX)) h1 (h.ddQ hX h0)
    (mul_pos (div_pos hQ (hX.b_pos y)) (by linarith)) hm

omit hX h in
lemma kappa_sub (y : ℝ) : p.kappa X y - p.Q0 = (p.binf - p.bfun X y) * (1 - p.γ) / p.γ ^ 2 := by
  unfold kappa Q0 binf; ring

omit h hX in
lemma kappa_QInf (y : ℝ) : p.kappa X y = p.QInf + p.bfun X y * (p.γ - 1) / p.γ ^ 2 := rfl

/-- The derivative of `J = w' + w/γ` at a tangent point. -/
lemma J_dd {y : ℝ} (h0 : v y + w y / p.γ = 0) (h1 : p.a2 X w v y + v y / p.γ = 0) :
    HasDerivAt (fun y => p.a2 X w v y + v y / p.γ)
      (w y * p.db X y / p.bfun X y * ((p.γ - 1) / p.γ ^ 2)) y := by
  have hb := (hX.b_pos y).ne'
  have hγ := p.γ_pos.ne'
  refine ((h.sol.d3 hX y).add ((h.sol.d2 y).div_const p.γ)).congr_deriv ?_
  have hv : v y = -(w y / p.γ) := by linarith
  have ha : p.a2 X w v y = w y / p.γ ^ 2 := by
    have : p.a2 X w v y = -(v y / p.γ) := by linarith
    rw [this, hv]; field_simp
  have hE : p.Esrc y = p.r * w y - (p.ρ - p.r) * v y - p.bfun X y * (p.a2 X w v y + v y) := by
    unfold a2; field_simp; ring
  rw [hE, ha, hv]
  field_simp
  ring

/-- `γ < 1`: `w' > -w/γ`. -/
theorem gt_of_lt_one (hγ1 : p.γ < 1) (y : ℝ) : -(w y / p.γ) < v y := by
  have hγ := p.γ_pos
  have hκ : StrictAnti (p.kappa X) := by
    intro a b hab
    have := hX.b_mono hab
    rw [kappa_QInf, kappa_QInf, mul_div_assoc, mul_div_assoc]
    have h2 : (p.γ - 1) / p.γ ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    nlinarith
  obtain ⟨K, hK, -, hG⟩ := p.exists_K
  have hR : ∀ y₀, (∀ y > y₀, p.Qf w y₀ < p.Qf w y) → ∀ y, p.Qf w y₀ < p.kappa X y := by
    rcases lt_or_ge K p.γ with hc | hc
    · obtain ⟨hQ, hT⟩ := h.T_top_large hX hK hG hc
      have := hT.inv₀ (one_div_pos.mpr hQ).ne'
      rw [one_div, inv_inv] at this
      refine right_of_tendsto (this.congr fun y => (Qf_eq y).symm) fun y => ?_
      have h1 := kappa_sub (p := p) (X := X) y
      have h2 : 0 < (p.binf - p.bfun X y) * (1 - p.γ) / p.γ ^ 2 :=
        div_pos (mul_pos (sub_pos.mpr (hX.b_lt y)) (by linarith)) (by positivity)
      linarith
    · obtain ⟨-, hT⟩ := h.T_top_le hX hK hG hc
      exact right_of_lt (hT.inv_tendsto_atTop.congr fun y => (Qf_eq y).symm) (h.Q_pos hX)
  have hle : ∀ y, 0 ≤ v y + w y / p.γ := by
    intro y
    have h1 := deriv_nonpos_of_level (fun y => (h.dQ hX y).differentiableAt) hκ
      (fun y hy => h.Q_min hX hy) (fun y hy => h.Q_max hX hy)
      (left_of_tendsto (h.Q_bot hX) fun y => by
        rw [kappa_QInf]
        have : p.bfun X y * (p.γ - 1) / p.γ ^ 2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hX.b_pos y) (by linarith)) (by positivity)
        linarith) hR y
    rw [(h.dQ hX y).deriv] at h1
    have h2 := div_pos (h.Q_pos hX y) (h.pos hX y)
    by_contra hn; push Not at hn
    nlinarith
  by_contra hn; push Not at hn
  have h0 : v y + w y / p.γ = 0 := le_antisymm (by linarith) (hle y)
  have hJ : ∀ y, HasDerivAt (fun y => v y + w y / p.γ) (p.a2 X w v y + v y / p.γ) y := fun y =>
    (h.sol.d2 y).add ((h.sol.dw y).div_const _)
  have hmin : IsLocalMin (fun y => v y + w y / p.γ) y :=
    Eventually.of_forall fun z => by show v y + w y / p.γ ≤ _; rw [h0]; exact hle z
  have h1 := hmin.hasDerivAt_eq_zero (hJ y)
  refine not_isLocalMin (Eventually.of_forall hJ) h1 (h.J_dd hX h0 h1) ?_ hmin
  exact mul_neg_of_pos_of_neg (div_pos (mul_pos (h.pos hX y) (db_pos hX y)) (hX.b_pos y))
    (div_neg_of_neg_of_pos (by linarith) (by positivity))

/-- `γ > 1`: `w' < -w/γ`. -/
theorem lt_of_one_lt (hγ1 : 1 < p.γ) (y : ℝ) : v y < -(w y / p.γ) := by
  have hγ := p.γ_pos
  have hκ : StrictAnti fun y => -p.kappa X y := by
    intro a b hab
    have := hX.b_mono hab
    simp only [kappa_QInf, mul_div_assoc]
    have h2 : 0 < (p.γ - 1) / p.γ ^ 2 := div_pos (by linarith) (by positivity)
    nlinarith
  obtain ⟨K, hK, hK1, hG⟩ := p.exists_K
  obtain ⟨hQ, hT⟩ := h.T_top_large hX hK hG (hK1.trans hγ1)
  have hT2 := hT.inv₀ (one_div_pos.mpr hQ).ne'
  rw [one_div, inv_inv] at hT2
  have hle : ∀ y, v y + w y / p.γ ≤ 0 := by
    intro y
    have h1 := deriv_nonpos_of_level (f := fun y => -p.Qf w y) (g := fun y => -p.kappa X y)
      (fun y => (h.dQ hX y).neg.differentiableAt) hκ
      (fun y hy => neg_le_neg (h.Q_max hX (by simpa using hy.neg)))
      (fun y hy => neg_le_neg (h.Q_min hX (by simpa using hy.neg)))
      (left_of_tendsto (h.Q_bot hX).neg fun y => by
        rw [kappa_QInf]
        have : 0 < p.bfun X y * (p.γ - 1) / p.γ ^ 2 :=
          div_pos (mul_pos (hX.b_pos y) (by linarith)) (by positivity)
        linarith)
      (right_of_tendsto (hT2.congr fun y => (Qf_eq y).symm).neg fun y => by
        have h1 := kappa_sub (p := p) (X := X) y
        have h2 : (p.binf - p.bfun X y) * (1 - p.γ) / p.γ ^ 2 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr (hX.b_lt y)) (by linarith))
            (by positivity)
        linarith) y
    have h3 : deriv (fun y => -p.Qf w y) y = _ := (h.dQ hX y).neg.deriv
    rw [h3] at h1
    have h2 := div_pos (h.Q_pos hX y) (h.pos hX y)
    by_contra hn; push Not at hn
    nlinarith
  by_contra hn; push Not at hn
  have h0 : v y + w y / p.γ = 0 := le_antisymm (hle y) (by linarith)
  have hJ : ∀ y, HasDerivAt (fun y => v y + w y / p.γ) (p.a2 X w v y + v y / p.γ) y := fun y =>
    (h.sol.d2 y).add ((h.sol.dw y).div_const _)
  have hmax : IsLocalMax (fun y => v y + w y / p.γ) y :=
    Eventually.of_forall fun z => by show _ ≤ v y + w y / p.γ; rw [h0]; exact hle z
  have h1 := hmax.hasDerivAt_eq_zero (hJ y)
  refine not_isLocalMax (Eventually.of_forall hJ) h1 (h.J_dd hX h0 h1) ?_ hmax
  exact mul_pos (div_pos (mul_pos (h.pos hX y) (db_pos hX y)) (hX.b_pos y))
    (div_pos (by linarith) (by positivity))

omit hX in
lemma dWt (y : ℝ) : HasDerivAt (Wtfun w) (Real.exp y * (w y + v y)) y := by
  refine ((Real.hasDerivAt_exp y).mul (h.sol.dw y)).congr_deriv ?_
  ring

lemma ddWt {y : ℝ} (h0 : w y + v y = 0) : HasDerivAt (fun y => Real.exp y * (w y + v y))
    (Real.exp y / p.bfun X y * (p.ρ * w y - p.Esrc y)) y := by
  have hb := (hX.b_pos y).ne'
  refine ((Real.hasDerivAt_exp y).mul ((h.sol.dw y).add (h.sol.d2 y))).congr_deriv ?_
  have hv : v y = -w y := by linarith
  simp only [Pi.add_apply]
  rw [h0]; unfold a2; rw [hv]; field_simp; ring

lemma Wt_min {y : ℝ} (hm : IsLocalMin (Wtfun w) y) :
    Real.exp y * p.Esrc y / p.ρ ≤ Wtfun w y := by
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  by_contra hn; push Not at hn
  have hE := Real.exp_pos y
  rw [Wtfun, lt_div_iff₀ hρ] at hn
  have h1 := hm.hasDerivAt_eq_zero (h.dWt y)
  have h0 := (mul_eq_zero.mp h1).resolve_left hE.ne'
  have h2 : p.ρ * w y - p.Esrc y < 0 := by by_contra hc; push Not at hc; nlinarith
  exact not_isLocalMin (Eventually.of_forall h.dWt) h1 (h.ddWt hX h0)
    (mul_neg_of_pos_of_neg (div_pos hE (hX.b_pos y)) h2) hm

lemma Wt_max {y : ℝ} (hm : IsLocalMax (Wtfun w) y) :
    Wtfun w y ≤ Real.exp y * p.Esrc y / p.ρ := by
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  by_contra hn; push Not at hn
  have hE := Real.exp_pos y
  rw [Wtfun, div_lt_iff₀ hρ] at hn
  have h1 := hm.hasDerivAt_eq_zero (h.dWt y)
  have h0 := (mul_eq_zero.mp h1).resolve_left hE.ne'
  have h2 : 0 < p.ρ * w y - p.Esrc y := by by_contra hc; push Not at hc; nlinarith
  exact not_isLocalMax (Eventually.of_forall h.dWt) h1 (h.ddWt hX h0)
    (mul_pos (div_pos hE (hX.b_pos y)) h2) hm

lemma J1_dd {y : ℝ} (h0 : w y + v y = 0) (h1 : v y + p.a2 X w v y = 0) :
    HasDerivAt (fun y => v y + p.a2 X w v y) (p.ρ * w y / p.bfun X y * (1 / p.γ - 1)) y := by
  have hb := (hX.b_pos y).ne'
  have hγ := p.γ_pos.ne'
  refine ((h.sol.d2 y).add (h.sol.d3 hX y)).congr_deriv ?_
  have hv : v y = -w y := by linarith
  have ha : p.a2 X w v y = w y := by linarith
  have hE : p.Esrc y = p.r * w y - (p.ρ - p.r) * v y - p.bfun X y * (p.a2 X w v y + v y) := by
    unfold a2; field_simp; ring
  rw [hE, ha, hv]
  field_simp
  ring

omit h hX in
lemma S_eq (y : ℝ) : Real.exp y * p.Esrc y = Real.exp (-(1 / p.γ - 1) * y) := by
  rw [Esrc_eq, ← Real.exp_add]; congr 1; ring

omit h hX in
lemma Wt_eq (y : ℝ) : Wtfun w y = p.Tfun w y * Real.exp (-(1 / p.γ - 1) * y) := by
  unfold Wtfun
  rw [Tfun_eq, mul_right_comm, ← Real.exp_add]; congr 2; ring

/-- `γ < 1`: `w' < -w`. -/
theorem lt_neg_of_lt_one (hγ1 : p.γ < 1) (y : ℝ) : v y < -w y := by
  have hγ := p.γ_pos
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  have g : 0 < 1 / p.γ - 1 := by rw [sub_pos, lt_div_iff₀ hγ]; linarith
  have hanti : StrictAnti fun y => Real.exp y * p.Esrc y / p.ρ := by
    intro a b hab
    simp only [S_eq]
    have : Real.exp (-(1 / p.γ - 1) * b) < Real.exp (-(1 / p.γ - 1) * a) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    gcongr
  have hbot : Tendsto (Wtfun w) atBot atTop := by
    have h1 : Tendsto (fun y => Real.exp (-(1 / p.γ - 1) * y)) atBot atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_const_mul_atTop_of_neg (neg_neg_of_pos g)).mpr tendsto_id)
    exact ((h.T_bot hX).pos_mul_atTop (one_div_pos.mpr p.QInf_pos') h1).congr
      fun y => (Wt_eq y).symm
  have hle : ∀ y, w y + v y ≤ 0 := by
    intro y
    have h1 := deriv_nonpos_of_level (fun y => (h.dWt y).differentiableAt) hanti
      (fun y hy => h.Wt_min hX hy) (fun y hy => h.Wt_max hX hy) (left_of_atTop hbot)
      (right_of_lt (h.Wt_top hX hγ1) fun y => mul_pos (Real.exp_pos y) (h.pos hX y)) y
    rw [(h.dWt y).deriv] at h1
    have := Real.exp_pos y
    by_contra hn; push Not at hn
    nlinarith
  by_contra hn; push Not at hn
  have h0 : w y + v y = 0 := le_antisymm (hle y) (by linarith)
  have hJ : ∀ y, HasDerivAt (fun y => w y + v y) (v y + p.a2 X w v y) y := fun y =>
    (h.sol.dw y).add (h.sol.d2 y)
  have hmax : IsLocalMax (fun y => w y + v y) y :=
    Eventually.of_forall fun z => by show _ ≤ w y + v y; rw [h0]; exact hle z
  have h1 := hmax.hasDerivAt_eq_zero (hJ y)
  exact not_isLocalMax (Eventually.of_forall hJ) h1 (h.J1_dd hX h0 h1)
    (mul_pos (div_pos (mul_pos hρ (h.pos hX y)) (hX.b_pos y)) g) hmax

/-- `γ > 1`: `w' > -w`. -/
theorem neg_lt_of_one_lt (hγ1 : 1 < p.γ) (y : ℝ) : -w y < v y := by
  have hγ := p.γ_pos
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  have g : 0 < 1 - 1 / p.γ := by rw [sub_pos, div_lt_iff₀ hγ]; linarith
  have hanti : StrictAnti fun y => -(Real.exp y * p.Esrc y / p.ρ) := by
    intro a b hab
    simp only [S_eq]
    have : Real.exp (-(1 / p.γ - 1) * a) < Real.exp (-(1 / p.γ - 1) * b) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have h2 := div_lt_div_of_pos_right this hρ
    linarith
  have hbot : Tendsto (fun y => -Wtfun w y) atBot (𝓝 0) := by
    have h1 := ((h.T_bot hX).mul (exp_bot g)).neg
    rw [mul_zero, neg_zero] at h1
    refine h1.congr fun y => ?_
    rw [Wt_eq]; congr 3; ring
  obtain ⟨K, hK, hK1, hG⟩ := p.exists_K
  obtain ⟨hQ, hT⟩ := h.T_top_large hX hK hG (hK1.trans hγ1)
  have htop : Tendsto (Wtfun w) atTop atTop := by
    have h1 : Tendsto (fun y => Real.exp (-(1 / p.γ - 1) * y)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((tendsto_const_mul_atTop_of_pos (by linarith)).mpr tendsto_id)
    exact (hT.pos_mul_atTop (one_div_pos.mpr hQ) h1).congr fun y => (Wt_eq y).symm
  have hle : ∀ y, 0 ≤ w y + v y := by
    intro y
    have h1 := deriv_nonpos_of_level (f := fun y => -Wtfun w y)
      (g := fun y => -(Real.exp y * p.Esrc y / p.ρ)) (fun y => (h.dWt y).neg.differentiableAt) hanti
      (fun y hy => neg_le_neg (h.Wt_max hX (by simpa using hy.neg)))
      (fun y hy => neg_le_neg (h.Wt_min hX (by simpa using hy.neg)))
      (left_of_tendsto hbot fun y => neg_neg_of_pos
        (div_pos (mul_pos (Real.exp_pos y) (p.Esrc_pos y)) hρ))
      (fun y₀ hy _ => by
        obtain ⟨z, h1, h2⟩ := ((htop.eventually_gt_atTop (Wtfun w y₀)).and
          (eventually_gt_atTop y₀)).exists
        have := hy z h2
        linarith) y
    have h3 : deriv (fun y => -Wtfun w y) y = _ := (h.dWt y).neg.deriv
    rw [h3] at h1
    have := Real.exp_pos y
    by_contra hn; push Not at hn
    nlinarith
  by_contra hn; push Not at hn
  have h0 : w y + v y = 0 := le_antisymm (by linarith) (hle y)
  have hJ : ∀ y, HasDerivAt (fun y => w y + v y) (v y + p.a2 X w v y) y := fun y =>
    (h.sol.dw y).add (h.sol.d2 y)
  have hmin : IsLocalMin (fun y => w y + v y) y :=
    Eventually.of_forall fun z => by show w y + v y ≤ _; rw [h0]; exact hle z
  have h1 := hmin.hasDerivAt_eq_zero (hJ y)
  exact not_isLocalMin (Eventually.of_forall hJ) h1 (h.J1_dd hX h0 h1)
    (mul_neg_of_pos_of_neg (div_pos (mul_pos hρ (h.pos hX y)) (hX.b_pos y)) (by linarith)) hmin

end WSol
end Params
end KV
#print axioms KV.Params.WSol.neg_lt_of_one_lt
#print axioms KV.Params.WSol.lt_neg_of_lt_one
#print axioms KV.Params.WSol.lt_of_one_lt
#print axioms KV.Params.WSol.gt_of_lt_one
