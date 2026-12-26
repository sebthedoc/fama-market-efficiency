import KV.Bounds

/-!
# `exists_isW`: for every `X` with `IsX` there is a `w` with `IsW`, for all parameters

Here: smoothness, the case `γ = 1`, and the limits of `R = -w/w'` at both ends.
-/

open Filter Topology Set

namespace KV

/-- If `f` converges at `+∞` and `|f''| ≤ C (|f'| + 1)` there, then `f' → 0`. -/
lemma deriv_to_zero_top {f f₁ f₂ : ℝ → ℝ} {L C Y₀ : ℝ} (d : ∀ y, HasDerivAt f (f₁ y) y)
    (d₁ : ∀ y, HasDerivAt f₁ (f₂ y) y) (hL : Tendsto f atTop (𝓝 L)) (hC : 0 < C)
    (hb : ∀ y ≥ Y₀, |f₂ y| ≤ C * (|f₁ y| + 1)) : Tendsto f₁ atTop (𝓝 0) := by
  have key : ∀ (g g₁ g₂ : ℝ → ℝ) (M : ℝ), (∀ y, HasDerivAt g (g₁ y) y) →
      (∀ y, HasDerivAt g₁ (g₂ y) y) → Tendsto g atTop (𝓝 M) →
      (∀ y ≥ Y₀, |g₂ y| ≤ C * (|g₁ y| + 1)) → ∀ ε > 0, ε ≤ 1 → ∀ᶠ y in atTop, g₁ y < ε := by
    intro g g₁ g₂ M e e₁ hg hu ε hε hε1
    set τ := ε / (12 * C) with hτ
    have hτ0 : 0 < τ := by positivity
    have hτC : 3 * C * τ = ε / 4 := by rw [hτ]; field_simp; ring
    obtain ⟨Y, hY⟩ := (Metric.tendsto_atTop.mp hg) (τ * ε / 8) (by positivity)
    filter_upwards [eventually_ge_atTop (max Y Y₀)] with y hy
    by_contra hn; push Not at hn
    have y1 := (le_max_left _ _).trans hy
    have y2 := (le_max_right _ _).trans hy
    have hl : ∀ t, HasDerivAt (fun t => g₁ t - (3 * ε / 4 - 3 * C * (t - y))) (g₂ t + 3 * C) t := by
      intro t
      have h1 := (((hasDerivAt_id t).sub_const y).const_mul (3 * C)).const_sub (3 * ε / 4)
      exact ((e₁ t).sub h1).congr_deriv (by ring)
    have h1 := stay_pos_Icc (G := fun t => g₁ t - (3 * ε / 4 - 3 * C * (t - y))) (a := y) (b := y + τ)
      (fun t _ => (hl t).continuousAt.continuousWithinAt)
      (by simp only [sub_self, mul_zero, sub_zero]; linarith)
      (fun t ht ht2 h0 _ => by
        refine ⟨_, ?_, hl t⟩
        have t1 : 0 ≤ 3 * C * (t - y) := by have := ht.le; have : 0 ≤ t - y := by linarith
                                            positivity
        have t2 : 3 * C * (t - y) ≤ 3 * C * τ := by gcongr; linarith
        have t3 : 0 ≤ g₁ t := by linarith
        have t4 : g₁ t < 1 := by linarith
        have t5 := (abs_le.mp (hu t (by linarith))).1
        rw [abs_of_nonneg t3] at t5
        nlinarith)
    have h2 : ∀ t ∈ Icc y (y + τ), ε / 2 < g₁ t := fun t ht => by
      have := h1 t ht.1 ht.2
      have : 3 * C * (t - y) ≤ 3 * C * τ := by gcongr; linarith [ht.2]
      linarith
    obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope g g₁ (show y < y + τ by linarith)
      (fun t _ => (e t).continuousAt.continuousWithinAt) (fun t _ => e t)
    have h3 := h2 s ⟨hs.1.le, hs.2.le⟩
    rw [hse, add_sub_cancel_left, lt_div_iff₀ hτ0] at h3
    have h4 := abs_lt.mp (by simpa [Real.dist_eq] using hY y y1)
    have h5 := abs_lt.mp (by simpa [Real.dist_eq] using hY (y + τ) (by linarith))
    nlinarith [h4.1, h4.2, h5.1, h5.2, mul_pos hτ0 hε]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have k1 := key f f₁ f₂ L d d₁ hL hb _ hm (min_le_right _ _)
  have k2 := key (fun y => -f y) (fun y => -f₁ y) (fun y => -f₂ y) (-L) (fun y => (d y).neg)
    (fun y => (d₁ y).neg) hL.neg (fun y hy => by simpa using hb y hy) _ hm (min_le_right _ _)
  filter_upwards [k1, k2] with y h1 h2
  have := min_le_left ε 1
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

/-- The solution of (W), with the explicit one for `γ = 1`. -/
theorem exists_WSol (hX : p.IsX X) :
    ∃ w v, p.WSol X w v ∧ (p.γ = 1 → ∀ y, w y = p.Esrc y / p.ρ ∧ v y = -w y) := by
  have hρ : 0 < p.ρ := p.r_pos.trans p.r_lt_ρ
  by_cases hγ : p.γ = 1
  · refine ⟨fun y => p.Esrc y / p.ρ, fun y => -(p.Esrc y / p.ρ), ⟨⟨fun y => ?_, fun y => ?_⟩,
      fun y => (div_pos (p.Esrc_pos y) hρ).le, 1 / p.ρ, 0, by positivity, le_rfl, fun y => ?_⟩,
      fun _ y => ⟨rfl, rfl⟩⟩
    · refine ((p.hasDerivAt_E y).div_const p.ρ).congr_deriv ?_
      rw [hγ]; ring
    · refine ((p.hasDerivAt_E y).div_const p.ρ).neg.congr_deriv ?_
      have : p.r * (p.Esrc y / p.ρ) - (p.ρ - p.r) * -(p.Esrc y / p.ρ) - p.Esrc y = 0 := by
        field_simp; ring
      rw [this, hγ]; ring
    · unfold Uf; rw [← Esrc_eq]; exact le_of_eq (by ring)
  · obtain ⟨w, v, c₁, c₂, H, h1, h2, hU⟩ := exists_between hX
    exact ⟨w, v, ⟨H, fun y => (hU y).1, c₁, c₂, h1, h2, fun y => (hU y).2⟩, fun h => absurd h hγ⟩

lemma LSol.contDiff (hX : p.IsX X) (H : p.LSol X p.Esrc w v) : ContDiff ℝ 3 w ∧ ContDiff ℝ 3 v := by
  have hE : ContDiff ℝ 2 p.Esrc := by unfold Esrc; fun_prop
  have step : ∀ n : ℕ, n ≤ 2 → ContDiff ℝ n w ∧ ContDiff ℝ n v →
      ContDiff ℝ (n + 1 : ℕ) w ∧ ContDiff ℝ (n + 1 : ℕ) v := by
    intro n hn ⟨h1, h2⟩
    have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    have h3 : ContDiff ℝ n (p.a2 X w v) := by
      unfold a2
      exact h2.neg.add ((((contDiff_const.mul h1).sub (contDiff_const.mul h2)).sub
        (hE.of_le hn')).div (hX.b_cd.of_le hn') fun y => (hX.b_pos y).ne')
    have e1 : deriv w = v := funext fun y => (H.dw y).deriv
    have e2 : deriv v = p.a2 X w v := funext fun y => (H.d2 y).deriv
    push_cast
    constructor
    · exact contDiff_succ_iff_deriv.mpr ⟨fun y => (H.dw y).differentiableAt, by simp, e1 ▸ h2⟩
    · exact contDiff_succ_iff_deriv.mpr ⟨fun y => (H.d2 y).differentiableAt, by simp, e2 ▸ h3⟩
  have h0 : ContDiff ℝ (0 : ℕ) w ∧ ContDiff ℝ (0 : ℕ) v := by
    constructor <;> refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y => ?_)
    · exact (H.dw y).continuousAt
    · exact (H.d2 y).continuousAt
  have := step 2 le_rfl (step 1 (by norm_num) (step 0 (by norm_num) h0))
  exact_mod_cast this

lemma bE_bot (hX : p.IsX X) : Tendsto (fun y => p.bfun X y * p.Esrc y) atBot (𝓝 0) := by
  obtain ⟨C₀, hC₀, hb⟩ := hX.b_rate
  have l := (exp_bot (one_div_pos.mpr p.γ_pos)).const_mul C₀
  rw [mul_zero] at l
  refine squeeze_zero' (Eventually.of_forall fun y =>
    mul_nonneg (hX.b_pos y).le (p.Esrc_pos y).le) (hb.mono fun y hy => ?_) l
  calc p.bfun X y * p.Esrc y ≤ C₀ * Real.exp (2 * y / p.γ) * p.Esrc y :=
        mul_le_mul_of_nonneg_right hy (p.Esrc_pos y).le
    _ = _ := by unfold Esrc; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma e_E (y : ℝ) : Real.exp (1 / p.γ * y) * p.Esrc y = 1 := by
  rw [Esrc_eq, ← Real.exp_add, show 1 / p.γ * y + -(1 / p.γ) * y = 0 by ring, Real.exp_zero]

namespace WSol
variable (hX : p.IsX X) (h : p.WSol X w v)
include hX h

/-- `w - E/Q_∞ → 0` at `-∞` (stronger than the limit of `T`; used for the limit of `F`). -/
theorem w_sub_bot : Tendsto (fun y => w y - p.Esrc y / p.QInf) atBot (𝓝 0) := by
  have hγ := p.γ_pos; have hr := p.r_pos; have hd := p.dr_pos
  obtain ⟨δ, h0, h1⟩ := _root_.exists_between
    (show 0 < min (1 / p.γ) (p.r / (p.ρ - p.r)) by positivity)
  have h2 := lt_min_iff.mp h1
  obtain ⟨C, Y, hC, hr⟩ := h.rate hX h0 h2.1 (by have := h2.2; rw [lt_div_iff₀ hd] at this; linarith)
  have l := (exp_bot h0).const_mul C
  rw [mul_zero] at l
  exact squeeze_zero_norm' ((eventually_le_atBot Y).mono hr) l

/-- `w' + E/(γ Q_∞) → 0` at `-∞`. -/
theorem v_bot : Tendsto (fun y => v y + p.Esrc y / (p.γ * p.QInf)) atBot (𝓝 0) := by
  have hγ := p.γ_pos; have hd := p.dr_pos; have hQ := p.QInf_pos'
  have l0 := h.w_sub_bot hX
  set s : ℝ → ℝ := fun y => p.r * (w y - p.Esrc y / p.QInf)
    + (p.γ - 1) / (p.γ ^ 2 * p.QInf) * (p.bfun X y * p.Esrc y) with hs
  have ls : Tendsto s atBot (𝓝 0) := by
    have := (l0.const_mul p.r).add ((bE_bot hX).const_mul ((p.γ - 1) / (p.γ ^ 2 * p.QInf)))
    rwa [mul_zero, mul_zero, add_zero] at this
  have hid : ∀ y, p.bfun X y * (p.a2 X w v y - p.Esrc y / (p.γ ^ 2 * p.QInf))
      = -(p.bfun X y + (p.ρ - p.r)) * (v y + p.Esrc y / (p.γ * p.QInf)) + s y := by
    intro y
    have hb := (hX.b_pos y).ne'
    have hr : p.r = p.QInf - (p.ρ - p.r) / p.γ := by unfold QInf; ring
    have e : p.bfun X y * p.a2 X w v y
        = -(p.bfun X y * v y) + (p.r * w y - (p.ρ - p.r) * v y - p.Esrc y) := by
      unfold a2; field_simp
    rw [mul_sub, e, hs]
    simp only
    have e2 : p.r * (p.Esrc y / p.QInf) = p.Esrc y - (p.ρ - p.r) * p.Esrc y / (p.γ * p.QInf) := by
      nth_rewrite 1 [hr]; field_simp
    have e3 : p.bfun X y * (p.Esrc y / (p.γ ^ 2 * p.QInf)) = p.bfun X y * (p.Esrc y / (p.γ * p.QInf))
        - (p.γ - 1) / (p.γ ^ 2 * p.QInf) * (p.bfun X y * p.Esrc y) := by field_simp; ring
    rw [e3]
    linear_combination e2
  obtain ⟨Y₀, hY₀⟩ := eventually_atBot.mp (l0.eventually (Metric.ball_mem_nhds 0 one_pos))
  refine deriv_to_zero_bot (h := fun y => w y - p.Esrc y / p.QInf) (M := 1) (Y₀ := Y₀)
    (h₂ := fun y => p.a2 X w v y - p.Esrc y / (p.γ ^ 2 * p.QInf)) (fun y => ?_) (fun y => ?_)
    (fun y hy => by have := hY₀ y hy; rw [Real.dist_eq, sub_zero] at this; exact this.le)
    (fun ε hε => ?_) (fun ε hε => ?_)
  · refine ((h.sol.dw y).sub ((p.hasDerivAt_E y).div_const p.QInf)).congr_deriv ?_
    field_simp; ring
  · refine ((h.sol.d2 y).add ((p.hasDerivAt_E y).div_const (p.γ * p.QInf))).congr_deriv ?_
    field_simp; ring
  · obtain ⟨Y, hY⟩ := eventually_atBot.mp (ls.eventually (gt_mem_nhds
      (show 0 < (p.ρ - p.r) * ε by positivity)))
    refine ⟨Y, fun y hy hh => ?_⟩
    have hb := hX.b_pos y
    have h1 := hY y hy
    have h2 := hid y
    have h3 : (p.bfun X y + (p.ρ - p.r)) * ε
        ≤ (p.bfun X y + (p.ρ - p.r)) * (v y + p.Esrc y / (p.γ * p.QInf)) := by gcongr
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hb.le hn, mul_pos hb hε]
  · obtain ⟨Y, hY⟩ := eventually_atBot.mp (ls.eventually (lt_mem_nhds
      (show -((p.ρ - p.r) * ε) < 0 by have := mul_pos hd hε; linarith)))
    refine ⟨Y, fun y hy hh => ?_⟩
    have hb := hX.b_pos y
    have h1 := hY y hy
    have h2 := hid y
    have h3 : (p.bfun X y + (p.ρ - p.r)) * (v y + p.Esrc y / (p.γ * p.QInf))
        ≤ (p.bfun X y + (p.ρ - p.r)) * -ε := by gcongr
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hn), mul_pos hb hε,
      mul_nonpos_of_nonneg_of_nonpos hb.le hn]

omit hX h in
/-- `R` from the limits of `T` and of `e^{y/γ} w'`. -/
lemma R_of {l : Filter ℝ} {L : ℝ} (hL : 0 < L) (h1 : Tendsto (p.Tfun w) l (𝓝 L))
    (h2 : Tendsto (fun y => Real.exp (1 / p.γ * y) * v y) l (𝓝 (-(L / p.γ)))) :
    Tendsto (fun y => -w y / v y) l (𝓝 p.γ) := by
  have hγ := p.γ_pos
  have h3 := (h1.neg).div h2 (neg_ne_zero.mpr (div_pos hL hγ).ne')
  have e : -L / -(L / p.γ) = p.γ := by field_simp
  rw [e] at h3
  refine h3.congr fun y => ?_
  simp only [Pi.div_apply]
  rw [Tfun_eq, ← mul_neg, mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem R_bot : Tendsto (fun y => -w y / v y) atBot (𝓝 p.γ) := by
  have hγ := p.γ_pos; have hQ := p.QInf_pos'
  refine R_of (one_div_pos.mpr hQ) (h.T_bot hX) ?_
  have h1 := ((exp_bot (one_div_pos.mpr hγ)).mul (h.v_bot hX)).sub_const (1 / p.QInf / p.γ)
  rw [mul_zero, zero_sub] at h1
  refine h1.congr fun y => ?_
  have := p.e_E y
  have e : 1 / p.QInf / p.γ = 1 / (p.γ * p.QInf) := by field_simp
  rw [e]
  linear_combination (1 / (p.γ * p.QInf)) * this

theorem R_top_large {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hKγ : K < p.γ) :
    Tendsto (fun y => -w y / v y) atTop (𝓝 p.γ) := by
  have hγ := p.γ_pos; have hd := p.dr_pos
  obtain ⟨hQ, hT⟩ := h.T_top_large hX hK hG hKγ
  have hb0 := hX.b_pos 0
  have dT : ∀ y, HasDerivAt (p.Tfun w) (Real.exp (1 / p.γ * y) * (v y + w y / p.γ)) y := by
    intro y
    have e1 := (hasDerivAt_ex (-(1 / p.γ)) y).mul (h.sol.dw y)
    rw [neg_neg] at e1
    have e2 : p.Tfun w = fun y => Real.exp (1 / p.γ * y) * w y := funext Tfun_eq
    rw [e2]
    exact e1.congr_deriv (by ring)
  have ddT : ∀ y, HasDerivAt (fun y => Real.exp (1 / p.γ * y) * (v y + w y / p.γ))
      (Real.exp (1 / p.γ * y) * (p.a2 X w v y + 2 * v y / p.γ + w y / p.γ ^ 2)) y := by
    intro y
    have e1 := (hasDerivAt_ex (-(1 / p.γ)) y).mul ((h.sol.d2 y).add ((h.sol.dw y).div_const p.γ))
    rw [neg_neg] at e1
    refine e1.congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp; ring
  have hκ : Tendsto (fun y => p.kappa X y * p.Tfun w y - 1) atTop (𝓝 0) := by
    have h1 : Tendsto (p.kappa X) atTop (𝓝 p.Q0) := by
      have := ((hX.b_top.mul_const (p.γ - 1)).div_const (p.γ ^ 2)).const_add p.QInf
      have e : p.QInf + p.binf * (p.γ - 1) / p.γ ^ 2 = p.Q0 := by unfold Q0 QInf binf; ring
      rw [e] at this
      exact this
    have := (h1.mul hT).sub_const 1
    rwa [mul_one_div_cancel hQ.ne', sub_self] at this
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((hκ.eventually (Metric.ball_mem_nhds 0 one_pos)).and
    (eventually_ge_atTop 0))
  have hC : 0 < |1 - 2 / p.γ| + (p.ρ - p.r) / p.bfun X 0 + 1 / p.bfun X 0 := by positivity
  have h0 := deriv_to_zero_top (Y₀ := Y) dT ddT hT hC (fun y hy => by
    obtain ⟨h1, h2⟩ := hY y hy
    rw [Real.dist_eq, sub_zero] at h1
    have hb := hX.b_pos y
    have hbb : p.bfun X 0 ≤ p.bfun X y := hX.b_mono.monotone h2
    set f1 := Real.exp (1 / p.γ * y) * (v y + w y / p.γ) with hf1
    have e : Real.exp (1 / p.γ * y) * (p.a2 X w v y + 2 * v y / p.γ + w y / p.γ ^ 2)
        = -((1 - 2 / p.γ) * f1) - (p.ρ - p.r) / p.bfun X y * f1
          + (p.kappa X y * p.Tfun w y - 1) / p.bfun X y := by
      have e0 : Real.exp (1 / p.γ * y) * (p.a2 X w v y + 2 * v y / p.γ + w y / p.γ ^ 2)
          = -((1 - 2 / p.γ) * f1) - (p.ρ - p.r) / p.bfun X y * f1
            + (p.kappa X y * p.Tfun w y - Real.exp (1 / p.γ * y) * p.Esrc y) / p.bfun X y := by
        rw [hf1, Tfun_eq]
        unfold a2 kappa
        generalize Real.exp (1 / p.γ * y) = e
        field_simp
        ring
      rwa [p.e_E y] at e0
    rw [e]
    have a1 : |-((1 - 2 / p.γ) * f1)| = |1 - 2 / p.γ| * |f1| := by rw [abs_neg, abs_mul]
    have a2 : |(p.ρ - p.r) / p.bfun X y * f1| ≤ (p.ρ - p.r) / p.bfun X 0 * |f1| := by
      rw [abs_mul, abs_of_pos (div_pos hd hb)]; gcongr
    have a3 : |(p.kappa X y * p.Tfun w y - 1) / p.bfun X y| ≤ 1 / p.bfun X 0 := by
      rw [abs_div, abs_of_pos hb]; gcongr
    have a4 := abs_add_le (-((1 - 2 / p.γ) * f1) - (p.ρ - p.r) / p.bfun X y * f1)
      ((p.kappa X y * p.Tfun w y - 1) / p.bfun X y)
    have a5 := abs_sub (-((1 - 2 / p.γ) * f1)) ((p.ρ - p.r) / p.bfun X y * f1)
    have b1 : 0 ≤ |1 - 2 / p.γ| := abs_nonneg _
    have b2 : 0 ≤ (p.ρ - p.r) / p.bfun X 0 := by positivity
    have b3 : 0 ≤ 1 / p.bfun X 0 * |f1| := by positivity
    nlinarith)
  refine R_of (one_div_pos.mpr hQ) hT ?_
  have h1 := h0.sub (hT.div_const p.γ)
  rw [zero_sub] at h1
  refine h1.congr fun y => ?_
  rw [Tfun_eq]; ring

theorem R_top_small {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hKγ : p.γ ≤ K) (hK1 : K < 1) :
    Tendsto (fun y => -w y / v y) atTop (𝓝 K) := by
  have hγ := p.γ_pos; have hd := p.dr_pos; have hr := p.r_pos
  have hγ1 : p.γ < 1 := hKγ.trans_lt hK1
  have hB := p.binf_pos
  obtain ⟨-, hT⟩ := h.T_top_le hX hK hG hKγ
  have hQ : Tendsto (p.Qf w) atTop (𝓝 0) := hT.inv_tendsto_atTop.congr fun y => (Qf_eq y).symm
  -- `V = -w'/w = 1/R`
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ, ∀ y, V y = -v y / w y := ⟨_, fun _ => rfl⟩
  have V1 : ∀ y, 1 < V y := fun y => by
    rw [hV, lt_div_iff₀ (h.pos hX y)]; linarith [h.lt_neg_of_lt_one hX hγ1 y]
  have V2 : ∀ y, V y < 1 / p.γ := fun y => by
    rw [hV, div_lt_iff₀ (h.pos hX y)]
    have := h.gt_of_lt_one hX hγ1 y
    have e : 1 / p.γ * w y = w y / p.γ := by ring
    linarith
  have dV : ∀ y, HasDerivAt V ((p.ch (p.bfun X y) (V y) + p.Qf w y) / p.bfun X y) y := by
    intro y
    have hw := (h.pos hX y).ne'; have hb := (hX.b_pos y).ne'
    have e : V = fun y => -v y / w y := funext hV
    rw [e]
    refine ((h.sol.d2 y).neg.div (h.sol.dw y) hw).congr_deriv ?_
    unfold ch a2 Qf
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hlim : Tendsto V atTop (𝓝 (1 / K)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev1 := (hX.b_top.const_sub p.binf).div_const (p.γ ^ 2)
    rw [sub_self, zero_div] at hev1
    have hε4 : 0 < ε / 4 * p.binf := by positivity
    obtain ⟨Y, hY⟩ := eventually_atTop.mp ((hev1.eventually (gt_mem_nhds hε4)).and
      (hQ.eventually (gt_mem_nhds hε4)))
    have low : ∀ y ≥ Y, 1 / K + ε / 2 ≤ V y →
        ε / 4 ≤ (p.ch (p.bfun X y) (V y) + p.Qf w y) / p.bfun X y := by
      intro y hy hVy
      have hb := hX.b_pos y; have hbl := hX.b_lt y
      have v1 := V1 y; have v2 := V2 y
      have q0 := h.Q_pos hX y
      have b1 := (hY y hy).1
      have c1 : ε / 2 * p.binf ≤ p.ch p.binf (V y) := by
        rw [ch_binf hK hG]
        have : p.binf ≤ p.binf * V y + p.r * K := by nlinarith [mul_pos hr hK]
        exact mul_le_mul (by linarith) this hB.le (by linarith)
      have c2 : p.ch p.binf (V y) - p.ch (p.bfun X y) (V y)
          = (p.binf - p.bfun X y) * (V y ^ 2 - V y) := by unfold ch; ring
      have c3 : (p.binf - p.bfun X y) * (V y ^ 2 - V y) ≤ (p.binf - p.bfun X y) / p.γ ^ 2 := by
        have : V y ^ 2 - V y ≤ 1 / p.γ ^ 2 := by
          have : V y ^ 2 ≤ (1 / p.γ) ^ 2 := by gcongr
          rw [one_div_pow] at this; linarith
        calc _ ≤ (p.binf - p.bfun X y) * (1 / p.γ ^ 2) := by
              have := sub_nonneg.mpr hbl.le; gcongr
          _ = _ := by ring
      rw [le_div_iff₀ hb]
      have : ε / 4 * p.bfun X y ≤ ε / 4 * p.binf := by gcongr
      linarith
    have high : ∀ y ≥ Y, V y ≤ 1 / K - ε / 2 →
        (p.ch (p.bfun X y) (V y) + p.Qf w y) / p.bfun X y ≤ -(ε / 4) := by
      intro y hy hVy
      have hb := hX.b_pos y; have hbl := hX.b_lt y
      have v1 := V1 y
      have c1 : p.ch p.binf (V y) ≤ -(ε / 2) * p.binf := by
        rw [ch_binf hK hG]
        have h1 : p.binf ≤ p.binf * V y + p.r * K := by nlinarith [mul_pos hr hK]
        have h2 : (V y - 1 / K) * (p.binf * V y + p.r * K)
            ≤ -(ε / 2) * (p.binf * V y + p.r * K) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        nlinarith
      have c2 := ch_le (p := p) hbl.le v1.le
      rw [div_le_iff₀ hb]
      have : ε / 4 * p.bfun X y ≤ ε / 4 * p.binf := by gcongr
      linarith [(hY y hy).2]
    filter_upwards [eventually_ge_atTop Y] with y hy
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra hn; push Not at hn
      have h1 := stay_pos (G := fun t => (1 / K - ε / 2) - V t) (a := y)
        (fun t _ => ((dV t).const_sub _).continuousAt.continuousWithinAt) (by linarith)
        (fun t ht h0 _ => ⟨_, by have := high t (by linarith) (by linarith); linarith,
          (dV t).const_sub _⟩)
      obtain ⟨t, -, ht⟩ := exists_lt_of_deriv_le (f := V) (a := y) (δ := ε / 4) (by linarith)
        (fun t _ => dV t) (fun t ht => high t (hy.trans ht) (by linarith [h1 t ht])) 1
      linarith [V1 t]
    · by_contra hn; push Not at hn
      have h1 := stay_pos (G := fun t => V t - (1 / K + ε / 2)) (a := y)
        (fun t _ => ((dV t).sub_const _).continuousAt.continuousWithinAt) (by linarith)
        (fun t ht h0 _ => ⟨_, by have := low t (by linarith) (by linarith); linarith,
          (dV t).sub_const _⟩)
      obtain ⟨t, -, ht⟩ := exists_lt_of_deriv_le (f := fun t => -V t) (a := y) (δ := ε / 4)
        (by linarith) (fun t _ => (dV t).neg)
        (fun t ht => neg_le_neg (low t (hy.trans ht) (by linarith [h1 t ht]))) (-(1 / p.γ))
      linarith [V2 t]
  have := hlim.inv₀ (one_div_pos.mpr hK).ne'
  rw [one_div, inv_inv] at this
  refine this.congr fun y => ?_
  rw [hV, inv_div, div_neg, neg_div]

end WSol

/-- For every solution of (X) there is a solution of (W), with all limits, for all parameters. The
second part gives `R` strictly between 1 and `γ`, and the third the limits used for `F`. -/
theorem exists_isW (hX : p.IsX X) : ∃ w, p.IsW X w ∧ p.WSol X w (deriv w) ∧
    (p.γ = 1 → ∀ y, w y = p.Esrc y / p.ρ) := by
  obtain ⟨w, v, h, h1⟩ := exists_WSol hX
  have ev : deriv w = v := funext fun y => (h.sol.dw y).deriv
  have ea : deriv v = p.a2 X w v := funext fun y => (h.sol.d2 y).deriv
  have hγ := p.γ_pos
  obtain ⟨K₀, k0, k1, kG⟩ := p.exists_K
  have uniq : ∀ K, 0 < K → p.G K = 0 → K < 1 := by
    intro K hK hG
    by_contra hn; push Not at hn
    have a1 := p.binf_pos; have a2 := p.dr_pos; have a3 := p.r_pos
    have := ch_binf hK hG 1
    unfold ch at this
    have h4 : 1 / K ≤ 1 := by rw [div_le_one hK]; exact hn
    have : 0 ≤ (1 - 1 / K) * (p.binf * 1 + p.r * K) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hneg : ∀ y, v y < 0 := by
    intro y
    have hw := h.pos hX y
    rcases lt_trichotomy p.γ 1 with hc | hc | hc
    · linarith [h.lt_neg_of_lt_one hX hc y]
    · linarith [(h1 hc y).2]
    · have := h.lt_of_one_lt hX hc y; have := div_pos hw hγ; linarith
  refine ⟨w, ⟨(h.sol.contDiff hX).1, h.pos hX, ?_, ?_, ?_, h.top, h.T_bot hX, ?_, ?_,
    ?_, ?_, ?_⟩, ev ▸ h, fun hc y => (h1 hc y).1⟩
  · rw [ev]; exact hneg
  · intro y
    have hb := (hX.b_pos y).ne'
    unfold EqW
    rw [ev, ea]
    change p.bfun X y * (p.a2 X w v y + v y) + (p.ρ - p.r) * v y - p.r * w y + p.Esrc y = 0
    unfold a2; field_simp; ring
  · have l1 : Tendsto p.Esrc atBot atTop := by
      have e : p.Esrc = fun y => Real.exp (-(1 / p.γ) * y) := funext Esrc_eq
      rw [e]
      exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg
        (neg_neg_of_pos (one_div_pos.mpr hγ))).mpr tendsto_id)
    refine ((h.T_bot hX).pos_mul_atTop (one_div_pos.mpr p.QInf_pos') l1).congr fun y => ?_
    rw [Tfun_eq, mul_right_comm, p.e_E, one_mul]
  · exact fun K a b c => (h.T_top_large hX a b c).2
  · exact fun K a b c => (h.T_top_le hX a b c).2
  · unfold Rfun; rw [ev]; exact h.R_bot hX
  · intro K a b c
    unfold Rfun; rw [ev]; exact h.R_top_small hX a b c.le (uniq K a b)
  · intro K a b c
    unfold Rfun; rw [ev]
    rcases eq_or_lt_of_le c with he | hlt
    · rw [← he]; exact h.R_top_small hX a b he.ge (uniq K a b)
    · exact h.R_top_large hX a b hlt

end Params
end KV
#print axioms KV.Params.exists_isW
