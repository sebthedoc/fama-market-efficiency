import KV.Main

/-!
# `A` is strictly decreasing whenever `γ ≤ ρ/r`, for every `z`

At a minimum of `-w'` equation (W) and its derivative give `E/(γ r) ≤ -w'`, and `-w' < w` gives
`-w' < E/(ρ + b)`. Both hold only if `ρ < γ r`. See THRESHOLD.md, section 2.
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

/-- `w' → -∞` at `-∞`. -/
lemma WSol.v_atBot (hX : p.IsX X) (h : p.WSol X w v) : Tendsto v atBot atBot := by
  have hγ := p.γ_pos
  have hQ := p.QInf_pos'
  have l1 : Tendsto p.Esrc atBot atTop := by
    have e : p.Esrc = fun y => Real.exp (-(1 / p.γ) * y) := funext Esrc_eq
    rw [e]
    exact Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_neg
      (neg_neg_of_pos (one_div_pos.mpr hγ))).mpr tendsto_id)
  have l2 : Tendsto (fun y => -(p.Esrc y / (p.γ * p.QInf))) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (l1.atTop_div_const (mul_pos hγ hQ))
  exact ((h.v_bot hX).add_atBot l2).congr fun y => by ring

/-- Where `w'' = 0`, the third derivative of `w` is positive, if `1 < γ` and `γ r ≤ ρ`. -/
lemma WSol.third_pos (hX : p.IsX X) (h : p.WSol X w v) (hγ : 1 < p.γ) (hr : p.γ * p.r ≤ p.ρ)
    {y : ℝ} (h0 : p.a2 X w v y = 0) :
    0 < (p.r - p.db X y) * v y + p.Esrc y / p.γ := by
  have g := p.γ_pos
  have hb := hX.b_pos y
  have hb' := p.db_pos hX y
  have hR := h.neg_lt_of_one_lt hX hγ y
  have hv : v y < 0 := by
    have := h.lt_of_one_lt hX hγ y; have := div_pos (h.pos hX y) g; linarith
  have e : p.Esrc y = p.r * w y - (p.ρ - p.r) * v y - p.bfun X y * v y := by
    unfold a2 at h0
    field_simp at h0
    linarith
  have h1 : p.ρ * -v y < p.Esrc y := by
    have := mul_pos p.r_pos (show 0 < w y + v y by linarith)
    have := mul_pos hb (neg_pos.mpr hv)
    nlinarith
  have h2 : p.r * -v y < p.Esrc y / p.γ := by
    rw [lt_div_iff₀ g]
    have := mul_le_mul_of_nonneg_right hr (neg_pos.mpr hv).le
    linarith
  have := mul_pos hb' (neg_pos.mpr hv)
  linarith

/-- `w'' > 0` for `1 < γ ≤ ρ/r`. -/
theorem WSol.w2_pos_ratio (hX : p.IsX X) (h : p.WSol X w v) (hγ : 1 < p.γ)
    (hr : p.γ * p.r ≤ p.ρ) (y₀ : ℝ) : 0 < p.a2 X w v y₀ := by
  by_contra hn
  push Not at hn
  have vc : Continuous v := continuous_iff_continuousAt.mpr fun y => (h.sol.d2 y).continuousAt
  -- the maximum of `w'` on `(-∞, y₀]`
  obtain ⟨Y, hY⟩ := eventually_atBot.mp ((h.v_atBot hX).eventually (eventually_lt_atBot (v y₀)))
  have hYy : Y ≤ y₀ := by
    by_contra hc; push Not at hc; exact lt_irrefl _ (hY y₀ hc.le)
  obtain ⟨y₁, hy₁, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hYy) vc.continuousOn
  have hmax : ∀ y ≤ y₁, v y ≤ v y₁ := by
    intro y hy
    rcases le_total Y y with hc | hc
    · exact hm ⟨hc, hy.trans hy₁.2⟩
    · exact ((hY y hc).le).trans (hm ⟨hYy, le_rfl⟩)
  have left : ∀ {D : ℝ}, HasDerivAt v D y₁ → 0 ≤ D := by
    intro D hD
    by_contra hc
    push Not at hc
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hD).mono_left
      (nhdsWithin_mono y₁ (fun y (hy : y < y₁) => hy.ne) : 𝓝[<] y₁ ≤ 𝓝[≠] y₁)
    obtain ⟨y, hy, hyl⟩ := ((h1.eventually (gt_mem_nhds hc)).and self_mem_nhdsWithin).exists
    have hyl' : y - y₁ < 0 := sub_neg.mpr hyl
    rw [slope_def_field, div_neg_iff] at hy
    rcases hy with hy | hy <;> linarith [hmax y (le_of_lt hyl), hy.1, hy.2]
  have a0 : p.a2 X w v y₁ = 0 := by
    refine le_antisymm ?_ (left (h.sol.d2 y₁))
    rcases eq_or_lt_of_le hy₁.2 with hc | hc
    · rw [hc]; exact hn
    · by_contra hc2
      push Not at hc2
      have h1 := (hasDerivAt_iff_tendsto_slope.mp (h.sol.d2 y₁)).mono_left
        (nhdsWithin_mono y₁ (fun y (hy : y₁ < y) => hy.ne') : 𝓝[>] y₁ ≤ 𝓝[≠] y₁)
      obtain ⟨y, hy, hyl⟩ := ((h1.eventually (lt_mem_nhds hc2)).and
        (Ioo_mem_nhdsGT hc)).exists
      rw [slope_def_field, div_pos_iff] at hy
      have := hm ⟨hy₁.1.trans hyl.1.le, hyl.2.le⟩
      simp only [mem_ofPred_eq] at this
      rcases hy with hy | hy <;> linarith [hy.1, hy.2, hyl.1]
  -- so `w''' > 0` there, `w'' < 0` just before, and `w'` was larger before
  have h3 := h.sol.d3 hX y₁
  have hpos := h.third_pos hX hγ hr a0
  have hb := hX.b_pos y₁
  have hD : 0 < -p.a2 X w v y₁ + (p.r * v y₁ - (p.ρ - p.r) * p.a2 X w v y₁
      + 1 / p.γ * p.Esrc y₁) / p.bfun X y₁
      - (p.a2 X w v y₁ + v y₁) * p.db X y₁ / p.bfun X y₁ := by
    rw [a0]
    have := div_pos hpos hb
    have e : ((p.r - p.db X y₁) * v y₁ + p.Esrc y₁ / p.γ) / p.bfun X y₁
        = -0 + (p.r * v y₁ - (p.ρ - p.r) * 0 + 1 / p.γ * p.Esrc y₁) / p.bfun X y₁
          - (0 + v y₁) * p.db X y₁ / p.bfun X y₁ := by ring
    rwa [← e]
  have h4 := (hasDerivAt_iff_tendsto_slope.mp h3).mono_left
    (nhdsWithin_mono y₁ (fun y (hy : y < y₁) => hy.ne) : 𝓝[<] y₁ ≤ 𝓝[≠] y₁)
  obtain ⟨l, hl, hls⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (h4.eventually (lt_mem_nhds hD))
  have hl' : l < y₁ := hl
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope v (p.a2 X w v)
    (show (l + y₁) / 2 < y₁ by linarith) vc.continuousOn (fun t _ => h.sol.d2 t)
  have h5 : 0 < slope (p.a2 X w v) y₁ c := hls ⟨by linarith [hc.1], hc.2⟩
  rw [slope_def_field, a0, sub_zero, div_pos_iff] at h5
  have h6 : p.a2 X w v c < 0 := by
    rcases h5 with h5 | h5
    · linarith [h5.2, hc.2]
    · exact h5.1
  rw [hce, div_neg_iff] at h6
  have := hmax ((l + y₁) / 2) (by linarith)
  rcases h6 with h6 | h6 <;> linarith [h6.1, h6.2]

/-- `A` is strictly decreasing for the constructed solution whenever `γ r ≤ ρ`. -/
theorem A_strictAnti_ratio (hX : p.IsX X) (hw : p.IsW X w) (h : p.WSol X w (deriv w))
    (hr : p.γ * p.r ≤ p.ρ) : StrictAntiOn (p.A (p.qOf w)) (Ioi 0) := by
  rcases le_or_gt p.γ 1 with hc | hc
  · exact A_strictAnti hX hw hc
  have hm : StrictMono (deriv w) := strictMono_of_deriv_pos fun y => by
    rw [(h.sol.d2 y).deriv]; exact h.w2_pos_ratio hX hc hr y
  intro a ha b hb hab
  rw [A_eq hw ha, A_eq hw hb]
  have h1 := hm (inv_lt hw hb (by rw [w_inv hw ha]; exact hab) : inv w b < inv w a)
  have h2 := hw.w'_neg (inv w a)
  have h3 := hw.w'_neg (inv w b)
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_neg_of_lt h2 h1

end Params

/-- For all parameters with `γ ≤ ρ/r` there is a solution with everything in the full statement and
`A` strictly decreasing, whatever `z` is. -/
theorem full_of_ratio (p : Params) (hr : p.γ * p.r ≤ p.ρ) : ∃ q F : ℝ → ℝ,
    p.IsSolution q F ∧ p.Monotone' q ∧ p.Limits q F ∧ Params.DerivLimits F ∧
      StrictAntiOn (p.A q) (Ioi 0) := by
  obtain ⟨X, hX⟩ := p.exists_isX
  obtain ⟨w, hw, h, -⟩ := Params.exists_isW hX
  exact ⟨p.qOf w, p.FOf X w, Params.isSolution hw hX, Params.monotone' hX hw h,
    Params.limits hw hX, Params.derivLimits hw hX, Params.A_strictAnti_ratio hX hw h hr⟩

/-- `fig1` (`r = 1/50, ρ = 1/25, γ = 2`) lies exactly on the line `γ = ρ/r`. -/
theorem fig1_A_strictAnti : ∃ q F : ℝ → ℝ, fig1.IsSolution q F ∧ StrictAntiOn (fig1.A q) (Ioi 0) := by
  obtain ⟨q, F, h1, -, -, -, h2⟩ := full_of_ratio fig1 (by norm_num [fig1])
  exact ⟨q, F, h1, h2⟩

end KV
#print axioms KV.full_of_ratio
#print axioms KV.fig1_A_strictAnti
