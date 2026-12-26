import KV.Unique1
import KV.NotMono2
import KV.ExistX5

/-!
# Uniqueness, part 2: the ends of `X`

UNIQUE.md, Sections 3 and 4: `Z = X - X₀` tends to 0 at `-∞` and to `α S/(2r)` at `+∞`.
-/

open Set Filter Topology

noncomputable section

namespace KV

/-- Lemma 1, first half. -/
lemma dich {Z Z1 : ℝ → ℝ} {Y e : ℝ} (dZ : ∀ y, HasDerivAt Z (Z1 y) y)
    (hcr : ∀ y ≤ Y, e ≤ Z y → Z1 y = 0 → ∃ c, 0 < c ∧ HasDerivAt Z1 c y) :
    (∀ᶠ y in atBot, Z y < e) ∨ ∀ᶠ y in atBot, e ≤ Z y := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  obtain ⟨p₂, hp2, hz2⟩ := frequently_atBot.mp h2 Y
  obtain ⟨s, hs, hzs⟩ := frequently_atBot.mp h1 p₂
  obtain ⟨p₁, hp1, hz1⟩ := frequently_atBot.mp h2 s
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hp1, hs⟩
    (fun y _ => (dZ y).continuousAt.continuousWithinAt : ContinuousOn Z (Icc p₁ p₂))
  have h3 : Z s ≤ Z m := hmax ⟨hp1, hs⟩
  have ham : p₁ < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
  have hmb : m < p₂ := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hl := hmax.isLocalMax (Icc_mem_nhds ham hmb)
  have h0 := hl.hasDerivAt_eq_zero (dZ m)
  obtain ⟨c, hc, h4⟩ := hcr m (hm.2.trans hp2) (hzs.trans h3) h0
  exact not_isLocalMax (Eventually.of_forall dZ) h0 h4 hc hl

/-- Lemma 1, second half. -/
lemma dich_mono {Z Z1 : ℝ → ℝ} {Y e : ℝ} (hZ1 : Continuous Z1)
    (hcr : ∀ y ≤ Y, e ≤ Z y → Z1 y = 0 → ∃ c, 0 < c ∧ HasDerivAt Z1 c y) (h : ∀ y ≤ Y, e ≤ Z y) :
    (∃ Y', ∀ y ≤ Y', Z1 y < 0) ∨ ∀ y ≤ Y, 0 ≤ Z1 y := by
  by_cases hc : ∀ y ≤ Y, 0 ≤ Z1 y
  · exact Or.inr hc
  · push Not at hc
    obtain ⟨a, ha, h1⟩ := hc
    refine Or.inl ⟨a, fun y hy => ?_⟩
    have := stay_pos_left (G := fun y => -Z1 y) (a := a) hZ1.neg.continuousOn (by linarith)
      (fun y hy h0 _ => by
        obtain ⟨c, hc, h2⟩ := hcr y (hy.le.trans ha) (h y (hy.le.trans ha)) (by linarith)
        exact ⟨-c, by linarith, h2.neg⟩) y hy
    linarith

section
variable {p : Params}

lemma P0_bot (p : Params) : Tendsto p.P0 atBot atTop := by
  have h1 : Tendsto (fun y : ℝ => Real.exp (-y / p.γ)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.atTop_div_const p.γ_pos)
  exact tendsto_atTop_add_const_right _ _
    (h1.atTop_div_const (mul_pos p.γ_pos p.QInf_pos))

/-- Lemma 2: if `Z' = P₀ - P` and `Z` is bounded far left, then `σ = S/(2P) → 0`. -/
lemma sigma_small {Z P s1 : ℝ → ℝ} {M m : ℝ} (hP : ∀ y, 0 < P y)
    (dZ : ∀ y, HasDerivAt Z (p.P0 y - P y) y)
    (ds : ∀ y, HasDerivAt (fun y => p.S / (2 * P y)) (s1 y) y)
    (hb : ∀ᶠ y in atBot, s1 y ≤ M - (p.ρ - p.r) * (p.P0 y - P y)) (hm : ∀ᶠ y in atBot, m ≤ Z y)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in atBot, p.S / (2 * P y) < δ := by
  have hd := sub_pos.mpr p.r_lt_ρ
  have hS := p.S_pos
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (hb.and (hm.and ((P0_bot p).eventually_ge_atTop
    (p.S / δ + 1 + (|M| + 1) / (p.ρ - p.r)))))
  have big : ∀ y ≤ Y, δ / 2 ≤ p.S / (2 * P y) → 1 + (|M| + 1) / (p.ρ - p.r) ≤ p.P0 y - P y := by
    intro y hy h
    have h1 := (hY y hy).2.2
    have h2 : P y ≤ p.S / δ := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hP y])] at h
      rw [le_div_iff₀ hδ]; linarith
    linarith
  have hq : 0 < (|M| + 1) / (p.ρ - p.r) := by positivity
  filter_upwards [eventually_le_atBot Y] with a ha
  by_contra hc
  push Not at hc
  have hall := stay_pos_left (G := fun y => p.S / (2 * P y) - δ / 2) (a := a)
    (fun y _ => ((ds y).sub_const _).continuousAt.continuousWithinAt) (by linarith)
    (fun y hy h0 _ => by
      refine ⟨_, ?_, (ds y).sub_const _⟩
      have h1 := big y (hy.le.trans ha) (by linarith)
      have h2 := (hY y (hy.le.trans ha)).1
      have h3 := mul_le_mul_of_nonneg_left h1 hd.le
      have h4 : (p.ρ - p.r) * (1 + (|M| + 1) / (p.ρ - p.r)) = (p.ρ - p.r) + (|M| + 1) := by
        field_simp
      linarith [le_abs_self M])
  obtain ⟨t, ht, h1⟩ := exists_lt_left (a := a) one_pos (fun y _ => dZ y)
    (fun y hy => by linarith [big y (hy.trans ha) (by linarith [hall y hy])]) m
  linarith [(hY t (ht.trans ha)).2.1]

namespace US
variable {w v a X P P1 : ℝ → ℝ} (h : US p w v a X P P1)
include h

lemma dZ (y : ℝ) : HasDerivAt (fun y => X y - p.X0 y) (p.P0 y - P y) y :=
  ((h.dX y).sub (p.hasDerivAt_X0 y)).congr_deriv (by ring)

/-- Equation (1) of UNIQUE.md. -/
lemma ds (y : ℝ) : HasDerivAt (fun y => p.S / (2 * P y))
    (p.r * (X y - p.X0 y) - p.S / (2 * P y) - (p.ρ - p.r) * (p.P0 y - P y)) y := by
  have hP := (h.P_pos y).ne'
  refine ((hasDerivAt_const y p.S).div ((h.dP y).const_mul 2) (by positivity)).congr_deriv ?_
  have h1 := h.eqX y
  have h2 := p.X0_id y
  have h3 : p.S / (2 * P y ^ 2) * (P y - P1 y) = p.S / (2 * P y)
      + (0 * (2 * P y) - p.S * (2 * P1 y)) / (2 * P y) ^ 2 := by field_simp; ring
  linarith

lemma dH (y : ℝ) : HasDerivAt (fun y => p.S / (2 * P y) + (p.ρ - p.r) * (X y - p.X0 y))
    (p.r * (X y - p.X0 y) - p.S / (2 * P y)) y :=
  ((h.ds y).add ((h.dZ y).const_mul _)).congr_deriv (by ring)

lemma s_pos (y : ℝ) : 0 < p.S / (2 * P y) :=
  div_pos p.S_pos (mul_pos two_pos (h.P_pos y))

/-- Equation (2): `Z''` at a critical point of `Z`. -/
lemma ddZ {y : ℝ} (h0 : p.P0 y - P y = 0) : HasDerivAt (fun y => p.P0 y - P y)
    (p.dP0 y - p.P0 y + 2 * p.P0 y ^ 2 / p.S * (p.r * (X y - p.X0 y))) y := by
  refine ((p.hasDerivAt_P0 y).sub (h.dP y)).congr_deriv ?_
  have hP : P y = p.P0 y := by linarith
  have h1 := h.eqX y
  have h2 := p.X0_id y
  have h3 := (p.P0_pos y).ne'
  have h4 := p.S_pos.ne'
  rw [hP] at h1
  have h5 : p.S / (2 * p.P0 y ^ 2) * (p.P0 y - P1 y) = p.r * (X y - p.X0 y) := by linarith
  rw [← h5]; field_simp; ring

/-- 4.1, upper half. -/
lemma Z_lt {e : ℝ} (he : 0 < e) : ∀ᶠ y in atBot, X y - p.X0 y < e := by
  have hr := p.r_pos; have hS := p.S_pos; have hγ := p.γ_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  obtain ⟨Y, hY⟩ := eventually_atBot.mp ((P0_bot p).eventually_gt_atTop
    (p.S * (1 + 1 / p.γ) / (2 * p.r * e)))
  have hcr : ∀ y ≤ Y, e ≤ X y - p.X0 y → p.P0 y - P y = 0 →
      ∃ c, 0 < c ∧ HasDerivAt (fun y => p.P0 y - P y) c y := by
    intro y hy hz h0
    refine ⟨_, ?_, h.ddZ h0⟩
    have h1 := hY y hy
    have hP := p.P0_pos y
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : 2 * p.P0 y ^ 2 / p.S * (p.r * e) ≤
        2 * p.P0 y ^ 2 / p.S * (p.r * (X y - p.X0 y)) := by gcongr
    have h3 : p.P0 y * (1 + 1 / p.γ) < 2 * p.P0 y ^ 2 / p.S * (p.r * e) := by
      have := mul_lt_mul_of_pos_left h1 (div_pos hP hS)
      calc p.P0 y * (1 + 1 / p.γ) = p.P0 y / p.S * (p.S * (1 + 1 / p.γ)) := by field_simp
        _ < _ := this
        _ = _ := by ring
    have h4 : p.dP0 y = -(p.P0 y / p.γ) + 1 / p.α / p.γ := by rw [p.dP0_eq]; ring
    have h5 : 0 < 1 / p.α / p.γ := by have := p.α_pos; positivity
    have h6 : p.P0 y * (1 + 1 / p.γ) = p.P0 y + p.P0 y / p.γ := by ring
    linarith
  rcases dich h.dZ hcr with h1 | h1
  · exact h1
  exfalso
  obtain ⟨Y₁, hY1⟩ := eventually_atBot.mp (h1.and (eventually_le_atBot Y))
  have hcont : Continuous fun y => p.P0 y - P y := continuous_iff_continuousAt.mpr fun y =>
    ((p.hasDerivAt_P0 y).sub (h.dP y)).continuousAt
  have hσ : ∀ᶠ y in atBot, p.S / (2 * P y) < p.r * e / 2 := by
    rcases dich_mono (Y := Y₁) (e := e) hcont (fun y hy => hcr y (hY1 y hy).2)
      (fun y hy => (hY1 y hy).1) with ⟨Y₂, h2⟩ | h2
    · filter_upwards [eventually_le_atBot Y₂, (P0_bot p).eventually_gt_atTop (p.S / (p.r * e))]
        with y hy h3
      have h4 := h2 y hy
      rw [div_lt_iff₀ (by positivity)] at h3
      rw [div_lt_iff₀ (by linarith [h.P_pos y])]
      have : p.P0 y * (p.r * e) < P y * (p.r * e) := by
        have : p.P0 y < P y := by linarith
        gcongr
      linarith
    · refine sigma_small (M := p.r * (X Y₁ - p.X0 Y₁)) (m := e) h.P_pos h.dZ h.ds ?_ h1
        (by positivity)
      filter_upwards [eventually_le_atBot Y₁] with y hy
      have h3 := mvt_ge (C := 0) hy (fun s _ => h.dZ s) (fun s hs => h2 s hs.2.le)
      have h4 := mul_le_mul_of_nonneg_left (show X y - p.X0 y ≤ X Y₁ - p.X0 Y₁ by linarith) hr.le
      linarith [h.s_pos y]
  obtain ⟨Y₃, hY3⟩ := eventually_atBot.mp (hσ.and h1)
  obtain ⟨t, ht, h5⟩ := exists_lt_left (a := Y₃) (show 0 < p.r * e / 2 by positivity)
    (fun y _ => h.dH y) (fun y hy => by
      have := mul_le_mul_of_nonneg_left (hY3 y hy).2 hr.le
      linarith [(hY3 y hy).1]) 0
  have h6 : 0 < (p.ρ - p.r) * (X t - p.X0 t) := mul_pos hd (by linarith [(hY3 t ht).2])
  linarith [h.s_pos t]

/-- 4.1, lower half. -/
lemma Z_gt {e : ℝ} (he : 0 < e) : ∀ᶠ y in atBot, -e < X y - p.X0 y := by
  have hr := p.r_pos; have hS := p.S_pos; have hα := p.α_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  have hcr : ∀ y ≤ (0:ℝ), e ≤ -(X y - p.X0 y) → -(p.P0 y - P y) = 0 →
      ∃ c, 0 < c ∧ HasDerivAt (fun y => -(p.P0 y - P y)) c y := by
    intro y _ hz h0
    refine ⟨_, ?_, (h.ddZ (by linarith)).neg⟩
    have h1 := p.phi_low y
    have h2 : 0 ≤ 2 * p.P0 y ^ 2 / p.S * (p.r * -(X y - p.X0 y)) := by
      have : 0 ≤ -(X y - p.X0 y) := by linarith
      positivity
    linarith
  rcases dich (Z := fun y => -(X y - p.X0 y)) (fun y => (h.dZ y).neg) hcr with h1 | h1
  · filter_upwards [h1] with y hy using by linarith
  exfalso
  obtain ⟨Y, hY⟩ := eventually_atBot.mp h1
  -- `H ≥ H(Y) + r e (Y - y)`
  have hH : ∀ y ≤ Y, p.S / (2 * P Y) + (p.ρ - p.r) * (X Y - p.X0 Y) + p.r * e * (Y - y)
      ≤ p.S / (2 * P y) := by
    intro y hy
    have h2 := mvt_le (C := -(p.r * e)) hy (fun s _ => h.dH s) (fun s hs => by
      have := mul_le_mul_of_nonneg_left (hY s hs.2.le) hr.le
      linarith [h.s_pos s])
    have h3 : (p.ρ - p.r) * (X y - p.X0 y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith [hY y hy])
    linarith
  have hlin : Tendsto (fun y => p.S / (2 * P Y) + (p.ρ - p.r) * (X Y - p.X0 Y)
      + p.r * e * (Y - y)) atBot atTop :=
    tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_left _ Y
      tendsto_neg_atBot_atTop).const_mul_atTop (mul_pos hr he) |>.congr fun y => by ring)
  obtain ⟨c, hc⟩ := h.F_bot
  obtain ⟨Y₂, hY2⟩ := eventually_atBot.mp ((hlin.eventually_ge_atTop (p.S * p.α)).and
    ((eventually_le_atBot Y).and (hc.eventually (gt_mem_nhds (lt_add_one c)))))
  have hPs : ∀ y ≤ Y₂, P y ≤ 1 / (2 * p.α) := by
    intro y hy
    have h2 := (hY2 y hy).1.trans (hH y (hY2 y hy).2.1)
    have hP := h.P_pos y
    rw [le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ (by positivity)]
    have : p.S * (P y * (2 * p.α)) ≤ p.S * 1 := by linarith
    exact le_of_mul_le_mul_left this hS
  obtain ⟨t, ht, h3⟩ := exists_lt_left (f := fun y => X y + y / p.α) (a := Y₂)
    (show 0 < 1 / (2 * p.α) by positivity)
    (fun y _ => (h.dX y).add ((hasDerivAt_id y).div_const p.α)) (fun y hy => by
      have h4 := hPs y hy
      have h5 : 1 / p.α = 1 / (2 * p.α) + 1 / (2 * p.α) := by field_simp; ring
      linarith) (-((c + 1) / p.α))
  have h4 := (hY2 t ht).2.2
  have h5 : X t + t / p.α = w t - (p.α * (w t - X t) - t) / p.α := by field_simp; ring
  have h6 : (p.α * (w t - X t) - t) / p.α < (c + 1) / p.α := by gcongr
  linarith [h.w_pos t]

theorem Z_bot : Tendsto (fun y => X y - p.X0 y) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h.Z_lt he, h.Z_gt he] with y h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨h2, h1⟩

/-- `σ → 0` at `-∞`. -/
theorem sigma_bot {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ y in atBot, p.S / (2 * P y) < δ := by
  refine sigma_small (M := p.r * 1) (m := -1) h.P_pos h.dZ h.ds ?_
    ((h.Z_gt one_pos).mono fun y hy => hy.le) hδ
  filter_upwards [h.Z_lt one_pos] with y hy
  have := mul_le_mul_of_nonneg_left hy.le p.r_pos.le
  linarith [h.s_pos y]

/-- 4.2. -/
theorem Z_top : Tendsto (fun y => X y - p.X0 y) atTop (𝓝 p.ZInf) := by
  have hr := p.r_pos; have hS := p.S_pos; have hα := p.α_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  have hE := Params.ZSol.tendsto_exp_top p
  obtain ⟨c, hc⟩ := h.F_top
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun y => X y - p.X0 y) atTop (𝓝 L) := by
    refine ⟨_, (((h.w_top.sub (hc.div_const p.α)).sub (hE.div_const p.QInf)).sub_const
      p.bInf).congr fun y => ?_⟩
    unfold Params.X0; field_simp; ring
  have hP0 : Tendsto p.P0 atTop (𝓝 (1 / p.α)) := by
    have := (hE.div_const (p.γ * p.QInf)).add_const (1 / p.α)
    rw [zero_div, zero_add] at this
    exact this
  set d := p.ρ - p.r with hdd
  set v₀ := p.r * L - d * (1 / p.α) with hv₀
  have hδ : 0 < d * p.S / 2 := by positivity
  set s := Real.sqrt (v₀ ^ 2 + 4 * (d * p.S / 2)) with hs
  have hs2 : s ^ 2 = v₀ ^ 2 + 4 * (d * p.S / 2) := Real.sq_sqrt (by positivity)
  have hsp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsv : -v₀ < s := by
    by_contra hn
    push Not at hn
    nlinarith
  set T := (v₀ + s) / 2 with hT
  have hTp : 0 < T := by linarith
  have h0 : v₀ + d * p.S / 2 / T - T = 0 := by
    have h1 : T ^ 2 = v₀ * T + d * p.S / 2 := by rw [hT]; linear_combination (1 / 4) * hs2
    have h2 : d * p.S / 2 / T = T - v₀ := by
      rw [div_eq_iff hTp.ne']; linear_combination -h1
    linarith
  have hσ : Tendsto (fun y => p.S / (2 * P y)) atTop (𝓝 T) := by
    refine attract (v := fun y => p.r * (X y - p.X0 y) - d * p.P0 y) hδ hTp h0 h.s_pos
      (fun y => (h.ds y).congr_deriv ?_) ((hL.const_mul p.r).sub (hP0.const_mul d))
    have := (h.P_pos y).ne'
    have e : d * p.S / 2 / (p.S / (2 * P y)) = d * P y := by field_simp
    rw [e]; ring
  have hP : Tendsto P atTop (𝓝 (p.S / 2 / T)) := by
    refine ((tendsto_const_nhds (x := p.S / 2)).div hσ hTp.ne').congr fun y => ?_
    have := (h.P_pos y).ne'
    simp only [Pi.div_apply]
    field_simp
  have hl := deriv_limit_zero h.dZ hL (hP0.sub hP)
  have hT2 : T = p.α * p.S / 2 := by
    have h1 : 1 / p.α = p.S / 2 / T := by linarith
    rw [div_eq_div_iff hα.ne' hTp.ne'] at h1
    linarith
  have h1 : d * p.S / 2 / T = d * (1 / p.α) := by rw [hT2]; field_simp
  have h2 : p.r * L = p.α * p.S / 2 := by rw [h1] at h0; linarith
  have h3 : L = p.ZInf := by
    unfold Params.ZInf
    rw [eq_div_iff (by positivity)]; linarith
  rwa [h3] at hL

end US
end
end KV
#print axioms KV.US.Z_bot
#print axioms KV.US.Z_top
