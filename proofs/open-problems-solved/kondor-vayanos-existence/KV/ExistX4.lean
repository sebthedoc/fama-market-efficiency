import KV.ExistX3

/-!
# Equation (X): monotonicity, limits at both ends, and `IsX`
-/

open Set Filter Topology

noncomputable section

namespace KV

namespace Params
variable {p : Params}

namespace ZSol
variable {Z P : ℝ → ℝ}

/-- `P'` along a solution. -/
def G (p : Params) (Z P : ℝ → ℝ) (y : ℝ) : ℝ := p.gP (p.P0 y) (Z y) (P y)

lemma toTSol (h : p.ZSol Z P) (a : ℝ) :
    ∃ L, p.TSol L a Z P ∧ ∀ y, a ≤ y → p.chi L (P y) = P y := by
  obtain ⟨L, hL⟩ := h.bdd a
  have hc : ∀ y, a ≤ y → p.chi (max L (p.B a) + 1) (P y) = P y := fun y hy =>
    p.chi_eq (h.lower y) ((hL y hy).trans ((le_max_left _ _).trans (lt_add_one _).le))
  refine ⟨max L (p.B a) + 1, ⟨fun y hy => ?_, fun y hy => ?_, fun y _ => h.nonneg y,
    fun y _ => h.le_bar y, (le_max_right _ _).trans_lt (lt_add_one _)⟩, hc⟩
  · rw [hc y hy]; exact h.dZ y
  · rw [hc y hy]; exact h.dP y

lemma P_pos (h : p.ZSol Z P) (y : ℝ) : 0 < P y :=
  (one_div_pos.mpr p.α_pos).trans_le (h.lower y)

lemma no_rise (h : p.ZSol Z P) {y : ℝ} (hB : p.B y ≤ P y) (hG : 0 < G p Z P y) : False := by
  obtain ⟨L, hT, hc⟩ := h.toTSol y
  exact hT.no_rise le_rfl hB (by rw [hc y le_rfl]; exact hG)

/-- The factor of `P'` in `P''`. -/
def qf (p : Params) (Z P : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 - 4 * P y / p.S * (p.r * Z y + (p.ρ - p.r) * (P y - p.P0 y)) - 2 * P y ^ 2 / p.S * (p.ρ - p.r)

/-- `P''`. -/
def Gd (p : Params) (Z P : ℝ → ℝ) (y : ℝ) : ℝ :=
  G p Z P y * qf p Z P y + 2 * p.r / p.S * P y ^ 2 * (P y - p.B y)

lemma dG (h : p.ZSol Z P) (y : ℝ) : HasDerivAt (G p Z P) (Gd p Z P y) y := by
  have hP := h.dP y
  have h1 := hP.sub ((((hP.pow 2).const_mul 2).div_const p.S).mul
    (((h.dZ y).const_mul p.r).add ((hP.sub (p.hasDerivAt_P0 y)).const_mul (p.ρ - p.r))))
  have hS := p.S_pos.ne'
  refine h1.congr_deriv ?_
  have hB := p.B_id y (P y)
  change _ = Gd p Z P y
  have e : p.gP (p.P0 y) (Z y) (P y) = G p Z P y := rfl
  rw [e]
  unfold Gd qf
  simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  field_simp
  linear_combination (2 * P y ^ 2) * hB

lemma contG (h : p.ZSol Z P) : Continuous (G p Z P) :=
  continuous_iff_continuousAt.mpr fun y => (h.dG y).continuousAt

lemma tendsto_exp_bot (p : Params) : Tendsto (fun y => Real.exp (-y / p.γ)) atBot atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.atTop_div_const p.γ_pos)

lemma tendsto_exp_top (p : Params) : Tendsto (fun y => Real.exp (-y / p.γ)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const p.γ_pos)

lemma tendsto_P0_bot (p : Params) : Tendsto p.P0 atBot atTop :=
  tendsto_atTop_add_const_right _ _
    ((tendsto_exp_bot p).atTop_div_const (mul_pos p.γ_pos p.QInf_pos))

lemma tendsto_P0_top (p : Params) : Tendsto p.P0 atTop (𝓝 (1 / p.α)) := by
  have := ((tendsto_exp_top p).div_const (p.γ * p.QInf)).add_const (1 / p.α)
  rw [zero_div, zero_add] at this
  exact this

/-- `P` never rises. -/
lemma G_nonpos (h : p.ZSol Z P) (y₀ : ℝ) : G p Z P y₀ ≤ 0 := by
  by_contra hn
  push Not at hn
  have hB : P y₀ < p.B y₀ := by
    by_contra hc; exact h.no_rise (not_lt.mp hc) hn
  have mono : ∀ t, t ≤ y₀ → (∀ s ∈ Ioc t y₀, 0 < G p Z P s) → P t ≤ P y₀ := by
    intro t ht hs
    rcases eq_or_lt_of_le ht with e | hlt
    · rw [e]
    obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope P (G p Z P) hlt
      (fun s _ => (h.dP s).continuousAt.continuousWithinAt) (fun s _ => h.dP s)
    have h3 := hs s ⟨hs1.1, hs1.2.le⟩
    rw [hs2, lt_div_iff₀ (by linarith)] at h3
    linarith
  have pos := stay_pos_left (a := y₀) h.contG.continuousOn hn (fun m hm h0 hlt => by
    refine ⟨_, ?_, h.dG m⟩
    have h1 := mono m hm.le hlt
    have h2 := p.B_anti hm
    have := h.P_pos m; have := p.r_pos; have := p.S_pos
    have h3 : 0 < p.B m - P m := by linarith
    have : 0 < 2 * p.r / p.S * P m ^ 2 * (p.B m - P m) := by positivity
    unfold Gd; rw [h0]; linarith)
  obtain ⟨t₀, ht₀, h1⟩ := (((tendsto_P0_bot p).eventually_ge_atTop (P y₀ + 1)).and
    (eventually_le_atBot y₀)).exists
  obtain ⟨t, ht, h2⟩ := exists_lt_left (a := t₀) one_pos (fun t _ => h.dZ t) (fun t ht => by
    have h3 := p.P0_anti.antitone ht
    have h4 := mono t (ht.trans h1) (fun s hs => pos s hs.2)
    linarith) 0
  linarith [h.nonneg t]

/-- `P` strictly falls. -/
lemma G_neg (h : p.ZSol Z P) (y : ℝ) : G p Z P y < 0 := by
  refine lt_of_le_of_ne (h.G_nonpos y) fun h0 => ?_
  have hmax : IsLocalMax (G p Z P) y := Eventually.of_forall fun t => by
    rw [h0]; exact h.G_nonpos t
  have h1 := hmax.hasDerivAt_eq_zero (h.dG y)
  have hr := p.r_pos; have hS := p.S_pos; have hP := h.P_pos y
  have h2 : P y - p.B y = 0 := by
    have h3 := h1
    unfold Gd at h3
    rw [h0, zero_mul, zero_add] at h3
    exact (mul_eq_zero.mp h3).resolve_left (by positivity)
  have hBd : HasDerivAt p.B (-(Real.exp (-y / p.γ) / p.γ) / (p.r * p.γ)) y :=
    ((p.hasDerivAt_exp_γ y).div_const _).add_const _
  have dq : DifferentiableAt ℝ (qf p Z P) y := by
    have d1 := (h.dZ y).differentiableAt
    have d2 := (h.dP y).differentiableAt
    have d3 := (p.hasDerivAt_P0 y).differentiableAt
    unfold qf; fun_prop
  have dk : DifferentiableAt ℝ (fun t => 2 * p.r / p.S * P t ^ 2) y := by
    have d2 := (h.dP y).differentiableAt
    fun_prop
  have h4 : HasDerivAt (Gd p Z P) (2 * p.r / p.S * P y ^ 2
      * (Real.exp (-y / p.γ) / p.γ / (p.r * p.γ))) y := by
    refine (((h.dG y).mul dq.hasDerivAt).add
      (dk.hasDerivAt.mul ((h.dP y).sub hBd))).congr_deriv ?_
    have e : p.gP (p.P0 y) (Z y) (P y) = 0 := h0
    simp only [Pi.sub_apply]
    rw [h1, h0, h2, e]; ring
  have hg := p.γ_pos; have := Real.exp_pos (-y / p.γ)
  exact not_isLocalMax (Eventually.of_forall h.dG) h1 h4 (by positivity) hmax

lemma P_anti (h : p.ZSol Z P) : StrictAnti P :=
  strictAnti_of_hasDerivAt_neg (fun y => h.dP y) h.G_neg

/-- `P(y) ≥ P₀(y + 1) - Zbar`. -/
lemma P_ge (h : p.ZSol Z P) (y : ℝ) : p.P0 (y + 1) - p.Zbar ≤ P y := by
  obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope Z _ (by linarith : y < y + 1)
    (fun s _ => (h.dZ s).continuousAt.continuousWithinAt) (fun s _ => h.dZ s)
  rw [add_sub_cancel_left, div_one] at hse
  have h1 := h.P_anti hs.1
  have h2 := p.P0_anti hs.2
  linarith [h.nonneg y, h.le_bar (y + 1)]

lemma P_bot (h : p.ZSol Z P) : Tendsto P atBot atTop := by
  refine tendsto_atTop_mono h.P_ge ?_
  exact tendsto_atTop_add_const_right _ _
    ((tendsto_P0_bot p).comp (tendsto_atBot_add_const_right _ _ tendsto_id))

lemma P_top (h : p.ZSol Z P) : Tendsto P atTop (𝓝 (1 / p.α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have key : ∃ N, P N < 1 / p.α + ε := by
    by_contra hn
    push Not at hn
    obtain ⟨t₀, h1⟩ := ((tendsto_P0_top p).eventually
      (gt_mem_nhds (by linarith : 1 / p.α < 1 / p.α + ε / 2))).exists
    obtain ⟨t, -, h2⟩ := exists_lt_of_deriv_le (half_pos hε) (a := t₀) (fun t _ => h.dZ t)
      (fun t ht => by linarith [hn t, p.P0_anti.antitone ht]) 0
    linarith [h.nonneg t]
  obtain ⟨N, hN⟩ := key
  refine ⟨N, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.lower y, h.P_anti.antitone hy]

/-- Rate of `b` at `-∞`. -/
lemma b_rate (h : p.ZSol Z P) :
    ∃ C > 0, ∀ᶠ y in atBot, p.S / (2 * P y ^ 2) ≤ C * Real.exp (2 * y / p.γ) := by
  have hg := p.γ_pos; have hQ := p.QInf_pos; have hS := p.S_pos; have hb := p.Zbar_pos
  set κ := Real.exp (-1 / p.γ) / (p.γ * p.QInf) with hκ
  have hκp : 0 < κ := by positivity
  refine ⟨2 * p.S / κ ^ 2, by positivity, ?_⟩
  filter_upwards [(tendsto_exp_bot p).eventually_ge_atTop (2 * p.Zbar / κ)] with y hy
  set e := Real.exp (-y / p.γ) with he
  have hep : 0 < e := Real.exp_pos _
  have h1 : κ * e ≤ p.P0 (y + 1) := by
    have : Real.exp (-(y + 1) / p.γ) = Real.exp (-1 / p.γ) * e := by
      rw [he, ← Real.exp_add]; congr 1; ring
    unfold P0; rw [this, hκ]
    have := one_div_pos.mpr p.α_pos
    have e2 : Real.exp (-1 / p.γ) / (p.γ * p.QInf) * e
      = Real.exp (-1 / p.γ) * e / (p.γ * p.QInf) := by ring
    linarith
  rw [div_le_iff₀ hκp] at hy
  have h2 : κ * e / 2 ≤ P y := by nlinarith [h.P_ge y]
  have h3 : (κ * e / 2) ^ 2 ≤ P y ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : Real.exp (2 * y / p.γ) = 1 / e ^ 2 := by
    rw [he, ← Real.exp_nat_mul, one_div, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [h4]
  calc p.S / (2 * P y ^ 2) ≤ p.S / (2 * (κ * e / 2) ^ 2) := by gcongr
    _ = 2 * p.S / κ ^ 2 * (1 / e ^ 2) := by field_simp

/-- `Z → Z_∞` at `+∞`. -/
lemma Z_top (h : p.ZSol Z P) : Tendsto Z atTop (𝓝 p.ZInf) := by
  have ha := p.α_pos; have hr := p.r_pos; have hS := p.S_pos
  -- `P'` as an affine function of `Z` with convergent coefficients
  have hG : ∀ y, G p Z P y = (P y - 2 * P y ^ 2 / p.S * ((p.ρ - p.r) * (P y - p.P0 y)))
      - 2 * P y ^ 2 / p.S * p.r * Z y := fun y => by unfold G gP; ring
  have hk0 : 0 < 2 * (1 / p.α) ^ 2 / p.S * p.r := by positivity
  set k := 2 * (1 / p.α) ^ 2 / p.S * p.r with hk
  have t1 : Tendsto (fun y => 2 * P y ^ 2 / p.S * p.r) atTop (𝓝 k) :=
    (((h.P_top.pow 2).const_mul 2).div_const p.S).mul_const p.r
  have t2 : Tendsto (fun y => P y - 2 * P y ^ 2 / p.S * ((p.ρ - p.r) * (P y - p.P0 y))) atTop
      (𝓝 (k * p.ZInf)) := by
    have := h.P_top.sub ((((h.P_top.pow 2).const_mul 2).div_const p.S).mul
      ((h.P_top.sub (tendsto_P0_top p)).const_mul (p.ρ - p.r)))
    refine this.congr' (Eventually.of_forall fun y => rfl) |>.trans (le_of_eq ?_)
    congr 1
    rw [hk]; unfold ZInf; field_simp; ring
  have t3 : Tendsto (fun y => G p Z P y - k * (p.ZInf - Z y)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun y => (k - 2 * P y ^ 2 / p.S * p.r) * Z y) atTop (𝓝 0) := by
      have h0 : Tendsto (fun y => k - 2 * P y ^ 2 / p.S * p.r) atTop (𝓝 0) := by
        simpa using t1.const_sub k
      refine squeeze_zero_norm (a := fun y => |k - 2 * P y ^ 2 / p.S * p.r| * p.Zbar) (fun y => ?_)
        (by simpa using h0.abs.mul_const p.Zbar)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg y)]
      exact mul_le_mul_of_nonneg_left (h.le_bar y) (abs_nonneg _)
    have := (t2.sub_const (k * p.ZInf)).add hbd
    rw [sub_self, zero_add] at this
    refine this.congr fun y => ?_
    rw [hG]; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hkε : 0 < k * ε := mul_pos hk0 hε
  have e1 : ∀ᶠ y in atTop, |G p Z P y - k * (p.ZInf - Z y)| < k * ε / 4 := by
    have := t3.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < k * ε / 4))
    refine this.mono fun y hy => ?_
    rwa [Real.dist_eq, sub_zero] at hy
  have e2 : ∀ᶠ y in atTop, P y < 1 / p.α + min (ε / 2) (k * ε / 8) :=
    h.P_top.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity)))
  have e3 : ∀ᶠ y in atTop, p.P0 y < 1 / p.α + ε / 2 :=
    (tendsto_P0_top p).eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨N, fun y hy => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- `P' ≤ 0` gives the lower bound
    have h1 := (abs_lt.mp (hN y hy).1).1
    have h2 := h.G_nonpos y
    by_contra hc
    push Not at hc
    have : k * ε ≤ k * (p.ZInf - Z y) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    linarith
  · -- otherwise `P` would fall by a fixed amount on `[y, y + 1]`
    by_contra hc
    push Not at hc
    have hZ : ∀ s ∈ Icc y (y + 1), p.ZInf + ε / 2 ≤ Z s := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with e | hlt
      · rw [← e]; linarith
      obtain ⟨u, hu, hue⟩ := exists_hasDerivAt_eq_slope Z _ hlt
        (fun s _ => (h.dZ s).continuousAt.continuousWithinAt) (fun s _ => h.dZ s)
      have h1 := (hN u (by linarith [hu.1])).2.1
      have h2 := p.P0_gt u
      have h3 : -(ε / 2) ≤ p.P0 u - P u := by linarith [min_le_left (ε / 2) (k * ε / 8)]
      rw [hue, le_div_iff₀ (by linarith)] at h3
      nlinarith [hs.2]
    obtain ⟨u, hu, hue⟩ := exists_hasDerivAt_eq_slope P (G p Z P) (by linarith : y < y + 1)
      (fun s _ => (h.dP s).continuousAt.continuousWithinAt) (fun s _ => h.dP s)
    rw [add_sub_cancel_left, div_one] at hue
    have h1 := (abs_lt.mp (hN u (by linarith [hu.1])).1).2
    have h2 := hZ u ⟨hu.1.le, hu.2.le⟩
    have h3 : k * (p.ZInf - Z u) ≤ k * (-(ε / 2)) := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    have h4 := (hN y hy).2.1
    have h5 := h.lower (y + 1)
    linarith [min_le_right (ε / 2) (k * ε / 8)]

/-- `Z'' = P₀' - P'`. -/
lemma dZ' (h : p.ZSol Z P) (y : ℝ) :
    HasDerivAt (fun t => p.P0 t - P t) (p.dP0 y - G p Z P y) y :=
  (p.hasDerivAt_P0 y).sub (h.dP y)

lemma contZ' (h : p.ZSol Z P) : Continuous fun t => p.P0 t - P t :=
  continuous_iff_continuousAt.mpr fun y => (h.dZ' y).continuousAt

lemma dP0_ge (p : Params) (y : ℝ) : -(p.P0 y) / p.γ ≤ p.dP0 y := by
  rw [p.dP0_eq]
  refine div_le_div_of_nonneg_right ?_ p.γ_pos.le
  linarith [one_div_pos.mpr p.α_pos]

/-- For very negative `y`: if `r Z - (ρ - r) Z' ≥ c > 0` and `Z' ≤ δ`, then `Z'' > 1`. -/
lemma second_large (h : p.ZSol Z P) {c δ : ℝ} (hc : 0 < c) :
    ∀ᶠ y in atBot, c ≤ p.r * Z y - (p.ρ - p.r) * (p.P0 y - P y) → p.P0 y - P y ≤ δ →
      1 < p.dP0 y - G p Z P y := by
  have hg := p.γ_pos; have hS := p.S_pos
  have t1 : Tendsto (fun x : ℝ => x * (2 * c / p.S * x - (1 + 1 / p.γ))) atTop atTop := by
    refine tendsto_id.atTop_mul_atTop₀ ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [(t1.comp h.P_bot).eventually_gt_atTop (1 + δ / p.γ)] with y hy h1 h2
  simp only [Function.comp] at hy
  have h3 := dP0_ge p y
  have h4 : -(P y + δ) / p.γ ≤ -(p.P0 y) / p.γ := div_le_div_of_nonneg_right (by linarith) hg.le
  have h5 : 2 * P y ^ 2 / p.S * c
      ≤ 2 * P y ^ 2 / p.S * (p.r * Z y - (p.ρ - p.r) * (p.P0 y - P y)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : G p Z P y
      = P y - 2 * P y ^ 2 / p.S * (p.r * Z y - (p.ρ - p.r) * (p.P0 y - P y)) := by
    unfold G gP; ring
  have h7 : P y * (2 * c / p.S * P y - (1 + 1 / p.γ)) - δ / p.γ
      = 2 * P y ^ 2 / p.S * c - P y + -(P y + δ) / p.γ := by ring
  rw [h6]
  linarith

/-- `Z → 0` at `-∞`. -/
lemma Z_bot (h : p.ZSol Z P) : Tendsto Z atBot (𝓝 0) := by
  have hr := p.r_pos; have hd := sub_pos.mpr p.r_lt_ρ; have hb := p.Zbar_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := p.r * ε / (2 * (p.ρ - p.r)) with hδ
  have hδp : 0 < δ := by positivity
  have hδe : (p.ρ - p.r) * δ = p.r * ε / 2 := by rw [hδ]; field_simp
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (h.second_large (c := p.r * ε / 2) (δ := δ) (by positivity))
  have big : ∀ y, y ≤ Y → ε ≤ Z y → p.P0 y - P y ≤ δ → 1 < p.dP0 y - G p Z P y := by
    intro y hy h1 h2
    refine hY y hy ?_ h2
    have e1 := mul_le_mul_of_nonneg_left h1 hr.le
    have e2 := mul_le_mul_of_nonneg_left h2 hd.le
    linarith
  -- Case A: `Z' < 0`
  have caseA : ∀ y₁, y₁ ≤ Y → ε ≤ Z y₁ → ¬ p.P0 y₁ - P y₁ < 0 := by
    intro y₁ hy₁ hZ hneg
    have mono : ∀ t, t ≤ y₁ → (∀ s ∈ Ioc t y₁, 0 < -(p.P0 s - P s)) → Z y₁ ≤ Z t := by
      intro t ht hs
      rcases eq_or_lt_of_le ht with e | hlt
      · rw [e]
      obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope Z _ hlt
        (fun s _ => (h.dZ s).continuousAt.continuousWithinAt) (fun s _ => h.dZ s)
      have h3 := hs s ⟨hs1.1, hs1.2.le⟩
      rw [hs2, neg_pos, div_lt_iff₀ (by linarith)] at h3
      linarith
    have pos := stay_pos_left (G := fun t => -(p.P0 t - P t)) (a := y₁)
      h.contZ'.neg.continuousOn (by linarith) (fun m hm h0 hlt => by
        have h0' : p.P0 m - P m = 0 := neg_eq_zero.mp h0
        exact ⟨_, by linarith [big m (hm.le.trans hy₁) (hZ.trans (mono m hm.le hlt)) (by linarith)],
          (h.dZ' m).neg⟩)
    have all : ∀ t, t ≤ y₁ → ε ≤ Z t := fun t ht =>
      hZ.trans (mono t ht fun s hs => pos s hs.2)
    obtain ⟨t, ht, h1⟩ := exists_lt_left (f := fun t => -Z t) (a := y₁ - 1) one_pos
      (fun t _ => (h.dZ t).neg) (fun t ht => by
        obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope (fun t => p.P0 t - P t) _
          (by linarith : t < y₁) h.contZ'.continuousOn (fun s _ => h.dZ' s)
        have h2 := big s (hs.2.le.trans hy₁) (all s hs.2.le) (by linarith [pos s hs.2.le])
        rw [hse, lt_div_iff₀ (by linarith)] at h2
        linarith) (-p.Zbar)
    linarith [h.le_bar t]
  -- Case B: `Z' > 0`
  have caseB : ∀ y₁, y₁ ≤ Y - (δ + 2 * p.Zbar / δ + 1) → ε ≤ Z y₁ → ¬ 0 < p.P0 y₁ - P y₁ := by
    intro y₁ hy₁ hZ hpos
    have hq : 0 < 2 * p.Zbar / δ := by positivity
    have mono : ∀ t, y₁ ≤ t → (∀ s ∈ Ico y₁ t, 0 < p.P0 s - P s) → Z y₁ ≤ Z t := by
      intro t ht hs
      rcases eq_or_lt_of_le ht with e | hlt
      · rw [e]
      obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope Z _ hlt
        (fun s _ => (h.dZ s).continuousAt.continuousWithinAt) (fun s _ => h.dZ s)
      have h3 := hs s ⟨hs1.1.le, hs1.2⟩
      rw [hs2, lt_div_iff₀ (by linarith)] at h3
      linarith
    have pos := stay_pos_Icc (G := fun t => p.P0 t - P t) (a := y₁) (b := Y)
      h.contZ'.continuousOn hpos (fun m hm hmY h0 hlt =>
        ⟨_, by linarith [big m hmY (hZ.trans (mono m hm.le hlt)) (by linarith)], h.dZ' m⟩)
    have all : ∀ t, y₁ ≤ t → t ≤ Y → ε ≤ Z t := fun t ht htY =>
      hZ.trans (mono t ht fun s hs => pos s hs.1 (hs.2.le.trans htY))
    obtain ⟨t₁, ht₁, h1⟩ : ∃ t ∈ Icc y₁ (y₁ + δ), δ ≤ p.P0 t - P t := by
      by_contra hn
      push Not at hn
      obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope (fun t => p.P0 t - P t) _
        (by linarith : y₁ < y₁ + δ) h.contZ'.continuousOn (fun s _ => h.dZ' s)
      have h2 := big s (by linarith [hs.2]) (all s hs.1.le (by linarith [hs.2]))
        (hn s ⟨hs.1.le, hs.2.le⟩).le
      rw [hse, lt_div_iff₀ (by linarith)] at h2
      linarith [hn (y₁ + δ) ⟨by linarith, le_rfl⟩]
    have pos2 := stay_pos_Icc (G := fun t => p.P0 t - P t - δ / 2) (a := t₁) (b := Y)
      (h.contZ'.sub continuous_const).continuousOn (by linarith) (fun m hm hmY h0 _ =>
        ⟨_, by linarith [big m hmY (all m (ht₁.1.trans hm.le) hmY) (by linarith)],
          (h.dZ' m).sub_const _⟩)
    obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope Z _ (by linarith [ht₁.2] : t₁ < Y)
      (fun s _ => (h.dZ s).continuousAt.continuousWithinAt) (fun s _ => h.dZ s)
    have h2 := pos2 s hs.1.le hs.2.le
    have h3 : δ / 2 ≤ p.P0 s - P s := by linarith
    rw [hse, le_div_iff₀ (by linarith [ht₁.2])] at h3
    have h4 : δ / 2 * (2 * p.Zbar / δ) < δ / 2 * (Y - t₁) :=
      mul_lt_mul_of_pos_left (by linarith [ht₁.2]) (by positivity)
    have h5 : δ / 2 * (2 * p.Zbar / δ) = p.Zbar := by field_simp
    linarith [h.le_bar Y, h.nonneg t₁]
  have hq : 0 < 2 * p.Zbar / δ := by positivity
  filter_upwards [eventually_le_atBot (Y - (δ + 2 * p.Zbar / δ + 1) - 1)] with y₁ hy₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h.nonneg y₁)]
  by_contra hc
  push Not at hc
  rcases lt_trichotomy (p.P0 y₁ - P y₁) 0 with h1 | h1 | h1
  · exact caseA y₁ (by linarith) hc h1
  · -- just right of `y₁` we are in case B
    have h2 := big y₁ (by linarith) hc (by linarith)
    have e1 := (sign_of_deriv_pos (h.dZ' y₁) (by linarith) h1).filter_mono
      (nhdsWithin_le_nhds (s := Ioi y₁))
    have e2 := lt_right_of_second_neg (f := fun t => -Z t) (g := fun t => -(p.P0 t - P t))
      (Eventually.of_forall fun t => (h.dZ t).neg) (by rw [h1, neg_zero]) (h.dZ' y₁).neg
      (by linarith)
    have e3 : ∀ᶠ t in 𝓝[>] y₁, t ∈ Ioo y₁ (y₁ + 1) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨t, h3, h4, h5⟩ := (e1.and (e2.and e3)).exists
    exact caseB t (by linarith [h5.2]) (by linarith) (h3.1 h5.1)
  · exact caseB y₁ (by linarith) hc h1

/-- `Z' → 0` at `-∞`. -/
lemma Z'_bot (h : p.ZSol Z P) : Tendsto (fun y => p.P0 y - P y) atBot (𝓝 0) := by
  have hr := p.r_pos; have hd := sub_pos.mpr p.r_lt_ρ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := eventually_atBot.mp
    (h.second_large (c := (p.ρ - p.r) * (ε / 2)) (δ := 0) (by positivity))
  obtain ⟨Y₂, hY₂⟩ := eventually_atBot.mp
    (h.Z_bot.eventually (gt_mem_nhds (by positivity : 0 < (p.ρ - p.r) * (ε / 2) / p.r)))
  filter_upwards [eventually_le_atBot (min Y₁ Y₂)] with y₁ hy₁
  have hy1 := hy₁.trans (min_le_left _ _)
  have hy2 := hy₁.trans (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra hc
    push Not at hc
    have pos := stay_pos_left (G := fun t => -(p.P0 t - P t) - ε / 2) (a := y₁)
      (h.contZ'.neg.sub continuous_const).continuousOn (by linarith) (fun m hm h0 _ => ?_)
    · obtain ⟨t, ht, h1⟩ := exists_lt_left (f := fun t => -Z t) (a := y₁) (half_pos hε)
        (fun t _ => (h.dZ t).neg) (fun t ht => by linarith [pos t ht]) (-p.Zbar)
      linarith [h.le_bar t]
    · have h0' : p.P0 m - P m = -(ε / 2) := by linarith
      have := hY₁ m (hm.le.trans hy1) (by
        rw [h0']; linarith [mul_nonneg hr.le (h.nonneg m)]) (by linarith)
      exact ⟨_, by linarith, (h.dZ' m).neg.sub_const _⟩
  · by_contra hc
    push Not at hc
    have pos := stay_pos_left (G := fun t => p.P0 t - P t - ε / 2) (a := y₁)
      (h.contZ'.sub continuous_const).continuousOn (by linarith) (fun m hm h0 _ => ?_)
    · obtain ⟨t, ht, h1⟩ := exists_lt_left (f := Z) (a := y₁) (half_pos hε)
        (fun t _ => h.dZ t) (fun t ht => by linarith [pos t ht]) 0
      linarith [h.nonneg t]
    · have h0' : p.P0 m - P m = ε / 2 := by linarith
      have h1 := hY₂ m (hm.le.trans hy2)
      rw [lt_div_iff₀ hr] at h1
      refine ⟨_, ?_, (h.dZ' m).sub_const _⟩
      have h6 : G p Z P m
          = P m - 2 * P m ^ 2 / p.S * (p.r * Z m - (p.ρ - p.r) * (p.P0 m - P m)) := by
        unfold G gP; ring
      have hP := h.P_pos m; have hS := p.S_pos
      have h7 : 0 ≤ 2 * P m ^ 2 / p.S * ((p.ρ - p.r) * (ε / 2) - p.r * Z m) :=
        mul_nonneg (by positivity) (by linarith)
      rw [h6, h0']
      linarith [p.dP0_neg m]

end ZSol

end Params

end KV
