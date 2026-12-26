import KV.Short1
import KV.Unique3

/-!
# Short-lived hedgers, part 2: the left end, the maximum principle, and the theorem

UNIQUE.md, Section 6: `Z = w - e^{-y/γ}/Q_∞` tends to 0 at `-∞`, for every solution. Existence of a
solution is Theorem 1 of Kondor and Vayanos.
-/

open Set Filter Topology

noncomputable section

namespace KV
namespace Short

namespace SS
variable {p : Params} {w v a P : ℝ → ℝ} (h : SS p w v a P)
include h

lemma P_gt (y : ℝ) : 1 / p.α < P y := by rw [h.P_eq]; linarith [h.v_neg y]
lemma P_pos (y : ℝ) : 0 < P y := (one_div_pos.mpr p.α_pos).trans (h.P_gt y)

lemma dP (y : ℝ) : HasDerivAt P (-a y) y := by
  have e : P = fun y => 1 / p.α - v y := funext h.P_eq
  rw [e]; exact (h.dv y).const_sub _

lemma dZ (y : ℝ) : HasDerivAt (fun y => w y - Real.exp (-y / p.γ) / p.QInf) (p.P0 y - P y) y := by
  refine ((h.dw y).sub ((p.hasDerivAt_exp_γ y).div_const p.QInf)).congr_deriv ?_
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'
  rw [h.P_eq]; unfold Params.P0; field_simp; ring

omit h in
/-- `(ρ - r) w₀' - r w₀ + E = 0` for `w₀ = E/Q_∞`. -/
lemma w0_id (p : Params) (y : ℝ) : (p.ρ - p.r) * (1 / p.α - p.P0 y)
    - p.r * (Real.exp (-y / p.γ) / p.QInf) + Real.exp (-y / p.γ) = 0 := by
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'
  have h5 : p.γ * p.QInf = p.r * p.γ + (p.ρ - p.r) := by unfold Params.QInf; field_simp
  unfold Params.P0
  set E := Real.exp (-y / p.γ)
  have e : E / (p.γ * p.QInf) * (p.γ * p.QInf) = E := by field_simp
  have e2 : E / p.QInf = E / (p.γ * p.QInf) * p.γ := by field_simp
  rw [e2]
  linear_combination E / (p.γ * p.QInf) * h5 - e

/-- (W) in terms of `Z`. -/
lemma eqZ (y : ℝ) : p.S / (2 * P y ^ 2) * (a y + v y)
    = p.r * (w y - Real.exp (-y / p.γ) / p.QInf) - (p.ρ - p.r) * (p.P0 y - P y) := by
  have h1 := h.eqW y
  have h2 := w0_id p y
  have h3 := h.P_eq y
  linear_combination h1 - h2 - (p.ρ - p.r) * h3

/-- `g(σ) = σ (1 - σ/(α S/2))` with `σ = S/(2P)`. -/
def g (p : Params) (P : ℝ → ℝ) (y : ℝ) : ℝ :=
  p.S / (2 * P y) - 2 / (p.α * p.S) * (p.S / (2 * P y)) ^ 2

lemma s_pos (y : ℝ) : 0 < p.S / (2 * P y) := div_pos p.S_pos (mul_pos two_pos (h.P_pos y))

lemma s_lt (y : ℝ) : p.S / (2 * P y) < p.α * p.S / 2 := by
  have h1 := h.P_gt y
  have hα := p.α_pos; have hS := p.S_pos
  rw [div_lt_iff₀ hα] at h1
  rw [div_lt_div_iff₀ (by linarith [h.P_pos y]) (by norm_num)]
  have := mul_lt_mul_of_pos_left h1 hS
  linarith

omit h in
lemma g_le (y : ℝ) : g p P y ≤ p.S / (2 * P y) := by
  have := p.α_pos; have := p.S_pos
  have : 0 ≤ 2 / (p.α * p.S) * (p.S / (2 * P y)) ^ 2 := by positivity
  unfold g; linarith

omit h in
lemma g_le' (y : ℝ) : g p P y ≤ p.α * p.S / 2 / 4 := by
  have hα := p.α_pos; have hS := p.S_pos
  have e : p.α * p.S / 2 / 4 - g p P y
      = 2 / (p.α * p.S) * (p.S / (2 * P y) - p.α * p.S / 4) ^ 2 := by
    unfold g
    generalize p.S / (2 * P y) = s
    field_simp; ring
  have : 0 ≤ 2 / (p.α * p.S) * (p.S / (2 * P y) - p.α * p.S / 4) ^ 2 := by positivity
  linarith

lemma g_nonneg (y : ℝ) : 0 ≤ g p P y := by
  have hα := p.α_pos; have hS := p.S_pos
  have e : g p P y = 2 / (p.α * p.S) * (p.S / (2 * P y) * (p.α * p.S / 2 - p.S / (2 * P y))) := by
    unfold g
    generalize p.S / (2 * P y) = s
    field_simp
  rw [e]
  have h1 := h.s_pos y
  have h2 : 0 < p.α * p.S / 2 - p.S / (2 * P y) := sub_pos.mpr (h.s_lt y)
  positivity

lemma ds (y : ℝ) : HasDerivAt (fun y => p.S / (2 * P y))
    (p.r * (w y - Real.exp (-y / p.γ) / p.QInf) + g p P y - (p.ρ - p.r) * (p.P0 y - P y)) y := by
  have hP := (h.P_pos y).ne'
  have hα := p.α_pos.ne'; have hS := p.S_pos.ne'
  refine ((hasDerivAt_const y p.S).div ((h.dP y).const_mul 2) (by positivity)).congr_deriv ?_
  have h1 := h.eqZ y
  have hv : v y = 1 / p.α - P y := by linarith [h.P_eq y]
  have h3 : (0 * (2 * P y) - p.S * (2 * -a y)) / (2 * P y) ^ 2
      = p.S / (2 * P y ^ 2) * (a y + v y) + g p P y := by
    rw [hv]; unfold g; field_simp; ring
  rw [h3, h1]; ring

/-- Equation (4) of UNIQUE.md. -/
lemma dH (y : ℝ) : HasDerivAt (fun y => p.S / (2 * P y)
      + (p.ρ - p.r) * (w y - Real.exp (-y / p.γ) / p.QInf))
    (p.r * (w y - Real.exp (-y / p.γ) / p.QInf) + g p P y) y :=
  ((h.ds y).add ((h.dZ y).const_mul _)).congr_deriv (by ring)

/-- `Z''` at a critical point of `Z`. -/
lemma ddZ {y : ℝ} (h0 : p.P0 y - P y = 0) : HasDerivAt (fun y => p.P0 y - P y)
    (2 * p.P0 y ^ 2 / p.S * (p.r * (w y - Real.exp (-y / p.γ) / p.QInf))
      + (p.P0 y - 1 / p.α) * (1 - 1 / p.γ)) y := by
  refine ((p.hasDerivAt_P0 y).sub (h.dP y)).congr_deriv ?_
  have hP : P y = p.P0 y := by linarith
  have h1 := h.eqZ y
  have h3 := (p.P0_pos y).ne'
  have h4 := p.S_pos.ne'
  have hv : v y = 1 / p.α - p.P0 y := by rw [← hP]; linarith [h.P_eq y]
  rw [h0, mul_zero, sub_zero, hP] at h1
  rw [← h1, p.dP0_eq]
  have e : 2 * p.P0 y ^ 2 / p.S * (p.S / (2 * p.P0 y ^ 2) * (a y + v y)) = a y + v y := by
    field_simp
  rw [e, hv]; ring

omit h in
/-- Far left the term with `Z` rules `Z''`. -/
lemma far (p : Params) {e : ℝ} (he : 0 < e) : ∃ Y, ∀ y ≤ Y, ∀ z, e ≤ z →
    |(p.P0 y - 1 / p.α) * (1 - 1 / p.γ)| < 2 * p.P0 y ^ 2 / p.S * (p.r * z) := by
  have hr := p.r_pos; have hS := p.S_pos; have hγ := p.γ_pos; have hα := p.α_pos
  obtain ⟨Y, hY⟩ := eventually_atBot.mp ((P0_bot p).eventually_gt_atTop
    (p.S * (1 + 1 / p.γ) / (2 * p.r * e)))
  refine ⟨Y, fun y hy z hz => ?_⟩
  have h1 := hY y hy
  have hP := p.P0_pos y
  rw [div_lt_iff₀ (by positivity)] at h1
  have h2 : 2 * p.P0 y ^ 2 / p.S * (p.r * e) ≤ 2 * p.P0 y ^ 2 / p.S * (p.r * z) := by gcongr
  have h3 : p.P0 y * (1 + 1 / p.γ) < 2 * p.P0 y ^ 2 / p.S * (p.r * e) := by
    have := mul_lt_mul_of_pos_left h1 (div_pos hP hS)
    calc p.P0 y * (1 + 1 / p.γ) = p.P0 y / p.S * (p.S * (1 + 1 / p.γ)) := by field_simp
      _ < _ := this
      _ = _ := by ring
  refine lt_of_le_of_lt ?_ (h3.trans_le h2)
  have a1 : 0 < p.P0 y - 1 / p.α := sub_pos.mpr (p.P0_gt y)
  have a2 : 0 < 1 / p.α := one_div_pos.mpr hα
  have a3 : 0 < 1 / p.γ := one_div_pos.mpr hγ
  have a4 : |1 - 1 / p.γ| ≤ 1 + 1 / p.γ := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos a1]
  exact mul_le_mul (by linarith) a4 (abs_nonneg _) hP.le

lemma Z_lt {e : ℝ} (he : 0 < e) : ∀ᶠ y in atBot, w y - Real.exp (-y / p.γ) / p.QInf < e := by
  have hr := p.r_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  obtain ⟨Y, hY⟩ := far p he
  rcases dich h.dZ (fun y hy hz h0 =>
    ⟨_, by linarith [(abs_lt.mp (hY y hy _ hz)).1], h.ddZ h0⟩) with h1 | h1
  · exact h1
  exfalso
  obtain ⟨Y₁, hY1⟩ := eventually_atBot.mp h1
  obtain ⟨t, ht, h5⟩ := exists_lt_left (a := Y₁) (mul_pos hr he) (fun y _ => h.dH y)
    (fun y hy => by
      have := mul_le_mul_of_nonneg_left (hY1 y hy) hr.le
      linarith [h.g_nonneg y]) 0
  have h6 := mul_pos hd (he.trans_le (hY1 t ht))
  linarith [h.s_pos t]

/-- `Z ≤ -e` and `g ≤ r e/2` far left are impossible together. -/
lemma not_low {e : ℝ} (he : 0 < e)
    (h1 : ∀ᶠ y in atBot, e ≤ -(w y - Real.exp (-y / p.γ) / p.QInf))
    (h2 : ∀ᶠ y in atBot, g p P y ≤ p.r * e / 2) : False := by
  have hr := p.r_pos
  have hd := sub_pos.mpr p.r_lt_ρ
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (h1.and h2)
  obtain ⟨t, ht, h5⟩ := exists_lt_left (a := Y) (show 0 < p.r * e / 2 by positivity)
    (fun y _ => (h.dH y).neg) (fun y hy => by
      have := mul_le_mul_of_nonneg_left (hY y hy).1 hr.le
      linarith [(hY y hy).2]) (-(p.α * p.S / 2))
  have h6 := mul_pos hd (he.trans_le (hY t ht).1)
  simp only [Pi.neg_apply] at h5
  linarith [h.s_lt t]

lemma low {e : ℝ} (he : 0 < e) : (∀ᶠ y in atBot, -(w y - Real.exp (-y / p.γ) / p.QInf) < e) ∨
    ∀ᶠ y in atBot, e ≤ -(w y - Real.exp (-y / p.γ) / p.QInf) := by
  obtain ⟨Y, hY⟩ := far p he
  exact dich (Z := fun y => -(w y - Real.exp (-y / p.γ) / p.QInf)) (fun y => (h.dZ y).neg)
    (fun y hy hz h0 => ⟨_, by linarith [(abs_lt.mp (hY y hy _ hz)).2],
      (h.ddZ (by linarith)).neg⟩)

lemma Z_gt {e : ℝ} (he : 0 < e) :
    ∀ᶠ y in atBot, -(w y - Real.exp (-y / p.γ) / p.QInf) < e := by
  have hr := p.r_pos; have hα := p.α_pos; have hS := p.S_pos
  have hB : 0 < p.α * p.S / 2 / p.r := by positivity
  have h1 : ∀ᶠ y in atBot, -(w y - Real.exp (-y / p.γ) / p.QInf) < p.α * p.S / 2 / p.r := by
    rcases h.low hB with h1 | h1
    · exact h1
    · refine (h.not_low hB h1 (Eventually.of_forall fun y => (g_le' y).trans ?_)).elim
      rw [mul_div_cancel₀ _ hr.ne']
      have : 0 < p.α * p.S := by positivity
      linarith
  rcases h.low he with h2 | h2
  · exact h2
  refine (h.not_low he h2 ?_).elim
  have h3 := sigma_small (M := p.α * p.S / 2 / 4) (m := -(p.α * p.S / 2 / p.r))
    (δ := p.r * e / 2) h.P_pos h.dZ h.ds
    (h2.mono fun y hy => by
      have := mul_le_mul_of_nonneg_left hy hr.le
      have := mul_pos hr he
      linarith [g_le' (p := p) (P := P) y])
    (h1.mono fun y hy => by linarith) (by positivity)
  exact h3.mono fun y hy => (g_le y).trans hy.le

theorem Z_bot : Tendsto (fun y => w y - Real.exp (-y / p.γ) / p.QInf) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [h.Z_lt he, h.Z_gt he] with y h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

end SS

lemma w_le {p : Params} {w v a P w' v' a' P' : ℝ → ℝ} (h : SS p w v a P) (h' : SS p w' v' a' P')
    (y : ℝ) : w y ≤ w' y := by
  have hr := p.r_pos; have hS := p.S_pos
  have hb : Tendsto (fun y => w y - w' y) atBot (𝓝 0) := by
    have := h.Z_bot.sub h'.Z_bot
    rw [sub_zero] at this
    exact this.congr fun y => by ring
  have ht : Tendsto (fun y => w y - w' y) atTop (𝓝 0) := by
    have := h.w_top.sub h'.w_top
    rwa [sub_zero] at this
  have := le_zero_of_ends (D := fun y => w y - w' y) (fun y => (h.dw y).sub (h'.dw y)) hb ht
    (fun y hy h0 => by
      refine ⟨_, ?_, (h.dv y).sub (h'.dv y)⟩
      have e1 := h.eqW y
      have e2 := h'.eqW y
      have hP : P' y = P y := by rw [h.P_eq, h'.P_eq]; linarith
      rw [hP] at e2
      have hB : 0 < p.S / (2 * P y ^ 2) := by have := h.P_pos y; positivity
      have h3 : p.S / (2 * P y ^ 2) * (a y - a' y) = p.r * (w y - w' y) := by
        linear_combination e1 - e2 - (p.S / (2 * P y ^ 2) + (p.ρ - p.r)) * h0
      exact (mul_pos_iff_of_pos_left hB).mp (by rw [h3]; exact mul_pos hr hy)) y
  linarith

end Short

/-- Theorem S: two solutions with short-lived hedgers agree on `(0, ∞)`, for all parameters. -/
theorem shortUniqueStatement : ShortUniqueStatement := by
  intro p q₁ q₂ h1 h2 t ht
  obtain ⟨w, v, a, P, h, k⟩ := Short.exists_SS h1
  obtain ⟨w', v', a', P', h', k'⟩ := Short.exists_SS h2
  have ew : w = w' := funext fun y => le_antisymm (Short.w_le h h' y) (Short.w_le h' h y)
  subst ew
  have hinj : StrictAnti w := strictAnti_of_deriv_neg fun y => by
    rw [(h.dw y).deriv]; exact h.v_neg y
  have e := hinj.injective ((k t ht).trans (k' t ht).symm)
  unfold yOf at e
  exact Real.log_injOn_pos (h1.q_pos t ht) (h2.q_pos t ht) (by linarith)

end KV
#print axioms KV.shortUniqueStatement
