import KV.NotMono1
import KV.TwoPoint

/-!
# A need not decrease, part 2: Sections 2 to 5 of PROOF_NOT_MONOTONE.md

`λ → 1` and `V → K - 1` at `+∞`; `λ ≤ 1`; `λ' ≥ 0`; `w ≤ E`.
-/

open Set Filter Topology

noncomputable section

namespace KV

lemma mvt_le {f f' : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) (h : ∀ s ∈ Ioo x y, f' s ≤ C) :
    f y - f x ≤ C * (y - x) := by
  rcases eq_or_lt_of_le hxy with e | hlt
  · rw [e]; simp
  obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have := h s hs
  rwa [hse, div_le_iff₀ (by linarith)] at this

lemma mvt_ge {f f' : ℝ → ℝ} {x y C : ℝ} (hxy : x ≤ y)
    (hd : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) (h : ∀ s ∈ Ioo x y, C ≤ f' s) :
    C * (y - x) ≤ f y - f x := by
  have := mvt_le (f := fun s => -f s) (f' := fun s => -f' s) (C := -C) hxy
    (fun s hs => (hd s hs).neg) (fun s hs => by linarith [h s hs])
  linarith

/-- If `f` converges at `+∞` and `f'` converges, then `f' → 0`. -/
lemma deriv_limit_zero {f f' : ℝ → ℝ} {c l : ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (hf : Tendsto f atTop (𝓝 c)) (hl : Tendsto f' atTop (𝓝 l)) : l = 0 := by
  have key : ∀ (g g' : ℝ → ℝ) (c l : ℝ), (∀ y, HasDerivAt g (g' y) y) → Tendsto g atTop (𝓝 c) →
      Tendsto g' atTop (𝓝 l) → ¬ l < 0 := by
    intro g g' c l hd hf hl hneg
    obtain ⟨Y, hY⟩ := eventually_atTop.mp ((hl.eventually (gt_mem_nhds
      (by linarith : l < l / 2))).and (hf.eventually (lt_mem_nhds (sub_one_lt c))))
    obtain ⟨t, ht, h1⟩ := exists_lt_of_deriv_le (a := Y) (δ := -(l / 2)) (by linarith)
      (fun t _ => hd t) (fun t ht => by linarith [(hY t ht).1]) (c - 1)
    linarith [(hY t ht).2]
  rcases lt_trichotomy l 0 with h | h | h
  · exact absurd h (key f f' c l hd hf hl)
  · exact h
  · exact absurd (neg_lt_zero.mpr h) (key (fun y => -f y) (fun y => -f' y) (-c) (-l)
      (fun y => (hd y).neg) hf.neg hl.neg)

/-- `λ' = v + δ/λ - λ` with `v → v₀` drives `λ` to the positive zero of `v₀ + δ/λ - λ`. -/
lemma attract {lam v : ℝ → ℝ} {δ v₀ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) (h0 : v₀ + δ / L - L = 0)
    (hp : ∀ y, 0 < lam y) (hd : ∀ y, HasDerivAt lam (v y + δ / lam y - lam y) y)
    (hv : Tendsto v atTop (𝓝 v₀)) : Tendsto lam atTop (𝓝 L) := by
  have hcont : Continuous lam := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε := min (ε₀ / 2) (L / 2) with hε
  have hεp : 0 < ε := by positivity
  have hε1 : ε ≤ ε₀ / 2 := min_le_left _ _
  have hε2 : ε ≤ L / 2 := min_le_right _ _
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hv.eventually (Metric.ball_mem_nhds v₀ (half_pos hεp)))
  have hY' : ∀ y, Y ≤ y → v₀ - ε / 2 < v y ∧ v y < v₀ + ε / 2 := fun y hy => by
    have := hY y hy
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith
  have up : ∀ y, Y ≤ y → L + ε ≤ lam y → v y + δ / lam y - lam y ≤ -(ε / 2) := fun y hy h => by
    have h1 : δ / lam y ≤ δ / L := div_le_div_of_nonneg_left hδ.le hL (by linarith)
    linarith [(hY' y hy).2]
  have dn : ∀ y, Y ≤ y → lam y ≤ L - ε → ε / 2 ≤ v y + δ / lam y - lam y := fun y hy h => by
    have h1 : δ / L ≤ δ / lam y := div_le_div_of_nonneg_left hδ.le (hp y) (by linarith)
    linarith [(hY' y hy).1]
  obtain ⟨a, ha, h1⟩ : ∃ a, Y ≤ a ∧ lam a < L + ε := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, h2⟩ := exists_lt_of_deriv_le (a := Y) (half_pos hεp) (fun t _ => hd t)
      (fun t ht => up t ht (hn t ht)) 0
    linarith [hp t]
  obtain ⟨b, hb, h2⟩ : ∃ b, Y ≤ b ∧ L - ε < lam b := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, h2⟩ := exists_lt_of_deriv_le (a := Y) (f := fun t => -lam t) (half_pos hεp)
      (fun t _ => (hd t).neg) (fun t ht => by linarith [dn t ht (hn t ht)]) (-L)
    linarith [hn t ht]
  have s1 := stay_pos (G := fun y => L + ε - lam y) (a := a)
    (continuous_const.sub hcont).continuousOn (by linarith) (fun y hy h _ =>
      ⟨_, by linarith [up y (ha.trans hy.le) (by linarith)], (hd y).const_sub _⟩)
  have s2 := stay_pos (G := fun y => lam y - (L - ε)) (a := b)
    (hcont.sub continuous_const).continuousOn (by linarith) (fun y hy h _ =>
      ⟨_, by linarith [dn y (hb.trans hy.le) (by linarith)], (hd y).sub_const _⟩)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop b] with y hya hyb
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [s1 y hya, s2 y hyb]

lemma Ex_pos (y : ℝ) : 0 < Ex y := Real.exp_pos _
lemma dEx (y : ℝ) : HasDerivAt Ex (-(Ex y / 100)) y := nm.hasDerivAt_exp_γ y
lemma Ex_anti : StrictAnti Ex := fun _ _ h => nm.exp_anti h
lemma Ex_top : Tendsto Ex atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num))
lemma Ex_bot : Tendsto Ex atBot atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_neg_atBot_atTop.atTop_div_const (by norm_num))

namespace NM
variable {w u du lam V : ℝ → ℝ} (h : NM w u du lam V)
include h

/-- `λ''` at a critical point of `λ`. -/
lemma lam_second {y : ℝ} (h0 : V y / 100000 + 1 / 100000 / lam y - lam y = 0) :
    HasDerivAt (fun y => V y / 100000 + 1 / 100000 / lam y - lam y)
      ((1 + Ex y / 100 - 1 / lam y) / 100000) y := by
  have hl := h.dlam y
  rw [h0] at hl
  have := (((h.dV y).div_const 100000).add ((hasDerivAt_const y (1 / 100000 : ℝ)).div hl
    (h.lam_pos y).ne')).sub hl
  refine this.congr_deriv ?_
  simp

lemma at_max {y : ℝ} (hm : IsLocalMax lam y) : 1 + Ex y / 100 ≤ 1 / lam y := by
  by_contra hc
  push Not at hc
  have h0 := hm.hasDerivAt_eq_zero (h.dlam y)
  exact not_isLocalMax (Eventually.of_forall h.dlam) h0 (h.lam_second h0)
    (div_pos (by linarith) (by norm_num)) hm

lemma at_min {y : ℝ} (hm : IsLocalMin lam y) : 1 / lam y ≤ 1 + Ex y / 100 := by
  by_contra hc
  push Not at hc
  have h0 := hm.hasDerivAt_eq_zero (h.dlam y)
  exact not_isLocalMin (Eventually.of_forall h.dlam) h0 (h.lam_second h0)
    (div_neg_of_neg_of_pos (by linarith) (by norm_num)) hm

lemma dwE (y : ℝ) : HasDerivAt (fun y => w y - Ex y) (-u y + Ex y / 100) y :=
  ((h.dw y).sub (dEx y)).congr_deriv (by ring)

lemma dVE (y : ℝ) : HasDerivAt (fun y => V y + Ex y) (1 - 1 / lam y) y :=
  ((h.dV y).add (dEx y)).congr_deriv (by ring)

/-- Section 2. -/
lemma right_end : Tendsto lam atTop (𝓝 1) ∧ Tendsto V atTop (𝓝 99999) := by
  obtain ⟨c, hc⟩ := h.F_top
  have hV : Tendsto V atTop (𝓝 (-c)) := by
    have := (h.w_top.sub Ex_top).sub hc
    simp only [sub_zero, zero_sub] at this
    exact this.congr fun y => by ring
  set v₀ := -c / 100000 with hv₀
  set s := Real.sqrt (v₀ ^ 2 + 4 / 100000) with hs
  have hs2 : s ^ 2 = v₀ ^ 2 + 4 / 100000 := Real.sq_sqrt (by positivity)
  have hsp : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsv : -v₀ < s := by
    by_contra hn
    push Not at hn
    nlinarith
  set L := (v₀ + s) / 2 with hL
  have hLp : 0 < L := by linarith
  have h0 : v₀ + 1 / 100000 / L - L = 0 := by
    have h1 : L ^ 2 = v₀ * L + 1 / 100000 := by rw [hL]; linear_combination (1 / 4) * hs2
    field_simp
    linear_combination (-100000) * h1
  have hlam := attract (by norm_num) hLp h0 h.lam_pos h.dlam (hV.div_const 100000)
  have hinv : Tendsto (fun y => 1 / lam y) atTop (𝓝 (1 / L)) :=
    tendsto_const_nhds.div hlam hLp.ne'
  have hl := deriv_limit_zero h.dV hV (((Ex_top.div_const 100).const_add 1).sub hinv)
  have hL1 : L = 1 := by
    have h1 : 1 / L = 1 := by linarith
    field_simp at h1; linarith
  rw [hL1] at hlam h0
  refine ⟨hlam, ?_⟩
  have : -c = 99999 := by linarith
  rwa [this] at hV

/-- Section 3: `λ ≤ 1`. -/
lemma lam_le_one (y₀ : ℝ) : lam y₀ ≤ 1 := by
  by_contra hc
  push Not at hc
  have hcont : Continuous lam := continuous_iff_continuousAt.mpr fun y => (h.dlam y).continuousAt
  have left : ∀ y, y ≤ y₀ → 1 < lam y := by
    intro y hy
    by_contra hn
    push Not at hn
    obtain ⟨b, hb1, hb2⟩ := ((h.right_end.1.eventually (gt_mem_nhds hc)).and
      (eventually_ge_atTop y₀)).exists
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y₀, hy, hb2⟩ hcont.continuousOn
    have h1 : lam y₀ ≤ lam m := hmax ⟨hy, hb2⟩
    have hma : y < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have h2 := h.at_max (hmax.isLocalMax (Icc_mem_nhds hma hmb))
    have h3 : 1 / lam m < 1 := (div_lt_one (h.lam_pos m)).mpr (by linarith)
    linarith [Ex_pos m]
  obtain ⟨c, hF⟩ := h.F_bot
  obtain ⟨y, h1, h2, h3⟩ := ((h.w_bot.eventually_gt_atTop (V y₀ + Ex y₀ + c + 1)).and
    ((eventually_le_atBot y₀).and (hF.eventually (gt_mem_nhds (lt_add_one c))))).exists
  have h4 := mvt_ge (C := 0) h2 (fun s _ => h.dVE s) (fun s hs => by
    have : 1 / lam s ≤ 1 := (div_le_one (h.lam_pos s)).mpr (left s hs.2.le).le
    linarith)
  linarith

lemma one_le_P (y : ℝ) : 1 ≤ 1 / lam y := (one_le_div (h.lam_pos y)).mpr (h.lam_le_one y)

lemma du_nonpos (y : ℝ) : du y ≤ 0 := by
  rw [← (h.du' y).deriv]; exact h.u_anti.deriv_nonpos

/-- Section 4: `λ' ≥ 0`. -/
lemma dlam_nonneg (y₀ : ℝ) : 0 ≤ V y₀ / 100000 + 1 / 100000 / lam y₀ - lam y₀ := by
  have h1E : ∀ y, 0 < 1 + Ex y / 100 := fun y => by linarith [Ex_pos y]
  have key := deriv_nonpos_of_level (f := fun y => -lam y) (g := fun y => -(1 / (1 + Ex y / 100)))
    (fun y => (h.dlam y).neg.differentiableAt) ?_ ?_ ?_ ?_ ?_ y₀
  · have e : deriv (fun y => -lam y) y₀ = _ := (h.dlam y₀).neg.deriv
    rw [e] at key
    linarith
  · intro a b hab
    have := Ex_anti hab
    have := one_div_lt_one_div_of_lt (h1E b) (by linarith : 1 + Ex b / 100 < 1 + Ex a / 100)
    linarith
  · intro y hy
    have h1 := h.at_max (y := y) (by simpa using hy.neg)
    have := (le_one_div (h1E y) (h.lam_pos y)).mp h1
    linarith
  · intro y hy
    have h1 := h.at_min (y := y) (by simpa using hy.neg)
    have := (one_div_le (h.lam_pos y) (h1E y)).mp h1
    linarith
  · -- the left end
    intro y₀ hy
    exfalso
    have hlow : ∀ y, y < y₀ → lam y₀ < lam y := fun y hyy => by linarith [hy y hyy]
    set M := 1 / lam y₀ - 1 with hM
    obtain ⟨c, hF⟩ := h.F_bot
    set C := V y₀ + Ex y₀ + M * y₀ + c + 1 with hC
    obtain ⟨N, hN⟩ := eventually_atBot.mp (hF.eventually (gt_mem_nhds (lt_add_one c)))
    have wb : ∀ y, y ≤ min N y₀ → w y ≤ C - M * y := by
      intro y hyy
      have h1 := mvt_ge (C := -M) (hyy.trans (min_le_right _ _)) (fun s _ => h.dVE s)
        (fun s hs => by
          have := one_div_le_one_div_of_le (h.lam_pos y₀) (hlow s hs.2).le
          linarith)
      linarith [hN y (hyy.trans (min_le_left _ _))]
    have Eb : ∀ y, y ≤ min N y₀ → Ex y ≤ 100002 * (C + M) - 100002 * M * y := by
      intro y hyy
      have hu : u y ≤ w (y - 1) - w y := by
        have := mvt_le (C := -u y) (by linarith : y - 1 ≤ y) (fun s _ => h.dw s)
          (fun s hs => by linarith [h.u_anti hs.2.le])
        linarith
      have h2 := wb (y - 1) (by linarith)
      have h3 := h.w_pos y
      have h4 := h.u_pos y
      have h5 := h.eqW y
      have h6 : lam y ^ 2 ≤ 1 := pow_le_one₀ (h.lam_pos y).le (h.lam_le_one y)
      have h7 : 100000 * lam y ^ 2 * (du y + u y) ≤ 100000 * u y := by
        have a1 : 100000 * lam y ^ 2 * (du y + u y) ≤ 100000 * lam y ^ 2 * u y :=
          mul_le_mul_of_nonneg_left (by linarith [h.du_nonpos y]) (by positivity)
        have a2 := mul_le_mul_of_nonneg_right h6 h4.le
        linarith
      have h8 := h.w_pos (y - 1)
      linarith
    have t : Tendsto (fun y : ℝ => y * (y * (1 / 20000) + 100002 * M)) atBot atTop :=
      tendsto_id.atBot_mul_atBot₀ (tendsto_atBot_add_const_right _ _
        (tendsto_id.atBot_mul_const (by norm_num)))
    obtain ⟨y, h1, h2, h3⟩ := ((t.eventually_gt_atTop (100002 * (C + M))).and
      ((eventually_le_atBot (min N y₀)).and (eventually_le_atBot 0))).exists
    have h4 := Real.quadratic_le_exp_of_nonneg (x := -y / 100) (by linarith)
    have h5 : Real.exp (-y / 100) = Ex y := rfl
    rw [h5] at h4
    nlinarith [Eb y h2]
  · refine right_of_tendsto (L := -1) h.right_end.1.neg fun y => ?_
    have : 1 / (1 + Ex y / 100) < 1 := (div_lt_one (h1E y)).mpr (by linarith [Ex_pos y])
    linarith

lemma lam_mono : Monotone lam := fun a b hab => by
  have := mvt_ge (C := 0) hab (fun s _ => h.dlam s) (fun s _ => h.dlam_nonneg s)
  linarith

/-- Section 5: `w ≤ E`. -/
lemma w_le (y₀ : ℝ) : w y₀ ≤ Ex y₀ := by
  by_contra hc
  push Not at hc
  have neg : ∀ y, Ex y < w y → du y < -u y := by
    intro y hy
    have h1 := h.eqW y
    have h2 : 100000 * lam y ^ 2 * (du y + u y) < 0 := by linarith [h.u_pos y]
    have h3 : 0 < 100000 * lam y ^ 2 := by have := h.lam_pos y; positivity
    linarith [(pos_iff_neg_of_mul_neg h2).mp h3]
  have hcont : Continuous fun y => w y - Ex y :=
    continuous_iff_continuousAt.mpr fun y => (h.dwE y).continuousAt
  have left : ∀ y, y ≤ y₀ → Ex y < w y := by
    intro y hy
    by_contra hn
    push Not at hn
    have ht : Tendsto (fun y => w y - Ex y) atTop (𝓝 0) := by simpa using h.w_top.sub Ex_top
    obtain ⟨b, hb1, hb2⟩ := ((ht.eventually (gt_mem_nhds (sub_pos.mpr hc))).and
      (eventually_ge_atTop y₀)).exists
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y₀, hy, hb2⟩ hcont.continuousOn
    have h1 : w y₀ - Ex y₀ ≤ w m - Ex m := hmax ⟨hy, hb2⟩
    have hma : y < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have hmb : m < b := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have hloc : IsLocalMax (fun y => w y - Ex y) m := hmax.isLocalMax (Icc_mem_nhds hma hmb)
    have h0 := hloc.hasDerivAt_eq_zero (h.dwE m)
    refine not_isLocalMax (Eventually.of_forall h.dwE) h0
      ((h.du' m).neg.add ((dEx m).div_const 100)) ?_ hloc
    linarith [neg m (by linarith), Ex_pos m]
  -- `u ≥ c₁ e^{-y}`
  have dexp : ∀ y, HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-y)) y := fun y => by
    simpa using (hasDerivAt_neg y).exp
  set c₁ := u y₀ * Real.exp y₀ with hc₁
  have hc₁p : 0 < c₁ := mul_pos (h.u_pos _) (Real.exp_pos _)
  have ub : ∀ y, y ≤ y₀ → c₁ * Real.exp (-y) ≤ u y := by
    intro y hy
    have h1 := mvt_le (C := 0) hy (fun s _ => (h.du' s).mul (Real.hasDerivAt_exp s)) (fun s hs => by
      have := mul_neg_of_neg_of_pos (by linarith [neg s (left s hs.2.le)] : du s + u s < 0)
        (Real.exp_pos s)
      linarith)
    simp only [Pi.mul_apply] at h1
    have h2 : c₁ ≤ u y * Real.exp y := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-y)).le
    rwa [mul_assoc (u y), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h3
  have wb : ∀ y, y ≤ y₀ → w y₀ - c₁ * Real.exp (-y₀) + c₁ * Real.exp (-y) ≤ w y := by
    intro y hy
    have h1 := mvt_le (C := 0) hy (fun s _ => (h.dw s).sub ((dexp s).const_mul c₁))
      (fun s hs => by linarith [ub s hs.2.le])
    simp only [Pi.sub_apply] at h1
    linarith
  obtain ⟨c, hF⟩ := h.F_bot
  set C := w y₀ - c₁ * Real.exp (-y₀) with hC
  have t : Tendsto (fun y => Ex y * (c₁ * Ex y - 1)) atBot atTop :=
    Ex_bot.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (Ex_bot.const_mul_atTop hc₁p))
  obtain ⟨Y, hY⟩ := eventually_atBot.mp ((t.eventually_gt_atTop (200000 + c + 1 - C)).and
    ((eventually_le_atBot (min y₀ 0)).and (hF.eventually (gt_mem_nhds (lt_add_one c)))))
  obtain ⟨t, ht, h1⟩ := exists_lt_left (a := Y) one_pos (fun t _ => h.dlam t) (fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hY y hy
    have h4 := wb y (h2.trans (min_le_left _ _))
    have h5 : Ex y ^ 2 ≤ Real.exp (-y) := by
      unfold Ex
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith [h2.trans (min_le_right _ _)]
    have h6 := mul_le_mul_of_nonneg_left h5 hc₁p.le
    have h7 : 200000 ≤ V y := by nlinarith
    have h8 : 0 < 1 / 100000 / lam y := div_pos (by norm_num) (h.lam_pos y)
    linarith [h.lam_le_one y]) 0
  linarith [h.lam_pos t]

end NM

end KV
