import H1
import H2
open MeasureTheory Filter Set Topology
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} {g : ℕ → Game E}
namespace Game

lemma zp_ev (hh : Tendsto (fun k => (g k).m .h) atTop atTop) {ω : ℝ} (h : 0 < ω) : ∀ᶠ k in atTop, (g k).ZP ω := by
  obtain ⟨M, hM⟩ := zp (E := E) h
  filter_upwards [hh.eventually_ge_atTop M] with k hk using hM _ hk

lemma Q_neg (G : Game E) (θ) {p : ℝ} (hp : p < 0) : G.Q θ p = G.m θ := by
  unfold Q
  have h1 : (Ioi p : Set ℝ) =ᵐ[G.ν θ] univ :=
    eventuallyEq_univ.2 ((G.bid_ae θ).mono fun b hb => show p < b by linarith [hb.1])
  rw [measureReal_congr h1, probReal_univ, mul_one]
lemma Q_vh (G : Game E) (θ) {p : ℝ} (hp : E.vh ≤ p) : G.Q θ p = 0 := by
  unfold Q
  have : (G.ν θ).real (Ioi p) = 0 := by
    rw [measureReal_def, show G.ν θ (Ioi p) = 0 from measure_mono_null (t := {b | ¬ (0 ≤ b ∧ b ≤ E.vh)})
      (fun y hy h => absurd (hp.trans_lt (show p < y from hy)) (not_lt.2 h.2)) (G.bid_ae θ)]; rfl
  rw [this, mul_zero]

/-- no winning bids below `v_l` -/
lemma below (hl : Tendsto (fun k => (g k).m .l) atTop atTop) {p : ℝ} (hp : p < E.vl) (a : ℝ) :
    ∀ᶠ k in atTop, a < (g k).Q .l p := by
  rcases lt_or_ge p 0 with h | h
  · filter_upwards [hl.eventually_gt_atTop a] with k hk; rwa [Q_neg _ _ h]
  · have r1 := E.ρ_pos .l
    have q : 0 < E.ρ .l * (Real.exp (-a) * (E.vl - (p + E.vl) / 2)) := by
      have : 0 < E.vl - (p + E.vl) / 2 := by linarith
      positivity
    filter_upwards [hl.eventually_gt_atTop (E.Ev / (E.ρ .l * (Real.exp (-a) * (E.vl - (p + E.vl) / 2))))] with k hk
    by_contra hc; push Not at hc
    have := (g k).low_fin (p := p) (p' := (p + E.vl) / 2) (by linarith) (by linarith) (by linarith)
    rw [div_lt_iff₀ q] at hk
    have m := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hc)) (show 0 ≤ E.vl - (p + E.vl) / 2 by linarith)
    have := mul_le_mul_of_nonneg_left m (mul_pos r1 ((g k).m_pos .l)).le
    nlinarith

lemma U_ev (hh : Tendsto (fun k => (g k).m .h) atTop atTop) (hD : Tendsto (fun k => (g k).Δ) atTop (𝓝 0))
    {p a e : ℝ} {Λ : ℕ → ℝ} (h1 : ∀ k, 1 ≤ Λ k) (hΛ : ∀ᶠ k in atTop, (g k).lam ≤ Λ k) (h0 : 0 ≤ p) (e0 : 0 < e) (he : p + e < E.vh)
    (h : ∀ᶠ k in atTop, e + (p + e - E.vl) / (g k).c < (E.vh - p - e) * Real.exp (-((Λ k - 1) * a))) :
    ∀ᶠ k in atTop, a < (g k).Q .l p := by
  filter_upwards [hΛ, h, hD.eventually (ge_mem_nhds e0), zp_ev hh (show 0 < e * Real.exp (-a) by positivity)] with k k1 k2 k3 k4
  by_contra hc; push Not at hc
  have := (g k).U_fin (h1 k) k1 h0 (by linarith) e0 k3 k4 (a := a) (by rw [mul_assoc, ← Real.exp_add]; simp) (by positivity) hc
  have m : Real.exp (-((Λ k - 1) * a)) ≤ Real.exp (-((Λ k - 1) * (g k).Q .l p)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hc (by linarith [h1 k])))
  have := mul_le_mul_of_nonneg_left m (show 0 ≤ E.vh - p - e by linarith)
  linarith

/-- a mass that is large in state `l` is large in state `h` -/
lemma Qh_top {p R₀ : ℝ} (hR : 0 < R₀) (hr : ∀ᶠ k in atTop, R₀ ≤ (g k).R) (h : ∀ a, ∀ᶠ k in atTop, a < (g k).Q .l p) (a : ℝ) :
    ∀ᶠ k in atTop, a < (g k).Q .h p := by
  have L0 := L_pos (lo_mem (E := E))
  filter_upwards [hr, h (|a| / (E.L E.lo * R₀))] with k k1 k2
  have := (g k).ratio_ge (B := Ioi p) measurableSet_Ioi (κ := E.L E.lo) fun x hx _ => L_ge hx
  rw [div_lt_iff₀ (by positivity)] at k2
  have q := (g k).Q_nonneg .l p
  have m : E.L E.lo * R₀ * (g k).Q .l p ≤ E.L E.lo * (g k).R * (g k).Q .l p := by gcongr
  have := le_abs_self a
  unfold Q at *; linarith

lemma exp_zero {f : ℕ → ℝ} (h : ∀ a, ∀ᶠ k in atTop, a < f k) : Tendsto (fun k => Real.exp (-f k)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop.2 fun a => (h a).mono fun _ h => h.le)

section above
variable {lam : ℝ}

lemma ratio_ev (hl : Tendsto (fun k => (g k).m .l) atTop atTop) {R₁ : ℝ} (hR : ∀ᶠ k in atTop, (g k).R ≤ R₁) (hR1 : 0 < R₁)
    (a : ℝ) {δ : ℝ} (d0 : 0 < δ) : ∀ᶠ k in atTop, ∀ T, E.vl ≤ T → (g k).Q .l T ≤ a →
      ((g k).lam - δ) * (g k).Q .l T ≤ (g k).Q .h T := by
  obtain ⟨M, hM⟩ := upper (E := E) (κ := E.gbar - δ / R₁) (by have := div_pos d0 hR1; linarith) a
  filter_upwards [hl.eventually_ge_atTop M, hR] with k k1 k2 T hT hq
  have := hM _ k1 (Ioi T) measurableSet_Ioi (fun b hb => ⟨hT.trans (show T < b from hb).le, fun b' h => (show T < b from hb).trans_le h⟩) hq
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((g k).Q_nonneg .l T)) this
  have : δ / R₁ * (g k).R ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ hR1]; exact mul_le_mul_of_nonneg_left k2 d0.le
  unfold lam; nlinarith

variable (hl : Tendsto (fun k => (g k).m .l) atTop atTop) (hh : Tendsto (fun k => (g k).m .h) atTop atTop)
  (hD : Tendsto (fun k => (g k).Δ) atTop (𝓝 0)) (hlam : Tendsto (fun k => (g k).lam) atTop (𝓝 lam)) (h1 : 1 < lam)
include hl hh hD hlam h1

lemma R_bd : ∀ᶠ k in atTop, (g k).R ≤ (lam + 1) / E.gbar := by
  filter_upwards [hlam.eventually (ge_mem_nhds (show lam < lam + 1 by linarith))] with k hk
  rw [le_div_iff₀ gbar_pos]; unfold Game.lam at hk; linarith

lemma c_lim : Tendsto (fun k => (g k).c) atTop (𝓝 (E.odds * lam)) := hlam.const_mul _

lemma noatom {a ε : ℝ} (e0 : 0 < ε) : ∀ᶠ k in atTop, ∀ x ∈ Icc E.lo E.hi, E.vl ≤ (g k).β x →
    (g k).Q .l ((g k).β x) ≤ a → (g k).P .l ((g k).β x) < ε := by
  have c0 : 0 < E.odds * lam := mul_pos odds_pos (by linarith)
  have v := sub_pos.2 E.v_lt
  obtain ⟨η, n0, n1, hη⟩ := atom_gap (l₁ := (1 + lam) / 2) (by linarith) e0
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, Real.exp (δ * a) * (1 - η) ≤ 1 - η / 2 := by
    have : Tendsto (fun δ : ℝ => Real.exp (δ * a) * (1 - η)) (𝓝[>] 0) (𝓝 (Real.exp (0 * a) * (1 - η))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul, Real.exp_zero, one_mul] at this
    obtain ⟨δ, h, h'⟩ := ((this.eventually (ge_mem_nhds (show 1 - η < 1 - η/2 by linarith))).and self_mem_nhdsWithin).exists
    exact ⟨δ, h', h⟩
  set Z := η / 2 * Real.exp (-((lam - 1) * a)) * (E.vh - E.vl) with hZ
  have Z0 : 0 < Z := by positivity
  set C := (2 + 1 / (E.odds * lam)) * (1 + E.odds * lam) with hC
  have C0 : 0 < C := by positivity
  set e := Z / (2 * C) with he
  have ee : 0 < e := by positivity
  have t1 : Tendsto (fun k => η / 2 * Real.exp (-(((g k).lam - 1) * a)) * (E.vh - E.vl)) atTop (𝓝 Z) := by
    have : Continuous fun l : ℝ => η / 2 * Real.exp (-((l - 1) * a)) * (E.vh - E.vl) := by fun_prop
    exact (this.tendsto lam).comp hlam
  have cl := c_lim hl hh hD hlam h1
  have t2 : Tendsto (fun k => e * (2 + 1 / (g k).c) * (1 + (g k).c)) atTop (𝓝 (e * C)) := by
    rw [hC, ← mul_assoc]
    exact ((tendsto_const_nhds.add (tendsto_const_nhds.div cl c0.ne')).const_mul e).mul (tendsto_const_nhds.add cl)
  have lt : e * C < Z := by rw [he]; field_simp; linarith
  filter_upwards [t2.eventually_lt t1 lt, zp_ev hh (show 0 < e * Real.exp (-a) by positivity), hD.eventually (ge_mem_nhds ee),
    hlam.eventually (le_mem_nhds (show (1 + lam) / 2 < lam by linarith)),
    ratio_ev hl (R_bd hl hh hD hlam h1) (div_pos (by linarith) gbar_pos) a d0] with k k1 k2 k3 k4 k5 x hx hv ha
  by_contra hc; push Not at hc
  have := (g k).atom_fin (ω := e * Real.exp (-a)) (a := a) (e := e) (η := η) (ε := ε) (δ := δ) (by linarith) ee k3 k2
    (by rw [mul_assoc, ← Real.exp_add]; simp) (by positivity) hx hv ha hc e0 (hη _ k4 _ hc) n0 (k5 _ hv ha) d0.le hδ n1
  linarith

/-- lower bound of the distribution function in state `l` -/
theorem up_bound {a p : ℝ} (a0 : 0 < a) (hp : E.vl < p) (hp' : p < E.vh)
    (h : E.odds * lam * Real.exp (-((lam - 1) * a)) < (p - E.vl) / (E.vh - p)) : ∀ᶠ k in atTop, (g k).Q .l p ≤ a := by
  obtain ⟨s, s0, s1, s2, s3⟩ : ∃ s > 0, E.odds * lam * (Real.exp s * Real.exp (-((lam - s - 1) * (a - 2 * s)))) < (p - E.vl) / (E.vh - p)
      ∧ s < lam - 1 ∧ 2 * s < a := by
    have : Tendsto (fun s : ℝ => E.odds * lam * (Real.exp s * Real.exp (-((lam - s - 1) * (a - 2 * s))))) (𝓝[>] 0)
        (𝓝 (E.odds * lam * (Real.exp 0 * Real.exp (-((lam - 0 - 1) * (a - 2 * 0)))))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [Real.exp_zero, one_mul, sub_zero, mul_zero, sub_zero] at this
    obtain ⟨s, ⟨h1, h2⟩, h3⟩ := ((this.eventually (gt_mem_nhds h)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < min (lam - 1) (a/2) from lt_min (by linarith) (by linarith)))).and self_mem_nhdsWithin |>.exists
    exact ⟨s, h3, h1, h2.2.trans_le (min_le_left _ _), by have := h2.2.trans_le (min_le_right _ _); linarith⟩
  have t : Tendsto (fun k => (g k).c * (Real.exp s * Real.exp (-(((g k).lam - s - 1) * (a - 2 * s))))) atTop
      (𝓝 (E.odds * lam * (Real.exp s * Real.exp (-((lam - s - 1) * (a - 2 * s)))))) := by
    refine (c_lim hl hh hD hlam h1).mul ?_
    have : Continuous fun l : ℝ => Real.exp s * Real.exp (-((l - s - 1) * (a - 2 * s))) := by fun_prop
    exact (this.tendsto lam).comp hlam
  filter_upwards [t.eventually (gt_mem_nhds s1), noatom hl hh hD hlam h1 (a := a) s0,
    ratio_ev hl (R_bd hl hh hD hlam h1) (div_pos (by linarith) gbar_pos) a s0,
    hlam.eventually (lt_mem_nhds (show 1 + s < lam by linarith))] with k k1 k2 k3 k4
  by_contra hc; push Not at hc
  obtain ⟨x, hx, q0, q1, q2⟩ := (g k).quantile .l a0.le s0 hc (by linarith)
  have hv : E.vl ≤ (g k).β x := by linarith
  have pa := k2 x hx hv q1
  have ra := k3 _ hv q1
  have ir := (g k).ir hx
  set T := (g k).β x
  have tb := (g k).β_mem hx
  have c0 := (g k).c_pos
  have w1 : Real.exp (-((g k).Q .l T) - s) ≤ (g k).W .l T := (Real.exp_le_exp.2 (by linarith)).trans ((g k).W_ge .l T)
  have w2 := (g k).W_le .h T
  have i1 : Real.exp (-((g k).Q .l T) - s) * (p - E.vl) ≤ (g k).c * (Real.exp (-(g k).Q .h T) * (E.vh - p)) := by
    calc _ ≤ (g k).W .l T * (T - E.vl) := mul_le_mul w1 (by linarith) (by linarith) ((g k).W_pos .l T).le
      _ ≤ _ := ir
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul w2 (by linarith) (sub_nonneg.2 tb.2) (Real.exp_pos _).le) c0.le
  have i2 : (p - E.vl) / (E.vh - p) ≤ (g k).c * (Real.exp s * Real.exp ((g k).Q .l T - (g k).Q .h T)) := by
    rw [div_le_iff₀ (by linarith)]
    have e : Real.exp ((g k).Q .l T + s) * Real.exp (-((g k).Q .l T) - s) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left i1 (Real.exp_pos ((g k).Q .l T + s)).le
    rw [← mul_assoc, e, one_mul] at this
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_add, show s + ((g k).Q .l T - (g k).Q .h T) = ((g k).Q .l T + s) + -(g k).Q .h T by ring, Real.exp_add ((g k).Q .l T + s)]; ring
  have i3 : Real.exp ((g k).Q .l T - (g k).Q .h T) ≤ Real.exp (-(((g k).lam - s - 1) * (a - 2 * s))) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (show a - 2 * s ≤ (g k).Q .l T by linarith) (show 0 ≤ (g k).lam - s - 1 by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i3 (Real.exp_pos s).le) c0.le
  linarith

/-- upper bound -/
theorem lo_bound {a p : ℝ} (hp : E.vl ≤ p) (hp' : p < E.vh)
    (h : (p - E.vl) / (E.vh - p) < E.odds * lam * Real.exp (-((lam - 1) * a))) : ∀ᶠ k in atTop, a < (g k).Q .l p := by
  have c0 : 0 < E.odds * lam := mul_pos odds_pos (by linarith)
  have cl := c_lim hl hh hD hlam h1
  have h' : 0 + (p + 0 - E.vl) / (E.odds * lam) < (E.vh - p - 0) * Real.exp (-((lam - 1) * a)) := by
    rw [zero_add, add_zero, sub_zero, div_lt_iff₀ c0]
    rw [div_lt_iff₀ (by linarith)] at h; linarith
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e + (p + e - E.vl) / (E.odds * lam) < (E.vh - p - e) * Real.exp (-((lam - 1) * a)) ∧ p + e < E.vh := by
    have t1 : Tendsto (fun e : ℝ => e + (p + e - E.vl) / (E.odds * lam)) (𝓝[>] 0) (𝓝 (0 + (p + 0 - E.vl) / (E.odds * lam))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun e : ℝ => (E.vh - p - e) * Real.exp (-((lam - 1) * a))) (𝓝[>] 0) (𝓝 ((E.vh - p - 0) * Real.exp (-((lam - 1) * a)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    obtain ⟨e, h1, h2⟩ := ((t1.eventually_lt t2 h').and (Ioo_mem_nhdsGT (show (0:ℝ) < E.vh - p by linarith))).exists
    exact ⟨e, h2.1, h1, by linarith [h2.2]⟩
  refine U_ev hh hD (Λ := fun k => max 1 (g k).lam) (fun k => le_max_left _ _) (.of_forall fun k => le_max_right _ _) (E.vl_nonneg.trans hp) e0 e2 ?_
  have t1 : Tendsto (fun k => e + (p + e - E.vl) / (g k).c) atTop (𝓝 (e + (p + e - E.vl) / (E.odds * lam))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div cl c0.ne')
  have t2 : Tendsto (fun k => (E.vh - p - e) * Real.exp (-((max 1 (g k).lam - 1) * a))) atTop (𝓝 ((E.vh - p - e) * Real.exp (-((lam - 1) * a)))) := by
    have : Continuous fun l : ℝ => (E.vh - p - e) * Real.exp (-((max 1 l - 1) * a)) := by fun_prop
    have := (this.tendsto lam).comp hlam
    rwa [max_eq_right h1.le] at this
  exact t1.eventually_lt t2 e1
end above
end Game
end LW
