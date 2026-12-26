import K0
open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
variable {E : Prim} {g : ℕ → Game E}
namespace Game
/-- state `h` from state `l` -/
lemma Qh_lim (hl : Tendsto (fun k => (g k).m .l) atTop atTop) {lam : ℝ} (hlam : Tendsto (fun k => (g k).lam) atTop (𝓝 lam))
    {p q : ℝ} (hp : E.vl ≤ p) (hq : Tendsto (fun k => (g k).Q .l p) atTop (𝓝 q)) :
    Tendsto (fun k => (g k).Q .h p) atTop (𝓝 (lam * q)) := by
  have q0 : 0 ≤ q := ge_of_tendsto' hq fun k => (g k).Q_nonneg .l p
  have gb := gbar_pos (E := E)
  have lam0 : 0 ≤ lam := ge_of_tendsto' hlam fun k => (g k).lam_pos.le
  have t := hlam.mul hq
  have hR : ∀ᶠ k in atTop, (g k).R ≤ (lam + 1) / E.gbar := by
    filter_upwards [hlam.eventually (ge_mem_nhds (show lam < lam + 1 by linarith))] with k hk
    rw [le_div_iff₀ gb]; unfold Game.lam at hk; linarith
  have err : Tendsto (fun k => (g k).lam * (g k).Q .l p - (g k).Q .h p) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε e0
    have d0 : 0 < ε / (q + 2) := by positivity
    filter_upwards [ratio_ev hl hR (by positivity) (q + 1) d0, hq.eventually (ge_mem_nhds (show q < q + 1 by linarith))] with k k1 k2
    have a := k1 p hp k2
    have b := (g k).Q_ratio p
    have c := mul_le_mul_of_nonneg_left k2 d0.le
    have : ε / (q + 2) * (q + 1) < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; linarith
  have := t.sub err
  simpa using this
end Game

lemma Ev_le_iff {c p : ℝ} (c0 : 0 < c) (hp : p < E.vh) :
    (E.vl + c * E.vh) / (1 + c) ≤ p ↔ c ≤ (p - E.vl) / (E.vh - p) := by
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]; constructor <;> intro h <;> linarith

variable {r : ℝ≥0∞} (S : Seq E r)
/-- the limit of the mean number of bids above `p`, in state `l` -/
lemma q_lim (hr : r ≠ ⊤) (h1 : 1 < E.gbar * r.toReal) {p : ℝ} (hp : E.vl < p) :
    ∃ q ≥ 0, Tendsto (fun k => (S.G k).Q .l p) atTop (𝓝 q) ∧ OmegaL E r.toReal p = Real.exp (-q) := by
  have hlam := S.lam_lim hr
  set lam := E.gbar * r.toReal with hL
  have o := odds_pos (E := E)
  have c0 : 0 < E.odds * lam := mul_pos o (by linarith)
  have as : E.odds * E.gbar * r.toReal = E.odds * lam := by rw [hL]; ring
  unfold OmegaL; rw [if_neg (not_le.2 hp), as, ← hL]
  rcases lt_or_ge p E.vh with hv | hv
  swap
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · simp_rw [Game.Q_vh _ _ hv]; exact tendsto_const_nhds
    · rw [if_pos]
      · simp
      · rw [div_le_iff₀ (by linarith)]; nlinarith [E.v_lt]
  have K0 : 0 < (p - E.vl) / (E.vh - p) := div_pos (by linarith) (by linarith)
  set K := (p - E.vl) / (E.vh - p) with hK
  by_cases hc : (E.vl + E.odds * lam * E.vh) / (1 + E.odds * lam) ≤ p
  · rw [if_pos hc]
    refine ⟨0, le_rfl, ?_, by simp⟩
    rw [Ev_le_iff c0 hv] at hc
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le ((S.G k).Q_nonneg .l p), fun a ha => ?_⟩
    refine (Game.up_bound S.hl S.hh S.hD hlam h1 (a := a/2) (by linarith) hp hv ?_).mono fun k hk => by linarith
    refine lt_of_lt_of_le ?_ hc
    have : Real.exp (-((lam - 1) * (a/2))) < 1 := by
      rw [Real.exp_lt_one_iff]; have := mul_pos (sub_pos.2 h1) (half_pos ha); linarith
    nlinarith
  · rw [if_neg hc]
    rw [Ev_le_iff c0 hv, not_le] at hc
    change K < _ at hc
    have l1 : 0 < lam - 1 := by linarith
    set q := Real.log (E.odds * lam / K) / (lam - 1) with hq
    have q0 : 0 < q := div_pos (Real.log_pos (by rw [lt_div_iff₀ K0]; linarith)) l1
    have ex : E.odds * lam * Real.exp (-((lam - 1) * q)) = K := by
      rw [hq, mul_div_cancel₀ _ l1.ne', Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    refine ⟨q, q0.le, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, ?_⟩
    · refine Game.lo_bound S.hl S.hh S.hD hlam h1 hp.le hv ?_
      rw [← hK, ← ex]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left ha l1))) c0
    · refine (Game.up_bound S.hl S.hh S.hD hlam h1 (a := (q + a)/2) (by linarith) hp hv ?_).mono fun k hk => by linarith
      rw [← hK, ← ex]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left (by linarith) l1))) c0
    · rw [show 1 / (E.odds * lam) * K = (E.odds * lam / K)⁻¹ by field_simp, Real.rpow_def_of_pos (by positivity), Real.log_inv]
      congr 1; rw [hq]; ring

/-- no mass at or below `v_l` in the limit -/
lemma low_lim (hr : r ≠ ⊤) (h1 : 1 < E.gbar * r.toReal) {p : ℝ} (hp : p ≤ E.vl) (a : ℝ) : ∀ᶠ k in atTop, a < (S.G k).Q .l p := by
  rcases hp.lt_or_eq with h | rfl
  · exact Game.below S.hl h a
  · refine Game.lo_bound S.hl S.hh S.hD (S.lam_lim hr) h1 le_rfl E.v_lt ?_
    rw [sub_self, zero_div]
    have := odds_pos (E := E); positivity

/-- **Item 1 for finite `r`** -/
theorem item1_fin (hr : r ≠ ⊤) (h : 1 < ENNReal.ofReal E.gbar * r) (θ : State) (p : ℝ) :
    Tendsto (fun k => F E (S.m k) (S.β k) θ p) atTop (𝓝 (Omega E r.toReal p θ)) := by
  have h1 := one_lt_real hr h
  simp_rw [S.F_G]
  rcases le_or_gt p E.vl with hp | hp
  · have z : OmegaL E r.toReal p = 0 := by unfold OmegaL; rw [if_pos hp]
    have l := low_lim S hr h1 hp
    cases θ
    · show Tendsto _ _ (𝓝 (OmegaL E r.toReal p ^ (E.gbar * r.toReal)))
      rw [z, Real.zero_rpow (by linarith)]
      have r0 : 0 < r.toReal := by
        by_contra hc; push Not at hc
        have := mul_nonpos_of_nonneg_of_nonpos (gbar_pos (E := E)).le hc; linarith
      exact Game.exp_zero (Game.Qh_top (half_pos r0) ((S.R_lim hr).eventually (le_mem_nhds (by linarith))) l)
    · show Tendsto _ _ (𝓝 (OmegaL E r.toReal p)); rw [z]; exact Game.exp_zero l
  · obtain ⟨q, q0, t, e⟩ := q_lim S hr h1 hp
    cases θ
    · show Tendsto _ _ (𝓝 (OmegaL E r.toReal p ^ (E.gbar * r.toReal)))
      rw [e, ← Real.exp_mul, show -q * (E.gbar * r.toReal) = -(E.gbar * r.toReal * q) by ring]
      exact (Real.continuous_exp.tendsto _).comp (Game.Qh_lim S.hl (S.lam_lim hr) hp.le t).neg
    · show Tendsto _ _ (𝓝 (OmegaL E r.toReal p)); rw [e]
      exact (Real.continuous_exp.tendsto _).comp t.neg
end LW
