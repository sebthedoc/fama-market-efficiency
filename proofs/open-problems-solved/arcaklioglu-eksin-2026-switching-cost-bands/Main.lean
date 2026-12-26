/-
Arcaklioglu and Eksin (2026), "Dynamic Persuasion: Managing Reputation under Censored Feedback",
arXiv:2610.40881v1 [eess.SY] (29 Oct 2026), Section 3.4, p. 24 (Eq. (56) and text after Theorem 4):

  "The converse confirms this reading. Suppose the sender pays a fixed cost η > 0 each time it
   switches mode. One cycle then contains two switches, and the cycle payoff becomes
     ∫_s^S W G dr - 2 ρ (1 - p_h) η / ∫_s^S W dr.
   Since a degenerate band switches modes in a positive fraction of periods while a wide band
   switches only twice per cycle, we expect nondegenerate bands to become strictly optimal once
   η is large enough; we do not prove this, and state it as a conjecture supported by the
   switching-cost experiment in Section 4."

On p. 22 (right after Eq. (56)), the paper defines the boundary (zero-switch) (s, S) policies:
  "for s = 0 or S = 1 one phase never ends and the policy is the constant rate u ≡ 1 or u ≡ 0."
Their long-run payoffs are G(0) = q(0) and G(1) = p_h q(1) = p_h, with zero ongoing switching cost.

We prove three exact, unconditional theorems for the paper's regenerative-cycle payoff Jhat:
  1. `no_band_beats_corners_of_large_eta`: For EVERY p_h ∈ (0, 1), γ ∈ (0, 1], M > 0, ρ > 0,
     and EVERY η > (1 + 1 / (p_h * M)) / (2 * ρ * γ), NO nondegenerate band 0 < s < S < 1
     can beat max(G(0), G(1)):
       Jhat η p_h γ M ρ s S < max (G p_h γ M 0) (G p_h γ M 1).
     Thus, as η → ∞ at any fixed ρ > 0, the conjecture is FALSE (the constant corner policies
     s = 0 or S = 1 strictly dominate every nondegenerate band).
  2. `band_beats_corners_of_small_eta`: Whenever max(G(0), G(1)) < G(r₀) for some r₀ ∈ (0, 1),
     there exist 0 < s < S < 1 and η_hi > 0 such that for ALL η ∈ (0, η_hi),
       max (G p_h γ M 0) (G p_h γ M 1) < Jhat η p_h γ M ρ s S.
  3. `degenerate_limit_neg_inf`: For every τ ∈ (0, 1), η > 0, and B : ℝ, there exists δ > 0
     such that every nondegenerate band 0 < s < S < 1 around τ with S - s < δ has
       Jhat η p_h γ M ρ s S < B.
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
open MeasureTheory intervalIntegral

noncomputable section

namespace SwitchingCostBands

/-- Smooth purchase rule (Eq. (9) written in terms of the tolerance `M = (1 + c_o) / c_l`). -/
def q (ph M r : ℝ) : ℝ :=
  ph * M / (ph * M + (1 - ph) * (1 - r))

/-- Regenerative-cycle weight `W(r) = 1 / (1 - r) + 1 / (γ * r)` (Eq. (58)). -/
def W (gam r : ℝ) : ℝ :=
  1 / (1 - r) + 1 / (gam * r)

/-- Stationary payoff `G(r) = q(r) * (1 - r + p_h * γ * r) / (1 - r + γ * r)` (Eq. (58)). -/
def G (ph gam M r : ℝ) : ℝ :=
  q ph M r * ((1 - r + ph * gam * r) / (1 - r + gam * r))

/-- Regenerative-cycle payoff with fixed switching cost `η > 0` per mode switch (p. 24). -/
def Jhat (η ph gam M ρ s S : ℝ) : ℝ :=
  ((∫ r in s..S, W gam r * G ph gam M r) - 2 * ρ * (1 - ph) * η) /
  (∫ r in s..S, W gam r)

lemma q_zero (ph M : ℝ) : q ph M 0 = ph * M / (ph * M + (1 - ph)) := by
  unfold q; ring

lemma q_one {ph M : ℝ} (hph : 0 < ph) (hM : 0 < M) : q ph M 1 = 1 := by
  unfold q
  have hden : ph * M ≠ 0 := (mul_pos hph hM).ne'
  simp [hden]

lemma G_zero (ph gam M : ℝ) : G ph gam M 0 = q ph M 0 := by
  unfold G; simp

lemma G_one {ph gam M : ℝ} (hph : 0 < ph) (hM : 0 < M) (hgam : 0 < gam) :
    G ph gam M 1 = ph := by
  unfold G; rw [q_one hph hM]; simp [hgam.ne']

lemma W_pos {gam r : ℝ} (hgam : 0 < gam) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < W gam r := by
  unfold W
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  have h2 : 0 < gam * r := mul_pos hgam hr0
  positivity

private lemma den_f_pos {gam r : ℝ} (hgam0 : 0 < gam) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < 1 - r + gam * r := by
  by_cases hr : r = 0
  · subst hr; norm_num
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    linarith [mul_pos hgam0 hrp, sub_nonneg.mpr hr1]

lemma q_mem_Ioc {ph M r : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1) (hM : 0 < M)
    (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 < q ph M r ∧ q ph M r ≤ 1 := by
  unfold q
  have hnum : 0 < ph * M := mul_pos hph0 hM
  have hrem : 0 ≤ (1 - ph) * (1 - r) := mul_nonneg (by linarith) (by linarith)
  have hden : 0 < ph * M + (1 - ph) * (1 - r) := by linarith
  exact ⟨div_pos hnum hden, (div_le_one hden).mpr (by linarith)⟩

lemma G_mem_Icc {ph gam M r : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1) (hgam0 : 0 < gam)
    (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ G ph gam M r ∧ G ph gam M r ≤ 1 := by
  unfold G
  have hq := q_mem_Ioc hph0 hph1 hM hr0 hr1
  have hnum : 0 ≤ 1 - r + ph * gam * r := by
    have : 0 ≤ ph * gam * r := by positivity
    linarith
  have hden : 0 < 1 - r + gam * r := den_f_pos hgam0 hr0 hr1
  have hfrac_le : (1 - r + ph * gam * r) / (1 - r + gam * r) ≤ 1 :=
    (div_le_one hden).mpr (by nlinarith [mul_nonneg hgam0.le hr0])
  have hfrac_nn : 0 ≤ (1 - r + ph * gam * r) / (1 - r + gam * r) := div_nonneg hnum hden.le
  exact ⟨mul_nonneg hq.1.le hfrac_nn, by nlinarith [hq.1, hq.2, hfrac_nn, hfrac_le]⟩

/-- Elementary upper bound near `r = 0`: `G(r) - G(0) ≤ ((1 - ph) / (ph * M)) * r`. -/
lemma G_sub_G_zero_le {ph gam M r : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    G ph gam M r - G ph gam M 0 ≤ ((1 - ph) / (ph * M)) * r := by
  rw [G_zero]
  have hq := q_mem_Ioc hph0 hph1 hM hr0 hr1
  have hden_f : 0 < 1 - r + gam * r := den_f_pos hgam0 hr0 hr1
  have hf_le : (1 - r + ph * gam * r) / (1 - r + gam * r) ≤ 1 :=
    (div_le_one hden_f).mpr (by nlinarith [mul_nonneg hgam0.le hr0])
  have hG_le_q : G ph gam M r ≤ q ph M r := by
    unfold G; nlinarith [hq.1, hf_le]
  have hq_diff : q ph M r - q ph M 0 ≤ ((1 - ph) / (ph * M)) * r := by
    unfold q
    have hrem1 : 0 ≤ (1 - ph) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    have hpm : 0 < ph * M := mul_pos hph0 hM
    have hd1 : 0 < ph * M + (1 - ph) * (1 - r) := by linarith
    have hd2 : 0 < ph * M + (1 - ph) * (1 - 0) := by linarith
    have hid : ph * M / (ph * M + (1 - ph) * (1 - r)) -
        ph * M / (ph * M + (1 - ph) * (1 - 0)) =
        (ph * M * (1 - ph) * r) / ((ph * M + (1 - ph) * (1 - r)) * (ph * M + (1 - ph) * (1 - 0))) := by
      field_simp; ring
    rw [hid, div_le_iff₀ (mul_pos hd1 hd2)]
    have hprod : ph * M * (ph * M) ≤
        (ph * M + (1 - ph) * (1 - r)) * (ph * M + (1 - ph) * (1 - 0)) := by nlinarith
    have htarget : ((1 - ph) / (ph * M)) * r *
        ((ph * M + (1 - ph) * (1 - r)) * (ph * M + (1 - ph) * (1 - 0))) =
        (1 - ph) * r * (((ph * M + (1 - ph) * (1 - r)) * (ph * M + (1 - ph) * (1 - 0))) / (ph * M)) := by
      field_simp
    rw [htarget]
    have hdiv : ph * M ≤ ((ph * M + (1 - ph) * (1 - r)) * (ph * M + (1 - ph) * (1 - 0))) / (ph * M) := by
      rw [le_div_iff₀ hpm]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hph1.le) hr0]
  linarith

/-- Elementary upper bound near `r = 1`: `G(r) - G(1) ≤ ((1 - ph) / γ) * (1 - r)`. -/
lemma G_sub_G_one_le {ph gam M r : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hgam1 : gam ≤ 1) (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    G ph gam M r - G ph gam M 1 ≤ ((1 - ph) / gam) * (1 - r) := by
  rw [G_one hph0 hM hgam0]
  have hq := q_mem_Ioc hph0 hph1 hM hr0 hr1
  have hden_f : 0 < 1 - r + gam * r := den_f_pos hgam0 hr0 hr1
  have hnum_f : 0 ≤ 1 - r + ph * gam * r := by
    have : 0 ≤ ph * gam * r := by positivity
    linarith
  have hG_le : G ph gam M r ≤ (1 - r + ph * gam * r) / (1 - r + gam * r) := by
    unfold G; nlinarith [hq.2, div_nonneg hnum_f hden_f.le]
  have hdiff : (1 - r + ph * gam * r) / (1 - r + gam * r) - ph ≤ ((1 - ph) / gam) * (1 - r) := by
    have hid : (1 - r + ph * gam * r) / (1 - r + gam * r) - ph =
        ((1 - ph) * (1 - r)) / (1 - r + gam * r) := by
      rw [div_sub' hden_f.ne']
      congr 1; ring
    rw [hid]
    have hge : gam ≤ 1 - r + gam * r := by nlinarith
    rw [div_le_iff₀ hden_f]
    have hrhs : (1 - ph) / gam * (1 - r) * (1 - r + gam * r) =
        (1 - ph) * (1 - r) * ((1 - r + gam * r) / gam) := by field_simp
    rw [hrhs]
    have h1 : 1 ≤ (1 - r + gam * r) / gam := (one_le_div hgam0).mpr hge
    nlinarith [mul_nonneg (sub_nonneg.mpr hph1.le) (sub_nonneg.mpr hr1)]
  linarith

/-- Key pointwise bound: `W(r) * (G(r) - max(G(0), G(1)))` is uniformly bounded above
    on the entire open interval `(0, 1)` by `((1 - ph) / γ) * (1 + 1 / (ph * M))`. -/
lemma W_mul_excess_le {ph gam M r : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hgam1 : gam ≤ 1) (hM : 0 < M) (hr0 : 0 < r) (hr1 : r < 1) :
    W gam r * (G ph gam M r - max (G ph gam M 0) (G ph gam M 1)) ≤
    ((1 - ph) / gam) * (1 + 1 / (ph * M)) := by
  set Gc := max (G ph gam M 0) (G ph gam M 1)
  have hWpos := W_pos hgam0 hr0 hr1
  have hCnn : 0 ≤ ((1 - ph) / gam) * (1 + 1 / (ph * M)) := by
    have : 0 < 1 - ph := sub_pos.mpr hph1
    have : 0 < ph * M := mul_pos hph0 hM
    positivity
  by_cases hle : G ph gam M r ≤ Gc
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hWpos.le (sub_nonpos.mpr hle)) hCnn
  · have hpos : 0 < G ph gam M r - Gc := by linarith
    have h0 : G ph gam M r - Gc ≤ ((1 - ph) / (ph * M)) * r := by
      have : G ph gam M r - Gc ≤ G ph gam M r - G ph gam M 0 := sub_le_sub_left (le_max_left _ _) _
      linarith [G_sub_G_zero_le hph0 hph1 hgam0 hM hr0.le hr1.le]
    have h1 : G ph gam M r - Gc ≤ ((1 - ph) / gam) * (1 - r) := by
      have : G ph gam M r - Gc ≤ G ph gam M r - G ph gam M 1 := sub_le_sub_left (le_max_right _ _) _
      linarith [G_sub_G_one_le hph0 hph1 hgam0 hgam1 hM hr0.le hr1.le]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hgr : 0 < gam * r := mul_pos hgam0 hr0
    unfold W
    rw [add_mul]
    have ht1 : 1 / (1 - r) * (G ph gam M r - Gc) ≤ (1 - ph) / gam := by
      rw [one_div_mul_eq_div, div_le_iff₀ h1mr]; exact h1
    have ht2 : 1 / (gam * r) * (G ph gam M r - Gc) ≤ ((1 - ph) / gam) * (1 / (ph * M)) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hgr]
      have : ((1 - ph) / gam) * (1 / (ph * M)) * (gam * r) = ((1 - ph) / (ph * M)) * r := by
        field_simp
      rw [this]; exact h0
    linarith

lemma W_continuousOn {gam s S : ℝ} (hgam : 0 < gam) (hs0 : 0 < s) (hsS : s ≤ S) (hS1 : S < 1) :
    ContinuousOn (W gam) (Set.uIcc s S) := by
  intro r hr
  rw [Set.uIcc_of_le hsS] at hr
  have hr0 : 0 < r := lt_of_lt_of_le hs0 hr.1
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hS1
  unfold W
  exact (ContinuousAt.add
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hr1).ne')
    (continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_pos hgam hr0).ne')).continuousWithinAt

lemma G_continuousOn {ph gam M s S : ℝ} (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hM : 0 < M) (hs0 : 0 ≤ s) (hS1 : S ≤ 1) (hsS : s ≤ S) :
    ContinuousOn (G ph gam M) (Set.uIcc s S) := by
  intro r hr
  rw [Set.uIcc_of_le hsS] at hr
  have hden_q : ph * M + (1 - ph) * (1 - r) ≠ 0 := by
    have : 0 < ph * M := mul_pos hph0 hM
    have : 0 ≤ (1 - ph) * (1 - r) := mul_nonneg (by linarith) (by linarith [hr.2])
    linarith
  have hden_f : 1 - r + gam * r ≠ 0 :=
    (den_f_pos hgam0 (le_trans hs0 hr.1) (le_trans hr.2 hS1)).ne'
  unfold G q
  exact (ContinuousAt.mul
    (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) hden_q)
    (((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul continuousAt_id)).div
      ((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul continuousAt_id)) hden_f)).continuousWithinAt

lemma W_integral_pos {gam s S : ℝ} (hgam : 0 < gam) (hs0 : 0 < s) (hsS : s < S) (hS1 : S < 1) :
    0 < ∫ r in s..S, W gam r := by
  have hcont : ContinuousOn (W gam) (Set.Icc s S) := by
    have := W_continuousOn hgam hs0 hsS.le hS1
    rwa [Set.uIcc_of_le hsS.le] at this
  exact intervalIntegral.integral_pos hsS hcont
    (fun r hr => (W_pos hgam (lt_trans hs0 hr.1) (lt_of_le_of_lt hr.2 hS1)).le)
    ⟨(s + S) / 2, ⟨by linarith, by linarith⟩, W_pos hgam (by linarith) (by linarith)⟩

/-- **Theorem 1 (Refutation for large `η` at fixed `ρ > 0`):**
    Under the paper's regenerative-cycle payoff `Jhat` (Section 3.4, p. 24), including the
    zero-switch constant boundary policies `s = 0` (`u ≡ 1`, payoff `G(0)`) and `S = 1` (`u ≡ 0`,
    payoff `G(1)`) defined on p. 22, for EVERY `p_h ∈ (0, 1)`, `γ ∈ (0, 1]`, `M > 0`, `ρ > 0`,
    and EVERY `η > (1 + 1 / (p_h * M)) / (2 * ρ * γ)`, NO nondegenerate band `0 < s < S < 1`
    beats `max(G(0), G(1))`. -/
theorem no_band_beats_corners_of_large_eta
    {ph gam M ρ η s S : ℝ}
    (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hgam1 : gam ≤ 1)
    (hM : 0 < M) (hρ : 0 < ρ)
    (hs0 : 0 < s) (hsS : s < S) (hS1 : S < 1)
    (hη : (1 + 1 / (ph * M)) / (2 * ρ * gam) < η) :
    Jhat η ph gam M ρ s S < max (G ph gam M 0) (G ph gam M 1) := by
  set Gc := max (G ph gam M 0) (G ph gam M 1)
  have hWint_pos : 0 < ∫ r in s..S, W gam r := W_integral_pos hgam0 hs0 hsS hS1
  have hWcont : ContinuousOn (W gam) (Set.uIcc s S) := W_continuousOn hgam0 hs0 hsS.le hS1
  have hGcont : ContinuousOn (G ph gam M) (Set.uIcc s S) :=
    G_continuousOn hph0 hph1 hgam0 hM hs0.le hS1.le hsS.le
  have hW_int : IntervalIntegrable (W gam) volume s S := hWcont.intervalIntegrable
  have hWG_int : IntervalIntegrable (fun r => W gam r * G ph gam M r) volume s S :=
    (hWcont.mul hGcont).intervalIntegrable
  have hWGc_int : IntervalIntegrable (fun r => W gam r * Gc) volume s S :=
    (hWcont.mul continuousOn_const).intervalIntegrable
  unfold Jhat
  rw [div_lt_iff₀ hWint_pos]
  have hsub : (∫ r in s..S, W gam r * G ph gam M r) - Gc * (∫ r in s..S, W gam r) =
      ∫ r in s..S, W gam r * (G ph gam M r - Gc) := by
    have : Gc * (∫ r in s..S, W gam r) = ∫ r in s..S, W gam r * Gc := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun r _ => by ring)
    rw [this, ← intervalIntegral.integral_sub hWG_int hWGc_int]
    exact intervalIntegral.integral_congr (fun r _ => by ring)
  have hbound : ∫ r in s..S, W gam r * (G ph gam M r - Gc) ≤
      ((1 - ph) / gam) * (1 + 1 / (ph * M)) := by
    calc ∫ r in s..S, W gam r * (G ph gam M r - Gc)
        ≤ ∫ _r in s..S, ((1 - ph) / gam) * (1 + 1 / (ph * M)) := by
            apply intervalIntegral.integral_mono_on hsS.le
              (hWG_int.sub hWGc_int |>.congr (fun r _ => by ring))
              intervalIntegrable_const
            intro r hr
            exact W_mul_excess_le hph0 hph1 hgam0 hgam1 hM (lt_of_lt_of_le hs0 hr.1) (lt_of_le_of_lt hr.2 hS1)
      _ = (S - s) * (((1 - ph) / gam) * (1 + 1 / (ph * M))) := by
            simp [intervalIntegral.integral_const]; ring
      _ ≤ 1 * (((1 - ph) / gam) * (1 + 1 / (ph * M))) := by
            have hCnn : 0 ≤ ((1 - ph) / gam) * (1 + 1 / (ph * M)) := by
              have : 0 < 1 - ph := sub_pos.mpr hph1
              have : 0 < ph * M := mul_pos hph0 hM
              positivity
            nlinarith [hs0, hS1, hsS]
      _ = ((1 - ph) / gam) * (1 + 1 / (ph * M)) := one_mul _
  have hcost : ((1 - ph) / gam) * (1 + 1 / (ph * M)) < 2 * ρ * (1 - ph) * η := by
    have h1ph : 0 < 1 - ph := sub_pos.mpr hph1
    have hden : 0 < 2 * ρ * gam := by positivity
    rw [div_lt_iff₀ hden] at hη
    have hmul : (1 + 1 / (ph * M)) * (1 - ph) < η * (2 * ρ * gam) * (1 - ph) :=
      mul_lt_mul_of_pos_right hη h1ph
    have : ((1 - ph) / gam) * (1 + 1 / (ph * M)) < 2 * ρ * (1 - ph) * η := by
      rw [show ((1 - ph) / gam) * (1 + 1 / (ph * M)) = ((1 + 1 / (ph * M)) * (1 - ph)) / gam by ring,
          div_lt_iff₀ hgam0]
      linarith
    exact this
  linarith

/-- **Theorem 2 (Positive intermediate window):**
    Whenever there is an interior point `r₀ ∈ (0, 1)` where `G(r₀) > max(G(0), G(1))`,
    there exist a nondegenerate band `0 < s < S < 1` and a positive threshold `η_hi > 0`
    such that for every `η < η_hi`, `Jhat η p_h γ M ρ s S > max(G(0), G(1))`. -/
theorem band_beats_corners_of_small_eta
    {ph gam M ρ r₀ : ℝ}
    (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hM : 0 < M) (hρ : 0 < ρ)
    (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hpeak : max (G ph gam M 0) (G ph gam M 1) < G ph gam M r₀) :
    ∃ s S η_hi : ℝ, 0 < s ∧ s < S ∧ S < 1 ∧ 0 < η_hi ∧
      ∀ η, η < η_hi → max (G ph gam M 0) (G ph gam M 1) < Jhat η ph gam M ρ s S := by
  set Gc := max (G ph gam M 0) (G ph gam M 1)
  set ε := (G ph gam M r₀ - Gc) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hGcontAt : ContinuousAt (G ph gam M) r₀ := by
    have hden_q : ph * M + (1 - ph) * (1 - r₀) ≠ 0 := by nlinarith
    have hden_f : 1 - r₀ + gam * r₀ ≠ 0 := by nlinarith
    unfold G q
    exact ContinuousAt.mul
      (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))) hden_q)
      (((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul continuousAt_id)).div
        ((continuousAt_const.sub continuousAt_id).add (continuousAt_const.mul continuousAt_id)) hden_f)
  have hev : ∀ᶠ r in nhds r₀, Gc + ε < G ph gam M r :=
    (isOpen_lt continuous_const continuous_id).mem_nhds (by dsimp [ε]; linarith) |> fun h =>
      hGcontAt.eventually h
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ_pos, hδ⟩
  set δ' := min (δ / 2) (min (r₀ / 2) ((1 - r₀) / 2))
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  set s := r₀ - δ'
  set S := r₀ + δ'
  have hs0 : 0 < s := by
    have : δ' ≤ r₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hS1 : S < 1 := by
    have : δ' ≤ (1 - r₀) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hsS : s < S := by linarith
  have hWint_pos : 0 < ∫ r in s..S, W gam r := W_integral_pos hgam0 hs0 hsS hS1
  have hWcont : ContinuousOn (W gam) (Set.uIcc s S) := W_continuousOn hgam0 hs0 hsS.le hS1
  have hGcont : ContinuousOn (G ph gam M) (Set.uIcc s S) :=
    G_continuousOn hph0 hph1 hgam0 hM hs0.le hS1.le hsS.le
  have hWG_int : IntervalIntegrable (fun r => W gam r * G ph gam M r) volume s S :=
    (hWcont.mul hGcont).intervalIntegrable
  have hWGc_int : IntervalIntegrable (fun r => W gam r * (Gc + ε)) volume s S :=
    (hWcont.mul continuousOn_const).intervalIntegrable
  have hlow : (Gc + ε) * (∫ r in s..S, W gam r) ≤ ∫ r in s..S, W gam r * G ph gam M r := by
    have heq : (Gc + ε) * (∫ r in s..S, W gam r) = ∫ r in s..S, W gam r * (Gc + ε) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun r _ => by ring)
    rw [heq]
    apply intervalIntegral.integral_mono_on hsS.le hWGc_int hWG_int
    intro r hr
    have hdist : dist r r₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ' ≤ δ / 2 := min_le_left _ _
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hGr : Gc + ε < G ph gam M r := hδ hdist
    have hWnn : 0 ≤ W gam r := (W_pos hgam0 (lt_of_lt_of_le hs0 hr.1) (lt_of_le_of_lt hr.2 hS1)).le
    exact mul_le_mul_of_nonneg_left hGr.le hWnn
  set η_hi := (ε * (∫ r in s..S, W gam r)) / (2 * ρ * (1 - ph))
  have hη_hi_pos : 0 < η_hi := by
    have : 0 < 1 - ph := sub_pos.mpr hph1
    positivity
  refine ⟨s, S, η_hi, hs0, hsS, hS1, hη_hi_pos, ?_⟩
  intro η hη
  unfold Jhat
  rw [lt_div_iff₀ hWint_pos]
  have h1ph : 0 < 2 * ρ * (1 - ph) := by have := sub_pos.mpr hph1; positivity
  have hcost : 2 * ρ * (1 - ph) * η < ε * (∫ r in s..S, W gam r) := by
    rw [lt_div_iff₀ h1ph] at hη; linarith
  linarith

/-- **Theorem 3 (Degenerate-band penalty diverges for any `η > 0`):**
    For any interior cutoff `τ ∈ (0, 1)`, any `η > 0`, and any target `B : ℝ`,
    every sufficiently narrow nondegenerate band `[s, S]` around `τ` satisfies `Jhat < B`. -/
theorem degenerate_limit_neg_inf
    {ph gam M ρ η τ B : ℝ}
    (hph0 : 0 < ph) (hph1 : ph < 1)
    (hgam0 : 0 < gam) (hM : 0 < M) (hρ : 0 < ρ) (hη : 0 < η)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    ∃ δ > 0, ∀ s S : ℝ, 0 < s → s ≤ τ → τ ≤ S → S < 1 → s < S → S - s < δ →
      Jhat η ph gam M ρ s S < B := by
  set lo := τ / 2
  set hi := (1 + τ) / 2
  set Wmax := 1 / (1 - hi) + 1 / (gam * lo)
  have hWmax_pos : 0 < Wmax := by
    have h1 : 0 < 1 - hi := by dsimp [hi]; linarith
    have h2 : 0 < gam * lo := by dsimp [lo]; positivity
    dsimp [Wmax]; positivity
  set gap := max (1 - B) 1
  have hgap_pos : 0 < gap := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ := min (min (τ / 2) ((1 - τ) / 2)) ((ρ * (1 - ph) * η) / (Wmax * gap))
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - ph := sub_pos.mpr hph1
    have : 0 < τ / 2 := by linarith
    have : 0 < (1 - τ) / 2 := by linarith
    dsimp [δ]; positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro s S hs0 hsτ hτS hS1 hsS hwidth
  have hs_lo : lo ≤ s := by
    have h1 : δ ≤ τ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [lo]; linarith
  have hS_hi : S ≤ hi := by
    have h1 : δ ≤ (1 - τ) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [hi]; linarith
  have hWint_pos : 0 < ∫ r in s..S, W gam r := W_integral_pos hgam0 hs0 hsS hS1
  have hWcont : ContinuousOn (W gam) (Set.uIcc s S) := W_continuousOn hgam0 hs0 hsS.le hS1
  have hGcont : ContinuousOn (G ph gam M) (Set.uIcc s S) :=
    G_continuousOn hph0 hph1 hgam0 hM hs0.le hS1.le hsS.le
  have hWG_int : IntervalIntegrable (fun r => W gam r * G ph gam M r) volume s S :=
    (hWcont.mul hGcont).intervalIntegrable
  have hW_int : IntervalIntegrable (W gam) volume s S := hWcont.intervalIntegrable
  have hWG_le : ∫ r in s..S, W gam r * G ph gam M r ≤ ∫ r in s..S, W gam r := by
    apply intervalIntegral.integral_mono_on hsS.le hWG_int hW_int
    intro r hr
    have hWnn := (W_pos hgam0 (lt_of_lt_of_le hs0 hr.1) (lt_of_le_of_lt hr.2 hS1)).le
    have hGle := (G_mem_Icc hph0 hph1 hgam0 hM (lt_of_lt_of_le hs0 hr.1).le (lt_of_le_of_lt hr.2 hS1).le).2
    nlinarith
  have hW_le : ∫ r in s..S, W gam r ≤ (S - s) * Wmax := by
    calc ∫ r in s..S, W gam r
        ≤ ∫ _r in s..S, Wmax := by
            apply intervalIntegral.integral_mono_on hsS.le hW_int intervalIntegrable_const
            intro r hr
            unfold W; dsimp [Wmax]
            have h1 : 1 / (1 - r) ≤ 1 / (1 - hi) := by
              apply one_div_le_one_div_of_le (by dsimp [hi]; linarith) (by linarith [hr.2, hS_hi])
            have h2 : 1 / (gam * r) ≤ 1 / (gam * lo) := by
              apply one_div_le_one_div_of_le (by dsimp [lo]; positivity)
                (mul_le_mul_of_nonneg_left (by linarith [hr.1, hs_lo]) hgam0.le)
            linarith
      _ = (S - s) * Wmax := by simp [intervalIntegral.integral_const]
  have hsmall : (S - s) * Wmax * gap < ρ * (1 - ph) * η := by
    have h1 : δ ≤ (ρ * (1 - ph) * η) / (Wmax * gap) := min_le_right _ _
    have hlt : S - s < (ρ * (1 - ph) * η) / (Wmax * gap) := lt_of_lt_of_le hwidth h1
    have hden : 0 < Wmax * gap := mul_pos hWmax_pos hgap_pos
    rw [lt_div_iff₀ hden] at hlt; linarith
  have hWgap : gap * (∫ r in s..S, W gam r) < ρ * (1 - ph) * η := by
    calc gap * (∫ r in s..S, W gam r)
        ≤ gap * ((S - s) * Wmax) := mul_le_mul_of_nonneg_left hW_le hgap_pos.le
      _ = (S - s) * Wmax * gap := by ring
      _ < ρ * (1 - ph) * η := hsmall
  have h1B : 1 - B ≤ gap := le_max_left _ _
  unfold Jhat
  rw [div_lt_iff₀ hWint_pos]
  have hcost_pos : 0 < ρ * (1 - ph) * η := by have := sub_pos.mpr hph1; positivity
  nlinarith

end SwitchingCostBands

#print axioms SwitchingCostBands.no_band_beats_corners_of_large_eta
#print axioms SwitchingCostBands.band_beats_corners_of_small_eta
#print axioms SwitchingCostBands.degenerate_limit_neg_inf
