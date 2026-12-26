import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Nakamura (2026): Full Fee-Equilibrium in Glosten–Milgrom with Flip Noise

Source: Yuki Nakamura, "The Privacy Subsidy in Glosten-Milgrom: Bid-Ask Spread
and Welfare under Flip-Noise Direction Observation", arXiv:2605.19742v4 (31 May 2026),
Section 6, Remark 3, p. 6 (confirmed still open in consolidating paper arXiv:2609.10543v1).

We formalize the complete single-round Glosten–Milgrom model under flip noise `η ∈ [0, 1/2]`
and flat per-trade fee `f ≥ 0`:
1. Effective informed share `muEff μ q` among executed trades, channel probabilities,
   exact Bayes posteriors `postHGivenBuy` / `postHGivenSell`, committed Bayesian quotes
   `askQuote` / `bidQuote`, and `spread`.
2. Per-trade net payoffs `piINet`, `piIWrong` (strictly dominated by abstaining), `piNNet`,
   `piMNet`, and the exact zero-sum identity.
3. Exact best-response equilibrium predicate `IsFeeEquilibrium`.
4. Complete closed-form classification and uniqueness (`fee_eq_unique_full`,
   `fee_eq_unique_mixed`, `fee_eq_unique_shutdown`, plus `fee_eq_eta_half`).
5. Exact break-even fee theorem (`breakeven_fee_no_distortion` and `breakeven_fee_unique`):
   `f* = μ * η * Δ` lies strictly below the distortion threshold `fLow` by `(1 - μ) * Δ / 2`,
   preserves full participation `q* = 1` as the unique equilibrium, restores exact classical
   `η = 0` payoffs, and is the unique break-even fee across all `f ≥ 0`.
6. Concrete non-vacuity witnesses across all three regimes (`μ = 1/2, η = 1/4, Δ = 10`).
-/

namespace NakamuraGMFeeEq

/-- Effective informed fraction among executed trades when informed arrive with prob `μ`
and participate with prob `q`, while noise traders arrive with prob `1 - μ`. -/
noncomputable def muEff (μ q : ℝ) : ℝ :=
  μ * q / (μ * q + (1 - μ))

/-- Informative weight `s = μ_eff(q) * (1 - 2η)`. -/
noncomputable def sWeight (μ η q : ℝ) : ℝ :=
  muEff μ q * (1 - 2 * η)

/-- Channel probability `P(d̃ = buy | v_H)` conditional on trade execution. -/
noncomputable def pBuyGivenH (μ η q : ℝ) : ℝ :=
  (1 + muEff μ q) / 2 * (1 - η) + (1 - muEff μ q) / 2 * η

/-- Channel probability `P(d̃ = buy | v_L)` conditional on trade execution. -/
noncomputable def pBuyGivenL (μ η q : ℝ) : ℝ :=
  (1 - muEff μ q) / 2 * (1 - η) + (1 + muEff μ q) / 2 * η

/-- Marginal probability `P(d̃ = buy)` under symmetric prior `1/2`. -/
noncomputable def pBuy (μ η q : ℝ) : ℝ :=
  (1 / 2) * pBuyGivenH μ η q + (1 / 2) * pBuyGivenL μ η q

/-- Bayesian posterior `P(v_H | d̃ = buy)`. -/
noncomputable def postHGivenBuy (μ η q : ℝ) : ℝ :=
  ((1 / 2) * pBuyGivenH μ η q) / pBuy μ η q

/-- Bayesian posterior `P(v_H | d̃ = sell)`. -/
noncomputable def postHGivenSell (μ η q : ℝ) : ℝ :=
  ((1 / 2) * (1 - pBuyGivenH μ η q)) / (1 - pBuy μ η q)

/-- Committed Bayesian ask quote `E[v | d̃ = buy]`. -/
noncomputable def askQuote (vL vH μ η q : ℝ) : ℝ :=
  postHGivenBuy μ η q * vH + (1 - postHGivenBuy μ η q) * vL

/-- Committed Bayesian bid quote `E[v | d̃ = sell]`. -/
noncomputable def bidQuote (vL vH μ η q : ℝ) : ℝ :=
  postHGivenSell μ η q * vH + (1 - postHGivenSell μ η q) * vL

/-- Bid-ask spread. -/
noncomputable def spread (vL vH μ η q : ℝ) : ℝ :=
  askQuote vL vH μ η q - bidQuote vL vH μ η q

/-- Net expected payoff to an informed trader trading the right direction. -/
noncomputable def piINet (vL vH μ η q f : ℝ) : ℝ :=
  ((1 - sWeight μ η q) / 2) * (vH - vL) - f

/-- Net expected payoff to an informed trader trading the wrong direction. -/
noncomputable def piIWrong (vL vH μ η q f : ℝ) : ℝ :=
  bidQuote vL vH μ η q - vH - f

/-- Net expected payoff to a noise trader. -/
noncomputable def piNNet (vL vH μ η q f : ℝ) : ℝ :=
  -(sWeight μ η q / 2) * (vH - vL) - f

/-- Net expected payoff per executed trade to the market maker / LP pool. -/
noncomputable def piMNet (vL vH μ η q f : ℝ) : ℝ :=
  f - muEff μ q * η * (vH - vL)

/-- Lower fee threshold below which full participation (`q = 1`) is unique. -/
noncomputable def fLow (μ η Δ : ℝ) : ℝ :=
  ((1 - μ * (1 - 2 * η)) / 2) * Δ

/-- Upper fee threshold above which informed trading shuts down (`q = 0`). -/
noncomputable def fHigh (Δ : ℝ) : ℝ :=
  Δ / 2

/-- No-fee protocol break-even fee `f* = μ * η * Δ`. -/
def fBreakEven (μ η Δ : ℝ) : ℝ :=
  μ * η * Δ

/-- Closed-form mixed participation probability for `fLow < f < fHigh`, `η < 1/2`. -/
noncomputable def qMixed (μ η Δ f : ℝ) : ℝ :=
  ((1 - μ) / μ) * ((Δ - 2 * f) / (2 * f - 2 * η * Δ))

/-- Exact fee-equilibrium condition: `q ∈ [0, 1]` is a best response given the
market maker's committed Bayesian quotes conditional on execution. -/
def IsFeeEquilibrium (vL vH μ η f q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧
  (q = 0 → piINet vL vH μ η 0 f ≤ 0) ∧
  (0 < q → q < 1 → piINet vL vH μ η q f = 0) ∧
  (q = 1 → 0 ≤ piINet vL vH μ η 1 f)

/-! ## Exact Bayesian quotes, payoffs, and zero-sum identity -/

lemma pBuy_eq_half (μ η q : ℝ) : pBuy μ η q = 1 / 2 := by
  unfold pBuy pBuyGivenH pBuyGivenL
  ring

lemma postHGivenBuy_eq (μ η q : ℝ) :
    postHGivenBuy μ η q = (1 + sWeight μ η q) / 2 := by
  unfold postHGivenBuy
  simp only [pBuy_eq_half, pBuyGivenH, sWeight]
  ring

lemma postHGivenSell_eq (μ η q : ℝ) :
    postHGivenSell μ η q = (1 - sWeight μ η q) / 2 := by
  unfold postHGivenSell
  simp only [pBuy_eq_half, pBuyGivenH, sWeight]
  ring

lemma askQuote_eq (vL vH μ η q : ℝ) :
    askQuote vL vH μ η q = (vH + vL) / 2 + (sWeight μ η q / 2) * (vH - vL) := by
  unfold askQuote
  rw [postHGivenBuy_eq]
  ring

lemma bidQuote_eq (vL vH μ η q : ℝ) :
    bidQuote vL vH μ η q = (vH + vL) / 2 - (sWeight μ η q / 2) * (vH - vL) := by
  unfold bidQuote
  rw [postHGivenSell_eq]
  ring

lemma spread_eq (vL vH μ η q : ℝ) :
    spread vL vH μ η q = sWeight μ η q * (vH - vL) := by
  unfold spread
  rw [askQuote_eq, bidQuote_eq]
  ring

lemma piINet_eq_buy (vL vH μ η q f : ℝ) :
    piINet vL vH μ η q f = vH - askQuote vL vH μ η q - f := by
  unfold piINet
  rw [askQuote_eq]
  ring

lemma piINet_eq_sell (vL vH μ η q f : ℝ) :
    piINet vL vH μ η q f = bidQuote vL vH μ η q - vL - f := by
  unfold piINet
  rw [bidQuote_eq]
  ring

lemma muEff_denom_pos {μ q : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hq0 : 0 ≤ q) :
    0 < μ * q + (1 - μ) := by nlinarith

lemma muEff_nonneg {μ q : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hq0 : 0 ≤ q) :
    0 ≤ muEff μ q :=
  div_nonneg (by nlinarith) (muEff_denom_pos hμ0 hμ1 hq0).le

lemma muEff_le_mu {μ q : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    muEff μ q ≤ μ := by
  unfold muEff
  have hd := muEff_denom_pos hμ0 hμ1 hq0
  have hdiff : 0 ≤ μ * (1 - μ) * (1 - q) :=
    mul_nonneg (mul_nonneg hμ0.le (by linarith)) (by linarith)
  exact (div_le_iff₀ hd).mpr (by linarith)

lemma muEff_zero (μ : ℝ) : muEff μ 0 = 0 := by
  unfold muEff; simp

lemma muEff_one (μ : ℝ) : muEff μ 1 = μ := by
  unfold muEff; simp

lemma muEff_strictMono {μ q1 q2 : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hq1 : 0 ≤ q1) (h12 : q1 < q2) :
    muEff μ q1 < muEff μ q2 := by
  unfold muEff
  have hd1 := muEff_denom_pos hμ0 hμ1 hq1
  have hd2 := muEff_denom_pos hμ0 hμ1 (le_trans hq1 h12.le)
  rw [div_lt_div_iff₀ hd1 hd2]
  have hpos : 0 < μ * (1 - μ) * (q2 - q1) :=
    mul_pos (mul_pos hμ0 (by linarith)) (by linarith)
  linarith

lemma piIWrong_neg {vL vH μ η q f : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη1 : η ≤ 1 / 2) (hq0 : 0 ≤ q) (hf : 0 ≤ f) :
    piIWrong vL vH μ η q f < 0 := by
  unfold piIWrong
  rw [bidQuote_eq]
  have hs : 0 ≤ sWeight μ η q := mul_nonneg (muEff_nonneg hμ0 hμ1 hq0) (by linarith)
  nlinarith

lemma zero_sum_per_trade (vL vH μ η q f : ℝ) :
    muEff μ q * piINet vL vH μ η q f +
      (1 - muEff μ q) * piNNet vL vH μ η q f +
      piMNet vL vH μ η q f = 0 := by
  unfold piINet piNNet piMNet sWeight
  ring

lemma piINet_strictAnti {vL vH μ η f q1 q2 : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη1 : η < 1 / 2) (hq1 : 0 ≤ q1) (h12 : q1 < q2) :
    piINet vL vH μ η q2 f < piINet vL vH μ η q1 f := by
  unfold piINet sWeight
  have hme := muEff_strictMono hμ0 hμ1 hq1 h12
  have h12η : 0 < 1 - 2 * η := by linarith
  have hdiff : 0 < vH - vL := sub_pos.mpr hΔ
  have hpos : 0 < (muEff μ q2 - muEff μ q1) * (1 - 2 * η) * (vH - vL) :=
    mul_pos (mul_pos (by linarith) h12η) hdiff
  linarith

/-! ## Complete equilibrium classification and uniqueness -/

/-- **Regime 1 (Full participation):** For `η < 1/2` and `0 ≤ f ≤ fLow`, `q* = 1`
is the unique fee equilibrium. -/
theorem fee_eq_unique_full {vL vH μ η f : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη1 : η < 1 / 2) (hf : f ≤ fLow μ η (vH - vL)) :
    ∀ q, IsFeeEquilibrium vL vH μ η f q ↔ q = 1 := by
  have h1 : 0 ≤ piINet vL vH μ η 1 f := by
    unfold piINet sWeight fLow at *
    rw [muEff_one]; linarith
  intro q
  constructor
  · rintro ⟨hq0, hq1, h0, hmid, _⟩
    by_contra hne
    have hlt1 : q < 1 := lt_of_le_of_ne hq1 hne
    have hgt : 0 < piINet vL vH μ η q f :=
      lt_of_le_of_lt h1 (piINet_strictAnti hΔ hμ0 hμ1 hη1 hq0 hlt1)
    rcases eq_or_lt_of_le hq0 with rfl | hpos
    · linarith [h0 rfl]
    · linarith [hmid hpos hlt1]
  · rintro rfl
    refine ⟨zero_le_one, le_rfl, ?_, ?_, fun _ => h1⟩
    · intro h; norm_num at h
    · intro _ h; norm_num at h

/-- **Regime 2 (Unique interior mixed participation):** For `η < 1/2` and
`fLow < f < fHigh`, `qMixed μ η Δ f ∈ (0, 1)` is the unique fee equilibrium. -/
theorem fee_eq_unique_mixed {vL vH μ η f : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη1 : η < 1 / 2)
    (hf_lo : fLow μ η (vH - vL) < f) (hf_hi : f < fHigh (vH - vL)) :
    let qstar := qMixed μ η (vH - vL) f
    0 < qstar ∧ qstar < 1 ∧ (∀ q, IsFeeEquilibrium vL vH μ η f q ↔ q = qstar) := by
  set Δ := vH - vL
  have hΔ_pos : 0 < Δ := sub_pos.mpr hΔ
  have h12η : 0 < 1 - 2 * η := by linarith
  have hnum_pos : 0 < Δ - 2 * f := by unfold fHigh at hf_hi; linarith
  have hden_pos : 0 < 2 * f - 2 * η * Δ := by
    unfold fLow at hf_lo
    have hgap : 0 < (1 - μ) * (1 - 2 * η) * Δ := by positivity
    nlinarith
  set qstar := qMixed μ η Δ f
  have hq_pos : 0 < qstar := by
    unfold qstar qMixed
    exact mul_pos (div_pos (by linarith) hμ0) (div_pos hnum_pos hden_pos)
  have hq_lt1 : qstar < 1 := by
    unfold qstar qMixed
    rw [div_mul_div_comm, div_lt_one (mul_pos hμ0 hden_pos)]
    unfold fLow at hf_lo
    nlinarith
  have hme_eq : muEff μ qstar = (Δ - 2 * f) / ((1 - 2 * η) * Δ) := by
    have h1μ_ne : 1 - μ ≠ 0 := by linarith
    have hnum : μ * qstar = (1 - μ) * (Δ - 2 * f) / (2 * f - 2 * η * Δ) := by
      unfold qstar qMixed
      field_simp [hμ0.ne', hden_pos.ne']
    have hden : μ * qstar + (1 - μ) = (1 - μ) * ((1 - 2 * η) * Δ) / (2 * f - 2 * η * Δ) := by
      rw [hnum, div_add' _ _ _ hden_pos.ne']
      congr 1; ring
    unfold muEff
    rw [hden, hnum]
    rw [div_div_div_cancel_right₀ hden_pos.ne']
    rw [mul_div_mul_left _ _ h1μ_ne]
  have hpi_zero : piINet vL vH μ η qstar f = 0 := by
    unfold piINet sWeight
    rw [hme_eq]
    change (1 - (Δ - 2 * f) / ((1 - 2 * η) * Δ) * (1 - 2 * η)) / 2 * Δ - f = 0
    field_simp [h12η.ne', hΔ_pos.ne']
    ring
  refine ⟨hq_pos, hq_lt1, fun q => ?_⟩
  constructor
  · rintro ⟨hq0, hq1, h0, hmid, h1⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : 0 < piINet vL vH μ η q f := by
        have := piINet_strictAnti (f := f) hΔ hμ0 hμ1 hη1 hq0 hlt
        linarith
      rcases eq_or_lt_of_le hq0 with rfl | hqpos
      · linarith [h0 rfl]
      · linarith [hmid hqpos (lt_trans hlt hq_lt1)]
    · have hneg : piINet vL vH μ η q f < 0 := by
        have := piINet_strictAnti (f := f) hΔ hμ0 hμ1 hη1 hq_pos.le hgt
        linarith
      rcases eq_or_lt_of_le hq1 with rfl | hqlt1
      · linarith [h1 rfl]
      · linarith [hmid (lt_trans hq_pos hgt) hqlt1]
  · rintro rfl
    exact ⟨hq_pos.le, hq_lt1.le, fun h => by linarith, fun _ _ => hpi_zero, fun h => by linarith⟩

/-- **Regime 3 (Informed shutdown):** For `η < 1/2` and `f ≥ fHigh = Δ/2`, `q* = 0`
is the unique fee equilibrium, and the spread collapses to `0`. -/
theorem fee_eq_unique_shutdown {vL vH μ η f : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη1 : η < 1 / 2) (hf : fHigh (vH - vL) ≤ f) :
    spread vL vH μ η 0 = 0 ∧ (∀ q, IsFeeEquilibrium vL vH μ η f q ↔ q = 0) := by
  have h0_le : piINet vL vH μ η 0 f ≤ 0 := by
    unfold piINet sWeight fHigh at *
    rw [muEff_zero]; linarith
  refine ⟨by rw [spread_eq]; unfold sWeight; rw [muEff_zero]; ring, fun q => ?_⟩
  constructor
  · rintro ⟨hq0, hq1, _, hmid, h1⟩
    by_contra hne
    have hpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hne)
    have hneg : piINet vL vH μ η q f < 0 :=
      lt_of_lt_of_le (piINet_strictAnti hΔ hμ0 hμ1 hη1 le_rfl hpos) h0_le
    rcases eq_or_lt_of_le hq1 with rfl | hlt1
    · linarith [h1 rfl]
    · linarith [hmid hpos hlt1]
  · rintro rfl
    refine ⟨le_rfl, zero_le_one, fun _ => h0_le, ?_, ?_⟩
    · intro h; linarith
    · intro h; norm_num at h

/-- **Boundary case `η = 1/2` (perfect privacy).** -/
theorem fee_eq_eta_half {vL vH μ f : ℝ} :
    (f < fHigh (vH - vL) → ∀ q, IsFeeEquilibrium vL vH μ (1 / 2) f q ↔ q = 1) ∧
    (f = fHigh (vH - vL) → ∀ q, IsFeeEquilibrium vL vH μ (1 / 2) f q ↔ 0 ≤ q ∧ q ≤ 1) ∧
    (fHigh (vH - vL) < f → ∀ q, IsFeeEquilibrium vL vH μ (1 / 2) f q ↔ q = 0) := by
  have hpi : ∀ q, piINet vL vH μ (1 / 2) q f = (vH - vL) / 2 - f := by
    intro q; unfold piINet sWeight; ring
  refine ⟨fun hlt q => ?_, fun heq q => ?_, fun hgt q => ?_⟩
  · unfold fHigh at hlt
    constructor
    · rintro ⟨hq0, hq1, h0, hmid, _⟩
      by_contra hne
      rcases eq_or_lt_of_le hq0 with rfl | hpos
      · have := h0 rfl; rw [hpi] at this; linarith
      · have := hmid hpos (lt_of_le_of_ne hq1 hne); rw [hpi] at this; linarith
    · rintro rfl
      refine ⟨zero_le_one, le_rfl, fun h => by norm_num at h,
        fun _ h => by norm_num at h, fun _ => by rw [hpi]; linarith⟩
  · unfold fHigh at heq
    constructor
    · rintro ⟨hq0, hq1, _⟩; exact ⟨hq0, hq1⟩
    · rintro ⟨hq0, hq1⟩
      exact ⟨hq0, hq1, fun _ => by rw [hpi]; linarith,
        fun _ _ => by rw [hpi]; linarith, fun _ => by rw [hpi]; linarith⟩
  · unfold fHigh at hgt
    constructor
    · rintro ⟨hq0, hq1, _, hmid, h1⟩
      by_contra hne
      rcases eq_or_lt_of_le hq1 with rfl | hlt1
      · have := h1 rfl; rw [hpi] at this; linarith
      · have := hmid (lt_of_le_of_ne hq0 (Ne.symm hne)) hlt1; rw [hpi] at this; linarith
    · rintro rfl
      refine ⟨le_rfl, zero_le_one, fun _ => by rw [hpi]; linarith,
        fun h _ => by linarith, fun h => by norm_num at h⟩

/-! ## Break-even fee theorem (Remark 3 holds in full fee equilibrium) -/

lemma fLow_sub_fBreakEven (μ η Δ : ℝ) :
    fLow μ η Δ - fBreakEven μ η Δ = ((1 - μ) / 2) * Δ := by
  unfold fLow fBreakEven
  ring

/-- **Main Theorem (Break-even fee never distorts informed participation).**
For all `μ ∈ (0, 1)`, `η ∈ [0, 1/2]`, and `vL < vH`, at `f* = μ * η * (vH - vL)`:
1. `q* = 1` is the unique fee equilibrium (no participation distortion);
2. the market maker breaks even exactly (`piMNet = 0`);
3. informed and noise-trader net payoffs equal their classical `η = 0` values. -/
theorem breakeven_fee_no_distortion {vL vH μ η : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (_hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    let Δ := vH - vL
    let fstar := fBreakEven μ η Δ
    fstar < fLow μ η Δ ∧
    (∀ q, IsFeeEquilibrium vL vH μ η fstar q ↔ q = 1) ∧
    piMNet vL vH μ η 1 fstar = 0 ∧
    piINet vL vH μ η 1 fstar = ((1 - μ) / 2) * Δ ∧
    piNNet vL vH μ η 1 fstar = -(μ / 2) * Δ := by
  set Δ := vH - vL
  have hΔ_pos : 0 < Δ := sub_pos.mpr hΔ
  have hslack : fBreakEven μ η Δ < fLow μ η Δ := by
    have := fLow_sub_fBreakEven μ η Δ
    nlinarith
  have huniq : ∀ q, IsFeeEquilibrium vL vH μ η (fBreakEven μ η Δ) q ↔ q = 1 := by
    rcases eq_or_lt_of_le hη1 with rfl | hηlt
    · have hlt : fBreakEven μ (1 / 2) Δ < fHigh Δ := by
        unfold fBreakEven fHigh; nlinarith
      exact (fee_eq_eta_half (vL := vL) (vH := vH) (μ := μ) (f := fBreakEven μ (1 / 2) Δ)).1 hlt
    · exact fee_eq_unique_full hΔ hμ0 hμ1 hηlt hslack.le
  refine ⟨hslack, huniq, ?_, ?_, ?_⟩
  · unfold piMNet fBreakEven; rw [muEff_one]; ring
  · unfold piINet sWeight fBreakEven; rw [muEff_one]; ring
  · unfold piNNet sWeight fBreakEven; rw [muEff_one]; ring

/-- **Uniqueness of the break-even fee across all `f ≥ 0`.** -/
theorem breakeven_fee_unique {vL vH μ η f q : ℝ}
    (hΔ : vL < vH) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (heq : IsFeeEquilibrium vL vH μ η f q)
    (hbe : piMNet vL vH μ η q f = 0) :
    f = fBreakEven μ η (vH - vL) := by
  set Δ := vH - vL
  have hΔ_pos : 0 < Δ := sub_pos.mpr hΔ
  have hle : muEff μ q ≤ μ := muEff_le_mu hμ0 hμ1 heq.1 heq.2.1
  have hηΔ : 0 ≤ η * Δ := mul_nonneg hη0 hΔ_pos.le
  unfold piMNet at hbe
  have hf_le : f ≤ fBreakEven μ η Δ := by
    unfold fBreakEven
    nlinarith
  have hf_ge : fBreakEven μ η Δ ≤ f := by
    by_contra hlt
    push Not at hlt
    have hq1 : q = 1 := by
      rcases eq_or_lt_of_le hη1 with rfl | hηlt
      · have hlt_hi : f < fHigh Δ := by unfold fBreakEven fHigh at *; nlinarith
        exact ((fee_eq_eta_half (vL := vL) (vH := vH) (μ := μ) (f := f)).1 hlt_hi q).mp heq
      · have hlt_lo : f ≤ fLow μ η Δ := by
          have := fLow_sub_fBreakEven μ η Δ; nlinarith
        exact (fee_eq_unique_full hΔ hμ0 hμ1 hηlt hlt_lo q).mp heq
    rw [hq1, muEff_one] at hbe
    unfold fBreakEven at hlt
    linarith
  linarith

/-! ## Concrete non-vacuity witnesses across all three regimes -/

/-- Witness with `vL = 0, vH = 10, μ = 1/2, η = 1/4`:
- `f* = 5/4` (unique break-even, full participation `q* = 1`),
- `f = 17/4` (unique mixed participation `q* = 3/7`),
- `f = 5` (unique informed shutdown `q* = 0`). -/
theorem non_vacuity_three_regimes :
    IsFeeEquilibrium 0 10 (1 / 2) (1 / 4) (5 / 4) 1 ∧
    IsFeeEquilibrium 0 10 (1 / 2) (1 / 4) (17 / 4) (3 / 7) ∧
    IsFeeEquilibrium 0 10 (1 / 2) (1 / 4) 5 0 ∧
    piMNet 0 10 (1 / 2) (1 / 4) 1 (5 / 4) = 0 ∧
    piMNet 0 10 (1 / 2) (1 / 4) (3 / 7) (17 / 4) = 7 / 2 := by
  have h1 := (breakeven_fee_no_distortion (vL := 0) (vH := 10) (μ := 1 / 2) (η := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hbe_eq : fBreakEven (1 / 2) (1 / 4) (10 - 0) = 5 / 4 := by unfold fBreakEven; norm_num
  have h2 := fee_eq_unique_mixed (vL := 0) (vH := 10) (μ := 1 / 2) (η := 1 / 4) (f := 17 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold fLow; norm_num) (by unfold fHigh; norm_num)
  have hqm : qMixed (1 / 2) (1 / 4) (10 - 0) (17 / 4) = 3 / 7 := by unfold qMixed; norm_num
  have h3 := fee_eq_unique_shutdown (vL := 0) (vH := 10) (μ := 1 / 2) (η := 1 / 4) (f := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by unfold fHigh; norm_num)
  refine ⟨(h1.2.1 1).mpr rfl |> fun h => by rwa [hbe_eq] at h,
    (h2.2.2 (3 / 7)).mpr hqm.symm,
    (h3.2 0).mpr rfl,
    by rw [← hbe_eq]; exact h1.2.2.1,
    by unfold piMNet muEff; norm_num⟩

#print axioms fee_eq_unique_full
#print axioms fee_eq_unique_mixed
#print axioms fee_eq_unique_shutdown
#print axioms fee_eq_eta_half
#print axioms breakeven_fee_no_distortion
#print axioms breakeven_fee_unique
#print axioms non_vacuity_three_regimes

/-! Participation may depend on the value.
`x = μ q_H`, `y = μ q_L`, `a = (1 - μ)/2`. In state H a trade is a buy with mass `x + a` and a sale with mass `a`;
in state L a buy with mass `a` and a sale with mass `y + a`. The observed direction is flipped with probability `η`. -/

/-- `P(v_L | observed buy)`: the gain of the informed trader in state H, per unit of `v_H - v_L`. -/
noncomputable def gainH (a η x y : ℝ) : ℝ :=
  (a * (1 - η) + (y + a) * η) /
    (((x + a) * (1 - η) + a * η) + (a * (1 - η) + (y + a) * η))

/-- `P(v_H | observed sale)`: the gain of the informed trader in state L, per unit of `v_H - v_L`. -/
noncomputable def gainL (a η x y : ℝ) : ℝ :=
  (a * (1 - η) + (x + a) * η) /
    (((y + a) * (1 - η) + a * η) + (a * (1 - η) + (x + a) * η))

/-- Best response of one informed type with gain `G`, fee `f` and participation `q`. -/
def Best (G f q : ℝ) : Prop := (q < 1 → G ≤ f) ∧ (0 < q → f ≤ G)

lemma reader_gain_lt {a η x y : ℝ} (ha : 0 < a) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/2) (hy : 0 ≤ y) (h : y < x) :
    gainH a η x y < gainL a η x y := by
  have hx : 0 < x := lt_of_le_of_lt hy h
  have h1 : 0 ≤ x * (1 - η) := mul_nonneg hx.le (by linarith)
  have h2 : 0 ≤ y * (1 - η) := mul_nonneg hy (by linarith)
  have h3 : 0 ≤ x * η := mul_nonneg hx.le hη0
  have h4 : 0 ≤ y * η := mul_nonneg hy hη0
  unfold gainH gainL
  rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  have key : 0 < (x - y) * (a + (x + y) * (η * (1 - η))) := by
    apply mul_pos (by linarith)
    have : 0 ≤ (x + y) * (η * (1 - η)) :=
      mul_nonneg (by linarith) (mul_nonneg hη0 (by linarith))
    linarith
  nlinarith [key]

/-- In every equilibrium both informed types take part with the same probability, at every fee. -/
theorem reader_symmetric {μ η f qH qL : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/2)
    (hH0 : 0 ≤ qH) (hH1 : qH ≤ 1) (hL0 : 0 ≤ qL) (hL1 : qL ≤ 1)
    (bH : Best (gainH ((1 - μ)/2) η (μ * qH) (μ * qL)) f qH)
    (bL : Best (gainL ((1 - μ)/2) η (μ * qH) (μ * qL)) f qL) : qH = qL := by
  have ha : 0 < (1 - μ)/2 := by linarith
  rcases lt_trichotomy qH qL with h | h | h
  · have hs : gainH ((1 - μ)/2) η (μ * qL) (μ * qH) < gainL ((1 - μ)/2) η (μ * qL) (μ * qH) :=
      reader_gain_lt ha hη0 hη1 (by positivity) (by nlinarith)
    have h1 := bH.1 (by linarith)
    have h2 := bL.2 (by linarith)
    have e1 : gainH ((1 - μ)/2) η (μ * qL) (μ * qH) = gainL ((1 - μ)/2) η (μ * qH) (μ * qL) := rfl
    have e2 : gainL ((1 - μ)/2) η (μ * qL) (μ * qH) = gainH ((1 - μ)/2) η (μ * qH) (μ * qL) := rfl
    linarith
  · exact h
  · have hs := reader_gain_lt (x := μ * qH) (y := μ * qL) ha hη0 hη1 (by positivity) (by nlinarith)
    have h1 := bL.1 (by linarith)
    have h2 := bH.2 (by linarith)
    linarith

/-- With equal participation the gain is the one in `piINet`. -/
theorem reader_gain_eq {μ η q : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) (hq : 0 ≤ q) :
    gainH ((1 - μ)/2) η (μ * q) (μ * q) = (1 - sWeight μ η q) / 2 ∧
    gainL ((1 - μ)/2) η (μ * q) (μ * q) = (1 - sWeight μ η q) / 2 := by
  have hd := muEff_denom_pos hμ0 hμ1 hq
  have h : gainH ((1 - μ)/2) η (μ * q) (μ * q) = (1 - sWeight μ η q) / 2 := by
    unfold gainH sWeight muEff
    have e : (μ * q + (1 - μ)/2) * (1 - η) + (1 - μ)/2 * η +
        ((1 - μ)/2 * (1 - η) + (μ * q + (1 - μ)/2) * η) = μ * q + (1 - μ) := by ring
    rw [e]
    field_simp
    ring
  exact ⟨h, h⟩

#print axioms reader_symmetric
#print axioms reader_gain_eq

end NakamuraGMFeeEq
