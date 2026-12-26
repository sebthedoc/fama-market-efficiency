import Mathlib

/-!
# Tightness of the Action-Volatility Upper Bound M(α, ε)

Source: Wanying Huang, "Action Volatility in a Changing World",
arXiv:2208.14570v3 (3 Nov 2026), Section 7 (Conclusion), PDF p. 16,
and Proposition 2 (Appendix A, p. 19).

Question: Is the upper bound
  M(α, ε) = (1 + π̄ · K(α, ε)) / (1 - π̄)
on the expected duration E[D_i | ℓ_{T_{i-1}}] between consecutive sign switches
of the public log-likelihood ratio tight?

Answer: NO: for EVERY α ∈ (1/2, 1) and EVERY ε ∈ (0, α(1 - α)).
We construct an explicit strictly smaller uniform upper bound M'(α, ε)
satisfying

  E[D_i | ℓ_{T_{i-1}}] ≤ M'(α, ε) ≤ Mcont(α, ε) < M(α, ε) < 1/ε,

using two exact facts already present in the proof of Proposition 2:
  (1) After a sign switch, the public belief satisfies q_{T_{i-1}} ≤ G_ε(α) < α,
      so the first-step supporting-signal probability is at most
      π₁(α, ε) = π̄ - ε(2α - 1)² < π̄.
  (2) The cascade length bound is the integer K = ⌊K(α, ε)⌋ ≤ K(α, ε).

At Huang's own simulation parameters α = 9/10, ε = 1/20:
  - K = 1,
  - M'(9/10, 1/20) = 439/45 < 10,
  - M(9/10, 1/20) > 619/45 > 13.75,
so M exceeds M' by more than 4 periods.
-/

noncomputable section

open Real

namespace HuangVolatility

/-- Maximum supporting-signal probability in the learning region: π̄ = 1 - 2α(1 - α). -/
def piBar (α : ℝ) : ℝ := 1 - 2 * α * (1 - α)

/-- Continuous maximum cascade-length bound: K(α, ε) = log(π̄) / log(1 - 2ε). -/
def Kreal (α ε : ℝ) : ℝ := Real.log (piBar α) / Real.log (1 - 2 * ε)

/-- Integer cascade-length bound: K = ⌊K(α, ε)⌋. -/
def Kfloor (α ε : ℝ) : ℕ := ⌊Kreal α ε⌋₊

/-- Huang's Proposition 2 upper bound: M(α, ε) = (1 + π̄ · K(α, ε)) / (1 - π̄). -/
def M (α ε : ℝ) : ℝ := (1 + piBar α * Kreal α ε) / (1 - piBar α)

/-- Markov belief update over one period with switching probability ε. -/
def Gε (ε q : ℝ) : ℝ := (1 - ε) * q + ε * (1 - q)

/-- Supporting-signal probability at public belief q. -/
def sigProb (α q : ℝ) : ℝ := α * q + (1 - α) * (1 - q)

/-- Exact supporting-signal probability after one Markov step from belief α. -/
def pi1 (α ε : ℝ) : ℝ := piBar α - ε * (2 * α - 1) ^ 2

/-- Strictly tighter continuous bound (incorporating π₁, before taking the floor). -/
def Mcont (α ε : ℝ) : ℝ :=
  (1 + piBar α * Kreal α ε - (Kreal α ε + 1) * ε * (2 * α - 1) ^ 2) / (1 - piBar α)

/-- Strictly tighter uniform upper bound (incorporating both π₁ and K = ⌊K(α, ε)⌋). -/
def Mtight (α ε : ℝ) : ℝ :=
  (1 + piBar α * (Kfloor α ε : ℝ) - ((Kfloor α ε : ℝ) + 1) * ε * (2 * α - 1) ^ 2) / (1 - piBar α)

/-! ## Section 1: Basic parameter inequalities -/

lemma one_sub_piBar (α : ℝ) : 1 - piBar α = 2 * α * (1 - α) := by
  unfold piBar; ring

lemma piBar_gt_half {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) : 1 / 2 < piBar α := by
  unfold piBar; nlinarith

lemma piBar_lt_one {α : ℝ} (hα1 : 1 / 2 < α) (_hα2 : α < 1) : piBar α < 1 := by
  unfold piBar; nlinarith

lemma piBar_pos {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) : 0 < piBar α := by
  linarith [piBar_gt_half hα1 hα2]

lemma one_sub_piBar_pos {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) : 0 < 1 - piBar α := by
  linarith [piBar_lt_one hα1 hα2]

lemma piBar_lt_one_sub_two_eps {α ε : ℝ} (hε2 : ε < α * (1 - α)) :
    piBar α < 1 - 2 * ε := by
  unfold piBar; linarith

lemma one_sub_two_eps_lt_one {ε : ℝ} (hε1 : 0 < ε) : 1 - 2 * ε < 1 := by
  linarith

lemma Kreal_gt_one {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    1 < Kreal α ε := by
  unfold Kreal
  have hp_pos : 0 < piBar α := piBar_pos hα1 hα2
  have hp_lt : piBar α < 1 - 2 * ε := piBar_lt_one_sub_two_eps hε2
  have h1e_pos : 0 < 1 - 2 * ε := lt_trans hp_pos hp_lt
  have h1e_lt : 1 - 2 * ε < 1 := one_sub_two_eps_lt_one hε1
  have hlog_neg : Real.log (1 - 2 * ε) < 0 := Real.log_neg h1e_pos h1e_lt
  have hlog_lt : Real.log (piBar α) < Real.log (1 - 2 * ε) := Real.log_lt_log hp_pos hp_lt
  exact (one_lt_div_of_neg hlog_neg).mpr hlog_lt

lemma Kfloor_ge_one {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    1 ≤ Kfloor α ε := by
  unfold Kfloor
  exact Nat.floor_pos.mpr (le_of_lt (Kreal_gt_one hα1 hα2 hε1 hε2))

lemma Kfloor_le_Kreal {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    (Kfloor α ε : ℝ) ≤ Kreal α ε :=
  Nat.floor_le (le_of_lt (lt_trans zero_lt_one (Kreal_gt_one hα1 hα2 hε1 hε2)))

/-! ## Section 2: Sharp first-step supporting-signal probability -/

lemma sigProb_Gε_alpha (α ε : ℝ) : sigProb α (Gε ε α) = pi1 α ε := by
  unfold sigProb Gε pi1 piBar; ring

lemma sigProb_le_pi1 {α ε q : ℝ} (hα1 : 1 / 2 < α) (hq : q ≤ Gε ε α) :
    sigProb α q ≤ pi1 α ε := by
  rw [← sigProb_Gε_alpha]
  unfold sigProb
  nlinarith

lemma pi1_gt_half {α ε : ℝ} (hα1 : 1 / 2 < α) (hε2 : ε < α * (1 - α)) :
    1 / 2 < pi1 α ε := by
  unfold pi1 piBar
  have h1 : 1 / 2 < (1 - 2 * α * (1 - α)) - α * (1 - α) * (2 * α - 1) ^ 2 := by
    have : 1 - 2 * α * (1 - α) - α * (1 - α) * (2 * α - 1) ^ 2 - 1 / 2 =
        (2 * α - 1) ^ 2 * (1 / 2 - α * (1 - α)) := by ring
    nlinarith
  nlinarith

lemma pi1_pos {α ε : ℝ} (hα1 : 1 / 2 < α) (hε2 : ε < α * (1 - α)) :
    0 < pi1 α ε := by
  linarith [pi1_gt_half hα1 hε2]

lemma pi1_lt_piBar {α ε : ℝ} (hα1 : 1 / 2 < α) (hε1 : 0 < ε) :
    pi1 α ε < piBar α := by
  unfold pi1
  have hsq : 0 < (2 * α - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have : 0 < ε * (2 * α - 1) ^ 2 := mul_pos hε1 hsq
  linarith

/-! ## Section 3: Geometric tail bound on E[R_i] and E[D_i] -/

/-- If `tail k = P[R_i > k + 1 | ℓ_{T_{i-1}}] ≤ π₁(α, ε) · π̄^k` for all `k : ℕ`, then
`1 + ∑' k, tail k ≤ (1 - ε(2α - 1)²) / (1 - π̄) < 1 / (1 - π̄)`. -/
lemma expected_R_le {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (tail : ℕ → ℝ) (htail_nn : ∀ k, 0 ≤ tail k)
    (htail_le : ∀ k, tail k ≤ pi1 α ε * (piBar α) ^ k) :
    1 + ∑' k, tail k ≤ (1 - ε * (2 * α - 1) ^ 2) / (1 - piBar α) := by
  have hp_pos := piBar_pos hα1 hα2
  have hp_lt := piBar_lt_one hα1 hα2
  have h1p := one_sub_piBar_pos hα1 hα2
  have hgeom : Summable (fun k : ℕ => pi1 α ε * (piBar α) ^ k) :=
    (summable_geometric_of_lt_one (le_of_lt hp_pos) hp_lt).mul_left (pi1 α ε)
  have hsumm : Summable tail := Summable.of_nonneg_of_le htail_nn htail_le hgeom
  have htsum_le : ∑' k, tail k ≤ ∑' k : ℕ, pi1 α ε * (piBar α) ^ k :=
    hsumm.tsum_le_tsum htail_le hgeom
  have htsum_eq : ∑' k : ℕ, pi1 α ε * (piBar α) ^ k = pi1 α ε / (1 - piBar α) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hp_pos) hp_lt, div_eq_mul_inv]
  have hsimp : 1 + pi1 α ε / (1 - piBar α) = (1 - ε * (2 * α - 1) ^ 2) / (1 - piBar α) := by
    unfold pi1
    field_simp
    ring
  linarith

/-! ## Section 4: Main Theorem 1: Universal strict non-tightness of M(α, ε) -/

/-- Exact relation `M(α, ε) - Mcont(α, ε) = (K(α, ε) + 1) · ε(2α - 1)² / (1 - π̄) > 0`. -/
lemma M_sub_Mcont {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    M α ε - Mcont α ε = (Kreal α ε + 1) * ε * (2 * α - 1) ^ 2 / (1 - piBar α) := by
  unfold M Mcont
  have h1p := ne_of_gt (one_sub_piBar_pos hα1 hα2)
  field_simp
  ring

lemma Mtight_le_Mcont {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    Mtight α ε ≤ Mcont α ε := by
  unfold Mtight Mcont
  have h1p := one_sub_piBar_pos hα1 hα2
  have hk := Kfloor_le_Kreal hα1 hα2 hε1 hε2
  have hpi1 := pi1_pos hα1 hε2
  unfold pi1 at hpi1
  apply div_le_div_of_nonneg_right _ (le_of_lt h1p)
  nlinarith

lemma Mcont_lt_M {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    Mcont α ε < M α ε := by
  have hgap := M_sub_Mcont (α := α) (ε := ε) hα1 hα2
  have h1p := one_sub_piBar_pos hα1 hα2
  have hk := Kreal_gt_one hα1 hα2 hε1 hε2
  have hpos : 0 < (Kreal α ε + 1) * ε * (2 * α - 1) ^ 2 / (1 - piBar α) := by
    apply div_pos _ h1p
    have hsq : 0 < (2 * α - 1) ^ 2 := sq_pos_of_pos (by linarith)
    exact mul_pos (mul_pos (by linarith) hε1) hsq
  linarith

/-- **Main Theorem 1 (Proposition 2 is strictly not tight for ALL α, ε):**
For every α ∈ (1/2, 1) and ε ∈ (0, α(1 - α)), given Huang's equation (A.2) and
the sharp first-step supporting-signal tail bound `tail k ≤ π₁(α, ε) · π̄^k`:
  (1) `ED ≤ Mtight α ε`, and
  (2) `Mtight α ε ≤ Mcont α ε < M α ε`. -/
theorem huang_M_not_tight_uniform {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (tail : ℕ → ℝ) (htail_nn : ∀ k, 0 ≤ tail k)
    (htail_le : ∀ k, tail k ≤ pi1 α ε * (piBar α) ^ k)
    (ED : ℝ) (hED : ED ≤ ((Kfloor α ε : ℝ) + 1) * (1 + ∑' k, tail k) - (Kfloor α ε : ℝ)) :
    ED ≤ Mtight α ε ∧ Mtight α ε ≤ Mcont α ε ∧ Mcont α ε < M α ε := by
  have h1p := one_sub_piBar_pos hα1 hα2
  have hER := expected_R_le hα1 hα2 hε1 hε2 tail htail_nn htail_le
  have hKnn : 0 ≤ (Kfloor α ε : ℝ) + 1 := by positivity
  have hED_le : ED ≤ Mtight α ε := by
    calc ED ≤ ((Kfloor α ε : ℝ) + 1) * (1 + ∑' k, tail k) - (Kfloor α ε : ℝ) := hED
      _ ≤ ((Kfloor α ε : ℝ) + 1) * ((1 - ε * (2 * α - 1) ^ 2) / (1 - piBar α)) -
            (Kfloor α ε : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hER hKnn]
      _ = Mtight α ε := by
          unfold Mtight
          have hne := ne_of_gt h1p
          field_simp
          ring
  exact ⟨hED_le, Mtight_le_Mcont hα1 hα2 hε1 hε2, Mcont_lt_M hα1 hα2 hε1 hε2⟩

/-- Explicit quantitative lower bound on the gap `M(α, ε) - Mtight(α, ε)`. -/
theorem huang_gap_lb {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    ((Kfloor α ε : ℝ) + 1) * ε * (2 * α - 1) ^ 2 / (2 * α * (1 - α)) ≤ M α ε - Mtight α ε := by
  rw [← one_sub_piBar α]
  have h1p := one_sub_piBar_pos hα1 hα2
  have hk := Kfloor_le_Kreal hα1 hα2 hε1 hε2
  have hsub : M α ε - Mtight α ε =
      (piBar α * (Kreal α ε - (Kfloor α ε : ℝ)) +
        ((Kfloor α ε : ℝ) + 1) * ε * (2 * α - 1) ^ 2) / (1 - piBar α) := by
    unfold M Mtight
    have hne := ne_of_gt h1p
    field_simp
    ring
  rw [hsub]
  apply div_le_div_of_nonneg_right _ (le_of_lt h1p)
  have hp := piBar_pos hα1 hα2
  nlinarith

/-! ## Section 5: Main Theorem 2: Exact gap at Huang's simulation point (α = 9/10, ε = 1/20) -/

/-- At Huang's simulation parameters α = 9/10, ε = 1/20:
  - K = ⌊K(9/10, 1/20)⌋ = 1,
  - Mtight(9/10, 1/20) = 439/45 (≈ 9.756),
  - M(9/10, 1/20) > 619/45 (≈ 13.756),
so M exceeds our uniform upper bound Mtight by strictly more than 4 periods. -/
theorem huang_simulation_point_gap :
    Kfloor (9 / 10) (1 / 20) = 1 ∧
    Mtight (9 / 10) (1 / 20) = 439 / 45 ∧
    (619 : ℝ) / 45 < M (9 / 10) (1 / 20) ∧
    (4 : ℝ) < M (9 / 10) (1 / 20) - Mtight (9 / 10) (1 / 20) := by
  have hpi : piBar (9 / 10) = 41 / 50 := by unfold piBar; norm_num
  have h1e : (1 : ℝ) - 2 * (1 / 20) = 9 / 10 := by norm_num
  have hlog_neg : Real.log (9 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hK_gt_1 : 1 < Kreal (9 / 10) (1 / 20) := by
    exact Kreal_gt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hK_lt_2 : Kreal (9 / 10) (1 / 20) < 2 := by
    unfold Kreal
    rw [hpi, h1e, div_lt_iff_of_neg hlog_neg]
    have hpow : (9 / 10 : ℝ) ^ 2 < 41 / 50 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hK_eq : Kfloor (9 / 10) (1 / 20) = 1 := by
    unfold Kfloor
    exact Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hMt : Mtight (9 / 10) (1 / 20) = 439 / 45 := by
    unfold Mtight
    rw [hK_eq, hpi]
    norm_num
  have hK_gt_9_5 : (9 : ℝ) / 5 < Kreal (9 / 10) (1 / 20) := by
    unfold Kreal
    rw [hpi, h1e, lt_div_iff_of_neg hlog_neg]
    have hpow : (41 / 50 : ℝ) ^ 10 < (9 / 10 : ℝ) ^ 18 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hM_gt : (619 : ℝ) / 45 < M (9 / 10) (1 / 20) := by
    unfold M
    rw [hpi]
    have hden : (1 : ℝ) - 41 / 50 = 9 / 50 := by norm_num
    rw [hden]
    linarith
  refine ⟨hK_eq, hMt, hM_gt, by linarith⟩

/-! ## Section 6: Belief-chain formalization (Section 5.1): assumption-free theorem -/

/-- Bayes posterior belief after observing a supporting signal `s = +1` at belief `q`. -/
def bayesPlus (α q : ℝ) : ℝ := α * q / sigProb α q

/-- One-period public-belief update in the learning region after a supporting action. -/
def nextLearnPlus (α ε q : ℝ) : ℝ := Gε ε (bayesPlus α q)

/-- Cascade-entry upper bound `m(α, ε) = G_ε(bayesPlus α α)`. -/
def mEntry (α ε : ℝ) : ℝ := nextLearnPlus α ε α

/-- Single step that advances under `Gε` only while in the cascade region (`q ≥ α`). -/
def cascExitStep (α ε q : ℝ) : ℝ := if q < α then q else Gε ε q

/-- Number of cascade periods elapsed starting from `q` (capped at `n`). -/
def cascSteps (α ε q : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if q < α then 0 else 1 + cascSteps α ε (Gε ε q) n

/-- Belief upon exiting any cascade triggered by a supporting action at `q`. -/
def afterSupport (α ε q : ℝ) : ℝ :=
  (cascExitStep α ε)^[Kfloor α ε] (nextLearnPlus α ε q)

/-- Learning-region belief after `k` consecutive supporting actions. -/
def learnState (α ε : ℝ) : ℕ → ℝ → ℝ
  | 0, q => q
  | k + 1, q => afterSupport α ε (learnState α ε k q)

/-- Survival probability `P[R_i > k + 1 | q]` for the belief chain starting at `q`. -/
def learnTail (α ε : ℝ) : ℕ → ℝ → ℝ
  | 0, q => sigProb α q
  | k + 1, q => sigProb α q * learnTail α ε k (afterSupport α ε q)

/-- Expected run duration `E[D | q]` starting from learning belief `q`
    (1 for the current learning action + for each step `k`, survival probability times
    `1` learning action plus the actual number of cascade periods spent `≥ α`). -/
def runDur (α ε q : ℝ) : ℝ :=
  1 + ∑' k : ℕ, learnTail α ε k q *
    (1 + (cascSteps α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε) : ℝ))

lemma sigProb_pos {α q : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 < sigProb α q := by
  unfold sigProb; nlinarith

lemma sigProb_le_piBar {α q : ℝ} (hα1 : 1 / 2 < α) (hq : q ≤ α) :
    sigProb α q ≤ piBar α := by
  unfold sigProb piBar; nlinarith

lemma sigProb_gt_half {α q : ℝ} (hα1 : 1 / 2 < α) (hq : 1 / 2 < q) :
    1 / 2 < sigProb α q := by
  unfold sigProb; nlinarith

lemma Gε_mono {ε x y : ℝ} (hε : ε < 1 / 2) (hxy : x ≤ y) : Gε ε x ≤ Gε ε y := by
  unfold Gε; nlinarith

lemma Gε_gt_half {ε x : ℝ} (hε : ε < 1 / 2) (hx : 1 / 2 < x) : 1 / 2 < Gε ε x := by
  unfold Gε; nlinarith

lemma Gε_alpha_lt_alpha {α ε : ℝ} (hα1 : 1 / 2 < α) (hε1 : 0 < ε) :
    Gε ε α < α := by
  unfold Gε; nlinarith

lemma Gε_iterate_formula (ε x : ℝ) (h : ℕ) :
    (Gε ε)^[h] x = 1 / 2 + (1 - 2 * ε) ^ h * (x - 1 / 2) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold Gε
    ring

lemma bayesPlus_mono {α x y : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    bayesPlus α x ≤ bayesPlus α y := by
  unfold bayesPlus
  have hpx := sigProb_pos hα1 hα2 hx0 hx1
  have hpy := sigProb_pos hα1 hα2 hy0 hy1
  rw [div_le_div_iff₀ hpx hpy]
  unfold sigProb
  have hdiff : α * y * (α * x + (1 - α) * (1 - x)) - α * x * (α * y + (1 - α) * (1 - y)) =
      α * (1 - α) * (y - x) := by ring
  have hpos : 0 ≤ α * (1 - α) * (y - x) := mul_nonneg (by nlinarith) (by linarith)
  linarith

lemma bayesPlus_half {α : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    bayesPlus α (1 / 2) = α := by
  unfold bayesPlus sigProb
  field_simp
  ring

lemma bayesPlus_gt_half {α q : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hq0 : 1 - α < q) (hq1 : q ≤ 1) : 1 / 2 < bayesPlus α q := by
  unfold bayesPlus
  have hp := sigProb_pos hα1 hα2 (by linarith) hq1
  rw [lt_div_iff₀ hp]
  unfold sigProb
  nlinarith

lemma bayesPlus_lt_one {α q : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : bayesPlus α q < 1 := by
  unfold bayesPlus
  have hp := sigProb_pos hα1 hα2 hq0 (le_of_lt hq1)
  rw [div_lt_one hp]
  unfold sigProb
  nlinarith

/-- **(a) After a sign switch** from `qPrev ∈ (1 - α, 1/2]` via an opposing signal,
    the new run begins at a belief strictly above `1/2` and at most `G_ε(α) < α`. -/
theorem start_belief_bounds {α ε qPrev : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (hq0 : 1 - α < qPrev) (hq1 : qPrev ≤ 1 / 2) :
    1 / 2 < nextLearnPlus α ε qPrev ∧ nextLearnPlus α ε qPrev ≤ Gε ε α := by
  have hε_half : ε < 1 / 2 := by nlinarith
  have hgt : 1 / 2 < bayesPlus α qPrev := bayesPlus_gt_half hα1 hα2 hq0 (by linarith)
  have hle : bayesPlus α qPrev ≤ α :=
    calc bayesPlus α qPrev
        ≤ bayesPlus α (1 / 2) :=
          bayesPlus_mono hα1 hα2
            (by linarith : 0 ≤ qPrev) (by linarith : qPrev ≤ 1)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hq1
      _ = α := bayesPlus_half hα1 hα2
  exact ⟨Gε_gt_half hε_half hgt, Gε_mono hε_half hle⟩

lemma mEntry_sub_half {α ε : ℝ} (hα1 : 1 / 2 < α) (hα2 : α < 1) :
    mEntry α ε - 1 / 2 =
      (1 - 2 * ε) * (2 * α - 1) / (2 * piBar α) := by
  have hden : piBar α ≠ 0 := ne_of_gt (piBar_pos hα1 hα2)
  have hbp : bayesPlus α α = α ^ 2 / piBar α := by
    unfold bayesPlus sigProb piBar
    congr 1 <;> ring
  have hg : mEntry α ε - 1 / 2 = (1 - 2 * ε) * (bayesPlus α α - 1 / 2) := by
    unfold mEntry nextLearnPlus Gε
    ring
  rw [hg, hbp]
  field_simp [hden]
  unfold piBar
  ring

/-- **(b) Every cascade lasts at most `K = ⌊K(α, ε)⌋` periods:**
    For any learning belief `q < α`, after one supporting update and `Kfloor α ε`
    cascade steps under `Gε`, the belief is strictly below `α`. -/
theorem cascade_duration_le_Kfloor {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (hq0 : 0 ≤ q) (hq1 : q < α) :
    (Gε ε)^[Kfloor α ε] (nextLearnPlus α ε q) < α := by
  have hε_half : ε < 1 / 2 := by nlinarith
  have h1e_pos : 0 < 1 - 2 * ε := by linarith
  have h1e_lt : 1 - 2 * ε < 1 := by linarith
  have hp_pos : 0 < piBar α := piBar_pos hα1 hα2
  have hstep1 : nextLearnPlus α ε q ≤ mEntry α ε := by
    unfold nextLearnPlus mEntry
    apply Gε_mono hε_half
    exact bayesPlus_mono hα1 hα2 hq0 (by linarith) (by linarith) (by linarith) (le_of_lt hq1)
  have hiter_mono : ∀ h : ℕ,
      (Gε ε)^[h] (nextLearnPlus α ε q) ≤ (Gε ε)^[h] (mEntry α ε) := by
    intro h
    rw [Gε_iterate_formula, Gε_iterate_formula]
    have hpow : 0 ≤ (1 - 2 * ε) ^ h := pow_nonneg h1e_pos.le h
    nlinarith
  have hpow_lt : (1 - 2 * ε) ^ (Kfloor α ε + 1) < piBar α := by
    have hk_lt : Kreal α ε < (Kfloor α ε : ℝ) + 1 := Nat.lt_floor_add_one (Kreal α ε)
    have hlog_neg : Real.log (1 - 2 * ε) < 0 := Real.log_neg h1e_pos h1e_lt
    have hmul : ((Kfloor α ε : ℝ) + 1) * Real.log (1 - 2 * ε) < Real.log (piBar α) := by
      unfold Kreal at hk_lt
      exact (div_lt_iff_of_neg hlog_neg).mp hk_lt
    rw [show ((Kfloor α ε : ℝ) + 1) = ((Kfloor α ε + 1 : ℕ) : ℝ) by push_cast; ring,
        ← Real.log_pow] at hmul
    exact (Real.log_lt_log_iff (pow_pos h1e_pos _) hp_pos).mp hmul
  have hm_lt : (Gε ε)^[Kfloor α ε] (mEntry α ε) < α := by
    rw [Gε_iterate_formula, mEntry_sub_half hα1 hα2]
    have h1 : (1 - 2 * ε) ^ Kfloor α ε * ((1 - 2 * ε) * (2 * α - 1) / (2 * piBar α)) =
        (1 - 2 * ε) ^ (Kfloor α ε + 1) * (2 * α - 1) / (2 * piBar α) := by
      ring
    rw [h1]
    have h2 : (1 - 2 * ε) ^ (Kfloor α ε + 1) * (2 * α - 1) / (2 * piBar α) < (2 * α - 1) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  exact lt_of_le_of_lt (hiter_mono (Kfloor α ε)) hm_lt

lemma cascExitStep_in_half_one {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (hq0 : 1 / 2 < q) (hq1 : q < 1) :
    1 / 2 < cascExitStep α ε q ∧ cascExitStep α ε q < 1 := by
  unfold cascExitStep
  split_ifs with h
  · exact ⟨hq0, hq1⟩
  · have hε_half : ε < 1 / 2 := by nlinarith
    exact ⟨Gε_gt_half hε_half hq0, by unfold Gε; nlinarith⟩

lemma cascExitStep_iter_lt_alpha {α ε q : ℝ}
    (n : ℕ) (hexit : (Gε ε)^[n] q < α) :
    (cascExitStep α ε)^[n] q < α := by
  induction n generalizing q with
  | zero => simpa using hexit
  | succ n ih =>
    simp only [Function.iterate_succ_apply] at hexit ⊢
    by_cases hq : q < α
    · have hfix : ∀ m : ℕ, (cascExitStep α ε)^[m] q = q := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Function.iterate_succ_apply', ihm]
          simp [cascExitStep, hq]
      rw [show cascExitStep α ε q = q from by simp [cascExitStep, hq], hfix n]
      exact hq
    · rw [show cascExitStep α ε q = Gε ε q from by simp [cascExitStep, hq]]
      exact ih hexit

lemma afterSupport_in_learn {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (hq0 : 1 / 2 < q) (hq1 : q < α) :
    1 / 2 < afterSupport α ε q ∧ afterSupport α ε q < α := by
  have hε_half : ε < 1 / 2 := by nlinarith
  have hbp0 : 1 / 2 < bayesPlus α q := bayesPlus_gt_half hα1 hα2 (by linarith) (by linarith)
  have hbp1 : bayesPlus α q < 1 := bayesPlus_lt_one hα1 hα2 (by linarith) (by linarith)
  have hnp0 : 1 / 2 < nextLearnPlus α ε q := Gε_gt_half hε_half hbp0
  have hnp1 : nextLearnPlus α ε q < 1 := by unfold nextLearnPlus Gε; nlinarith
  have hlower : ∀ m : ℕ,
      1 / 2 < (cascExitStep α ε)^[m] (nextLearnPlus α ε q) ∧
      (cascExitStep α ε)^[m] (nextLearnPlus α ε q) < 1 := by
    intro m
    induction m with
    | zero => simpa using And.intro hnp0 hnp1
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact cascExitStep_in_half_one hα1 hα2 hε1 hε2 ihm.1 ihm.2
  have hupper : afterSupport α ε q < α := by
    unfold afterSupport
    exact cascExitStep_iter_lt_alpha (Kfloor α ε)
      (cascade_duration_le_Kfloor hα1 hα2 hε1 hε2 (by linarith) hq1)
  exact ⟨(hlower (Kfloor α ε)).1, hupper⟩

lemma learnTail_nonneg {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (k : ℕ) (hq0 : 1 / 2 < q) (hq1 : q < α) :
    0 ≤ learnTail α ε k q := by
  induction k generalizing q with
  | zero => exact le_of_lt (sigProb_pos hα1 hα2 (by linarith) (by linarith))
  | succ k ih =>
    simp only [learnTail]
    have hp := le_of_lt (sigProb_pos hα1 hα2 (by linarith) (by linarith))
    have hnext := afterSupport_in_learn hα1 hα2 hε1 hε2 hq0 hq1
    exact mul_nonneg hp (ih hnext.1 hnext.2)

lemma learnTail_le_piBar_pow {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (k : ℕ) (hq0 : 1 / 2 < q) (hq1 : q < α) :
    learnTail α ε k q ≤ (piBar α) ^ (k + 1) := by
  induction k generalizing q with
  | zero => simpa [learnTail] using sigProb_le_piBar hα1 (le_of_lt hq1)
  | succ k ih =>
    simp only [learnTail]
    have hp_le := sigProb_le_piBar hα1 (le_of_lt hq1)
    have hnext := afterSupport_in_learn hα1 hα2 hε1 hε2 hq0 hq1
    have htail_nn := learnTail_nonneg hα1 hα2 hε1 hε2 k hnext.1 hnext.2
    have htail_le := ih hnext.1 hnext.2
    have hp_nn := le_of_lt (piBar_pos hα1 hα2)
    calc sigProb α q * learnTail α ε k (afterSupport α ε q)
        ≤ piBar α * (piBar α) ^ (k + 1) := mul_le_mul hp_le htail_le htail_nn hp_nn
      _ = (piBar α) ^ (k + 2) := by ring

/-- **(c) Sharp tail bound for any start belief `q ∈ (1/2, G_ε(α)]`.** -/
theorem learnTail_le_pi1_pow {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (k : ℕ) (hq0 : 1 / 2 < q) (hq1 : q ≤ Gε ε α) :
    learnTail α ε k q ≤ pi1 α ε * (piBar α) ^ k := by
  have hqα : q < α := lt_of_le_of_lt hq1 (Gε_alpha_lt_alpha hα1 hε1)
  cases k with
  | zero =>
    simpa [learnTail] using sigProb_le_pi1 hα1 hq1
  | succ k =>
    simp only [learnTail]
    have hp_le := sigProb_le_pi1 hα1 hq1
    have hnext := afterSupport_in_learn hα1 hα2 hε1 hε2 hq0 hqα
    have htail_nn := learnTail_nonneg hα1 hα2 hε1 hε2 k hnext.1 hnext.2
    have htail_le := learnTail_le_piBar_pow hα1 hα2 hε1 hε2 k hnext.1 hnext.2
    have hpi1_nn := le_of_lt (pi1_pos hα1 hε2)
    calc sigProb α q * learnTail α ε k (afterSupport α ε q)
        ≤ pi1 α ε * (piBar α) ^ (k + 1) := mul_le_mul hp_le htail_le htail_nn hpi1_nn

lemma cascSteps_le (α ε q : ℝ) (n : ℕ) : cascSteps α ε q n ≤ n := by
  induction n generalizing q with
  | zero => simp [cascSteps]
  | succ n ih =>
    simp only [cascSteps]
    split_ifs
    · exact Nat.zero_le _
    · have := ih (Gε ε q); omega

/-- Derived Huang A.2 inequality for the actual belief-chain duration `runDur`. -/
lemma runDur_le_A2 {α ε q : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α))
    (hq0 : 1 / 2 < q) (hq1 : q ≤ Gε ε α) :
    runDur α ε q ≤
      ((Kfloor α ε : ℝ) + 1) * (1 + ∑' k : ℕ, learnTail α ε k q) - (Kfloor α ε : ℝ) := by
  have hp_pos := piBar_pos hα1 hα2
  have hp_lt := piBar_lt_one hα1 hα2
  have htail_nn : ∀ k, 0 ≤ learnTail α ε k q := fun k =>
    learnTail_nonneg hα1 hα2 hε1 hε2 k hq0 (lt_of_le_of_lt hq1 (Gε_alpha_lt_alpha hα1 hε1))
  have htail_le : ∀ k, learnTail α ε k q ≤ pi1 α ε * (piBar α) ^ k := fun k =>
    learnTail_le_pi1_pow hα1 hα2 hε1 hε2 k hq0 hq1
  have hgeom : Summable (fun k : ℕ => pi1 α ε * (piBar α) ^ k) :=
    (summable_geometric_of_lt_one (le_of_lt hp_pos) hp_lt).mul_left (pi1 α ε)
  have hsumm : Summable (fun k : ℕ => learnTail α ε k q) :=
    Summable.of_nonneg_of_le htail_nn htail_le hgeom
  have hK_nn : 0 ≤ 1 + (Kfloor α ε : ℝ) := by positivity
  have hsumm_lhs : Summable (fun k : ℕ =>
      learnTail α ε k q * (1 + (cascSteps α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε) : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (htail_nn k) (by positivity))
      (fun k => mul_le_mul_of_nonneg_left
        (by
          have hcs : (cascSteps α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε) : ℝ) ≤
              (Kfloor α ε : ℝ) := by
            exact_mod_cast cascSteps_le α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε)
          linarith)
        (htail_nn k))
      (hsumm.mul_right (1 + (Kfloor α ε : ℝ)))
  have htsum_le : ∑' k : ℕ,
      learnTail α ε k q * (1 + (cascSteps α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε) : ℝ)) ≤
      ∑' k : ℕ, learnTail α ε k q * (1 + (Kfloor α ε : ℝ)) :=
    hsumm_lhs.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left
        (by
          have hcs : (cascSteps α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε) : ℝ) ≤
              (Kfloor α ε : ℝ) := by
            exact_mod_cast cascSteps_le α ε (nextLearnPlus α ε (learnState α ε k q)) (Kfloor α ε)
          linarith)
        (htail_nn k))
      (hsumm.mul_right (1 + (Kfloor α ε : ℝ)))
  unfold runDur
  rw [tsum_mul_right] at htsum_le
  linarith

/-- **Assumption-free main theorem (Proposition 2 is strictly not tight):**
For every `α ∈ (1/2, 1)` and `ε ∈ (0, α(1 - α))`, there exists `c < M(α, ε)`
(namely `c = Mtight α ε`) such that for every belief `qPrev ∈ (1 - α, 1/2]`
immediately prior to a sign switch, the actual expected run duration `runDur`
of the belief chain starting at `nextLearnPlus α ε qPrev` satisfies
`runDur α ε (nextLearnPlus α ε qPrev) ≤ c`. -/
theorem huang_M_not_tight_unconditional {α ε : ℝ}
    (hα1 : 1 / 2 < α) (hα2 : α < 1) (hε1 : 0 < ε) (hε2 : ε < α * (1 - α)) :
    ∃ c : ℝ, c < M α ε ∧
      ∀ qPrev : ℝ, 1 - α < qPrev → qPrev ≤ 1 / 2 →
        runDur α ε (nextLearnPlus α ε qPrev) ≤ c := by
  refine ⟨Mtight α ε, lt_of_le_of_lt (Mtight_le_Mcont hα1 hα2 hε1 hε2) (Mcont_lt_M hα1 hα2 hε1 hε2), ?_⟩
  intro qPrev hq0 hq1
  have hstart := start_belief_bounds hα1 hα2 hε1 hε2 hq0 hq1
  have hqα : nextLearnPlus α ε qPrev < α := lt_of_le_of_lt hstart.2 (Gε_alpha_lt_alpha hα1 hε1)
  have hres := huang_M_not_tight_uniform hα1 hα2 hε1 hε2
    (fun k => learnTail α ε k (nextLearnPlus α ε qPrev))
    (fun k => learnTail_nonneg hα1 hα2 hε1 hε2 k hstart.1 hqα)
    (fun k => learnTail_le_pi1_pow hα1 hα2 hε1 hε2 k hstart.1 hstart.2)
    (runDur α ε (nextLearnPlus α ε qPrev))
    (runDur_le_A2 hα1 hα2 hε1 hε2 hstart.1 hstart.2)
  exact hres.1

#print axioms start_belief_bounds
#print axioms cascade_duration_le_Kfloor
#print axioms learnTail_le_pi1_pow
#print axioms runDur_le_A2
#print axioms huang_M_not_tight_unconditional
#print axioms huang_M_not_tight_uniform
#print axioms huang_gap_lb
#print axioms huang_simulation_point_gap

end HuangVolatility
