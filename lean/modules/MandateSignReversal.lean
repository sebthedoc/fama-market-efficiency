import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wave 68 — Mandate Sign Reversal, Net-vs-Gross Fee Identity & Cluster DEFF

Standalone Lean 4 formalization (33rd module) of the exact algebraic identities
underlying the Wave 62 / Wave 66 SEC EDGAR `N-CSR` TSR empirical findings:

1. **Mandate-aggregation Simpson's paradox & fee-slope bias**:
   - A convex mixture `weightedAvg w αE αB = w * αE + (1 - w) * αB` of negative
     equity alpha (`αE < 0`) and positive bond alpha (`αB > 0`) reverses sign
     across the exact threshold `w* = αB / (αB - αE) ∈ (0, 1)`.
   - Exact law-of-total-variance and law-of-total-covariance decompositions for
     a two-pool mixture with mandate share `w`.
   - Exact pooled OLS fee-slope bias: combining high-fee, low-alpha equity with
     low-fee, high-alpha bonds strictly induces a spurious negative fee slope
     even when within-pool fee slopes are zero (and strictly biases downward
     relative to any common within-pool slope `β₀` satisfying
     `αE - αB < β₀ * (μE - μB)`).
2. **Exact net-vs-gross active return identity & OLS fee slope**:
   - `r_net = r_gross - fee` and `slope_net = slope_gross - 1` identically over
     any nonempty finite sample with nonzero fee variance.
   - When gross alpha is orthogonal to fees (`Cov(fee, r_gross) = 0`),
     `slope_net = -1`.
   - Exact numerical witness for the `1Y: -4.79` vs `-3.79` fee-slope pair
     (Wave 62 `W62_NCSR_EXPAND_REPORT.md`) alongside Wave 66's `1Y` slopes
     (`-2.36` vs `-1.36` all trusts; `-1.84` vs `-0.84` equity only).
3. **Clustered vs. naive variance inflation factor (`DEFF`)**:
   - `DEFF(m, ρ) = 1 + (m - 1) * ρ ≥ 1` for `m ≥ 1, ρ ≥ 0`.
   - Strict inflation for `m > 1, ρ > 0`, monotonicity in `m` and `ρ`,
     exchangeable cluster-sum identity, and exact squared `t`-statistic
     deflation `t_cl² = t_naive² / DEFF(m, ρ)`.
-/

namespace Wave68.MandateSignReversal

open scoped BigOperators

/-! ## Section 1: Mandate-Aggregation Simpson's Paradox & Fee-Slope Bias -/

/-- Convex mixture of equity active return `αE` (share `w`) and bond active return `αB`. -/
def weightedAvg (w αE αB : ℝ) : ℝ :=
  w * αE + (1 - w) * αB

/-- Rational counterpart of `weightedAvg`. -/
def weightedAvgQ (w αE αB : ℚ) : ℚ :=
  w * αE + (1 - w) * αB

/-- Exact equity mandate share where `weightedAvg` crosses zero. -/
noncomputable def wStar (αE αB : ℝ) : ℝ :=
  αB / (αB - αE)

/-- Rational counterpart of `wStar`. -/
def wStarQ (αE αB : ℚ) : ℚ :=
  αB / (αB - αE)

/-- Total fee variance of a two-pool mixture (law of total variance). -/
def pooledVar (w vE vB μE μB : ℝ) : ℝ :=
  w * vE + (1 - w) * vB + w * (1 - w) * (μE - μB) ^ 2

/-- Total return–fee covariance of a two-pool mixture (law of total covariance). -/
def pooledCov (w cE cB αE αB μE μB : ℝ) : ℝ :=
  w * cE + (1 - w) * cB + w * (1 - w) * (αE - αB) * (μE - μB)

/-- Exact pooled OLS fee slope for a two-pool mixture with within-pool slopes `slopeE, slopeB`. -/
noncomputable def pooledFeeSlope (w vE vB μE μB slopeE slopeB αE αB : ℝ) : ℝ :=
  pooledCov w (slopeE * vE) (slopeB * vB) αE αB μE μB / pooledVar w vE vB μE μB

theorem weightedAvg_zero (αE αB : ℝ) :
    weightedAvg 0 αE αB = αB := by
  simp [weightedAvg]

theorem weightedAvg_one (αE αB : ℝ) :
    weightedAvg 1 αE αB = αE := by
  simp [weightedAvg]

theorem weightedAvg_strictAnti {αE αB w₁ w₂ : ℝ} (hα : αE < αB) (hw : w₁ < w₂) :
    weightedAvg w₂ αE αB < weightedAvg w₁ αE αB := by
  unfold weightedAvg
  nlinarith

theorem weightedAvg_bounds {w αE αB : ℝ} (hα : αE ≤ αB) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    αE ≤ weightedAvg w αE αB ∧ weightedAvg w αE αB ≤ αB := by
  unfold weightedAvg
  constructor <;> nlinarith

theorem wStar_mem_Ioo {αE αB : ℝ} (hE : αE < 0) (hB : 0 < αB) :
    0 < wStar αE αB ∧ wStar αE αB < 1 := by
  unfold wStar
  have hden : 0 < αB - αE := by linarith
  constructor
  · exact div_pos hB hden
  · rw [div_lt_one hden]
    linarith

theorem weightedAvg_eq_zero_at_wStar {αE αB : ℝ} (hE : αE < 0) (hB : 0 < αB) :
    weightedAvg (wStar αE αB) αE αB = 0 := by
  unfold weightedAvg wStar
  have hden : αB - αE ≠ 0 := by linarith
  field_simp [hden]
  ring

theorem weightedAvg_sign_reversal {w αE αB : ℝ} (hE : αE < 0) (hB : 0 < αB) :
    (w < wStar αE αB → 0 < weightedAvg w αE αB) ∧
    (w = wStar αE αB → weightedAvg w αE αB = 0) ∧
    (wStar αE αB < w → weightedAvg w αE αB < 0) := by
  have hα : αE < αB := lt_trans hE hB
  have hzero : weightedAvg (wStar αE αB) αE αB = 0 := weightedAvg_eq_zero_at_wStar hE hB
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [← hzero]
    exact weightedAvg_strictAnti hα hlt
  · intro heq
    rw [heq]
    exact hzero
  · intro hgt
    rw [← hzero]
    exact weightedAvg_strictAnti hα hgt

theorem weightedAvg_exists_sign_reversal {αE αB : ℝ} (hE : αE < 0) (hB : 0 < αB) :
    ∃ w₁ w₂ : ℝ, 0 < w₁ ∧ w₁ < w₂ ∧ w₂ < 1 ∧
      0 < weightedAvg w₁ αE αB ∧ weightedAvg w₂ αE αB < 0 := by
  have ⟨hs0, hs1⟩ := wStar_mem_Ioo hE hB
  refine ⟨wStar αE αB / 2, (wStar αE αB + 1) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · exact (weightedAvg_sign_reversal hE hB).1 (by linarith)
  · exact (weightedAvg_sign_reversal hE hB).2.2 (by linarith)

/-- Law of total variance for a binary mandate mixture equals the weighted sum of within
variance plus squared distance from the pooled mean. -/
theorem pooledVar_eq_within_add_between (w vE vB μE μB : ℝ) :
    pooledVar w vE vB μE μB =
      w * (vE + (μE - weightedAvg w μE μB) ^ 2) +
      (1 - w) * (vB + (μB - weightedAvg w μE μB) ^ 2) := by
  unfold pooledVar weightedAvg
  ring

/-- Law of total covariance for a binary mandate mixture equals the weighted sum of within
covariance plus cross-product of deviations from the pooled means. -/
theorem pooledCov_eq_within_add_between (w cE cB αE αB μE μB : ℝ) :
    pooledCov w cE cB αE αB μE μB =
      w * (cE + (αE - weightedAvg w αE αB) * (μE - weightedAvg w μE μB)) +
      (1 - w) * (cB + (αB - weightedAvg w αE αB) * (μB - weightedAvg w μE μB)) := by
  unfold pooledCov weightedAvg
  ring

theorem pooledVar_pos_of_mix {w vE vB μE μB : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hvE : 0 ≤ vE) (hvB : 0 ≤ vB) (hμ : μE ≠ μB) :
    0 < pooledVar w vE vB μE μB := by
  unfold pooledVar
  have h1 : 0 ≤ w * vE := mul_nonneg (le_of_lt hw0) hvE
  have h2 : 0 ≤ (1 - w) * vB := mul_nonneg (by linarith) hvB
  have hsq : 0 < (μE - μB) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hμ)
  have h3 : 0 < w * (1 - w) * (μE - μB) ^ 2 := mul_pos (mul_pos hw0 (by linarith)) hsq
  linarith

/-- Exact pooled fee-slope bias relative to a common within-pool slope `β₀`. -/
theorem pooledFeeSlope_bias_eq {w vE vB μE μB β₀ αE αB : ℝ}
    (hvar : pooledVar w vE vB μE μB ≠ 0) :
    pooledFeeSlope w vE vB μE μB β₀ β₀ αE αB - β₀ =
      (w * (1 - w) * (μE - μB) * ((αE - αB) - β₀ * (μE - μB))) /
        pooledVar w vE vB μE μB := by
  unfold pooledFeeSlope pooledCov pooledVar at *
  field_simp [hvar]
  ring

/-- Simpson's paradox for fee slopes: when both pools have zero within-pool fee slope,
combining high-fee low-alpha equity with low-fee high-alpha bonds strictly produces a
negative pooled fee slope for every interior mandate share `0 < w < 1`. -/
theorem pooledFeeSlope_spurious_neg {w vE vB μE μB αE αB : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hvE : 0 ≤ vE) (hvB : 0 ≤ vB)
    (hμ : μB < μE) (hα : αE < αB) :
    pooledFeeSlope w vE vB μE μB 0 0 αE αB < 0 := by
  have hvar : 0 < pooledVar w vE vB μE μB :=
    pooledVar_pos_of_mix hw0 hw1 hvE hvB (ne_of_gt hμ)
  have hbias := pooledFeeSlope_bias_eq (w := w) (vE := vE) (vB := vB)
    (μE := μE) (μB := μB) (β₀ := 0) (αE := αE) (αB := αB) (ne_of_gt hvar)
  simp only [sub_zero, zero_mul] at hbias
  rw [hbias]
  have hnum : w * (1 - w) * (μE - μB) * (αE - αB) < 0 := by
    have hp : 0 < w * (1 - w) * (μE - μB) :=
      mul_pos (mul_pos hw0 (by linarith)) (by linarith)
    nlinarith
  exact div_neg_of_neg_of_pos hnum hvar

/-- General downward bias when both pools share slope `β₀` and `αE - αB < β₀ * (μE - μB)`. -/
theorem pooledFeeSlope_downward_bias {w vE vB μE μB β₀ αE αB : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) (hvE : 0 ≤ vE) (hvB : 0 ≤ vB)
    (hμ : μB < μE) (hgap : αE - αB < β₀ * (μE - μB)) :
    pooledFeeSlope w vE vB μE μB β₀ β₀ αE αB < β₀ := by
  have hvar : 0 < pooledVar w vE vB μE μB :=
    pooledVar_pos_of_mix hw0 hw1 hvE hvB (ne_of_gt hμ)
  have hbias := pooledFeeSlope_bias_eq (w := w) (vE := vE) (vB := vB)
    (μE := μE) (μB := μB) (β₀ := β₀) (αE := αE) (αB := αB) (ne_of_gt hvar)
  have hnum : w * (1 - w) * (μE - μB) * ((αE - αB) - β₀ * (μE - μB)) < 0 := by
    have hp : 0 < w * (1 - w) * (μE - μB) :=
      mul_pos (mul_pos hw0 (by linarith)) (by linarith)
    nlinarith
  have hlt : (w * (1 - w) * (μE - μB) * ((αE - αB) - β₀ * (μE - μB))) /
      pooledVar w vE vB μE μB < 0 := div_neg_of_neg_of_pos hnum hvar
  linarith

theorem pooledFeeSlope_at_zero {vE vB μE μB slopeE slopeB αE αB : ℝ} (hvB : vB ≠ 0) :
    pooledFeeSlope 0 vE vB μE μB slopeE slopeB αE αB = slopeB := by
  unfold pooledFeeSlope pooledCov pooledVar
  field_simp [hvB]
  ring

theorem pooledFeeSlope_at_one {vE vB μE μB slopeE slopeB αE αB : ℝ} (hvE : vE ≠ 0) :
    pooledFeeSlope 1 vE vB μE μB slopeE slopeB αE αB = slopeE := by
  unfold pooledFeeSlope pooledCov pooledVar
  field_simp [hvE]
  ring

theorem weightedAvgQ_sign_reversal {w αE αB : ℚ} (hE : αE < 0) (hB : 0 < αB) :
    (w < wStarQ αE αB → 0 < weightedAvgQ w αE αB) ∧
    (w = wStarQ αE αB → weightedAvgQ w αE αB = 0) ∧
    (wStarQ αE αB < w → weightedAvgQ w αE αB < 0) := by
  have hden : (0 : ℚ) < αB - αE := by linarith
  have hzero : weightedAvgQ (wStarQ αE αB) αE αB = 0 := by
    unfold weightedAvgQ wStarQ
    field_simp [ne_of_gt hden]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [← hzero]
    unfold weightedAvgQ
    nlinarith
  · intro heq
    rw [heq]
    exact hzero
  · intro hgt
    rw [← hzero]
    unfold weightedAvgQ
    nlinarith

/-! ## Section 2: Exact Net-vs-Gross Active Return Identity & OLS Fee Slope -/

/-- Exact net-of-fee active return identity. -/
def activeNet (rGross fee : ℝ) : ℝ :=
  rGross - fee

/-- OLS slope `Cov(x, y) / Var(x)`. -/
noncomputable def olsSlope (covXY varX : ℝ) : ℝ :=
  covXY / varX

/-- Finite-sample arithmetic mean over a `Finset`. -/
noncomputable def finMean {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, x i) / s.card

/-- Finite-sample centered cross-product (unnormalized covariance). -/
noncomputable def finCov {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (x i - finMean s x) * (y i - finMean s y)

/-- Finite-sample centered sum of squares (unnormalized variance). -/
noncomputable def finVar {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  finCov s x x

theorem activeNet_eq (rGross fee : ℝ) :
    activeNet rGross fee = rGross - fee := rfl

theorem activeGross_eq_net_add_fee (rGross fee : ℝ) :
    rGross = activeNet rGross fee + fee := by
  unfold activeNet
  ring

theorem activeNet_neg_of_gross_nonpos_fee_pos {rGross fee : ℝ}
    (hg : rGross ≤ 0) (hf : 0 < fee) :
    activeNet rGross fee < 0 := by
  unfold activeNet
  linarith

theorem finMean_sub {ι : Type*} (s : Finset ι) (x y : ι → ℝ) :
    finMean s (fun i => x i - y i) = finMean s x - finMean s y := by
  unfold finMean
  rw [Finset.sum_sub_distrib, sub_div]

theorem finCov_sub_right {ι : Type*} (s : Finset ι) (x y z : ι → ℝ) :
    finCov s x (fun i => y i - z i) = finCov s x y - finCov s x z := by
  unfold finCov
  simp_rw [finMean_sub]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem finCov_net_fee {ι : Type*} (s : Finset ι) (fee rGross : ι → ℝ) :
    finCov s fee (fun i => rGross i - fee i) = finCov s fee rGross - finVar s fee := by
  unfold finVar
  exact finCov_sub_right s fee rGross fee

/-- Exact finite-sample net-vs-gross OLS fee slope identity:
`slope_net = slope_gross - 1` whenever fee variance is nonzero. -/
theorem olsSlope_net_eq_gross_sub_one {ι : Type*} (s : Finset ι) (fee rGross : ι → ℝ)
    (hvar : finVar s fee ≠ 0) :
    olsSlope (finCov s fee (fun i => rGross i - fee i)) (finVar s fee) =
      olsSlope (finCov s fee rGross) (finVar s fee) - 1 := by
  unfold olsSlope
  rw [finCov_net_fee]
  field_simp [hvar]

/-- When gross alpha is orthogonal to fees, the net-of-fee OLS slope is identically `-1`. -/
theorem olsSlope_net_eq_neg_one_of_orthog {ι : Type*} (s : Finset ι) (fee rGross : ι → ℝ)
    (hvar : finVar s fee ≠ 0) (horth : finCov s fee rGross = 0) :
    olsSlope (finCov s fee (fun i => rGross i - fee i)) (finVar s fee) = -1 := by
  rw [olsSlope_net_eq_gross_sub_one s fee rGross hvar]
  unfold olsSlope
  rw [horth, zero_div]
  ring

theorem olsSlope_net_sub_gross {covGross varF : ℝ} (hvar : varF ≠ 0) :
    olsSlope (covGross - varF) varF - olsSlope covGross varF = -1 := by
  unfold olsSlope
  field_simp [hvar]
  ring

theorem olsSlope_net_lt_neg_one_of_neg_gross_cov {covGross varF : ℝ}
    (hcov : covGross < 0) (hvar : 0 < varF) :
    olsSlope (covGross - varF) varF < -1 := by
  have hdiff := olsSlope_net_sub_gross (covGross := covGross) (varF := varF) (ne_of_gt hvar)
  have hg : olsSlope covGross varF < 0 := div_neg_of_neg_of_pos hcov hvar
  linarith

/-! ## Section 3: Clustered vs. Naive Variance Inflation Factor (`DEFF`) -/

/-- Kish design effect (variance inflation factor) for equal clusters of size `m`
with intracluster correlation `ρ`. -/
def deff (m ρ : ℝ) : ℝ :=
  1 + (m - 1) * ρ

/-- Rational counterpart of `deff`. -/
def deffQ (m ρ : ℚ) : ℚ :=
  1 + (m - 1) * ρ

/-- Clustered variance of a sample mean given naive variance `varNaive`. -/
def clusteredVar (varNaive m ρ : ℝ) : ℝ :=
  varNaive * deff m ρ

theorem deff_ge_one {m ρ : ℝ} (hm : 1 ≤ m) (hρ : 0 ≤ ρ) :
    1 ≤ deff m ρ := by
  unfold deff
  have h : 0 ≤ (m - 1) * ρ := mul_nonneg (by linarith) hρ
  linarith

theorem deff_gt_one {m ρ : ℝ} (hm : 1 < m) (hρ : 0 < ρ) :
    1 < deff m ρ := by
  unfold deff
  have h : 0 < (m - 1) * ρ := mul_pos (by linarith) hρ
  linarith

theorem deff_pos {m ρ : ℝ} (hm : 1 ≤ m) (hρ : 0 ≤ ρ) :
    0 < deff m ρ := by
  have h := deff_ge_one hm hρ
  linarith

theorem deff_eq_one_of_singleton (ρ : ℝ) :
    deff 1 ρ = 1 := by
  simp [deff]

theorem deff_eq_one_of_uncorr (m : ℝ) :
    deff m 0 = 1 := by
  simp [deff]

theorem deff_eq_m_of_perfect_corr (m : ℝ) :
    deff m 1 = m := by
  unfold deff
  ring

theorem deff_mono_m {m₁ m₂ ρ : ℝ} (hρ : 0 ≤ ρ) (hm : m₁ ≤ m₂) :
    deff m₁ ρ ≤ deff m₂ ρ := by
  unfold deff
  nlinarith

theorem deff_mono_rho {m ρ₁ ρ₂ : ℝ} (hm : 1 ≤ m) (hρ : ρ₁ ≤ ρ₂) :
    deff m ρ₁ ≤ deff m ρ₂ := by
  unfold deff
  nlinarith

theorem clusteredVar_ge_naive {varNaive m ρ : ℝ}
    (hv : 0 ≤ varNaive) (hm : 1 ≤ m) (hρ : 0 ≤ ρ) :
    varNaive ≤ clusteredVar varNaive m ρ := by
  unfold clusteredVar
  have hd : 1 ≤ deff m ρ := deff_ge_one hm hρ
  nlinarith

/-- Variance of the sum of `m` exchangeable unit-variance observations with pairwise
correlation `ρ`: `m` diagonal terms of `1` plus `m * (m - 1)` off-diagonal terms of `ρ`. -/
theorem exchangeable_cluster_sum_var (m ρ : ℝ) :
    m + m * (m - 1) * ρ = m * deff m ρ := by
  unfold deff
  ring

/-- Sample-mean variance of `m` exchangeable unit-variance observations equals
`(1 / m) * DEFF(m, ρ)`. -/
theorem exchangeable_cluster_mean_var {m ρ : ℝ} (hm : m ≠ 0) :
    (m + m * (m - 1) * ρ) / m ^ 2 = (1 / m) * deff m ρ := by
  rw [exchangeable_cluster_sum_var]
  field_simp [hm]

/-- Exact squared `t`-statistic deflation identity: `t_cl² = t_naive² / DEFF(m, ρ)`. -/
theorem tStatSq_exact_ratio {est varNaive m ρ : ℝ}
    (hv : varNaive ≠ 0) (hd : deff m ρ ≠ 0) :
    est ^ 2 / clusteredVar varNaive m ρ = (est ^ 2 / varNaive) / deff m ρ := by
  unfold clusteredVar
  field_simp [hv, hd]

/-- Clustering cannot increase the squared `t`-statistic when `m ≥ 1` and `ρ ≥ 0`. -/
theorem tStatSq_deflation {est varNaive m ρ : ℝ}
    (hv : 0 < varNaive) (hm : 1 ≤ m) (hρ : 0 ≤ ρ) :
    est ^ 2 / clusteredVar varNaive m ρ ≤ est ^ 2 / varNaive := by
  have hd : 1 ≤ deff m ρ := deff_ge_one hm hρ
  have hcv : 0 < clusteredVar varNaive m ρ := by
    unfold clusteredVar
    exact mul_pos hv (by linarith)
  rw [div_le_div_iff₀ hcv hv]
  unfold clusteredVar
  have hsq : 0 ≤ est ^ 2 := sq_nonneg est
  have hvle : varNaive ≤ varNaive * deff m ρ := le_mul_of_one_le_right (le_of_lt hv) hd
  exact mul_le_mul_of_nonneg_left hvle hsq

theorem deffQ_ge_one {m ρ : ℚ} (hm : 1 ≤ m) (hρ : 0 ≤ ρ) :
    1 ≤ deffQ m ρ := by
  unfold deffQ
  have h : 0 ≤ (m - 1) * ρ := mul_nonneg (by linarith) hρ
  linarith

/-! ## Section 4: Semantic Witnesses (`norm_num`, zero `native_decide`) -/

/-- Exact witness for the `1Y: -4.79` vs `-3.79` net-vs-gross fee-slope pair
(`wave62-ncsr-expand/W62_NCSR_EXPAND_REPORT.md`, lines 88–89; difference `-1.00`). -/
theorem witness_fee_slope_1Y_pair :
    ((-479 : ℚ) / 100 = (-379 : ℚ) / 100 - 1) ∧
    ((-479 : ℝ) / 100 = (-379 : ℝ) / 100 - 1) := by
  constructor <;> norm_num

/-- Exact witness for Wave 66 `1Y` net-vs-gross fee slopes (`all_trusts`: `-2.36` vs `-1.36`;
`equity_only`: `-1.84` vs `-0.84`). -/
theorem witness_fee_slope_1Y_w66 :
    ((-236 : ℚ) / 100 = (-136 : ℚ) / 100 - 1) ∧
    ((-184 : ℚ) / 100 = (-84 : ℚ) / 100 - 1) := by
  constructor <;> norm_num

/-- Exact witness for Wave 66 `equity_only` 1Y active return decomposition:
gross `-4.57%`, mean fee `0.90%`, net `-5.47%`. -/
theorem witness_activeNet_w66_1Y_equity :
    activeNet (-457 / 100) (90 / 100) = -547 / 100 := by
  unfold activeNet
  norm_num

/-- Concrete mandate-aggregation sign-reversal witness using Wave 66 `5Y` active returns:
equity `-4.65%` vs. bond `+2.50%`, crossing zero at `w* = 50 / 143`. -/
theorem witness_mandate_sign_reversal_w66_5Y :
    wStar (-465 / 100) (250 / 100) = 50 / 143 ∧
    0 < weightedAvg (1 / 4) (-465 / 100) (250 / 100) ∧
    weightedAvg (4 / 5) (-465 / 100) (250 / 100) < 0 := by
  unfold wStar weightedAvg
  norm_num

/-- Concrete Simpson's paradox witness for pooled fee slope: zero within-pool slopes,
high-fee low-alpha equity (`μE = 1, αE = -5`) mixed 50/50 with low-fee high-alpha bonds
(`μB = 0, αB = 2`) yields pooled slope `-7 / 5 < 0`. -/
theorem witness_spurious_fee_slope :
    pooledFeeSlope (1 / 2) 1 1 1 0 0 0 (-5) 2 = -7 / 5 ∧
    pooledFeeSlope (1 / 2) 1 1 1 0 0 0 (-5) 2 < 0 := by
  unfold pooledFeeSlope pooledCov pooledVar
  norm_num

/-- Concrete `DEFF` witness at Wave 66 average cluster size `m = 18` (`1,902 / 105 ≈ 18.1`)
and `ρ = 1/2`: `DEFF = 19/2 > 1` and squared `t`-stat scales by `2/19`. -/
theorem witness_deff_w66_scale :
    deff 18 (1 / 2) = 19 / 2 ∧
    1 < deff 18 (1 / 2) ∧
    (∀ est varNaive : ℝ, varNaive ≠ 0 →
      est ^ 2 / clusteredVar varNaive 18 (1 / 2) = (2 / 19) * (est ^ 2 / varNaive)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold deff; norm_num
  · unfold deff; norm_num
  · intro est varNaive hv
    unfold clusteredVar deff
    field_simp [hv]
    ring

/-! ## Section 5: Axiom Audit -/

#print axioms weightedAvg_strictAnti
#print axioms wStar_mem_Ioo
#print axioms weightedAvg_eq_zero_at_wStar
#print axioms weightedAvg_sign_reversal
#print axioms weightedAvg_exists_sign_reversal
#print axioms weightedAvg_bounds
#print axioms pooledVar_eq_within_add_between
#print axioms pooledCov_eq_within_add_between
#print axioms pooledFeeSlope_bias_eq
#print axioms pooledFeeSlope_spurious_neg
#print axioms pooledFeeSlope_downward_bias
#print axioms weightedAvgQ_sign_reversal
#print axioms activeGross_eq_net_add_fee
#print axioms finCov_net_fee
#print axioms olsSlope_net_eq_gross_sub_one
#print axioms olsSlope_net_eq_neg_one_of_orthog
#print axioms olsSlope_net_lt_neg_one_of_neg_gross_cov
#print axioms deff_ge_one
#print axioms deff_gt_one
#print axioms deff_mono_m
#print axioms deff_mono_rho
#print axioms clusteredVar_ge_naive
#print axioms exchangeable_cluster_sum_var
#print axioms exchangeable_cluster_mean_var
#print axioms tStatSq_exact_ratio
#print axioms tStatSq_deflation
#print axioms deffQ_ge_one
#print axioms witness_fee_slope_1Y_pair
#print axioms witness_fee_slope_1Y_w66
#print axioms witness_activeNet_w66_1Y_equity
#print axioms witness_mandate_sign_reversal_w66_5Y
#print axioms witness_spurious_fee_slope
#print axioms witness_deff_w66_scale

end Wave68.MandateSignReversal
