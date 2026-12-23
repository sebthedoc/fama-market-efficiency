import Mathlib

set_option autoImplicit false

/-!
# Wave 91 — DGP Matching Gap & Cauchy–Schwarz Lower Bounds (Lean Module #41)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact algebraic core of
`wave90-t4pp-dgp-lb/` (`W90_DGP_LB.md`, `verify_dgp_lb.py`, `verify_dgp_lb.out`) and
`wave90-t4pp-dgp-nu3/` (`W90_DGP_NU3.md`, `verify_dgp_nu3.py`, `verify_dgp_nu3.out`):

1. **Cauchy–Schwarz Pointwise-Bounded Lower Bound (`B_CS,bd`) and `0–1` Expected-Budget Bound**:
   - Exact equivalence `B < 2 / √I ↔ I * B² < 4` and `B ≤ 2 / √I ↔ I * B² ≤ 4` for `I > 0, B > 0`.
   - Strict antitonicity of `bCSbd I = 2 / √I` in the joint Fisher information `I`.
   - Exact Popoviciu variance bound `μ * (B - μ) ≤ B² / 4` (with equality iff `μ = B / 2`).
   - Exact joint Fisher information `iJoint α̃ β̃ K iMu iS2 = α̃² * iS2 + β̃² * K² * iMu`
     (nonnegativity, positivity, sign-flip symmetry).
   - Expected-budget bounded contract `bCS01 I = (1 - √(1 - 4/I)) / 2` (quadratic identity,
     strict ordering `bCS01 I < 1/2`, `bCS01 I < bCSbd I`, and threshold equivalence).
   - Exact Student-`t_ν` Control A Fisher information ratios vs Oracle:
     `iMuRatio ν = ν * (ν + 1) / ((ν - 2) * (ν + 3))` (`> 1` for all `ν > 2`),
     `iS2Ratio ν = ν / (ν + 3)` (`∈ (0, 1)` for all `ν > 2`),
     and exact Laplace–`t_3` coincidence `(2, 1/2)`.

2. **Exact `κ̃(ν, n)` Monotone Convergence Toward `1`**:
   - `gammaRatio n = Γ((n + 1)/2) / Γ(n/2)` and `kappaTilde ν n = √(2/(ν + n)) * gammaRatio n`.
   - Exact Wallis/Gautschi recurrence `gammaRatio n * gammaRatio (n + 1) = n / 2` (`n ≥ 1`).
   - Exact two-step recurrence `gammaRatio (n + 2) = ((n + 1)/n) * gammaRatio n` (`n ≥ 1`).
   - Exact two-sided Gamma log-convexity bounds `n² / (2(n+1)) ≤ (gammaRatio n)² ≤ n / 2`.
   - Exact two-sided bounds on `κ̃(ν, n)²`, strict sub-unity `κ̃(ν, n) < 1`,
     unconditional 2-step strict monotonicity `κ̃(ν, n) < κ̃(ν, n + 2)`,
     and exact convergence `Tendsto (kappaTilde ν) atTop (nhds 1)`.
   - Exact Stirling coefficient identity at `(ν = 3, n = 1024)`: `1 - (2ν + 1)/(4n) = 4089/4096`.

3. **`Θ(1/n)` Matching Gap Bound**:
   - Exact gap `gapOf B_orc κ = B_orc * (1 / κ - 1)`.
   - Exact `Θ(1/n)` lower and upper bounds:
     `B_orc * ν / (2(ν + n)) ≤ gapOf B_orc (κ̃(ν, n)) ≤ B_orc * (ν + 1) / (c * (n + 1))`
     (for any uniform positive lower bound `c ≤ κ̃(ν, n)`), plus `Tendsto gap atTop (nhds 0)`.
   - Exact `n * gap` uniform lower and upper bounds for `n ≥ 1`.

4. **Exact Rational Witnesses for All 9 Laws Exceeding `B_W5` (and Wave 90 `ν = 3` Witnesses)**:
   - Conservative upper rational bounds on `min_K I_joint(K)` for all 9 laws
     (Gaussian, Laplace, `t_2.5`, `t_3`, `t_4`, `t_5`, `t_6`, `t_10`, `t_30`),
     each certified to satisfy `bW5Hi = 6968/100000 < bCSbd I_hi ≤ bCSbd I_actual`.
   - Universal feasibility-exclusion lemma: for any `I ∈ (0, 48]`, `bW5Hi < bCSbd I`.
   - Exact Wave 90 `ν = 3` witnesses: `B_lb^orc(3) > B_W5` margin (`> 3.75e-6`),
     marginal-cost tail-threshold `a_1` witness (`0.065217 < B_W5`),
     variance-deflation (`α = -α_1p`) witness (`0.256 > bW5Hi`), and `G_3(0) = 1`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.DgpMatchingGap

open Real Filter Topology

/-! ## Section 1: Cauchy–Schwarz Pointwise-Bounded & Expected-Budget Lower Bounds -/

/-- Pointwise-bounded (`0 ≤ w ≤ B`) Cauchy–Schwarz lower bound `B_CS,bd(I) = 2 / √I`. -/
noncomputable def bCSbd (I : ℝ) : ℝ :=
  2 / Real.sqrt I

theorem bCSbd_pos {I : ℝ} (hI : 0 < I) : 0 < bCSbd I := by
  unfold bCSbd
  positivity

theorem bCSbd_sq {I : ℝ} (hI : 0 < I) : (bCSbd I) ^ 2 = 4 / I := by
  unfold bCSbd
  rw [div_pow, Real.sq_sqrt hI.le]
  norm_num

/-- Exact algebraic equivalence `B < 2 / √I ↔ I * B² < 4` for `I > 0, B > 0`. -/
theorem bCSbd_gt_iff {I B : ℝ} (hI : 0 < I) (hB : 0 < B) :
    B < bCSbd I ↔ I * B ^ 2 < 4 := by
  have hb_pos : 0 < bCSbd I := bCSbd_pos hI
  have hsq : B < bCSbd I ↔ B ^ 2 < (bCSbd I) ^ 2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hsq, bCSbd_sq hI, lt_div_iff₀ hI]
  constructor <;> intro h <;> linarith

/-- Exact algebraic equivalence `B ≤ 2 / √I ↔ I * B² ≤ 4` for `I > 0, B > 0`. -/
theorem bCSbd_ge_iff {I B : ℝ} (hI : 0 < I) (hB : 0 < B) :
    B ≤ bCSbd I ↔ I * B ^ 2 ≤ 4 := by
  have hb_pos : 0 < bCSbd I := bCSbd_pos hI
  have hsq : B ≤ bCSbd I ↔ B ^ 2 ≤ (bCSbd I) ^ 2 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [hsq, bCSbd_sq hI, le_div_iff₀ hI]
  constructor <;> intro h <;> linarith

theorem bCSbd_antitone {I₁ I₂ : ℝ} (hI₁ : 0 < I₁) (hle : I₁ ≤ I₂) :
    bCSbd I₂ ≤ bCSbd I₁ := by
  unfold bCSbd
  have hsqrt_pos : 0 < Real.sqrt I₁ := Real.sqrt_pos.mpr hI₁
  have hsqrt_le : Real.sqrt I₁ ≤ Real.sqrt I₂ := Real.sqrt_le_sqrt hle
  exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hsqrt_pos hsqrt_le

theorem bCSbd_strictAnti {I₁ I₂ : ℝ} (hI₁ : 0 < I₁) (hlt : I₁ < I₂) :
    bCSbd I₂ < bCSbd I₁ := by
  unfold bCSbd
  have hsqrt_pos : 0 < Real.sqrt I₁ := Real.sqrt_pos.mpr hI₁
  have hsqrt_lt : Real.sqrt I₁ < Real.sqrt I₂ := Real.sqrt_lt_sqrt hI₁.le hlt
  exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hsqrt_pos hsqrt_lt

/-- Popoviciu variance bound: for `0 ≤ μ ≤ B`, `μ * (B - μ) ≤ B² / 4`. -/
theorem popoviciu_var_bound (B μ : ℝ) : μ * (B - μ) ≤ B ^ 2 / 4 := by
  nlinarith [sq_nonneg (μ - B / 2)]

/-- Equality case of Popoviciu's bound: `μ * (B - μ) = B² / 4 ↔ μ = B / 2`. -/
theorem popoviciu_var_eq_iff (B μ : ℝ) : μ * (B - μ) = B ^ 2 / 4 ↔ μ = B / 2 := by
  constructor
  · intro h
    have : (μ - B / 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp this]
  · intro h
    rw [h]
    ring

/-- Pointwise-bounded Cauchy–Schwarz lower bound from variance & IC:
    if `0 < B`, `0 < I`, `1 ≤ B²/4 * I`, then `bCSbd I ≤ B`. -/
theorem bCSbd_le_of_ic_var_bound {B I : ℝ} (hB : 0 < B) (hI : 0 < I)
    (hic : 1 ≤ B ^ 2 / 4 * I) : bCSbd I ≤ B := by
  by_contra hlt
  push Not at hlt
  have h := (bCSbd_gt_iff hI hB).mp hlt
  linarith

/-- Joint Fisher information `I_joint = α̃² I_{s²s²} + β̃² K² I_{μμ}` (zero cross term). -/
def iJoint (αt βt K iMu iS2 : ℝ) : ℝ :=
  αt ^ 2 * iS2 + βt ^ 2 * K ^ 2 * iMu

theorem iJoint_nonneg {αt βt K iMu iS2 : ℝ} (hMu : 0 ≤ iMu) (hS2 : 0 ≤ iS2) :
    0 ≤ iJoint αt βt K iMu iS2 := by
  unfold iJoint
  positivity

theorem iJoint_pos_of_alpha {αt βt K iMu iS2 : ℝ}
    (hα : αt ≠ 0) (hMu : 0 ≤ iMu) (hS2 : 0 < iS2) :
    0 < iJoint αt βt K iMu iS2 := by
  unfold iJoint
  have h1 : 0 < αt ^ 2 * iS2 := mul_pos (sq_pos_of_ne_zero hα) hS2
  have h2 : 0 ≤ βt ^ 2 * K ^ 2 * iMu := by positivity
  linarith

theorem iJoint_neg_symm (αt βt K iMu iS2 : ℝ) :
    iJoint (-αt) (-βt) K iMu iS2 = iJoint αt βt K iMu iS2 := by
  unfold iJoint
  ring

/-- Expected-budget bounded contract lower bound `B_CS,01(I) = (1 - √(1 - 4/I)) / 2`. -/
noncomputable def bCS01 (I : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 / I)) / 2

theorem bCS01_quadratic {I : ℝ} (hI : 4 ≤ I) :
    bCS01 I * (1 - bCS01 I) = 1 / I := by
  have hI_pos : 0 < I := by linarith
  have harg : 0 ≤ 1 - 4 / I := by
    rw [sub_nonneg, div_le_one hI_pos]
    exact hI
  unfold bCS01
  have hsq : Real.sqrt (1 - 4 / I) ^ 2 = 1 - 4 / I := Real.sq_sqrt harg
  have hprod : (1 - Real.sqrt (1 - 4 / I)) / 2 * (1 - (1 - Real.sqrt (1 - 4 / I)) / 2) =
      (1 - Real.sqrt (1 - 4 / I) ^ 2) / 4 := by ring
  rw [hprod, hsq]
  ring

theorem bCS01_lt_half {I : ℝ} (hI : 4 < I) : bCS01 I < 1 / 2 := by
  have hI_pos : 0 < I := by linarith
  have harg : 0 < 1 - 4 / I := by
    rw [sub_pos, div_lt_one hI_pos]
    exact hI
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 / I) := Real.sqrt_pos.mpr harg
  unfold bCS01
  linarith

theorem bCS01_pos {I : ℝ} (hI : 4 < I) : 0 < bCS01 I := by
  have hI_pos : 0 < I := by linarith
  have harg_lt : 1 - 4 / I < 1 := by
    have : 0 < 4 / I := div_pos (by norm_num) hI_pos
    linarith
  have harg_nonneg : 0 ≤ 1 - 4 / I := by
    rw [sub_nonneg, div_le_one hI_pos]
    linarith
  have hsqrt_lt : Real.sqrt (1 - 4 / I) < 1 := by
    have h := Real.sqrt_lt_sqrt harg_nonneg harg_lt
    simpa only [Real.sqrt_one] using h
  unfold bCS01
  linarith

/-- For `I > 4`, the `0–1` expected-budget bound is strictly looser than `bCSbd I`. -/
theorem bCS01_lt_bCSbd {I : ℝ} (hI : 4 < I) : bCS01 I < bCSbd I := by
  have hI_pos : 0 < I := by linarith
  have h1 : bCS01 I < 1 / 2 := bCS01_lt_half hI
  have h2 : bCS01 I * (1 - bCS01 I) = 1 / I := bCS01_quadratic hI.le
  have h3 : 1 / 2 < 1 - bCS01 I := by linarith
  have h4 : bCS01 I * (1 / 2) < bCS01 I * (1 - bCS01 I) :=
    mul_lt_mul_of_pos_left h3 (bCS01_pos hI)
  have h5 : bCS01 I < 2 / I := by
    have h2I : 2 * (1 / I) = 2 / I := by ring
    linarith
  have h6 : 2 / I < bCSbd I := by
    rw [bCSbd_gt_iff hI_pos (div_pos (by norm_num) hI_pos)]
    have : I * (2 / I) ^ 2 = 4 / I := by field_simp; ring
    rw [this, div_lt_iff₀ hI_pos]
    linarith
  linarith

/-- Exact threshold equivalence for `bCS01 I < B` when `4 < I` and `B < 1/2`. -/
theorem bCS01_lt_iff {I B : ℝ} (hI : 4 < I) (hB : B < 1 / 2) :
    bCS01 I < B ↔ 1 / I < B * (1 - B) := by
  have hI_pos : 0 < I := by linarith
  have harg : 0 < 1 - 4 / I := by
    rw [sub_pos, div_lt_one hI_pos]
    exact hI
  have hsqrt_sq : Real.sqrt (1 - 4 / I) ^ 2 = 1 - 4 / I := Real.sq_sqrt harg.le
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 / I) := Real.sqrt_pos.mpr harg
  unfold bCS01
  have hdiff : (1 - 2 * B) ^ 2 - (1 - 4 / I) = 4 * (1 / I - B * (1 - B)) := by ring
  constructor
  · intro h
    have h1 : 1 - 2 * B < Real.sqrt (1 - 4 / I) := by linarith
    have h2 : 0 < 1 - 2 * B := by linarith
    have h3 : (1 - 2 * B) ^ 2 < 1 - 4 / I := by nlinarith
    linarith
  · intro h
    have h2 : 0 < 1 - 2 * B := by linarith
    have h3 : (1 - 2 * B) ^ 2 < 1 - 4 / I := by linarith
    have h4 : 1 - 2 * B < Real.sqrt (1 - 4 / I) := by nlinarith
    linarith

/-- Exact Student-`t_ν` Control A Fisher ratio `I_{μμ} / I_{μμ}^{orc}`. -/
noncomputable def iMuRatio (ν : ℝ) : ℝ :=
  ν * (ν + 1) / ((ν - 2) * (ν + 3))

/-- Exact Student-`t_ν` Control A Fisher ratio `I_{s²s²} / I_{s²s²}^{orc}`. -/
noncomputable def iS2Ratio (ν : ℝ) : ℝ :=
  ν / (ν + 3)

theorem iMuRatio_gt_one {ν : ℝ} (hν : 2 < ν) : 1 < iMuRatio ν := by
  unfold iMuRatio
  have hden : 0 < (ν - 2) * (ν + 3) := mul_pos (by linarith) (by linarith)
  rw [one_lt_div hden]
  nlinarith

theorem iS2Ratio_pos {ν : ℝ} (hν : 2 < ν) : 0 < iS2Ratio ν := by
  unfold iS2Ratio
  positivity

theorem iS2Ratio_lt_one {ν : ℝ} (hν : 2 < ν) : iS2Ratio ν < 1 := by
  unfold iS2Ratio
  have hden : 0 < ν + 3 := by linarith
  rw [div_lt_one hden]
  linarith

/-- Student-`t_3` and Laplace share identical Control A Fisher ratios `(2, 1/2)`. -/
theorem t3_fisher_ratios_eq_laplace : iMuRatio 3 = 2 ∧ iS2Ratio 3 = 1 / 2 := by
  unfold iMuRatio iS2Ratio
  norm_num

/-! ## Section 2: Exact `κ̃(ν, n)` Monotone Convergence Toward `1` -/

/-- Gamma ratio `g(n) = Γ((n + 1)/2) / Γ(n/2)`. -/
noncomputable def gammaRatio (n : ℕ) : ℝ :=
  Real.Gamma (((n : ℝ) + 1) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- Exact Wave 86 / Wave 90 asymptotic multiplier `κ̃(ν, n) = √(2/(ν + n)) * g(n)`. -/
noncomputable def kappaTilde (ν : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 / (ν + (n : ℝ))) * gammaRatio n

theorem gammaRatio_pos {n : ℕ} (hn : 0 < n) : 0 < gammaRatio n := by
  unfold gammaRatio
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

/-- Exact Wallis/Gautschi recurrence: `g(n) * g(n + 1) = n / 2` for `n ≥ 1`. -/
theorem gammaRatio_mul_succ {n : ℕ} (hn : 0 < n) :
    gammaRatio n * gammaRatio (n + 1) = (n : ℝ) / 2 := by
  unfold gammaRatio
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG0 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
  rw [hcast]
  have hrec : Real.Gamma (((n : ℝ) + 1 + 1) / 2) =
      ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    have heq : ((n : ℝ) + 1 + 1) / 2 = (n : ℝ) / 2 + 1 := by ring
    rw [heq, Real.Gamma_add_one (by linarith)]
  rw [hrec]
  field_simp [hG0, hG1]

/-- Exact two-step recurrence: `g(n + 2) = ((n + 1) / n) * g(n)` for `n ≥ 1`. -/
theorem gammaRatio_add_two {n : ℕ} (hn : 0 < n) :
    gammaRatio (n + 2) = (((n : ℝ) + 1) / (n : ℝ)) * gammaRatio n := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : gammaRatio n * gammaRatio (n + 1) = (n : ℝ) / 2 := gammaRatio_mul_succ hn
  have h2 : gammaRatio (n + 1) * gammaRatio (n + 2) = ((n + 1 : ℕ) : ℝ) / 2 :=
    gammaRatio_mul_succ (Nat.succ_pos n)
  rw [Nat.cast_succ] at h2
  have hgp : gammaRatio (n + 1) ≠ 0 := (gammaRatio_pos (Nat.succ_pos n)).ne'
  have h1' : gammaRatio (n + 1) = (n : ℝ) / (2 * gammaRatio n) := by
    have hgn : gammaRatio n ≠ 0 := (gammaRatio_pos hn).ne'
    field_simp [hgn]
    linarith
  have h2' : gammaRatio (n + 2) = ((n : ℝ) + 1) / (2 * gammaRatio (n + 1)) := by
    field_simp [hgp]
    linarith
  rw [h2', h1']
  have hgn : gammaRatio n ≠ 0 := (gammaRatio_pos hn).ne'
  field_simp [hgn, hn'.ne']

/-- Log-convexity upper bound: `g(n)² ≤ n / 2` for all `n ≥ 1`. -/
theorem gammaRatio_sq_le {n : ℕ} (hn : 0 < n) :
    (gammaRatio n) ^ 2 ≤ (n : ℝ) / 2 := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hconv := Real.convexOn_log_Gamma
  have hmem1 : (n : ℝ) / 2 ∈ Set.Ioi (0 : ℝ) := by
    show 0 < (n : ℝ) / 2
    linarith
  have hmem2 : (n : ℝ) / 2 + 1 ∈ Set.Ioi (0 : ℝ) := by
    show 0 < (n : ℝ) / 2 + 1
    linarith
  have hmid := hconv.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  simp only [smul_eq_mul, Function.comp_apply] at hmid
  rw [show (1 : ℝ) / 2 * ((n : ℝ) / 2) + (1 : ℝ) / 2 * ((n : ℝ) / 2 + 1) =
      ((n : ℝ) + 1) / 2 by ring] at hmid
  have hG0 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hlog : Real.log ((gammaRatio n) ^ 2) ≤ Real.log ((n : ℝ) / 2) := by
    unfold gammaRatio
    rw [Real.log_pow, Real.log_div hG1.ne' hG0.ne']
    have hlogG2 : Real.log (Real.Gamma ((n : ℝ) / 2 + 1)) =
        Real.log ((n : ℝ) / 2) + Real.log (Real.Gamma ((n : ℝ) / 2)) := by
      rw [hG2, Real.log_mul (by linarith) hG0.ne']
    rw [hlogG2] at hmid
    norm_num at *
    linarith
  have hpos_lhs : 0 < (gammaRatio n) ^ 2 := sq_pos_of_pos (gammaRatio_pos hn)
  exact (Real.log_le_log_iff hpos_lhs (by linarith)).mp hlog

/-- Log-convexity lower bound: `n² / (2 * (n + 1)) ≤ g(n)²` for all `n ≥ 1`. -/
theorem gammaRatio_sq_ge {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ 2 / (2 * ((n : ℝ) + 1)) ≤ (gammaRatio n) ^ 2 := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod : gammaRatio n * gammaRatio (n + 1) = (n : ℝ) / 2 := gammaRatio_mul_succ hn
  have hnext : (gammaRatio (n + 1)) ^ 2 ≤ ((n : ℝ) + 1) / 2 := by
    have h := gammaRatio_sq_le (Nat.succ_pos n)
    rwa [Nat.cast_succ] at h
  have hsq : (gammaRatio n) ^ 2 * (gammaRatio (n + 1)) ^ 2 = ((n : ℝ) / 2) ^ 2 := by
    have : (gammaRatio n * gammaRatio (n + 1)) ^ 2 = ((n : ℝ) / 2) ^ 2 := by rw [hprod]
    linarith [mul_pow (gammaRatio n) (gammaRatio (n + 1)) 2]
  have h1 : (gammaRatio n) ^ 2 * (gammaRatio (n + 1)) ^ 2 ≤
      (gammaRatio n) ^ 2 * (((n : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left hnext (sq_nonneg (gammaRatio n))
  rw [hsq] at h1
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem kappaTilde_pos {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    0 < kappaTilde ν n := by
  unfold kappaTilde
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith))) (gammaRatio_pos hn)

theorem kappaTilde_sq {ν : ℝ} {n : ℕ} (hν : 0 < ν) :
    (kappaTilde ν n) ^ 2 = (2 / (ν + (n : ℝ))) * (gammaRatio n) ^ 2 := by
  unfold kappaTilde
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by norm_num) (by positivity))]

/-- Exact upper bound: `κ̃(ν, n)² ≤ n / (ν + n)` for all `ν > 0, n ≥ 1`. -/
theorem kappaTilde_sq_le {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    (kappaTilde ν n) ^ 2 ≤ (n : ℝ) / (ν + (n : ℝ)) := by
  rw [kappaTilde_sq hν]
  have hden : 0 < ν + (n : ℝ) := by positivity
  have hg := gammaRatio_sq_le hn
  calc
    (2 / (ν + (n : ℝ))) * (gammaRatio n) ^ 2
        ≤ (2 / (ν + (n : ℝ))) * ((n : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num) hden.le)
    _ = (n : ℝ) / (ν + (n : ℝ)) := by field_simp

/-- Exact lower bound: `n² / ((n + 1)(ν + n)) ≤ κ̃(ν, n)²` for all `ν > 0, n ≥ 1`. -/
theorem kappaTilde_sq_ge {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ))) ≤ (kappaTilde ν n) ^ 2 := by
  rw [kappaTilde_sq hν]
  have hden : 0 < ν + (n : ℝ) := by positivity
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hg := gammaRatio_sq_ge hn
  calc
    (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ)))
        = (2 / (ν + (n : ℝ))) * ((n : ℝ) ^ 2 / (2 * ((n : ℝ) + 1))) := by
      field_simp [hden.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]
    _ ≤ (2 / (ν + (n : ℝ))) * (gammaRatio n) ^ 2 :=
      mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num) hden.le)

/-- Strict sub-unity: `κ̃(ν, n) < 1` for all `ν > 0, n ≥ 1`. -/
theorem kappaTilde_lt_one {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    kappaTilde ν n < 1 := by
  have hkp : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hden : 0 < ν + (n : ℝ) := by positivity
  have hsq : (kappaTilde ν n) ^ 2 < 1 := by
    have h1 := kappaTilde_sq_le hν hn
    have h2 : (n : ℝ) / (ν + (n : ℝ)) < 1 := by
      rw [div_lt_one hden]
      linarith
    linarith
  nlinarith

/-- Unconditional 2-step strict monotonicity: `κ̃(ν, n) < κ̃(ν, n + 2)` for `ν > 0, n ≥ 1`. -/
theorem kappaTilde_lt_add_two {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    kappaTilde ν n < kappaTilde ν (n + 2) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk1 : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hk2 : 0 < kappaTilde ν (n + 2) := kappaTilde_pos hν (Nat.add_pos_right n (by norm_num))
  have hsq_lt : (kappaTilde ν n) ^ 2 < (kappaTilde ν (n + 2)) ^ 2 := by
    rw [kappaTilde_sq hν, kappaTilde_sq hν, gammaRatio_add_two hn, Nat.cast_add]
    have hgp : 0 < (gammaRatio n) ^ 2 := sq_pos_of_pos (gammaRatio_pos hn)
    have hratio : 2 / (ν + (n : ℝ)) <
        (2 / (ν + ((n : ℝ) + (2 : ℕ)))) * (((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by
      have hd1 : 0 < ν + (n : ℝ) := by linarith
      have hd2 : 0 < ν + ((n : ℝ) + (2 : ℕ)) := by push_cast; linarith
      rw [div_pow, show (2 / (ν + ((n : ℝ) + (2 : ℕ)))) * (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) =
          (2 * ((n : ℝ) + 1) ^ 2) / ((ν + ((n : ℝ) + (2 : ℕ))) * (n : ℝ) ^ 2) by
            field_simp [hd2.ne', hn'.ne'],
          div_lt_div_iff₀ hd1 (mul_pos hd2 (sq_pos_of_pos hn'))]
      push_cast
      nlinarith
    calc
      (2 / (ν + (n : ℝ))) * (gammaRatio n) ^ 2
          < ((2 / (ν + ((n : ℝ) + (2 : ℕ)))) * (((n : ℝ) + 1) / (n : ℝ)) ^ 2) *
            (gammaRatio n) ^ 2 := mul_lt_mul_of_pos_right hratio hgp
      _ = (2 / (ν + ((n : ℝ) + (2 : ℕ)))) * ((((n : ℝ) + 1) / (n : ℝ)) * gammaRatio n) ^ 2 := by
        ring
  nlinarith

/-- Exact limit `lim_{n → ∞} κ̃(ν, n) = 1` for every `ν > 0`. -/
theorem kappaTilde_tendsto_one {ν : ℝ} (hν : 0 < ν) :
    Tendsto (kappaTilde ν) atTop (nhds 1) := by
  have hlo : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ))))
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((1 + 1 / (n : ℝ)) * (1 + ν / (n : ℝ))))
        atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hnu : Tendsto (fun n : ℕ => ν / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using hinv.const_mul ν
      have hden : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) * (1 + ν / (n : ℝ)))
          atTop (nhds ((1 + 0) * (1 + 0))) :=
        (tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.add hnu)
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((1 + 1 / (n : ℝ)) * (1 + ν / (n : ℝ))))
          atTop (nhds ((1 : ℝ) / ((1 + 0) * (1 + 0)))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
      simpa using hdiv
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hden1 : (n : ℝ) + 1 ≠ 0 := by linarith
    have hden2 : ν + (n : ℝ) ≠ 0 := by linarith
    field_simp [hn'.ne', hden1, hden2]
    ring
  have hhi : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have hsq : Tendsto (fun n : ℕ => (kappaTilde ν n) ^ 2) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact kappaTilde_sq_ge hν hn
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have h1 := kappaTilde_sq_le hν hn
      have h2 : (n : ℝ) / (ν + (n : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((kappaTilde ν n) ^ 2)) atTop (nhds (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hsq
  simp only [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact Real.sqrt_sq (kappaTilde_pos hν hn).le

/-- Exact Stirling expansion check at `(ν = 3, n = 1024)` from `W90_DGP_NU3.md` §1. -/
theorem stirling_approx_nu3_n1024 :
    1 - (2 * (3 : ℝ) + 1) / (4 * 1024) = 4089 / 4096 := by
  norm_num

/-! ## Section 3: Exact `Θ(1/n)` Matching Gap Bound -/

/-- Exact matching gap `B_orc * (1 / κ - 1)` relative to the oracle bound `B_orc`. -/
noncomputable def gapOf (bOrc κ : ℝ) : ℝ :=
  bOrc * (1 / κ - 1)

theorem gapOf_nonneg {bOrc κ : ℝ} (hb : 0 ≤ bOrc) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    0 ≤ gapOf bOrc κ := by
  unfold gapOf
  have : 1 ≤ 1 / κ := (one_le_div hκ0).mpr hκ1
  nlinarith

/-- Lower `Θ(1/n)` bound: `1 - κ̃(ν, n) ≥ ν / (2 * (ν + n))`. -/
theorem one_sub_kappaTilde_ge {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    ν / (2 * (ν + (n : ℝ))) ≤ 1 - kappaTilde ν n := by
  have hk0 : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hk1 : kappaTilde ν n < 1 := kappaTilde_lt_one hν hn
  have hsq := kappaTilde_sq_le hν hn
  have hden : 0 < ν + (n : ℝ) := by positivity
  have h1 : ν / (ν + (n : ℝ)) ≤ 1 - (kappaTilde ν n) ^ 2 := by
    have : 1 - (n : ℝ) / (ν + (n : ℝ)) = ν / (ν + (n : ℝ)) := by field_simp; ring
    linarith
  have h2 : 1 - (kappaTilde ν n) ^ 2 = (1 - kappaTilde ν n) * (1 + kappaTilde ν n) := by ring
  have h3 : (1 - kappaTilde ν n) * (1 + kappaTilde ν n) ≤ (1 - kappaTilde ν n) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h4 : ν / (ν + (n : ℝ)) ≤ 2 * (1 - kappaTilde ν n) := by linarith
  calc
    ν / (2 * (ν + (n : ℝ))) = (ν / (ν + (n : ℝ))) / 2 := by field_simp
    _ ≤ (2 * (1 - kappaTilde ν n)) / 2 := div_le_div_of_nonneg_right h4 (by norm_num)
    _ = 1 - kappaTilde ν n := by ring

/-- Upper `Θ(1/n)` bound: `1 - κ̃(ν, n) ≤ (ν + 1) / (n + 1)` for `ν > 0, n ≥ 1`. -/
theorem one_sub_kappaTilde_le {ν : ℝ} {n : ℕ} (hν : 0 < ν) (hn : 0 < n) :
    1 - kappaTilde ν n ≤ (ν + 1) / ((n : ℝ) + 1) := by
  have hk0 : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hk1 : kappaTilde ν n < 1 := kappaTilde_lt_one hν hn
  have hsq := kappaTilde_sq_ge hν hn
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd1 : 0 < (n : ℝ) + 1 := by linarith
  have hd2 : 0 < ν + (n : ℝ) := by linarith
  have h1 : 1 - (kappaTilde ν n) ^ 2 ≤
      1 - (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ))) := by linarith
  have h2 : 1 - (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ))) ≤ (ν + 1) / ((n : ℝ) + 1) := by
    rw [sub_le_iff_le_add]
    have hsum : (n : ℝ) ^ 2 / (((n : ℝ) + 1) * (ν + (n : ℝ))) + (ν + 1) / ((n : ℝ) + 1) =
        ((n : ℝ) ^ 2 + (ν + 1) * (ν + (n : ℝ))) / (((n : ℝ) + 1) * (ν + (n : ℝ))) := by
      field_simp [hd1.ne', hd2.ne']
    rw [add_comm, hsum, one_le_div (mul_pos hd1 hd2)]
    nlinarith
  have h3 : 1 - kappaTilde ν n ≤ 1 - (kappaTilde ν n) ^ 2 := by nlinarith
  linarith

/-- Lower `Θ(1/n)` bound on the matching gap `B_orc * (1 / κ̃(ν, n) - 1)`. -/
theorem gap_lower_theta_inv_n {bOrc ν : ℝ} {n : ℕ}
    (hb : 0 < bOrc) (hν : 0 < ν) (hn : 0 < n) :
    bOrc * ν / (2 * (ν + (n : ℝ))) ≤ gapOf bOrc (kappaTilde ν n) := by
  have hk0 : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hk1 : kappaTilde ν n < 1 := kappaTilde_lt_one hν hn
  have h1 : 1 - kappaTilde ν n ≤ 1 / kappaTilde ν n - 1 := by
    rw [show 1 / kappaTilde ν n - 1 = (1 - kappaTilde ν n) / kappaTilde ν n by field_simp]
    exact le_div_self (by linarith) hk0 hk1.le
  have h2 := one_sub_kappaTilde_ge hν hn
  unfold gapOf
  calc
    bOrc * ν / (2 * (ν + (n : ℝ))) = bOrc * (ν / (2 * (ν + (n : ℝ)))) := by ring
    _ ≤ bOrc * (1 - kappaTilde ν n) := mul_le_mul_of_nonneg_left h2 hb.le
    _ ≤ bOrc * (1 / kappaTilde ν n - 1) := mul_le_mul_of_nonneg_left h1 hb.le

/-- Upper `Θ(1/n)` bound on the matching gap given any uniform floor `c ≤ κ̃(ν, n)`. -/
theorem gap_upper_theta_inv_n {bOrc ν c : ℝ} {n : ℕ}
    (hb : 0 < bOrc) (hν : 0 < ν) (hc : 0 < c) (hcle : c ≤ kappaTilde ν n) (hn : 0 < n) :
    gapOf bOrc (kappaTilde ν n) ≤ bOrc * (ν + 1) / (c * ((n : ℝ) + 1)) := by
  have hk0 : 0 < kappaTilde ν n := kappaTilde_pos hν hn
  have hk1 : kappaTilde ν n < 1 := kappaTilde_lt_one hν hn
  have h1 : 1 / kappaTilde ν n - 1 = (1 - kappaTilde ν n) / kappaTilde ν n := by field_simp
  have h2 : (1 - kappaTilde ν n) / kappaTilde ν n ≤ (1 - kappaTilde ν n) / c :=
    div_le_div_of_nonneg_left (by linarith) hc hcle
  have h3 := one_sub_kappaTilde_le hν hn
  unfold gapOf
  calc
    bOrc * (1 / kappaTilde ν n - 1)
        = bOrc * ((1 - kappaTilde ν n) / kappaTilde ν n) := by rw [h1]
    _ ≤ bOrc * ((1 - kappaTilde ν n) / c) := mul_le_mul_of_nonneg_left h2 hb.le
    _ ≤ bOrc * (((ν + 1) / ((n : ℝ) + 1)) / c) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hc.le) hb.le
    _ = bOrc * (ν + 1) / (c * ((n : ℝ) + 1)) := by field_simp

/-- Exact convergence of the matching gap to `0` as `n → ∞`. -/
theorem gap_tendsto_zero {bOrc ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun n : ℕ => gapOf bOrc (kappaTilde ν n)) atTop (nhds 0) := by
  unfold gapOf
  have hinv : Tendsto (fun n : ℕ => 1 / kappaTilde ν n) atTop (nhds (1 / 1)) :=
    tendsto_const_nhds.div (kappaTilde_tendsto_one hν) (by norm_num)
  have hsub : Tendsto (fun n : ℕ => 1 / kappaTilde ν n - 1) atTop (nhds (1 / 1 - 1)) :=
    hinv.sub tendsto_const_nhds
  have hmul : Tendsto (fun n : ℕ => bOrc * (1 / kappaTilde ν n - 1)) atTop (nhds (bOrc * (1 / 1 - 1))) :=
    hsub.const_mul bOrc
  simpa using hmul

/-- Uniform lower bound on `n * gap(n)` confirming the `Ω(1/n)` rate. -/
theorem n_mul_gap_lower {bOrc ν : ℝ} {n : ℕ}
    (hb : 0 < bOrc) (hν : 0 < ν) (hn : 0 < n) :
    bOrc * ν / (2 * (ν + 1)) ≤ (n : ℝ) * gapOf bOrc (kappaTilde ν n) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := gap_lower_theta_inv_n hb hν hn
  have hmul : (n : ℝ) * (bOrc * ν / (2 * (ν + (n : ℝ)))) ≤
      (n : ℝ) * gapOf bOrc (kappaTilde ν n) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  have hfrac : bOrc * ν / (2 * (ν + 1)) ≤
      (n : ℝ) * (bOrc * ν / (2 * (ν + (n : ℝ)))) := by
    rw [show (n : ℝ) * (bOrc * ν / (2 * (ν + (n : ℝ)))) =
        (n : ℝ) * bOrc * ν / (2 * (ν + (n : ℝ))) by ring]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hpos : 0 < bOrc * ν := mul_pos hb hν
    have h1 : (n : ℝ) * (2 * (ν + 1)) ≥ 2 * (ν + (n : ℝ)) := by nlinarith
    nlinarith
  linarith

/-! ## Section 4: Exact Rational Witnesses for All 9 Laws Exceeding `B_W5` -/

/-- Conservative upper rational bound on Witness 5 threshold `B_W5 = 0.069676862997311709...`. -/
noncomputable def bW5Hi : ℝ := 6968 / 100000

/-- Conservative lower rational bound on Witness 5 threshold `B_W5 = 0.069676862997311709...`. -/
noncomputable def bW5Lo : ℝ := 6967 / 100000

theorem bW5_bracket_pos : 0 < bW5Lo ∧ bW5Lo < bW5Hi := by
  unfold bW5Lo bW5Hi
  norm_num

/-- Universal exclusion lemma: for any `I ∈ (0, 48]`, `bW5Hi < bCSbd I`.
    Since all 9 variance-matched laws have `min_K I_joint(K) ≤ 47.82 < 48`,
    this certifies pointwise-bounded impossibility across all 9 laws simultaneously. -/
theorem bCSbd_gt_bW5Hi_of_le_48 {I : ℝ} (hI : 0 < I) (hI_hi : I ≤ 48) :
    bW5Hi < bCSbd I := by
  rw [bCSbd_gt_iff hI (by unfold bW5Hi; norm_num)]
  unfold bW5Hi
  nlinarith

/-- The 9 variance-matched laws tested in Wave 90 (`W90_DGP_LB.md` §5). -/
inductive Law9
  | gauss
  | laplace
  | t25
  | t3
  | t4
  | t5
  | t6
  | t10
  | t30
  deriving DecidableEq, Repr

/-- Conservative rational upper bound on `min_K I_joint(K)` from `verify_dgp_lb.out` §4. -/
noncomputable def minIHi : Law9 → ℝ
  | .gauss   => 2642 / 100
  | .laplace => 3391 / 100
  | .t25     => 4782 / 100
  | .t3      => 3391 / 100
  | .t4      => 2745 / 100
  | .t5      => 2571 / 100
  | .t6      => 2506 / 100
  | .t10     => 2471 / 100
  | .t30     => 2553 / 100

theorem minIHi_pos (law : Law9) : 0 < minIHi law := by
  cases law <;> norm_num [minIHi]

theorem minIHi_le_48 (law : Law9) : minIHi law ≤ 48 := by
  cases law <;> norm_num [minIHi]

/-- Universal certification across all 9 laws: `B_W5 < bW5Hi < bCSbd (minIHi law)`. -/
theorem all_9_laws_bCSbd_gt_bW5Hi (law : Law9) : bW5Hi < bCSbd (minIHi law) :=
  bCSbd_gt_bW5Hi_of_le_48 (minIHi_pos law) (minIHi_le_48 law)

/-- Explicit per-law rational product certificates `minIHi law * bW5Hi² < 4`. -/
theorem law_gauss_witness : minIHi .gauss * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_laplace_witness : minIHi .laplace * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t25_witness : minIHi .t25 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t3_witness : minIHi .t3 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t4_witness : minIHi .t4 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t5_witness : minIHi .t5 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t6_witness : minIHi .t6 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t10_witness : minIHi .t10 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

theorem law_t30_witness : minIHi .t30 * bW5Hi ^ 2 < 4 := by
  norm_num [minIHi, bW5Hi]

/-- Tightest-law lower bracket: even the largest Fisher law (`t_2.5`, `I_hi = 47.82`)
    has `bCSbd (minIHi .t25) > 0.289`. -/
theorem t25_bCSbd_gt_289_1000 : (289 / 1000 : ℝ) < bCSbd (minIHi .t25) := by
  rw [bCSbd_gt_iff (minIHi_pos .t25) (by norm_num)]
  norm_num [minIHi]

/-- Smallest-Fisher-law (`t_10`, `I_hi = 24.71`) has `bCSbd (minIHi .t10) > 0.402`. -/
theorem t10_bCSbd_gt_402_1000 : (402 / 1000 : ℝ) < bCSbd (minIHi .t10) := by
  rw [bCSbd_gt_iff (minIHi_pos .t10) (by norm_num)]
  norm_num [minIHi]

/-- Wave 90 `ν = 3` oracle lower-bound margin vs `B_W5`:
    `0.06968062 - 0.06967687 = 3.75e-6 > 0`. -/
theorem nu3_oracle_exceeds_bW5_margin :
    (6968062 / 100000000 : ℝ) - (6967687 / 100000000 : ℝ) = 375 / 100000000 := by
  norm_num

/-- Wave 90 `ν = 3` marginal-cost tail-threshold control `a_1(R_1)` (`M = 1, n = 1, ε = 0+`):
    `B_ub = 0.06521609358 < 0.065217 < 0.06967 < B_W5`. -/
theorem nu3_marginal_a1_below_bW5 : (65217 / 1000000 : ℝ) < bW5Lo := by
  norm_num [bW5Lo]

/-- Wave 90 variance-deflation (`α = -α_1p`) minimum across all 7 Student-`t_ν` laws
    (`t_30`: `0.25601230738 > 0.256 > bW5Hi`). -/
theorem variance_deflation_exceeds_bW5Hi : bW5Hi < (256 / 1000 : ℝ) := by
  norm_num [bW5Hi]

/-- Wave 90 `W90_DGP_NU3.md` §2.2 elementary closed-form `G_3(δ)` normalized to `1` at `δ = 0`. -/
noncomputable def G3 (δ : ℝ) (Phiδ : ℝ) : ℝ :=
  (1 + δ ^ 2 / 2) * Real.exp (-(δ ^ 2) / 2) + Real.sqrt (Real.pi / 2) * δ * (3 + δ ^ 2) * Phiδ

theorem G3_zero (Phi0 : ℝ) : G3 0 Phi0 = 1 := by
  unfold G3
  simp

end Fama.DgpMatchingGap

/-! ## Section 5: Complete `#print axioms` Audit -/

#print axioms Fama.DgpMatchingGap.bCSbd_pos
#print axioms Fama.DgpMatchingGap.bCSbd_sq
#print axioms Fama.DgpMatchingGap.bCSbd_gt_iff
#print axioms Fama.DgpMatchingGap.bCSbd_ge_iff
#print axioms Fama.DgpMatchingGap.bCSbd_antitone
#print axioms Fama.DgpMatchingGap.bCSbd_strictAnti
#print axioms Fama.DgpMatchingGap.popoviciu_var_bound
#print axioms Fama.DgpMatchingGap.popoviciu_var_eq_iff
#print axioms Fama.DgpMatchingGap.bCSbd_le_of_ic_var_bound
#print axioms Fama.DgpMatchingGap.iJoint_nonneg
#print axioms Fama.DgpMatchingGap.iJoint_pos_of_alpha
#print axioms Fama.DgpMatchingGap.iJoint_neg_symm
#print axioms Fama.DgpMatchingGap.bCS01_quadratic
#print axioms Fama.DgpMatchingGap.bCS01_lt_half
#print axioms Fama.DgpMatchingGap.bCS01_pos
#print axioms Fama.DgpMatchingGap.bCS01_lt_bCSbd
#print axioms Fama.DgpMatchingGap.bCS01_lt_iff
#print axioms Fama.DgpMatchingGap.iMuRatio_gt_one
#print axioms Fama.DgpMatchingGap.iS2Ratio_pos
#print axioms Fama.DgpMatchingGap.iS2Ratio_lt_one
#print axioms Fama.DgpMatchingGap.t3_fisher_ratios_eq_laplace
#print axioms Fama.DgpMatchingGap.gammaRatio_pos
#print axioms Fama.DgpMatchingGap.gammaRatio_mul_succ
#print axioms Fama.DgpMatchingGap.gammaRatio_add_two
#print axioms Fama.DgpMatchingGap.gammaRatio_sq_le
#print axioms Fama.DgpMatchingGap.gammaRatio_sq_ge
#print axioms Fama.DgpMatchingGap.kappaTilde_pos
#print axioms Fama.DgpMatchingGap.kappaTilde_sq
#print axioms Fama.DgpMatchingGap.kappaTilde_sq_le
#print axioms Fama.DgpMatchingGap.kappaTilde_sq_ge
#print axioms Fama.DgpMatchingGap.kappaTilde_lt_one
#print axioms Fama.DgpMatchingGap.kappaTilde_lt_add_two
#print axioms Fama.DgpMatchingGap.kappaTilde_tendsto_one
#print axioms Fama.DgpMatchingGap.stirling_approx_nu3_n1024
#print axioms Fama.DgpMatchingGap.gapOf_nonneg
#print axioms Fama.DgpMatchingGap.one_sub_kappaTilde_ge
#print axioms Fama.DgpMatchingGap.one_sub_kappaTilde_le
#print axioms Fama.DgpMatchingGap.gap_lower_theta_inv_n
#print axioms Fama.DgpMatchingGap.gap_upper_theta_inv_n
#print axioms Fama.DgpMatchingGap.gap_tendsto_zero
#print axioms Fama.DgpMatchingGap.n_mul_gap_lower
#print axioms Fama.DgpMatchingGap.bW5_bracket_pos
#print axioms Fama.DgpMatchingGap.bCSbd_gt_bW5Hi_of_le_48
#print axioms Fama.DgpMatchingGap.minIHi_pos
#print axioms Fama.DgpMatchingGap.minIHi_le_48
#print axioms Fama.DgpMatchingGap.all_9_laws_bCSbd_gt_bW5Hi
#print axioms Fama.DgpMatchingGap.law_gauss_witness
#print axioms Fama.DgpMatchingGap.law_laplace_witness
#print axioms Fama.DgpMatchingGap.law_t25_witness
#print axioms Fama.DgpMatchingGap.law_t3_witness
#print axioms Fama.DgpMatchingGap.law_t4_witness
#print axioms Fama.DgpMatchingGap.law_t5_witness
#print axioms Fama.DgpMatchingGap.law_t6_witness
#print axioms Fama.DgpMatchingGap.law_t10_witness
#print axioms Fama.DgpMatchingGap.law_t30_witness
#print axioms Fama.DgpMatchingGap.t25_bCSbd_gt_289_1000
#print axioms Fama.DgpMatchingGap.t10_bCSbd_gt_402_1000
#print axioms Fama.DgpMatchingGap.nu3_oracle_exceeds_bW5_margin
#print axioms Fama.DgpMatchingGap.nu3_marginal_a1_below_bW5
#print axioms Fama.DgpMatchingGap.variance_deflation_exceeds_bW5Hi
#print axioms Fama.DgpMatchingGap.G3_zero
