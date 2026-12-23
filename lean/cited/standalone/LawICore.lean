/-
# Track D4: Law I Core Inequality from Economic Primitives

Standalone end-to-end Lean 4 formalization of Law I's core pricing-error bound

    E[T^I · |δ|²] ≥ 2 · E[C]

and its single-unit dollar forms (`2 · c ≤ τ · Δ_err` and `2 · A · c ≤ Δ_err`)
directly from explicit finite-state trader CARA-Gaussian / quadratic
mean-variance utility maximization.

## Economic primitives
- Finite state space `Ω` with probability weights `π : Ω → ℝ` satisfying
  `0 ≤ π ω` and `∑ ω, π ω = 1`.
- Finite population `ι` of heterogeneous informed buyers.
- For each buyer `i` and state `ω`:
  - risk tolerance `τ i ω > 0` (equivalently absolute risk aversion
    `A = 1 / τ > 0`),
  - conditional payoff variance `v i ω > 0` (precision `h = 1 / v > 0`),
  - effective risk tolerance `τ_eff i ω = τ i ω / v i ω = τ i ω * h i ω`,
  - information acquisition cost `C i ω : ℝ` (typically `≥ 0`).
- Pricing error (expected excess payoff / mispricing wedge) `δ ω = μ ω - p ω`.
- Aggregate informed risk tolerance (precision-weighted):
  `T^I(ω) = ∑ i, τ_eff i ω`.
- Aggregate information cost: `C_tot(ω) = ∑ i, C i ω`.

## Main results
1. **CARA-Gaussian equivalence (`caraTransform_strictMono`,
   `cara_argmax_iff_ce_argmax`):** For any absolute risk aversion `A > 0`,
   the exponential transform `t ↦ -exp(-A · t)` is strictly increasing on `ℝ`,
   so maximizing CARA certainty-equivalent expected utility is strictly
   equivalent to maximizing quadratic mean-variance utility
   `U(x) = x · δ - (A / 2) · x² · v - f`.
2. **Optimal demand by completing the square (`mvUtility_complete_square`,
   `mvUtility_le_opt`, `mvUtility_lt_opt_of_ne`, `mvUtility_unique_max`):**
   `x* = (τ / v) · δ` is the **unique** global maximizer of `U(x)`, with
   maximum certainty equivalent `U(x*) = (τ / (2 · v)) · |δ|² - f` and exact
   profit-surplus identity `x* · δ = 2 · (U(x*) + f)`.
3. **Single-unit dollar forms (`singleUnit_ir_iff_snr`,
   `singleUnit_ir_iff_delta_err`, `singleUnit_ir_iff_risk_aversion`,
   `singleUnit_ir_eq_iff`):** Comparing informed (`v₁`, `δ₁`, cost `c`)
   against the uninformed outside option (`v₀`, `δ₀`, cost `0`):
   - General SNR form: `U_inf* ≥ U_uninf* ↔ 2 · c ≤ τ · (|δ₁|² / v₁ - |δ₀|² / v₀)`.
   - Unit-variance form: `U_inf* ≥ U_uninf* ↔ 2 · c ≤ τ · Δ_err`
     and `↔ 2 · A · c ≤ Δ_err` where `Δ_err = |δ₁|² - |δ₀|²` and `A = 1 / τ`.
   - Zero-outside-option form (`δ₀ = 0`): `2 · c ≤ (τ / v₁) · |δ₁|²`.
   - Exact tightness at equality.
4. **Finite-state heterogeneous buyer optimization & IR
   (`buyer_optimal_demand`, `buyer_ir_iff`, `buyer_self_funding_iff`):**
   Each buyer `i` chooses a state-contingent demand `x_i : Ω → ℝ` to maximize
   expected certainty equivalent `EU_i(x_i) = E[x_i · δ - x_i² / (2 · τ_eff_i) - C_i]`.
   Optimal demand `x_i*(ω) = τ_eff_i(ω) · δ(ω)` is globally optimal and unique
   on every positive-probability state; individual rationality (self-funding
   vs outside option `0`) holds iff `E[τ_eff_i · |δ|²] ≥ 2 · E[C_i]`.
5. **Exact Law I aggregation (`lawI_core_inequality`,
   `lawI_core_inequality_suboptimal`, `lawI_surplus_identity`):**
   Summing across heterogeneous buyers yields
   `E[T^I · |δ|²] ≥ 2 · E[C_tot]`, even for *any* feasible demand profile
   satisfying IR (with exact quadratic deviation slack!).
6. **Tightness and strictness (`lawI_core_eq_iff`, `lawI_core_strict_iff`):**
   - Equality `E[T^I · |δ|²] = 2 · E[C_tot]` holds iff every buyer's IR
     constraint binds (`∀ i, EU_i(x_i*) = 0`), iff total surplus is `0`.
   - Strict inequality holds iff at least one buyer earns strictly positive
     net surplus.
7. **Mispricing floor corollaries (`lawI_mispricing_floor_of_bound`,
   `lawI_mispricing_floor_const`):**
   If `T^I(ω) ≤ T_max` across states (`T_max > 0`), then
   `E[|δ|²] ≥ 2 · E[C_tot] / T_max`.
8. **Concrete two-state tightness/strictness example
   (`twoState_tight_example`, `twoState_strict_example`)** and
   **multi-asset (`Fin d`) generalization (`lawI_core_inequality_multiAsset`)**.
9. **Bundled headline theorem (`lawI_core_headline`).**

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawICore

open scoped BigOperators

/-! ### Part 1: CARA-Gaussian transform and mean-variance utility -/

/-- CARA exponential certainty-equivalent transform `t ↦ -exp(-A · t)`. -/
noncomputable def caraTransform (A t : ℝ) : ℝ :=
  -Real.exp (-A * t)

/-- For any absolute risk aversion `A > 0`, `caraTransform A` is strictly
increasing on `ℝ`. -/
theorem caraTransform_strictMono {A : ℝ} (hA : 0 < A) :
    StrictMono (caraTransform A) := by
  intro x y hxy
  simp only [caraTransform, neg_lt_neg_iff]
  apply Real.exp_lt_exp.mpr
  nlinarith

/-- Maximizing `caraTransform A ∘ u` is strictly equivalent to maximizing the
certainty equivalent `u` itself. -/
theorem cara_argmax_iff_ce_argmax {α : Type*} {A : ℝ} (hA : 0 < A)
    (u : α → ℝ) (x : α) :
    (∀ y, caraTransform A (u y) ≤ caraTransform A (u x)) ↔
    (∀ y, u y ≤ u x) := by
  have hmono := caraTransform_strictMono hA
  exact forall_congr' (fun y => hmono.le_iff_le)

/-- Quadratic mean-variance certainty equivalent for a single risky asset:
- `τ`: risk tolerance (`τ > 0`, so absolute risk aversion is `A = 1 / τ`),
- `v`: conditional payoff variance (`v > 0`),
- `δ`: expected excess return / pricing error `μ - p`,
- `f`: fixed information fee/cost,
- `x`: chosen asset position. -/
noncomputable def mvUtility (τ v δ f x : ℝ) : ℝ :=
  x * δ - (1 / (2 * τ)) * x ^ 2 * v - f

/-- Equivalent parameterization via absolute risk aversion `A`. -/
noncomputable def mvUtilityA (A v δ f x : ℝ) : ℝ :=
  x * δ - (A / 2) * x ^ 2 * v - f

/-- Equivalence between risk-tolerance (`τ`) and risk-aversion (`A = 1 / τ`)
parameterizations. -/
theorem mvUtility_eq_mvUtilityA {τ : ℝ} (hτ : τ ≠ 0) (v δ f x : ℝ) :
    mvUtility τ v δ f x = mvUtilityA (1 / τ) v δ f x := by
  simp only [mvUtility, mvUtilityA]
  field_simp [hτ]

/-- Optimal demand for the mean-variance / CARA-Gaussian trader. -/
noncomputable def optDemand (τ v δ : ℝ) : ℝ :=
  (τ / v) * δ

/-- **Completing the square identity.** For any `τ > 0` and `v > 0`:
`U(x) = (τ / (2 · v)) · |δ|² - f - (v / (2 · τ)) · (x - x*)²`. -/
theorem mvUtility_complete_square {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (δ f x : ℝ) :
    mvUtility τ v δ f x =
      (τ / (2 * v)) * |δ| ^ 2 - f - (v / (2 * τ)) * (x - optDemand τ v δ) ^ 2 := by
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hv0 : v ≠ 0 := ne_of_gt hv
  simp only [mvUtility, optDemand, sq_abs]
  field_simp [hτ0, hv0]
  ring

/-- Value of the certainty equivalent at optimal demand `x*`. -/
theorem mvUtility_opt {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) (δ f : ℝ) :
    mvUtility τ v δ f (optDemand τ v δ) = (τ / (2 * v)) * |δ| ^ 2 - f := by
  rw [mvUtility_complete_square hτ hv]
  ring

/-- Global optimality of `x* = (τ / v) · δ`. -/
theorem mvUtility_le_opt {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) (δ f x : ℝ) :
    mvUtility τ v δ f x ≤ mvUtility τ v δ f (optDemand τ v δ) := by
  rw [mvUtility_complete_square hτ hv, mvUtility_opt hτ hv]
  have hcoef : 0 ≤ v / (2 * τ) := by positivity
  have hsq : 0 ≤ (x - optDemand τ v δ) ^ 2 := sq_nonneg _
  nlinarith

/-- Strict suboptimality for any demand `x ≠ x*`. -/
theorem mvUtility_lt_opt_of_ne {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (δ f x : ℝ) (hne : x ≠ optDemand τ v δ) :
    mvUtility τ v δ f x < mvUtility τ v δ f (optDemand τ v δ) := by
  rw [mvUtility_complete_square hτ hv, mvUtility_opt hτ hv]
  have hcoef : 0 < v / (2 * τ) := by positivity
  have hsq : 0 < (x - optDemand τ v δ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-- Uniqueness of the global maximizer `x*`. -/
theorem mvUtility_unique_max {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (δ f x : ℝ) :
    (∀ y, mvUtility τ v δ f y ≤ mvUtility τ v δ f x) ↔ x = optDemand τ v δ := by
  constructor
  · intro hmax
    by_contra hne
    have hlt := mvUtility_lt_opt_of_ne hτ hv δ f x hne
    have hle := hmax (optDemand τ v δ)
    linarith
  · rintro rfl y
    exact mvUtility_le_opt hτ hv δ f y

/-- Exact CARA-Gaussian optimality: `x*` is the unique global maximizer of
expected CARA utility `caraTransform (1 / τ) (mvUtility τ v δ f x)`. -/
theorem cara_unique_max {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) (δ f x : ℝ) :
    (∀ y, caraTransform (1 / τ) (mvUtility τ v δ f y) ≤
          caraTransform (1 / τ) (mvUtility τ v δ f x)) ↔
    x = optDemand τ v δ := by
  rw [cara_argmax_iff_ce_argmax (one_div_pos.mpr hτ)]
  exact mvUtility_unique_max hτ hv δ f x

/-- Exact position-times-edge identity: at optimal demand, expected gross trading
profit `x* · δ` equals twice the gross certainty equivalent `U(x*) + f`. -/
theorem opt_profit_eq_twice_surplus {τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v)
    (δ f : ℝ) :
    optDemand τ v δ * δ = 2 * (mvUtility τ v δ f (optDemand τ v δ) + f) := by
  rw [mvUtility_opt hτ hv]
  simp only [optDemand, sq_abs]
  have hv0 : v ≠ 0 := ne_of_gt hv
  field_simp [hv0]
  ring

/-! ### Part 2: Single-unit dollar forms of Law I -/

/-- General single-unit individual rationality (informed vs uninformed outside
option) in squared Sharpe-ratio / precision-weighted error form:
`U_inf* ≥ U_uninf* ↔ 2 · c ≤ τ · (|δ₁|² / v₁ - |δ₀|² / v₀)`. -/
theorem singleUnit_ir_iff_snr {τ v₀ v₁ : ℝ} (hτ : 0 < τ)
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (δ₀ δ₁ c : ℝ) :
    mvUtility τ v₀ δ₀ 0 (optDemand τ v₀ δ₀) ≤
      mvUtility τ v₁ δ₁ c (optDemand τ v₁ δ₁) ↔
    2 * c ≤ τ * (|δ₁| ^ 2 / v₁ - |δ₀| ^ 2 / v₀) := by
  rw [mvUtility_opt hτ hv₀, mvUtility_opt hτ hv₁]
  have h0 : (τ / (2 * v₀)) * |δ₀| ^ 2 - 0 = (τ * (|δ₀| ^ 2 / v₀)) / 2 := by ring
  have h1 : (τ / (2 * v₁)) * |δ₁| ^ 2 - c = (τ * (|δ₁| ^ 2 / v₁)) / 2 - c := by ring
  rw [h0, h1]
  constructor <;> intro h <;> linarith

/-- Exact tightness for the single-unit SNR form. -/
theorem singleUnit_ir_eq_iff_snr {τ v₀ v₁ : ℝ} (hτ : 0 < τ)
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (δ₀ δ₁ c : ℝ) :
    mvUtility τ v₀ δ₀ 0 (optDemand τ v₀ δ₀) =
      mvUtility τ v₁ δ₁ c (optDemand τ v₁ δ₁) ↔
    2 * c = τ * (|δ₁| ^ 2 / v₁ - |δ₀| ^ 2 / v₀) := by
  rw [mvUtility_opt hτ hv₀, mvUtility_opt hτ hv₁]
  have h0 : (τ / (2 * v₀)) * |δ₀| ^ 2 - 0 = (τ * (|δ₀| ^ 2 / v₀)) / 2 := by ring
  have h1 : (τ / (2 * v₁)) * |δ₁| ^ 2 - c = (τ * (|δ₁| ^ 2 / v₁)) / 2 - c := by ring
  rw [h0, h1]
  constructor <;> intro h <;> linarith

/-- Single-unit dollar form with unit conditional variance (`v₀ = v₁ = 1`):
`2 · c ≤ τ · Δ_err` where `Δ_err = |δ₁|² - |δ₀|²`. -/
theorem singleUnit_ir_iff_delta_err {τ : ℝ} (hτ : 0 < τ) (δ₀ δ₁ c : ℝ) :
    mvUtility τ 1 δ₀ 0 (optDemand τ 1 δ₀) ≤
      mvUtility τ 1 δ₁ c (optDemand τ 1 δ₁) ↔
    2 * c ≤ τ * (|δ₁| ^ 2 - |δ₀| ^ 2) := by
  simpa using singleUnit_ir_iff_snr hτ one_pos one_pos δ₀ δ₁ c

/-- Single-unit dollar form in terms of absolute risk aversion `A = 1 / τ > 0`:
`2 · A · c ≤ Δ_err` where `Δ_err = |δ₁|² - |δ₀|²`. -/
theorem singleUnit_ir_iff_risk_aversion {A : ℝ} (hA : 0 < A) (δ₀ δ₁ c : ℝ) :
    mvUtility (1 / A) 1 δ₀ 0 (optDemand (1 / A) 1 δ₀) ≤
      mvUtility (1 / A) 1 δ₁ c (optDemand (1 / A) 1 δ₁) ↔
    2 * A * c ≤ |δ₁| ^ 2 - |δ₀| ^ 2 := by
  rw [singleUnit_ir_iff_delta_err (one_div_pos.mpr hA)]
  have hA0 : A ≠ 0 := ne_of_gt hA
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left h (le_of_lt hA)
    have hsimp : A * ((1 / A) * (|δ₁| ^ 2 - |δ₀| ^ 2)) = |δ₁| ^ 2 - |δ₀| ^ 2 := by
      field_simp [hA0]
    nlinarith
  · intro h
    have := mul_le_mul_of_nonneg_left h (le_of_lt (one_div_pos.mpr hA))
    have hsimp : (1 / A) * (2 * A * c) = 2 * c := by
      field_simp [hA0]
    nlinarith

/-- Single-unit zero-outside-option form (`δ₀ = 0`):
`2 · c ≤ (τ / v₁) · |δ₁|²`. -/
theorem singleUnit_ir_zero_outside {τ v₁ : ℝ} (hτ : 0 < τ) (hv₁ : 0 < v₁)
    (δ₁ c : ℝ) :
    0 ≤ mvUtility τ v₁ δ₁ c (optDemand τ v₁ δ₁) ↔
    2 * c ≤ (τ / v₁) * |δ₁| ^ 2 := by
  have hzero : mvUtility τ v₁ 0 0 (optDemand τ v₁ 0) = 0 := by
    rw [mvUtility_opt hτ hv₁]
    simp
  rw [← hzero, singleUnit_ir_iff_snr hτ hv₁ hv₁ 0 δ₁ c]
  have : τ * (|δ₁| ^ 2 / v₁ - |0| ^ 2 / v₁) = (τ / v₁) * |δ₁| ^ 2 := by
    simp; ring
  rw [this]

/-- Single-unit tightness for the risk-aversion form. -/
theorem singleUnit_ir_eq_iff_risk_aversion {A : ℝ} (hA : 0 < A) (δ₀ δ₁ c : ℝ) :
    mvUtility (1 / A) 1 δ₀ 0 (optDemand (1 / A) 1 δ₀) =
      mvUtility (1 / A) 1 δ₁ c (optDemand (1 / A) 1 δ₁) ↔
    2 * A * c = |δ₁| ^ 2 - |δ₀| ^ 2 := by
  rw [singleUnit_ir_eq_iff_snr (one_div_pos.mpr hA) one_pos one_pos δ₀ δ₁ c]
  have hA0 : A ≠ 0 := ne_of_gt hA
  constructor
  · intro h
    have := congrArg (fun t => A * t) h
    have hsimp : A * ((1 / A) * (|δ₁| ^ 2 / 1 - |δ₀| ^ 2 / 1)) = |δ₁| ^ 2 - |δ₀| ^ 2 := by
      field_simp [hA0]
    linarith
  · intro h
    have := congrArg (fun t => (1 / A) * t) h
    have hsimp : (1 / A) * (2 * A * c) = 2 * c := by
      field_simp [hA0]
    simp only [div_one]
    linarith

/-! ### Part 3: Finite-state heterogeneous-buyer economy and Law I -/

/-- A finite-state economy with heterogeneous informed buyers.
- `Ω`: finite state space with probability weights `π`.
- `ι`: finite set of informed buyers.
- `τ i ω`: risk tolerance of buyer `i` in state `ω` (`> 0`).
- `v i ω`: conditional payoff variance faced by buyer `i` in state `ω` (`> 0`).
- `C i ω`: information cost borne by buyer `i` in state `ω`.
- `δ ω`: asset pricing error / mispricing wedge in state `ω`. -/
structure FiniteStateEconomy (Ω ι : Type*) [Fintype Ω] [Fintype ι] where
  π : Ω → ℝ
  hπ_nonneg : ∀ ω, 0 ≤ π ω
  hπ_sum : ∑ ω, π ω = 1
  τ : ι → Ω → ℝ
  hτ_pos : ∀ i ω, 0 < τ i ω
  v : ι → Ω → ℝ
  hv_pos : ∀ i ω, 0 < v i ω
  C : ι → Ω → ℝ
  δ : Ω → ℝ

namespace FiniteStateEconomy

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (e : FiniteStateEconomy Ω ι)

/-- Expectation operator under probability weights `π`. -/
def expect (f : Ω → ℝ) : ℝ :=
  ∑ ω, e.π ω * f ω

/-- Precision-weighted effective risk tolerance `τ_eff(i, ω) = τ(i, ω) / v(i, ω)`. -/
noncomputable def tauEff (i : ι) (ω : Ω) : ℝ :=
  e.τ i ω / e.v i ω

theorem tauEff_pos (i : ι) (ω : Ω) : 0 < e.tauEff i ω :=
  div_pos (e.hτ_pos i ω) (e.hv_pos i ω)

/-- Aggregate informed risk tolerance `T^I(ω) = ∑ i, τ_eff(i, ω)`. -/
noncomputable def aggTol (ω : Ω) : ℝ :=
  ∑ i, e.tauEff i ω

theorem aggTol_nonneg (ω : Ω) : 0 ≤ e.aggTol ω :=
  Finset.sum_nonneg (fun i _ => le_of_lt (e.tauEff_pos i ω))

/-- Aggregate information cost `C_tot(ω) = ∑ i, C(i, ω)`. -/
def aggCost (ω : Ω) : ℝ :=
  ∑ i, e.C i ω

/-- Buyer `i`'s optimal demand in state `ω`. -/
noncomputable def buyerOptDemand (i : ι) (ω : Ω) : ℝ :=
  optDemand (e.τ i ω) (e.v i ω) (e.δ ω)

/-- Buyer `i`'s expected certainty-equivalent payoff under demand profile `x`. -/
noncomputable def buyerExpectedUtility (i : ι) (x : Ω → ℝ) : ℝ :=
  e.expect (fun ω => mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω) (x ω))

/-- Aggregate expected certainty-equivalent surplus across all buyers. -/
noncomputable def aggSurplus (x : ι → Ω → ℝ) : ℝ :=
  ∑ i, e.buyerExpectedUtility i (x i)

/-- **State-by-state and ex-ante optimality of `buyerOptDemand`.** -/
theorem buyer_optimal_demand (i : ι) (x : Ω → ℝ) :
    e.buyerExpectedUtility i x ≤ e.buyerExpectedUtility i (e.buyerOptDemand i) := by
  apply Finset.sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (e.hπ_nonneg ω)
  exact mvUtility_le_opt (e.hτ_pos i ω) (e.hv_pos i ω) (e.δ ω) (e.C i ω) (x ω)

/-- **Exact buyer expected utility at optimal demand.** -/
theorem buyer_expectedUtility_opt (i : ι) :
    e.buyerExpectedUtility i (e.buyerOptDemand i) =
      (1 / 2) * e.expect (fun ω => e.tauEff i ω * |e.δ ω| ^ 2) -
        e.expect (fun ω => e.C i ω) := by
  simp only [buyerExpectedUtility, buyerOptDemand, expect, tauEff]
  have hterm : ∀ ω,
      e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω)
        (optDemand (e.τ i ω) (e.v i ω) (e.δ ω)) =
      (1 / 2) * (e.π ω * ((e.τ i ω / e.v i ω) * |e.δ ω| ^ 2)) -
        e.π ω * e.C i ω := by
    intro ω
    rw [mvUtility_opt (e.hτ_pos i ω) (e.hv_pos i ω)]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Exact individual rationality / self-funding characterization for buyer `i`.** -/
theorem buyer_ir_iff (i : ι) :
    0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i) ↔
    2 * e.expect (fun ω => e.C i ω) ≤
      e.expect (fun ω => e.tauEff i ω * |e.δ ω| ^ 2) := by
  rw [e.buyer_expectedUtility_opt i]
  constructor <;> intro h <;> linarith

/-- **Exact self-funding identity for buyer `i`** (expected optimal gross trading
profit equals twice expected net surplus plus twice expected cost). -/
theorem buyer_self_funding_identity (i : ι) :
    e.expect (fun ω => e.buyerOptDemand i ω * e.δ ω) =
      2 * e.buyerExpectedUtility i (e.buyerOptDemand i) +
        2 * e.expect (fun ω => e.C i ω) := by
  simp only [expect, buyerExpectedUtility, buyerOptDemand]
  have hterm : ∀ ω,
      e.π ω * (optDemand (e.τ i ω) (e.v i ω) (e.δ ω) * e.δ ω) =
      2 * (e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω)
            (optDemand (e.τ i ω) (e.v i ω) (e.δ ω))) +
      2 * (e.π ω * e.C i ω) := by
    intro ω
    rw [opt_profit_eq_twice_surplus (e.hτ_pos i ω) (e.hv_pos i ω) (e.δ ω) (e.C i ω)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Exact uniqueness of optimal demand on all positive-probability states.** -/
theorem buyer_optimal_demand_unique (i : ι) (x : Ω → ℝ)
    (hmax : e.buyerExpectedUtility i x = e.buyerExpectedUtility i (e.buyerOptDemand i))
    {ω : Ω} (hω : 0 < e.π ω) :
    x ω = e.buyerOptDemand i ω := by
  by_contra hne
  have hlt_ω :
      e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω) (x ω) <
      e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω) (e.buyerOptDemand i ω) :=
    mul_lt_mul_of_pos_left
      (mvUtility_lt_opt_of_ne (e.hτ_pos i ω) (e.hv_pos i ω) (e.δ ω) (e.C i ω) (x ω) hne)
      hω
  have hle_all : ∀ ω' ∈ (Finset.univ : Finset Ω),
      e.π ω' * mvUtility (e.τ i ω') (e.v i ω') (e.δ ω') (e.C i ω') (x ω') ≤
      e.π ω' * mvUtility (e.τ i ω') (e.v i ω') (e.δ ω') (e.C i ω') (e.buyerOptDemand i ω') :=
    fun ω' _ => mul_le_mul_of_nonneg_left
      (mvUtility_le_opt (e.hτ_pos i ω') (e.hv_pos i ω') (e.δ ω') (e.C i ω') (x ω'))
      (e.hπ_nonneg ω')
  have hlt_sum : e.buyerExpectedUtility i x < e.buyerExpectedUtility i (e.buyerOptDemand i) :=
    Finset.sum_lt_sum hle_all ⟨ω, Finset.mem_univ ω, hlt_ω⟩
  linarith

/-- **Exact linearity of aggregation for tolerance-weighted squared error.** -/
theorem sum_expect_tauEff_sq :
    ∑ i : ι, e.expect (fun ω => e.tauEff i ω * |e.δ ω| ^ 2) =
      e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) := by
  simp only [expect, aggTol]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_mul, Finset.mul_sum]

/-- **Exact linearity of aggregation for information costs.** -/
theorem sum_expect_cost :
    ∑ i : ι, e.expect (fun ω => e.C i ω) = e.expect e.aggCost := by
  simp only [expect, aggCost]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.mul_sum]

/-- **Exact aggregate surplus identity at optimal demands:**
`2 · S^I = E[T^I · |δ|²] - 2 · E[C_tot]`. -/
theorem lawI_surplus_identity :
    2 * e.aggSurplus e.buyerOptDemand =
      e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) - 2 * e.expect e.aggCost := by
  simp only [aggSurplus]
  have hsum :
      ∑ i : ι, e.buyerExpectedUtility i (e.buyerOptDemand i) =
        (1 / 2) * (∑ i : ι, e.expect (fun ω => e.tauEff i ω * |e.δ ω| ^ 2)) -
          ∑ i : ι, e.expect (fun ω => e.C i ω) := by
    simp_rw [e.buyer_expectedUtility_opt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum, e.sum_expect_tauEff_sq, e.sum_expect_cost]
  ring

/-- **Exact slack decomposition for ANY feasible demand profile `x`:**
`2 · S^I(x) + 2 · E[C_tot] = E[T^I · |δ|²] - E[∑ i, (x_i - x_i*)² / τ_eff_i]`. -/
theorem lawI_suboptimal_decomposition (x : ι → Ω → ℝ) :
    2 * e.aggSurplus x + 2 * e.expect e.aggCost =
      e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) -
        e.expect (fun ω =>
          ∑ i : ι, (x i ω - e.buyerOptDemand i ω) ^ 2 / e.tauEff i ω) := by
  have hdev :
      2 * (e.aggSurplus e.buyerOptDemand - e.aggSurplus x) =
        e.expect (fun ω =>
          ∑ i : ι, (x i ω - e.buyerOptDemand i ω) ^ 2 / e.tauEff i ω) := by
    simp only [aggSurplus, buyerExpectedUtility, buyerOptDemand, expect, tauEff]
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ i : ι,
        (∑ ω, e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω)
              (optDemand (e.τ i ω) (e.v i ω) (e.δ ω))) -
        (∑ ω, e.π ω * mvUtility (e.τ i ω) (e.v i ω) (e.δ ω) (e.C i ω) (x i ω)) =
        (1 / 2) * ∑ ω, e.π ω *
          ((x i ω - optDemand (e.τ i ω) (e.v i ω) (e.δ ω)) ^ 2 /
            (e.τ i ω / e.v i ω)) := by
      intro i
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      rw [mvUtility_opt (e.hτ_pos i ω) (e.hv_pos i ω),
          mvUtility_complete_square (e.hτ_pos i ω) (e.hv_pos i ω)]
      have hτ0 : e.τ i ω ≠ 0 := ne_of_gt (e.hτ_pos i ω)
      have hv0 : e.v i ω ≠ 0 := ne_of_gt (e.hv_pos i ω)
      field_simp [hτ0, hv0]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hcancel :
        2 * (1 / 2 * ∑ i : ι, ∑ ω : Ω, e.π ω *
          ((x i ω - optDemand (e.τ i ω) (e.v i ω) (e.δ ω)) ^ 2 /
            (e.τ i ω / e.v i ω))) =
        ∑ i : ι, ∑ ω : Ω, e.π ω *
          ((x i ω - optDemand (e.τ i ω) (e.v i ω) (e.δ ω)) ^ 2 /
            (e.τ i ω / e.v i ω)) := by ring
    rw [hcancel, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
  linarith [e.lawI_surplus_identity, hdev]

/-- **Law I Core Inequality (headline aggregation):**
If every informed buyer satisfies individual rationality at optimal demand
(buying information yields at least outside option `0`), then
`E[T^I · |δ|²] ≥ 2 · E[C_tot]`. -/
theorem lawI_core_inequality
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    2 * e.expect e.aggCost ≤ e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) := by
  have hS : 0 ≤ e.aggSurplus e.buyerOptDemand :=
    Finset.sum_nonneg (fun i _ => hIR i)
  linarith [e.lawI_surplus_identity]

/-- **Law I Core Inequality holds for ANY feasible IR demand profile `x`**,
even if buyers play suboptimal demands (deviation slack only strengthens the bound). -/
theorem lawI_core_inequality_suboptimal (x : ι → Ω → ℝ)
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (x i)) :
    2 * e.expect e.aggCost ≤ e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) := by
  apply e.lawI_core_inequality
  intro i
  exact le_trans (hIR i) (e.buyer_optimal_demand i (x i))

/-- **Exact tightness characterization for Law I:**
Equality `E[T^I · |δ|²] = 2 · E[C_tot]` holds iff every buyer's IR constraint
binds (`EU_i(x_i*) = 0`). -/
theorem lawI_core_eq_iff
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    2 * e.expect e.aggCost = e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) ↔
    ∀ i : ι, e.buyerExpectedUtility i (e.buyerOptDemand i) = 0 := by
  constructor
  · intro heq i
    have hS0 : e.aggSurplus e.buyerOptDemand = 0 := by
      linarith [e.lawI_surplus_identity]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hIR j)).mp hS0
    exact this i (Finset.mem_univ i)
  · intro hall
    have hS0 : e.aggSurplus e.buyerOptDemand = 0 :=
      Finset.sum_eq_zero (fun i _ => hall i)
    linarith [e.lawI_surplus_identity]

/-- **Exact strictness characterization for Law I:**
Strict inequality `2 · E[C_tot] < E[T^I · |δ|²]` holds iff at least one
buyer earns strictly positive net surplus. -/
theorem lawI_core_strict_iff
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    2 * e.expect e.aggCost < e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) ↔
    ∃ i : ι, 0 < e.buyerExpectedUtility i (e.buyerOptDemand i) := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hall : ∀ i : ι, e.buyerExpectedUtility i (e.buyerOptDemand i) = 0 :=
      fun i => le_antisymm (hno i) (hIR i)
    have heq := (e.lawI_core_eq_iff hIR).mpr hall
    linarith
  · rintro ⟨i, hi⟩
    have hS_pos : 0 < e.aggSurplus e.buyerOptDemand :=
      Finset.sum_pos' (fun j _ => hIR j) ⟨i, Finset.mem_univ i, hi⟩
    linarith [e.lawI_surplus_identity]

/-- **Mispricing floor corollary (bounded aggregate risk tolerance):**
If `T^I(ω) ≤ T_max` across all states with `T_max > 0`, then
`E[|δ|²] ≥ 2 · E[C_tot] / T_max`. -/
theorem lawI_mispricing_floor_of_bound {T_max : ℝ} (hT : 0 < T_max)
    (hbound : ∀ ω, e.aggTol ω ≤ T_max)
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    2 * e.expect e.aggCost / T_max ≤ e.expect (fun ω => |e.δ ω| ^ 2) := by
  have hcore := e.lawI_core_inequality hIR
  have hle : e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) ≤
      T_max * e.expect (fun ω => |e.δ ω| ^ 2) := by
    simp only [expect, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω _
    have hsq : 0 ≤ |e.δ ω| ^ 2 := sq_nonneg _
    have hstep : e.aggTol ω * |e.δ ω| ^ 2 ≤ T_max * |e.δ ω| ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound ω) hsq
    have := mul_le_mul_of_nonneg_left hstep (e.hπ_nonneg ω)
    linarith
  rw [div_le_iff₀ hT]
  linarith

/-- **Mispricing floor corollary (constant aggregate risk tolerance).** -/
theorem lawI_mispricing_floor_const {T : ℝ} (hT : 0 < T)
    (hconst : ∀ ω, e.aggTol ω = T)
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    2 * e.expect e.aggCost / T ≤ e.expect (fun ω => |e.δ ω| ^ 2) :=
  e.lawI_mispricing_floor_of_bound hT (fun ω => le_of_eq (hconst ω)) hIR

end FiniteStateEconomy

/-! ### Part 4: Multi-asset (`Fin d`) generalization -/

/-- For a vector of `d` conditionally independent unit-variance assets with
pricing error vector `δ : Ω → Fin d → ℝ` and Euclidean squared norm
`‖δ(ω)‖₂² := ∑ k, |δ(ω, k)|²`, if every buyer satisfies IR across the
portfolio, Law I holds with the squared Euclidean norm:
`E[T^I · ‖δ‖₂²] ≥ 2 · E[C_tot]`. -/
theorem lawI_core_inequality_multiAsset {Ω ι : Type*} {d : ℕ}
    [Fintype Ω] [Fintype ι]
    (π : Ω → ℝ) (_hπ : ∀ ω, 0 ≤ π ω)
    (τ : ι → Ω → ℝ) (hτ : ∀ i ω, 0 < τ i ω)
    (C : ι → Ω → ℝ)
    (δ : Ω → Fin d → ℝ)
    (hIR : ∀ i : ι, 0 ≤ ∑ ω : Ω, π ω *
      ((∑ k : Fin d, mvUtility (τ i ω) 1 (δ ω k) 0 (optDemand (τ i ω) 1 (δ ω k))) - C i ω)) :
    2 * (∑ ω : Ω, π ω * ∑ i : ι, C i ω) ≤
      ∑ ω : Ω, π ω * ((∑ i : ι, τ i ω) * ∑ k : Fin d, |δ ω k| ^ 2) := by
  have hsum_ir : 0 ≤ ∑ i : ι, ∑ ω : Ω, π ω *
      ((∑ k : Fin d, mvUtility (τ i ω) 1 (δ ω k) 0 (optDemand (τ i ω) 1 (δ ω k))) - C i ω) :=
    Finset.sum_nonneg (fun i _ => hIR i)
  have hbuyer : ∀ i : ι,
      ∑ ω : Ω, π ω *
        ((∑ k : Fin d, mvUtility (τ i ω) 1 (δ ω k) 0 (optDemand (τ i ω) 1 (δ ω k))) - C i ω) =
      (1 / 2) * (∑ ω : Ω, π ω * (τ i ω * ∑ k : Fin d, |δ ω k| ^ 2)) -
        ∑ ω : Ω, π ω * C i ω := by
    intro i
    have hterm : ∀ ω : Ω,
        π ω * ((∑ k : Fin d, mvUtility (τ i ω) 1 (δ ω k) 0 (optDemand (τ i ω) 1 (δ ω k))) - C i ω) =
        (1 / 2) * (π ω * (τ i ω * ∑ k : Fin d, |δ ω k| ^ 2)) - π ω * C i ω := by
      intro ω
      have hinner :
          ∑ k : Fin d, mvUtility (τ i ω) 1 (δ ω k) 0 (optDemand (τ i ω) 1 (δ ω k)) =
          (τ i ω / 2) * ∑ k : Fin d, |δ ω k| ^ 2 := by
        simp_rw [mvUtility_opt (hτ i ω) one_pos]
        simp only [mul_one, sub_zero, ← Finset.mul_sum]
      rw [hinner]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [hbuyer, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_ir
  have htol :
      ∑ i : ι, ∑ ω : Ω, π ω * (τ i ω * ∑ k : Fin d, |δ ω k| ^ 2) =
        ∑ ω : Ω, π ω * ((∑ i : ι, τ i ω) * ∑ k : Fin d, |δ ω k| ^ 2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.sum_mul, Finset.mul_sum]
  have hcost :
      ∑ i : ι, ∑ ω : Ω, π ω * C i ω = ∑ ω : Ω, π ω * ∑ i : ι, C i ω := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ω _
    rw [Finset.mul_sum]
  rw [htol, hcost] at hsum_ir
  linarith

/-! ### Part 5: Concrete two-state worked examples (tightness and strictness) -/

/-- Two-state symmetric economy with 2 heterogeneous buyers (`τ = 1` and `τ = 3`),
unit conditional variance, equal state probabilities `1/2`, and pricing error
`δ = ±1` (so `|δ|² = 1` in both states). -/
noncomputable def twoStateEconomy (c₀ c₁ : ℝ) : FiniteStateEconomy (Fin 2) (Fin 2) where
  π := fun _ => 1 / 2
  hπ_nonneg := by intro _; norm_num
  hπ_sum := by norm_num
  τ := fun i _ => if i = 0 then 1 else 3
  hτ_pos := by intro i _; fin_cases i <;> norm_num
  v := fun _ _ => 1
  hv_pos := by intro _ _; norm_num
  C := fun i _ => if i = 0 then c₀ else c₁
  δ := fun ω => if ω = 0 then 1 else -1

/-- **Tightness witness:** when `c₀ = 1/2` and `c₁ = 3/2`, both buyers break even
exactly, aggregate tolerance is `T^I = 4`, aggregate cost is `C_tot = 2`,
and Law I binds: `E[T^I · |δ|²] = 4 = 2 · E[C_tot]`. -/
theorem twoState_tight_example :
    let e := twoStateEconomy (1 / 2) (3 / 2)
    (∀ i, e.buyerExpectedUtility i (e.buyerOptDemand i) = 0) ∧
    e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) = 4 ∧
    2 * e.expect e.aggCost = 4 := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [e.buyer_expectedUtility_opt i]
    fin_cases i <;> simp [e, twoStateEconomy, FiniteStateEconomy.expect, FiniteStateEconomy.tauEff]
    norm_num
  · simp [e, twoStateEconomy, FiniteStateEconomy.expect, FiniteStateEconomy.aggTol,
          FiniteStateEconomy.tauEff]
    norm_num
  · simp [e, twoStateEconomy, FiniteStateEconomy.expect, FiniteStateEconomy.aggCost]
    norm_num

/-- **Strictness witness:** when `c₀ = 1/2` and `c₁ = 1/2`, buyer 0 breaks even
while buyer 1 earns strictly positive surplus `1`, and Law I is strict:
`2 · E[C_tot] = 2 < 4 = E[T^I · |δ|²]`. -/
theorem twoState_strict_example :
    let e := twoStateEconomy (1 / 2) (1 / 2)
    (∀ i, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) ∧
    0 < e.buyerExpectedUtility 1 (e.buyerOptDemand 1) ∧
    2 * e.expect e.aggCost < e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) := by
  intro e
  have hIR : ∀ i, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i) := by
    intro i
    rw [e.buyer_expectedUtility_opt i]
    fin_cases i <;> simp [e, twoStateEconomy, FiniteStateEconomy.expect, FiniteStateEconomy.tauEff]
  have hpos : 0 < e.buyerExpectedUtility 1 (e.buyerOptDemand 1) := by
    rw [e.buyer_expectedUtility_opt 1]
    simp [e, twoStateEconomy, FiniteStateEconomy.expect, FiniteStateEconomy.tauEff]
  exact ⟨hIR, hpos, (e.lawI_core_strict_iff hIR).mpr ⟨1, hpos⟩⟩

/-! ### Part 6: Bundled headline theorem -/

/-- **Law I Core Headline Theorem** bundling:
1. CARA-Gaussian / mean-variance optimal demand optimality and uniqueness,
2. Individual rationality equivalence and self-funding identity for every buyer,
3. Exact Law I core inequality `E[T^I · |δ|²] ≥ 2 · E[C_tot]` (including for
   arbitrary suboptimal IR demand profiles),
4. Exact tightness characterization (equality iff every buyer breaks even),
5. Exact strictness characterization (strict iff some buyer earns positive surplus). -/
theorem lawI_core_headline {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (e : FiniteStateEconomy Ω ι)
    (hIR : ∀ i : ι, 0 ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) :
    (∀ i (x : Ω → ℝ), e.buyerExpectedUtility i x ≤ e.buyerExpectedUtility i (e.buyerOptDemand i)) ∧
    (∀ i, e.expect (fun ω => e.buyerOptDemand i ω * e.δ ω) =
          2 * e.buyerExpectedUtility i (e.buyerOptDemand i) +
            2 * e.expect (fun ω => e.C i ω)) ∧
    (2 * e.expect e.aggCost ≤ e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2)) ∧
    (2 * e.expect e.aggCost = e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) ↔
      ∀ i, e.buyerExpectedUtility i (e.buyerOptDemand i) = 0) ∧
    (2 * e.expect e.aggCost < e.expect (fun ω => e.aggTol ω * |e.δ ω| ^ 2) ↔
      ∃ i, 0 < e.buyerExpectedUtility i (e.buyerOptDemand i)) :=
  ⟨e.buyer_optimal_demand,
   e.buyer_self_funding_identity,
   e.lawI_core_inequality hIR,
   e.lawI_core_eq_iff hIR,
   e.lawI_core_strict_iff hIR⟩

end Fama.TrackD.LawICore
