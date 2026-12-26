import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First-order conditions and initial-share bounds for Dindo–Massari (2020) (`γ = 1/100`)

Self-contained proofs of (zero `sorry`, zero new axioms):
1. Two-node CRRA first-order condition from local optimality (`crra_two_node_foc`).
2. Share-ratio recursion from the FOC (`share_ratio_log_recursion`).
3. One-step Arrow–Debreu state price formula from market clearing (`state_price_formula`).
4. One-period bond price upper bound `q(u) + q(d) ≤ 1.8 * β` (`bond_price_le`).
5. Exact date-0 initial-share bounds at `β = 1/10`, `w₁ = 10^{-6}`, `w₂ = w₃ = (1 - 10^{-6})/2`
   (`initial_share_bounds`).
-/

namespace DindoMassariLowRRA

open scoped BigOperators

/-- CRRA utility `u(c) = c^{1 - γ} / (1 - γ)`. -/
noncomputable def crraU (γ c : ℝ) : ℝ := c ^ (1 - γ) / (1 - γ)

/-- Derivative of CRRA utility at `c > 0`: `u'(c) = c^{-γ}`. -/
lemma hasDerivAt_crraU {γ c : ℝ} (hγ : γ < 1) (hc : 0 < c) :
    HasDerivAt (crraU γ) (c ^ (-γ)) c := by
  have hne : 1 - γ ≠ 0 := by linarith
  have h := Real.hasDerivAt_rpow_const (x := c) (p := 1 - γ) (Or.inl hc.ne')
  have hdiv := h.div_const (1 - γ)
  convert hdiv using 1
  · funext x; simp [crraU, div_eq_mul_inv]
  · rw [show (1 - γ - 1 : ℝ) = -γ by ring]; field_simp [hne]

/-- Two-node CRRA first-order condition: if `(c₁, c₂)` with `c₁, c₂ > 0` maximizes
`p₁ * u(x₁) + p₂ * u(x₂)` subject to `q₁ * x₁ + q₂ * x₂ = q₁ * c₁ + q₂ * c₂`,
then `p₁ * c₁^{-γ} / q₁ = p₂ * c₂^{-γ} / q₂`. -/
theorem crra_two_node_foc {γ p₁ p₂ q₁ q₂ c₁ c₂ : ℝ}
    (hγ : γ < 1) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hopt : ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ →
      q₁ * x₁ + q₂ * x₂ = q₁ * c₁ + q₂ * c₂ →
      p₁ * crraU γ x₁ + p₂ * crraU γ x₂ ≤ p₁ * crraU γ c₁ + p₂ * crraU γ c₂) :
    p₁ * c₁ ^ (-γ) / q₁ = p₂ * c₂ ^ (-γ) / q₂ := by
  let f : ℝ → ℝ := fun t => p₁ * crraU γ (c₁ + t / q₁) + p₂ * crraU γ (c₂ - t / q₂)
  have hmax : IsLocalMax f 0 := by
    let δ : ℝ := min (q₁ * c₁) (q₂ * c₂)
    have hδ : 0 < δ := lt_min (mul_pos hq₁ hc₁) (mul_pos hq₂ hc₂)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) (fun t ht => ?_)
    have habs : |t| < δ := by simpa [Real.dist_eq] using ht
    have ht1 : 0 ≤ c₁ + t / q₁ := by
      have : -t < q₁ * c₁ := lt_of_lt_of_le (by linarith [(abs_lt.mp habs).1]) (min_le_left _ _)
      have : -t / q₁ < c₁ := (div_lt_iff₀ hq₁).mpr (by linarith)
      linarith [neg_div q₁ t]
    have ht2 : 0 ≤ c₂ - t / q₂ := by
      have : t < q₂ * c₂ := lt_of_lt_of_le (abs_lt.mp habs).2 (min_le_right _ _)
      have : t / q₂ < c₂ := (div_lt_iff₀ hq₂).mpr (by linarith)
      linarith
    have hbud : q₁ * (c₁ + t / q₁) + q₂ * (c₂ - t / q₂) = q₁ * c₁ + q₂ * c₂ := by
      field_simp; ring
    simpa [f] using hopt (c₁ + t / q₁) (c₂ - t / q₂) ht1 ht2 hbud
  have hderiv : HasDerivAt f (p₁ * c₁ ^ (-γ) / q₁ - p₂ * c₂ ^ (-γ) / q₂) 0 := by
    have hlin1 : HasDerivAt (fun t : ℝ => c₁ + t / q₁) (1 / q₁) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).div_const q₁).const_add c₁
      simpa using h
    have hlin2 : HasDerivAt (fun t : ℝ => c₂ - t / q₂) (-1 / q₂) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).div_const q₂).const_sub c₂
      convert h using 1
      · funext t; simp [id]
      · ring
    have hd1 : HasDerivAt (fun t : ℝ => p₁ * crraU γ (c₁ + t / q₁))
        (p₁ * (c₁ ^ (-γ) * (1 / q₁))) 0 := by
      have hu1 : HasDerivAt (crraU γ) (c₁ ^ (-γ)) (c₁ + 0 / q₁) := by
        simpa using hasDerivAt_crraU hγ hc₁
      exact (hu1.comp (0 : ℝ) hlin1).const_mul p₁
    have hd2 : HasDerivAt (fun t : ℝ => p₂ * crraU γ (c₂ - t / q₂))
        (p₂ * (c₂ ^ (-γ) * (-1 / q₂))) 0 := by
      have hu2 : HasDerivAt (crraU γ) (c₂ ^ (-γ)) (c₂ - 0 / q₂) := by
        simpa using hasDerivAt_crraU hγ hc₂
      exact (hu2.comp (0 : ℝ) hlin2).const_mul p₂
    convert hd1.add hd2 using 1; ring
  have hzero : p₁ * c₁ ^ (-γ) / q₁ - p₂ * c₂ ^ (-γ) / q₂ = 0 :=
    hmax.hasDerivAt_eq_zero hderiv
  linarith

/-- Share-ratio recursion from the CRRA FOC for any two agents `i, j`:
if `c_i(s) = c_i * (β * p_i(s) / q)^m` and `c_j(s) = c_j * (β * p_j(s) / q)^m`, then
`log(c_i(s)/c_j(s)) = log(c_i/c_j) + m * log(p_i(s)/p_j(s))`. -/
theorem share_ratio_log_recursion {m : ℕ} {β q ci cj pi pj : ℝ}
    (hβ : 0 < β) (hq : 0 < q) (hci : 0 < ci) (hcj : 0 < cj)
    (hpi : 0 < pi) (hpj : 0 < pj) :
    let ci' := ci * (β * pi / q) ^ m
    let cj' := cj * (β * pj / q) ^ m
    Real.log (ci' / cj') = Real.log (ci / cj) + (m : ℝ) * Real.log (pi / pj) := by
  intro ci' cj'
  have hratio : ci' / cj' = (ci / cj) * (pi / pj) ^ m := by
    dsimp [ci', cj']
    have hq_ne : q ≠ 0 := hq.ne'
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hdiv : (β * pi / q) / (β * pj / q) = pi / pj := by field_simp
    calc ci * (β * pi / q) ^ m / (cj * (β * pj / q) ^ m)
        = (ci / cj) * ((β * pi / q) / (β * pj / q)) ^ m := by
            rw [div_pow]; ring
      _ = (ci / cj) * (pi / pj) ^ m := by rw [hdiv]
  rw [hratio, Real.log_mul (div_pos hci hcj).ne' (pow_pos (div_pos hpi hpj) m).ne',
      Real.log_pow]

/-- One-step Arrow–Debreu state price from market clearing:
if `∑ i, c_i * (β * p_i / q)^m = 1` with `q > 0`, `β > 0`, `m ≠ 0`, then
`q^m = β^m * ∑ i, c_i * p_i^m`. -/
theorem state_price_pow_eq {m : ℕ} {β q : ℝ} {c p : Fin 3 → ℝ}
    (hq : 0 < q)
    (hmkt : (∑ i : Fin 3, c i * (β * p i / q) ^ m) = 1) :
    q ^ m = β ^ m * (∑ i : Fin 3, c i * p i ^ m) := by
  have hqpow_ne : q ^ m ≠ 0 := (pow_pos hq m).ne'
  have hrew : (∑ i : Fin 3, c i * (β * p i / q) ^ m) =
      β ^ m / q ^ m * (∑ i : Fin 3, c i * p i ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [div_pow, mul_pow]
    ring
  rw [hrew] at hmkt
  have hmul := congrArg (fun x => x * q ^ m) hmkt
  field_simp [hqpow_ne] at hmul
  linarith

/-- One-step state price upper bound: `q ≤ β * 9/10` whenever `c_i ≥ 0`, `∑ c_i = 1`, `p_i ≤ 9/10`. -/
theorem state_price_le_nine_tenths {m : ℕ} (hm : m ≠ 0) {β q : ℝ} {c p : Fin 3 → ℝ}
    (hβ : 0 < β)
    (hc : ∀ i, 0 ≤ c i) (hcsum : (∑ i : Fin 3, c i) = 1)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_hi : ∀ i, p i ≤ 9 / 10)
    (hpow : q ^ m = β ^ m * (∑ i : Fin 3, c i * p i ^ m)) :
    q ≤ (9 / 10 : ℝ) * β := by
  have hsum_le : (∑ i : Fin 3, c i * p i ^ m) ≤ (9 / 10 : ℝ) ^ m := by
    calc (∑ i : Fin 3, c i * p i ^ m)
        ≤ ∑ i : Fin 3, c i * (9 / 10 : ℝ) ^ m :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp_nn i) (hp_hi i) m) (hc i))
      _ = (∑ i : Fin 3, c i) * (9 / 10 : ℝ) ^ m := (Finset.sum_mul _ _ _).symm
      _ = (9 / 10 : ℝ) ^ m := by rw [hcsum, one_mul]
  have hqpow_le : q ^ m ≤ ((9 / 10 : ℝ) * β) ^ m := by
    rw [hpow, mul_pow]
    calc β ^ m * (∑ i : Fin 3, c i * p i ^ m)
        ≤ β ^ m * (9 / 10 : ℝ) ^ m := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hβ.le m)
      _ = (9 / 10 : ℝ) ^ m * β ^ m := mul_comm _ _
  by_contra hlt
  push Not at hlt
  have : ((9 / 10 : ℝ) * β) ^ m < q ^ m :=
    pow_lt_pow_left₀ hlt (by linarith) hm
  linarith

/-- One-period bond price bound at `β = 1/10`: `q(u) + q(d) ≤ 18 / 100`. -/
theorem bond_price_le_eighteen_hundredths {qu qd : ℝ}
    (hu : qu ≤ (9 / 10 : ℝ) * (1 / 10)) (hd : qd ≤ (9 / 10 : ℝ) * (1 / 10)) :
    qu + qd ≤ 18 / 100 := by linarith

/-- Exact date-0 initial-share bounds (Lemma 2 of `PROOF.md`) at `β = 1/10`,
`w₁ = 10^{-6}`, `w₂ = w₃ = (1 - 10^{-6})/2`. -/
theorem initial_share_bounds {c0 c1 c2 tail0 tail1 tail2 tailQ abar : ℝ}
    (ha0 : 0 < abar) (ha1 : abar ≤ 8 / 100000)
    (hc0_pos : 0 < c0)
    (hc1_le : c1 ≤ 1)
    (ht0_nn : 0 ≤ tail0) (ht1_le : tail1 ≤ tailQ) (ht2_le : tail2 ≤ tailQ)
    (htQ_le : tailQ ≤ 9 / 41)
    (hbud0 : c0 + tail0 = (1 / 1000000 : ℝ) * (1 + tailQ))
    (hbud1 : c1 + tail1 = ((1 - 1 / 1000000) / 2 : ℝ) * (1 + tailQ))
    (hbud2 : c2 + tail2 = ((1 - 1 / 1000000) / 2 : ℝ) * (1 + tailQ)) :
    c0 < 5 / 4000000 ∧
    (1 / 4 : ℝ) < c1 ∧
    (1 / 4 : ℝ) < c2 ∧
    Real.log (c0 / c1) ≤ Real.log (1 / 10000) - 1 ∧
    (2 / 25 : ℝ) ≤ (1 / 100 : ℝ) * Real.log (c2 / (abar * c1)) := by
  have hc0_hi : c0 < 5 / 4000000 := by nlinarith
  have hc1_lo : (1 / 4 : ℝ) < c1 := by nlinarith
  have hc2_lo : (1 / 4 : ℝ) < c2 := by nlinarith
  refine ⟨hc0_hi, hc1_lo, hc2_lo, ?_, ?_⟩
  · -- x₀ = log(c0 / c1) ≤ log(10^{-4}) - 1
    have hc1_pos : 0 < c1 := by linarith
    have hratio : c0 / c1 < (1 / 10000 : ℝ) * Real.exp (-1) := by
      have he1 : Real.exp 1 ≤ 3 := by
        linarith [Real.exp_one_lt_d9]
      have he_neg : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) he1
      have h1 : c0 / c1 < (5 / 4000000 : ℝ) / (1 / 4) := by
        calc c0 / c1 < (5 / 4000000 : ℝ) / c1 := div_lt_div_of_pos_right hc0_hi hc1_pos
          _ ≤ (5 / 4000000 : ℝ) / (1 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc1_lo.le
      have h2 : (5 / 4000000 : ℝ) / (1 / 4) ≤ (1 / 10000 : ℝ) * (1 / 3) := by norm_num
      nlinarith
    calc Real.log (c0 / c1)
        ≤ Real.log ((1 / 10000 : ℝ) * Real.exp (-1)) :=
          Real.log_le_log (div_pos hc0_pos hc1_pos) hratio.le
      _ = Real.log (1 / 10000) + Real.log (Real.exp (-1)) :=
          Real.log_mul (by norm_num) (Real.exp_pos (-1)).ne'
      _ = Real.log (1 / 10000) - 1 := by rw [Real.log_exp]; ring
  · -- z₀ = (1/100) * log(c2 / (abar * c1)) ≥ 2/25 = 0.08
    have hratio : Real.exp 8 ≤ c2 / (abar * c1) := by
      have hexp8 : Real.exp 8 ≤ 3125 := by
        have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have : Real.exp 8 = (Real.exp 1) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 8).trans (by norm_num)
      have hmin : (3125 : ℝ) ≤ c2 / (abar * c1) := by
        have hden_pos : 0 < abar * c1 := mul_pos ha0 (by linarith)
        have hden_le : abar * c1 ≤ 8 / 100000 := by nlinarith
        calc (3125 : ℝ) = (1 / 4 : ℝ) / (8 / 100000) := by norm_num
          _ ≤ (1 / 4 : ℝ) / (abar * c1) :=
              div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
          _ ≤ c2 / (abar * c1) := div_le_div_of_nonneg_right hc2_lo.le hden_pos.le
      exact hexp8.trans hmin
    have hlog := Real.log_le_log (Real.exp_pos 8) hratio
    rw [Real.log_exp] at hlog
    linarith

end DindoMassariLowRRA
