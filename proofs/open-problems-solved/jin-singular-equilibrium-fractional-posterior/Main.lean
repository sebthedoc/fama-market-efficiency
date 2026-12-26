import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic

/-!
# Fractional Posteriors and Learning Coefficient Selection Across Classes

Formalization accompanying `PROOF.md` for David J. Jin,
*"Singular Equilibrium and Selection of Narratives"*, arXiv:2610.11615v1 (8 Oct 2026),
Supplemental Appendix S.7 ("Multiple KL-Minimizing Distributions"), p. S13 (PDF p. 57).

Conjecture:
> "We conjecture that the learning coefficient can select between classes if the agent
> updates her beliefs using fractional posteriors, but we do not pursue this here."

We construct an explicit one-dimensional misspecified two-class environment satisfying
Assumptions 1 and S.1 of Jin (2026):
- Outcome space: `Y = Fin 3 = {0, 1, 2}`, true law `P* = (1/3, 1/3, 1/3)`.
- Parameter space: `Θ = [-1, 1]`, uniform prior (density `1/2` cancels in the posterior).
- Subjective family: `Q_θ = (q0 θ, q1 θ, q2 θ)` built from `tMap θ = 1 - (1 - θ)^2 / 2`
  and `wMap θ = 1 - (tMap θ)^2`.
- Two KL-minimizing classes:
  - Class 1: `Θ₁* = {1}` with `Q₁ = (1/2, 1/4, 1/4)` and `K(θ) ≍ (1 - θ)^2` (`λ₁ = 1/2`).
  - Class 2: `Θ₂* = {-1}` with `Q₂ = (1/4, 1/2, 1/4)` and `K(θ) ≍ (1 + θ)` (`λ₂ = 1`).
- Between-class log-likelihood ratio: `log(Q₁(y) / Q₂(y)) = (±1 or 0) * log 2`,
  so `L_t = (log 2) * S_t` where `S_t = N_0(t) - N_1(t)` is a symmetric lazy random walk.

Main formal results (all about the fractional posterior `fracPost1`, `fracPost2` itself):
1. `q_sum_one`, `q_pos_lower`: valid probabilities with common support (`≥ 1/16`) on `[-1, 1]`.
2. `q_prod_eq`, `kl_eq_zero_iff`: exact KL minimizers are `{-1, 1}` with `Q₁ ≠ Q₂` and equal KL.
3. `kl_bounds_class1`, `kl_bounds_class2`: exact quadratic / linear bounds on `K` giving `λ₁ = 1/2 < 1 = λ₂`.
4. `f1_abs_le_kl`, `f2_abs_le_kl`: global renormalizability bound `|f_i(y, θ)| ≤ 264 * K(θ)`.
5. `fracPost_odds_bounds`: exact non-asymptotic bounds on `fracPost2 / fracPost1` in terms of
   `exp(-α * log 2 * S_t) * (α * t)^(-1/2)`.
6. `fracPost_refutes_fixed_alpha_oscillation`: when the random walk term dominates
   `(1/2) * log (α_t * t)` in both directions (the fixed-`α` and WBIC `α_t = 1/log t` regime),
   both classes reach posterior mass arbitrarily close to `1` (and `0`), so selection fails.
7. `fracPost_selects_when_decaying`: when `(1/2) * log (α_t * t) - α_t * log 2 * |S_t| → +∞`
   (the decaying regime, e.g. `α_t = t^(-γ)` with `γ ∈ [1/2, 1)`), `fracPost1 → 1` and `fracPost2 → 0`.
-/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JinFractional

/-! ### 1. The explicit two-class model -/

/-- Auxiliary map `t(θ) = 1 - (1 - θ)^2 / 2` taking `[-1, 1]` onto `[-1, 1]`,
with quadratic tangency at `θ = 1` and linear approach at `θ = -1`. -/
def tMap (θ : ℝ) : ℝ := 1 - (1 - θ) ^ 2 / 2

/-- Vanishing factor `w(θ) = 1 - t(θ)^2`, nonnegative on `[-1, 1]` and zero only at `±1`. -/
def wMap (θ : ℝ) : ℝ := 1 - (tMap θ) ^ 2

/-- Subjective probability assigned to outcome `y ∈ Fin 3` by parameter `θ ∈ ℝ`. -/
def qProb (θ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 3 / 8 + tMap θ / 8 + 3 / 32 * wMap θ
  | ⟨1, _⟩ => 3 / 8 - tMap θ / 8 + 3 / 32 * wMap θ
  | ⟨2, _⟩ => 1 / 4 - 3 / 16 * wMap θ

/-- KL-minimizing distribution of Class 1 (`Θ₁* = {1}`): `(1/2, 1/4, 1/4)`. -/
def Q1 : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1 / 4
  | ⟨2, _⟩ => 1 / 4

/-- KL-minimizing distribution of Class 2 (`Θ₂* = {-1}`): `(1/4, 1/2, 1/4)`. -/
def Q2 : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 1 / 4

/-- True distribution `P* = (1/3, 1/3, 1/3)`. -/
def pStar : Fin 3 → ℝ := fun _ => 1 / 3

/-- Recentered KL divergence `K(θ) = -(1/3) * log (32 * q0(θ) * q1(θ) * q2(θ))`. -/
def klDiv (θ : ℝ) : ℝ :=
  -(1 / 3) * Real.log (32 * qProb θ 0 * qProb θ 1 * qProb θ 2)

/-- Within-class log-likelihood ratio `f₁(y, θ) = log(Q₁(y) / Q_θ(y))`. -/
def f1 (y : Fin 3) (θ : ℝ) : ℝ := Real.log (Q1 y / qProb θ y)

/-- Within-class log-likelihood ratio `f₂(y, θ) = log(Q₂(y) / Q_θ(y))`. -/
def f2 (y : Fin 3) (θ : ℝ) : ℝ := Real.log (Q2 y / qProb θ y)

/-- Empirical count of outcome `y` in the first `t` observations. -/
def empCount {t : ℕ} (ys : Fin t → Fin 3) (y : Fin 3) : ℝ :=
  ((Finset.univ.filter (fun s => ys s = y)).card : ℝ)

/-- Symmetric lazy random walk `S_t = N_0(t) - N_1(t)` driving the between-class LLR. -/
def walkSum {t : ℕ} (ys : Fin t → Fin 3) : ℝ :=
  empCount ys 0 - empCount ys 1

/-- Empirical average of `f₁(y_s, θ)` over `s : Fin t`. -/
def empK1 {t : ℕ} (ys : Fin t → Fin 3) (θ : ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s : Fin t, f1 (ys s) θ

/-- Empirical average of `f₂(y_s, θ)` over `s : Fin t`. -/
def empK2 {t : ℕ} (ys : Fin t → Fin 3) (θ : ℝ) : ℝ :=
  (t : ℝ)⁻¹ * ∑ s : Fin t, f2 (ys s) θ

/-- Unnormalized fractional likelihood integral over a subinterval `[a, b]`. -/
def fracZ {t : ℕ} (α : ℝ) (ys : Fin t → Fin 3) (a b : ℝ) : ℝ :=
  ∫ θ in a..b, Real.exp (α * ∑ s : Fin t, Real.log (qProb θ (ys s)))

/-- Within-class fractional likelihood integral for Class 1 (`[0, 1]`). -/
def fracZ1Inner {t : ℕ} (α : ℝ) (ys : Fin t → Fin 3) : ℝ :=
  ∫ θ in (0 : ℝ)..1, Real.exp (-α * (t : ℝ) * empK1 ys θ)

/-- Within-class fractional likelihood integral for Class 2 (`[-1, 0]`). -/
def fracZ2Inner {t : ℕ} (α : ℝ) (ys : Fin t → Fin 3) : ℝ :=
  ∫ θ in (-1 : ℝ)..0, Real.exp (-α * (t : ℝ) * empK2 ys θ)

/-- Fractional posterior probability assigned to Class 1 region `[0, 1]`. -/
def fracPost1 {t : ℕ} (α : ℝ) (ys : Fin t → Fin 3) : ℝ :=
  fracZ α ys 0 1 / (fracZ α ys (-1) 0 + fracZ α ys 0 1)

/-- Fractional posterior probability assigned to Class 2 region `[-1, 0]`. -/
def fracPost2 {t : ℕ} (α : ℝ) (ys : Fin t → Fin 3) : ℝ :=
  fracZ α ys (-1) 0 / (fracZ α ys (-1) 0 + fracZ α ys 0 1)

/-! ### 2. Verification of model properties (Assumptions 1 and S.1) -/

lemma tMap_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    tMap θ ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold tMap
  constructor <;> nlinarith [hθ.1, hθ.2]

lemma wMap_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    wMap θ ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := tMap_mem_Icc hθ
  unfold wMap
  constructor <;> nlinarith [ht.1, ht.2]

lemma qProb_sum_one (θ : ℝ) : qProb θ 0 + qProb θ 1 + qProb θ 2 = 1 := by
  unfold qProb
  ring

lemma qProb_ge_one_sixteenth {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (y : Fin 3) :
    (1 / 16 : ℝ) ≤ qProb θ y := by
  have ht := tMap_mem_Icc hθ
  have hw := wMap_mem_Icc hθ
  fin_cases y <;> unfold qProb <;> linarith [ht.1, ht.2, hw.1, hw.2]

lemma qProb_pos {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (y : Fin 3) :
    0 < qProb θ y := by
  linarith [qProb_ge_one_sixteenth hθ y]

lemma Q1_pos (y : Fin 3) : 0 < Q1 y := by
  fin_cases y <;> unfold Q1 <;> norm_num

lemma Q2_pos (y : Fin 3) : 0 < Q2 y := by
  fin_cases y <;> unfold Q2 <;> norm_num

lemma Q1_ge_one_sixteenth (y : Fin 3) : (1 / 16 : ℝ) ≤ Q1 y := by
  fin_cases y <;> unfold Q1 <;> norm_num

lemma Q2_ge_one_sixteenth (y : Fin 3) : (1 / 16 : ℝ) ≤ Q2 y := by
  fin_cases y <;> unfold Q2 <;> norm_num

lemma Q1_ne_Q2 : Q1 ≠ Q2 := by
  intro h
  have h0 := congr_fun h 0
  unfold Q1 Q2 at h0
  norm_num at h0

lemma qProb_at_one : qProb 1 = Q1 := by
  funext y; fin_cases y <;> simp only [qProb, Q1, wMap, tMap] <;> norm_num

lemma qProb_at_neg_one : qProb (-1) = Q2 := by
  funext y; fin_cases y <;> simp only [qProb, Q2, wMap, tMap] <;> norm_num

/-- Exact polynomial factorization of `32 * q0(θ) * q1(θ) * q2(θ)`. -/
lemma thirty_two_q_prod (θ : ℝ) :
    32 * qProb θ 0 * qProb θ 1 * qProb θ 2 =
      1 - (1 / 8 : ℝ) * ((1 / 2) * wMap θ + (57 / 16) * (wMap θ) ^ 2 + (27 / 64) * (wMap θ) ^ 3) := by
  unfold qProb wMap
  ring

/-- Polynomial deficit `u(w) = 1 - 32 * q0 * q1 * q2`. -/
def uDeficit (θ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ((1 / 2) * wMap θ + (57 / 16) * (wMap θ) ^ 2 + (27 / 64) * (wMap θ) ^ 3)

lemma uDeficit_bounds {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 16 : ℝ) * wMap θ ≤ uDeficit θ ∧ uDeficit θ ≤ (3 / 4 : ℝ) * wMap θ := by
  have hw := wMap_mem_Icc hθ
  unfold uDeficit
  constructor <;> nlinarith [hw.1, hw.2, sq_nonneg (wMap θ)]

lemma uDeficit_lt_one {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : uDeficit θ < 1 := by
  have hw := wMap_mem_Icc hθ
  have hu := (uDeficit_bounds hθ).2
  linarith [hw.2]

/-- Elementary log inequalities: for `u ∈ [0, 3/4]`, `u ≤ -log(1 - u) ≤ 4 * u`. -/
lemma neg_log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu3 : u ≤ 3 / 4) :
    u ≤ -Real.log (1 - u) ∧ -Real.log (1 - u) ≤ 4 * u := by
  have h1u : 0 < 1 - u := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos h1u
    linarith
  · have hpos : 0 < (1 - u)⁻¹ := inv_pos.mpr h1u
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_inv] at h
    have hbound : (1 - u)⁻¹ - 1 ≤ 4 * u := by
      have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
      rw [this, div_le_iff₀ h1u]
      nlinarith
    linarith

/-- Global two-sided bound comparing `K(θ)` and `w(θ)` on `[-1, 1]`. -/
lemma klDiv_wMap_bounds {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 48 : ℝ) * wMap θ ≤ klDiv θ ∧ klDiv θ ≤ wMap θ := by
  have hw := wMap_mem_Icc hθ
  have hu := uDeficit_bounds hθ
  have hkl : klDiv θ = (1 / 3 : ℝ) * (-Real.log (1 - uDeficit θ)) := by
    unfold klDiv uDeficit
    have h := thirty_two_q_prod θ
    rw [h]
    ring
  rw [hkl]
  have hlog := neg_log_one_sub_bounds (u := uDeficit θ) (by linarith [hu.1, hw.1]) (by linarith [hu.2, hw.2])
  constructor <;> linarith [hu.1, hu.2, hlog.1, hlog.2]

/-- Exact KL-minimizing set: `K(θ) = 0 ↔ θ = -1 ∨ θ = 1` for `θ ∈ [-1, 1]`. -/
theorem klDiv_eq_zero_iff {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    klDiv θ = 0 ↔ θ = -1 ∨ θ = 1 := by
  constructor
  · intro h
    have hkl := (klDiv_wMap_bounds hθ).1
    have hw0 : wMap θ ≤ 0 := by linarith
    have hw_nonneg := (wMap_mem_Icc hθ).1
    have hw : wMap θ = 0 := le_antisymm hw0 hw_nonneg
    unfold wMap tMap at hw
    have hfac : (1 - θ) ^ 2 * (4 - (1 - θ) ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; nlinarith
    · left; nlinarith [hθ.1, hθ.2]
  · rintro (rfl | rfl)
    · have hw : wMap (-1) = 0 := by unfold wMap tMap; norm_num
      have hkl := klDiv_wMap_bounds hθ
      linarith [hkl.1, hkl.2]
    · have hw : wMap 1 = 0 := by unfold wMap tMap; norm_num
      have hkl := klDiv_wMap_bounds hθ
      linarith [hkl.1, hkl.2]

lemma wMap_eq_factored (θ : ℝ) :
    wMap θ = (1 / 4 : ℝ) * (1 - θ) ^ 2 * (1 + θ) * (3 - θ) := by
  unfold wMap tMap; ring

/-- Class 1 (`[0, 1]`): `K(θ) ≍ (1 - θ)^2`, giving local learning coefficient `λ₁ = 1/2`. -/
theorem klDiv_bounds_class1 {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 64 : ℝ) * (1 - θ) ^ 2 ≤ klDiv θ ∧ klDiv θ ≤ (1 - θ) ^ 2 := by
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have hkw := klDiv_wMap_bounds hmem
  have hw := wMap_eq_factored θ
  have hprod_lo : (3 : ℝ) ≤ (1 + θ) * (3 - θ) := by nlinarith [hθ.1, hθ.2]
  have hprod_hi : (1 + θ) * (3 - θ) ≤ 4 := by nlinarith [sq_nonneg (1 - θ)]
  have hw_lo : (3 / 4 : ℝ) * (1 - θ) ^ 2 ≤ wMap θ := by
    rw [hw]; nlinarith [sq_nonneg (1 - θ), hprod_lo]
  have hw_hi : wMap θ ≤ (1 - θ) ^ 2 := by
    rw [hw]; nlinarith [sq_nonneg (1 - θ), hprod_hi]
  constructor <;> linarith [hkw.1, hkw.2]

/-- Class 2 (`[-1, 0]`): `K(θ) ≍ (1 + θ)`, giving local learning coefficient `λ₂ = 1`. -/
theorem klDiv_bounds_class2 {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) :
    (1 / 64 : ℝ) * (1 + θ) ≤ klDiv θ ∧ klDiv θ ≤ 4 * (1 + θ) := by
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  have hkw := klDiv_wMap_bounds hmem
  have hw := wMap_eq_factored θ
  have h1m_lo : (1 : ℝ) ≤ (1 - θ) ^ 2 := by nlinarith [hθ.2]
  have h1m_hi : (1 - θ) ^ 2 ≤ 4 := by nlinarith [hθ.1, hθ.2]
  have hw_lo : (3 / 4 : ℝ) * (1 + θ) ≤ wMap θ := by
    rw [hw]
    have h1p : 0 ≤ 1 + θ := by linarith [hθ.1]
    have h3m : (3 : ℝ) ≤ 3 - θ := by linarith [hθ.2]
    nlinarith
  have hw_hi : wMap θ ≤ 4 * (1 + θ) := by
    rw [hw]
    have h1p : 0 ≤ 1 + θ := by linarith [hθ.1]
    have h3m : 3 - θ ≤ 4 := by linarith [hθ.1]
    nlinarith
  constructor <;> linarith [hkw.1, hkw.2]

/-! ### 3. Global renormalizability bounds on `f₁`, `f₂` -/

lemma abs_log_div_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |Real.log (a / b)| ≤ |a - b| / c := by
  have ha0 : 0 < a := lt_of_lt_of_le hc ha
  have hb0 : 0 < b := lt_of_lt_of_le hc hb
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [show b / a = (a / b)⁻¹ by field_simp, Real.log_inv] at h
    have hdiff : (a / b)⁻¹ - 1 ≤ |a - b| / c := by
      have : (a / b)⁻¹ - 1 = (b - a) / a := by field_simp
      rw [this]
      have h1 : b - a ≤ |a - b| := by
        rw [show b - a = -(a - b) by ring]; exact neg_le_abs (a - b)
      exact (div_le_div_of_nonneg_right h1 ha0.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hc ha)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have hdiff : a / b - 1 ≤ |a - b| / c := by
      have : a / b - 1 = (a - b) / b := by field_simp
      rw [this]
      exact (div_le_div_of_nonneg_right (le_abs_self (a - b)) hb0.le).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hc hb)
    linarith

lemma abs_f1_le_kl {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 3) :
    |f1 y θ| ≤ 264 * klDiv θ := by
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have hkw := (klDiv_wMap_bounds hmem).1
  have hq := qProb_ge_one_sixteenth hmem y
  have hQ := Q1_ge_one_sixteenth y
  have hlog : |f1 y θ| ≤ |Q1 y - qProb θ y| / (1 / 16) := abs_log_div_le (by norm_num) hQ hq
  have h1mt : 1 - tMap θ ≤ (2 / 3 : ℝ) * wMap θ := by
    have hfac : wMap θ = (1 - tMap θ) * (1 + tMap θ) := by unfold wMap; ring
    have h1m_nn : 0 ≤ 1 - tMap θ := by linarith [(tMap_mem_Icc hmem).2]
    have ht_lo : (1 / 2 : ℝ) ≤ tMap θ := by unfold tMap; nlinarith [hθ.1, hθ.2]
    nlinarith
  have hw0 := (wMap_mem_Icc hmem).1
  have hdiff : |Q1 y - qProb θ y| ≤ (3 / 16 : ℝ) * wMap θ := by
    fin_cases y <;> unfold Q1 qProb <;> rw [abs_le] <;> constructor <;>
      nlinarith [h1mt, hw0, (tMap_mem_Icc hmem).2]
  linarith

lemma abs_f2_le_kl {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) (y : Fin 3) :
    |f2 y θ| ≤ 264 * klDiv θ := by
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  have hkw := (klDiv_wMap_bounds hmem).1
  have hq := qProb_ge_one_sixteenth hmem y
  have hQ := Q2_ge_one_sixteenth y
  have hlog : |f2 y θ| ≤ |Q2 y - qProb θ y| / (1 / 16) := abs_log_div_le (by norm_num) hQ hq
  have h1pt : 1 + tMap θ ≤ 2 * wMap θ := by
    have hfac : wMap θ = (1 - tMap θ) * (1 + tMap θ) := by unfold wMap; ring
    have h1p_nn : 0 ≤ 1 + tMap θ := by linarith [(tMap_mem_Icc hmem).1]
    have ht_hi : tMap θ ≤ (1 / 2 : ℝ) := by unfold tMap; nlinarith [hθ.1, hθ.2]
    nlinarith
  have hw0 := (wMap_mem_Icc hmem).1
  have hdiff : |Q2 y - qProb θ y| ≤ (11 / 32 : ℝ) * wMap θ := by
    fin_cases y <;> unfold Q2 qProb <;> rw [abs_le] <;> constructor <;>
      nlinarith [h1pt, hw0, (tMap_mem_Icc hmem).1]
  linarith

/-- Sum of `f_i(y, θ)` over `y : Fin 3` equals `3 * K(θ)`. -/
lemma sum_f1_eq_three_kl {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ y : Fin 3, f1 y θ = 3 * klDiv θ := by
  rw [Fin.sum_univ_three]
  unfold f1 klDiv Q1
  have h0 := qProb_pos hθ 0
  have h1 := qProb_pos hθ 1
  have h2 := qProb_pos hθ 2
  rw [Real.log_div (by norm_num) h0.ne',
      Real.log_div (by norm_num) h1.ne',
      Real.log_div (by norm_num) h2.ne']
  have hprod : Real.log (32 * qProb θ 0 * qProb θ 1 * qProb θ 2) =
      Real.log 32 + Real.log (qProb θ 0) + Real.log (qProb θ 1) + Real.log (qProb θ 2) := by
    rw [Real.log_mul (by positivity) h2.ne',
        Real.log_mul (by positivity) h1.ne',
        Real.log_mul (by norm_num) h0.ne']
  have h32 : Real.log (32 : ℝ) = -(Real.log (1/2) + Real.log (1/4) + Real.log (1/4)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    rw [show (1 / 32 : ℝ) = 32⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hprod, h32]
  ring

lemma sum_f2_eq_three_kl {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ y : Fin 3, f2 y θ = 3 * klDiv θ := by
  rw [Fin.sum_univ_three]
  unfold f2 klDiv Q2
  have h0 := qProb_pos hθ 0
  have h1 := qProb_pos hθ 1
  have h2 := qProb_pos hθ 2
  rw [Real.log_div (by norm_num) h0.ne',
      Real.log_div (by norm_num) h1.ne',
      Real.log_div (by norm_num) h2.ne']
  have hprod : Real.log (32 * qProb θ 0 * qProb θ 1 * qProb θ 2) =
      Real.log 32 + Real.log (qProb θ 0) + Real.log (qProb θ 1) + Real.log (qProb θ 2) := by
    rw [Real.log_mul (by positivity) h2.ne',
        Real.log_mul (by positivity) h1.ne',
        Real.log_mul (by norm_num) h0.ne']
  have h32 : Real.log (32 : ℝ) = -(Real.log (1/4) + Real.log (1/2) + Real.log (1/4)) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    rw [show (1 / 32 : ℝ) = 32⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hprod, h32]
  ring

/-- Rewriting a sum over observations as a sum over outcomes weighted by `empCount`. -/
lemma sum_obs_eq_empCount {t : ℕ} (ys : Fin t → Fin 3) (g : Fin 3 → ℝ) :
    ∑ s : Fin t, g (ys s) = ∑ y : Fin 3, empCount ys y * g y := by
  unfold empCount
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := ys) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ s ∈ Finset.univ.filter (fun s => ys s = y), g (ys s)
      = ∑ _s ∈ Finset.univ.filter (fun s => ys s = y), g y := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [(Finset.mem_filter.mp hs).2]
    _ = ((Finset.univ.filter (fun s => ys s = y)).card : ℝ) * g y := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- Uniform empirical frequency condition: each outcome occurs within `1/1584` of `1/3`. -/
def EmpBalanced {t : ℕ} (ys : Fin t → Fin 3) : Prop :=
  ∀ y : Fin 3, |empCount ys y / (t : ℝ) - 1 / 3| ≤ (1 / 1584 : ℝ)

lemma empK1_bounds {t : ℕ} (ht : 0 < t) {ys : Fin t → Fin 3} (hb : EmpBalanced ys)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * klDiv θ ≤ empK1 ys θ ∧ empK1 ys θ ≤ (3 / 2 : ℝ) * klDiv θ := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have hsum : empK1 ys θ - klDiv θ =
      ∑ y : Fin 3, (empCount ys y / (t : ℝ) - 1 / 3) * f1 y θ := by
    unfold empK1
    rw [show ∑ s : Fin t, f1 (ys s) θ = ∑ y : Fin 3, empCount ys y * f1 y θ from
      sum_obs_eq_empCount ys (fun y => f1 y θ)]
    have hkl : klDiv θ = ∑ y : Fin 3, (1 / 3 : ℝ) * f1 y θ := by
      rw [← Finset.mul_sum, sum_f1_eq_three_kl hmem]; ring
    rw [hkl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have habs : |empK1 ys θ - klDiv θ| ≤ (1 / 2 : ℝ) * klDiv θ := by
    rw [hsum]
    calc |∑ y : Fin 3, (empCount ys y / (t : ℝ) - 1 / 3) * f1 y θ|
        ≤ ∑ y : Fin 3, |(empCount ys y / (t : ℝ) - 1 / 3) * f1 y θ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin 3, |empCount ys y / (t : ℝ) - 1 / 3| * |f1 y θ| := by
            refine Finset.sum_congr rfl fun y _ => abs_mul _ _
      _ ≤ ∑ _y : Fin 3, (1 / 1584 : ℝ) * (264 * klDiv θ) := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul (hb y) (abs_f1_le_kl hθ y) (abs_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) * klDiv θ := by rw [Fin.sum_univ_three]; ring
  rw [abs_le] at habs
  constructor <;> linarith

lemma empK2_bounds {t : ℕ} (_ht : 0 < t) {ys : Fin t → Fin 3} (hb : EmpBalanced ys)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 0) :
    (1 / 2 : ℝ) * klDiv θ ≤ empK2 ys θ ∧ empK2 ys θ ≤ (3 / 2 : ℝ) * klDiv θ := by
  have hmem : θ ∈ Set.Icc (-1 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  have hsum : empK2 ys θ - klDiv θ =
      ∑ y : Fin 3, (empCount ys y / (t : ℝ) - 1 / 3) * f2 y θ := by
    unfold empK2
    rw [show ∑ s : Fin t, f2 (ys s) θ = ∑ y : Fin 3, empCount ys y * f2 y θ from
      sum_obs_eq_empCount ys (fun y => f2 y θ)]
    have hkl : klDiv θ = ∑ y : Fin 3, (1 / 3 : ℝ) * f2 y θ := by
      rw [← Finset.mul_sum, sum_f2_eq_three_kl hmem]; ring
    rw [hkl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  have habs : |empK2 ys θ - klDiv θ| ≤ (1 / 2 : ℝ) * klDiv θ := by
    rw [hsum]
    calc |∑ y : Fin 3, (empCount ys y / (t : ℝ) - 1 / 3) * f2 y θ|
        ≤ ∑ y : Fin 3, |(empCount ys y / (t : ℝ) - 1 / 3) * f2 y θ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin 3, |empCount ys y / (t : ℝ) - 1 / 3| * |f2 y θ| := by
            refine Finset.sum_congr rfl fun y _ => abs_mul _ _
      _ ≤ ∑ _y : Fin 3, (1 / 1584 : ℝ) * (264 * klDiv θ) := by
            refine Finset.sum_le_sum fun y _ =>
              mul_le_mul (hb y) (abs_f2_le_kl hθ y) (abs_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) * klDiv θ := by rw [Fin.sum_univ_three]; ring
  rw [abs_le] at habs
  constructor <;> linarith

/-! ### 4. Exact factorization of the fractional posterior (analogue of eq. (S3)) -/

lemma fracZ_factor1 {t : ℕ} (ht : 0 < t) (α : ℝ) (ys : Fin t → Fin 3) :
    fracZ α ys 0 1 =
      Real.exp (α * ∑ s : Fin t, Real.log (Q1 (ys s))) * fracZ1Inner α ys := by
  unfold fracZ fracZ1Inner
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hθ' : θ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    exact ⟨by linarith [hθ.1], hθ.2⟩
  rw [← Real.exp_add]
  congr 1
  unfold empK1 f1
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hlog_sum : ∑ s : Fin t, Real.log (Q1 (ys s) / qProb θ (ys s)) =
      ∑ s : Fin t, Real.log (Q1 (ys s)) - ∑ s : Fin t, Real.log (qProb θ (ys s)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ =>
      Real.log_div (Q1_pos (ys s)).ne' (qProb_pos hθ' (ys s)).ne'
  rw [hlog_sum]
  field_simp [htR]
  ring

lemma fracZ_factor2 {t : ℕ} (ht : 0 < t) (α : ℝ) (ys : Fin t → Fin 3) :
    fracZ α ys (-1) 0 =
      Real.exp (α * ∑ s : Fin t, Real.log (Q2 (ys s))) * fracZ2Inner α ys := by
  unfold fracZ fracZ2Inner
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hθ' : θ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hθ
    exact ⟨hθ.1, by linarith [hθ.2]⟩
  rw [← Real.exp_add]
  congr 1
  unfold empK2 f2
  have htR : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hlog_sum : ∑ s : Fin t, Real.log (Q2 (ys s) / qProb θ (ys s)) =
      ∑ s : Fin t, Real.log (Q2 (ys s)) - ∑ s : Fin t, Real.log (qProb θ (ys s)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ =>
      Real.log_div (Q2_pos (ys s)).ne' (qProb_pos hθ' (ys s)).ne'
  rw [hlog_sum]
  field_simp [htR]
  ring

/-- The between-class log-likelihood ratio is `(log 2) * S_t`, where `S_t = N_0 - N_1`. -/
lemma llr_eq_log_two_walk {t : ℕ} (ys : Fin t → Fin 3) :
    ∑ s : Fin t, Real.log (Q1 (ys s)) - ∑ s : Fin t, Real.log (Q2 (ys s)) =
      Real.log 2 * walkSum ys := by
  rw [sum_obs_eq_empCount ys (fun y => Real.log (Q1 y)),
      sum_obs_eq_empCount ys (fun y => Real.log (Q2 y)),
      ← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_three]
  unfold Q1 Q2 walkSum
  have h1 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have h2 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    push_cast; ring
  rw [h1, h2]
  ring

/-! ### 5. Elementary 1D integral bounds for Class 1 (`s^(-1/2)`) and Class 2 (`s^(-1)`) -/

lemma continuousOn_qProb (y : Fin 3) : Continuous (fun θ => qProb θ y) := by
  have ht : Continuous tMap := by unfold tMap; fun_prop
  have hw : Continuous wMap := by unfold wMap; exact continuous_const.sub (ht.pow 2)
  fin_cases y
  · change Continuous (fun θ => 3 / 8 + tMap θ / 8 + 3 / 32 * wMap θ); fun_prop
  · change Continuous (fun θ => 3 / 8 - tMap θ / 8 + 3 / 32 * wMap θ); fun_prop
  · change Continuous (fun θ => 1 / 4 - 3 / 16 * wMap θ); fun_prop

private lemma continuousOn_sum_aux {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {A : Set ℝ}
    (h : ∀ i ∈ s, ContinuousOn (f i) A) : ContinuousOn (fun θ => ∑ i ∈ s, f i θ) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun θ => ∑ i ∈ insert a s, f i θ) = fun θ => f a θ + ∑ i ∈ s, f i θ := by
      ext θ; exact Finset.sum_insert ha
    rw [heq]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma continuousOn_empK1 {t : ℕ} (ys : Fin t → Fin 3) :
    ContinuousOn (empK1 ys) (Set.Icc 0 1) := by
  unfold empK1 f1
  refine continuousOn_const.mul ?_
  refine continuousOn_sum_aux (s := Finset.univ) (f := fun s θ => Real.log (Q1 (ys s) / qProb θ (ys s))) fun s _ => ?_
  refine ContinuousOn.log ?_ ?_
  · exact continuousOn_const.div (continuousOn_qProb (ys s)).continuousOn
      (fun θ hθ => (qProb_pos ⟨by linarith [hθ.1], hθ.2⟩ (ys s)).ne')
  · intro θ hθ
    exact (div_pos (Q1_pos (ys s)) (qProb_pos ⟨by linarith [hθ.1], hθ.2⟩ (ys s))).ne'

lemma continuousOn_empK2 {t : ℕ} (ys : Fin t → Fin 3) :
    ContinuousOn (empK2 ys) (Set.Icc (-1) 0) := by
  unfold empK2 f2
  refine continuousOn_const.mul ?_
  refine continuousOn_sum_aux (s := Finset.univ) (f := fun s θ => Real.log (Q2 (ys s) / qProb θ (ys s))) fun s _ => ?_
  refine ContinuousOn.log ?_ ?_
  · exact continuousOn_const.div (continuousOn_qProb (ys s)).continuousOn
      (fun θ hθ => (qProb_pos ⟨hθ.1, by linarith [hθ.2]⟩ (ys s)).ne')
  · intro θ hθ
    exact (div_pos (Q2_pos (ys s)) (qProb_pos ⟨hθ.1, by linarith [hθ.2]⟩ (ys s))).ne'

/-- Lower bound for `∫_0^1 exp(-c * s * x^2) dx ≥ exp(-c) * s^(-1/2)` when `s ≥ 1, c ≥ 0`. -/
lemma int_exp_neg_sq_lower {s c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c) :
    Real.exp (-c) * (Real.sqrt s)⁻¹ ≤ ∫ x in (0 : ℝ)..1, Real.exp (-c * s * x ^ 2) := by
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hδ0 : 0 ≤ (Real.sqrt s)⁻¹ := by positivity
  have hδ1 : (Real.sqrt s)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr hs
  have hcont : Continuous (fun x : ℝ => Real.exp (-c * s * x ^ 2)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.sqrt s)⁻¹)
    (hcont.intervalIntegrable (μ := volume) (Real.sqrt s)⁻¹ 1)).symm
  rw [hsplit]
  have hnonneg : 0 ≤ ∫ x in (Real.sqrt s)⁻¹..1, Real.exp (-c * s * x ^ 2) :=
    intervalIntegral.integral_nonneg hδ1 (fun _ _ => (Real.exp_pos _).le)
  have hlow : Real.exp (-c) * (Real.sqrt s)⁻¹ ≤
      ∫ x in (0 : ℝ)..(Real.sqrt s)⁻¹, Real.exp (-c * s * x ^ 2) := by
    calc Real.exp (-c) * (Real.sqrt s)⁻¹
        = ∫ _x in (0 : ℝ)..(Real.sqrt s)⁻¹, Real.exp (-c) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      _ ≤ ∫ x in (0 : ℝ)..(Real.sqrt s)⁻¹, Real.exp (-c * s * x ^ 2) := by
          refine intervalIntegral.integral_mono_on hδ0
            (continuous_const.intervalIntegrable _ _)
            (hcont.intervalIntegrable _ _) fun x hx => ?_
          apply Real.exp_le_exp.mpr
          have hxsq : x ^ 2 ≤ ((Real.sqrt s)⁻¹) ^ 2 := by nlinarith [hx.1, hx.2]
          have hinvsq : ((Real.sqrt s)⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs0.le]
          rw [hinvsq] at hxsq
          have hsx : s * x ^ 2 ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hxsq hs0.le
            rwa [mul_inv_cancel₀ hs0.ne'] at this
          nlinarith
  linarith

/-- Upper bound for `∫_0^1 exp(-c * s * x^2) dx ≤ (1 + 1/c) * s^(-1/2)` when `s ≥ 1, c > 0`. -/
lemma int_exp_neg_sq_upper {s c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, Real.exp (-c * s * x ^ 2) ≤ (1 + c⁻¹) * (Real.sqrt s)⁻¹ := by
  have hs0 : 0 < s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hδ0 : 0 < (Real.sqrt s)⁻¹ := inv_pos.mpr hsq
  have hδ1 : (Real.sqrt s)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; exact Real.one_le_sqrt.mpr hs
  have hcont : Continuous (fun x : ℝ => Real.exp (-c * s * x ^ 2)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.sqrt s)⁻¹)
    (hcont.intervalIntegrable (μ := volume) (Real.sqrt s)⁻¹ 1)).symm
  rw [hsplit]
  have hpart1 : ∫ x in (0 : ℝ)..(Real.sqrt s)⁻¹, Real.exp (-c * s * x ^ 2) ≤ (Real.sqrt s)⁻¹ := by
    calc ∫ x in (0 : ℝ)..(Real.sqrt s)⁻¹, Real.exp (-c * s * x ^ 2)
        ≤ ∫ _x in (0 : ℝ)..(Real.sqrt s)⁻¹, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hδ0.le
            (hcont.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun x _ => ?_
          exact Real.exp_le_one_iff.mpr (by
            have hcs : 0 ≤ c * s := by positivity
            nlinarith [sq_nonneg x])
      _ = (Real.sqrt s)⁻¹ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hpart2 : ∫ x in (Real.sqrt s)⁻¹..1, Real.exp (-c * s * x ^ 2) ≤ c⁻¹ * (Real.sqrt s)⁻¹ := by
    have hinv_cont : ContinuousOn (fun x : ℝ => (c * s)⁻¹ * x ^ (-2 : ℤ))
        (Set.Icc (Real.sqrt s)⁻¹ 1) := by
      refine continuousOn_const.mul ?_
      exact continuousOn_id.zpow₀ (-2) (fun (x : ℝ) (hx : x ∈ Set.Icc (Real.sqrt s)⁻¹ 1) =>
        Or.inl (lt_of_lt_of_le hδ0 hx.1).ne')
    have hstep : ∫ x in (Real.sqrt s)⁻¹..1, Real.exp (-c * s * x ^ 2) ≤
        ∫ x in (Real.sqrt s)⁻¹..1, (c * s)⁻¹ * x ^ (-2 : ℤ) := by
      refine intervalIntegral.integral_mono_on hδ1
        (hcont.intervalIntegrable _ _)
        (hinv_cont.intervalIntegrable_of_Icc hδ1) fun x hx => ?_
      have hx0 : 0 < x := lt_of_lt_of_le hδ0 hx.1
      have hpos : 0 < c * s * x ^ 2 := by positivity
      have hexp : Real.exp (-(c * s * x ^ 2)) ≤ (c * s * x ^ 2)⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (c * s * x ^ 2)])
      have hrew : (c * s * x ^ 2)⁻¹ = (c * s)⁻¹ * x ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two, ← sq, mul_inv]
      rw [show -c * s * x ^ 2 = -(c * s * x ^ 2) by ring, ← hrew]
      exact hexp
    have hcalc : ∫ x in (Real.sqrt s)⁻¹..1, (c * s)⁻¹ * x ^ (-2 : ℤ) =
        (c * s)⁻¹ * (Real.sqrt s - 1) := by
      rw [intervalIntegral.integral_const_mul]
      rw [integral_zpow (Or.inr ⟨by norm_num, by
        intro h
        rw [Set.uIcc_of_le hδ1] at h
        linarith [h.1]⟩)]
      norm_num
      have hne : Real.sqrt s ≠ 0 := hsq.ne'
      field_simp [hne]
      left; ring
    rw [hcalc] at hstep
    have hbound : (c * s)⁻¹ * (Real.sqrt s - 1) ≤ c⁻¹ * (Real.sqrt s)⁻¹ := by
      have : (c * s)⁻¹ * Real.sqrt s = c⁻¹ * (Real.sqrt s)⁻¹ := by
        have hsq' : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
        field_simp [hc.ne', hs0.ne', hsq.ne']
        linarith
      nlinarith [show 0 ≤ (c * s)⁻¹ by positivity]
    linarith
  linarith

/-- Lower bound for `∫_0^1 exp(-c * s * x) dx ≥ exp(-c) * s^(-1)` when `s ≥ 1, c ≥ 0`. -/
lemma int_exp_neg_lin_lower {s c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c) :
    Real.exp (-c) * s⁻¹ ≤ ∫ x in (0 : ℝ)..1, Real.exp (-c * s * x) := by
  have hs0 : 0 < s := by linarith
  have hδ0 : 0 ≤ s⁻¹ := by positivity
  have hδ1 : s⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; exact Or.inr hs
  have hcont : Continuous (fun x : ℝ => Real.exp (-c * s * x)) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 s⁻¹)
    (hcont.intervalIntegrable (μ := volume) s⁻¹ 1)).symm
  rw [hsplit]
  have hnonneg : 0 ≤ ∫ x in s⁻¹..1, Real.exp (-c * s * x) :=
    intervalIntegral.integral_nonneg hδ1 (fun _ _ => (Real.exp_pos _).le)
  have hlow : Real.exp (-c) * s⁻¹ ≤ ∫ x in (0 : ℝ)..s⁻¹, Real.exp (-c * s * x) := by
    calc Real.exp (-c) * s⁻¹
        = ∫ _x in (0 : ℝ)..s⁻¹, Real.exp (-c) := by simp [mul_comm]
      _ ≤ ∫ x in (0 : ℝ)..s⁻¹, Real.exp (-c * s * x) := by
          refine intervalIntegral.integral_mono_on hδ0
            (continuous_const.intervalIntegrable _ _)
            (hcont.intervalIntegrable _ _) fun x hx => ?_
          apply Real.exp_le_exp.mpr
          have hsx : s * x ≤ 1 := by
            have := mul_le_mul_of_nonneg_left hx.2 hs0.le
            rwa [mul_inv_cancel₀ hs0.ne'] at this
          nlinarith
  linarith

/-- Upper bound for `∫_0^1 exp(-c * s * x) dx ≤ (1/c) * s^(-1)` when `s > 0, c > 0`. -/
lemma int_exp_neg_lin_upper {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∫ x in (0 : ℝ)..1, Real.exp (-c * s * x) ≤ c⁻¹ * s⁻¹ := by
  have hcs : c * s ≠ 0 := (mul_pos hc hs).ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -(c * s)⁻¹ * Real.exp (-c * s * u)) (Real.exp (-c * s * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => -c * s * u) (-c * s) x := by
      simpa using (hasDerivAt_id x).const_mul (-c * s)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-c * s * u)) (Real.exp (-c * s * x) * (-c * s)) x :=
      h1.exp
    convert h2.const_mul (-(c * s)⁻¹) using 1
    field_simp [hcs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have : -(c * s)⁻¹ * Real.exp (-c * s) - -(c * s)⁻¹ =
      (c * s)⁻¹ * (1 - Real.exp (-c * s)) := by ring
  rw [this, show c⁻¹ * s⁻¹ = (c * s)⁻¹ by rw [mul_inv]]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-c * s)])

/-- Uniform within-class bounds for Class 1: `e^(-3/2) s^(-1/2) ≤ Z₁ ≤ 129 s^(-1/2)`. -/
theorem fracZ1Inner_bounds {t : ℕ} (ht : 0 < t) {α : ℝ} (_hα : 0 < α) (hs : 1 ≤ α * (t : ℝ))
    {ys : Fin t → Fin 3} (hb : EmpBalanced ys) :
    Real.exp (-(3 / 2 : ℝ)) * (Real.sqrt (α * (t : ℝ)))⁻¹ ≤ fracZ1Inner α ys ∧
      fracZ1Inner α ys ≤ 129 * (Real.sqrt (α * (t : ℝ)))⁻¹ := by
  have hs0 : 0 < α * (t : ℝ) := by linarith
  have hcontZ : ContinuousOn (fun θ => Real.exp (-α * (t : ℝ) * empK1 ys θ)) (Set.Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_empK1 ys))
  constructor
  · have hstep : ∫ θ in (0 : ℝ)..1, Real.exp (-(3 / 2 : ℝ) * (α * (t : ℝ)) * (1 - θ) ^ 2) ≤
        fracZ1Inner α ys := by
      unfold fracZ1Inner
      refine intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (hcontZ.intervalIntegrable_of_Icc (by norm_num)) fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hk := (klDiv_bounds_class1 hθ).2
      have he := (empK1_bounds ht hb hθ).2
      nlinarith
    have hsub : ∫ θ in (0 : ℝ)..1, Real.exp (-(3 / 2 : ℝ) * (α * (t : ℝ)) * (1 - θ) ^ 2) =
        ∫ x in (0 : ℝ)..1, Real.exp (-(3 / 2 : ℝ) * (α * (t : ℝ)) * x ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => Real.exp (-(3 / 2 : ℝ) * (α * (t : ℝ)) * x ^ 2)) 1 (a := 0) (b := 1)
      simpa using h
    rw [hsub] at hstep
    exact (int_exp_neg_sq_lower hs (by norm_num)).trans hstep
  · have hstep : fracZ1Inner α ys ≤
        ∫ θ in (0 : ℝ)..1, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * (1 - θ) ^ 2) := by
      unfold fracZ1Inner
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcontZ.intervalIntegrable_of_Icc (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hk := (klDiv_bounds_class1 hθ).1
      have he := (empK1_bounds ht hb hθ).1
      nlinarith
    have hsub : ∫ θ in (0 : ℝ)..1, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * (1 - θ) ^ 2) =
        ∫ x in (0 : ℝ)..1, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * x ^ 2) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun x : ℝ => Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * x ^ 2)) 1 (a := 0) (b := 1)
      simpa using h
    rw [hsub] at hstep
    have hup := int_exp_neg_sq_upper hs (c := (1 / 128 : ℝ)) (by norm_num)
    rw [show (1 : ℝ) + (1 / 128 : ℝ)⁻¹ = 129 by norm_num] at hup
    exact hstep.trans hup

/-- Uniform within-class bounds for Class 2: `e^(-6) s^(-1) ≤ Z₂ ≤ 128 s^(-1)`. -/
theorem fracZ2Inner_bounds {t : ℕ} (ht : 0 < t) {α : ℝ} (_hα : 0 < α) (hs : 1 ≤ α * (t : ℝ))
    {ys : Fin t → Fin 3} (hb : EmpBalanced ys) :
    Real.exp (-(6 : ℝ)) * (α * (t : ℝ))⁻¹ ≤ fracZ2Inner α ys ∧
      fracZ2Inner α ys ≤ 128 * (α * (t : ℝ))⁻¹ := by
  have hs0 : 0 < α * (t : ℝ) := by linarith
  have hcontZ : ContinuousOn (fun θ => Real.exp (-α * (t : ℝ) * empK2 ys θ)) (Set.Icc (-1) 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_empK2 ys))
  constructor
  · have hstep : ∫ θ in (-1 : ℝ)..0, Real.exp (-(6 : ℝ) * (α * (t : ℝ)) * (θ + 1)) ≤
        fracZ2Inner α ys := by
      unfold fracZ2Inner
      refine intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)
        (hcontZ.intervalIntegrable_of_Icc (by norm_num)) fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hk := (klDiv_bounds_class2 hθ).2
      have he := (empK2_bounds ht hb hθ).2
      nlinarith
    have hsub : ∫ θ in (-1 : ℝ)..0, Real.exp (-(6 : ℝ) * (α * (t : ℝ)) * (θ + 1)) =
        ∫ x in (0 : ℝ)..1, Real.exp (-(6 : ℝ) * (α * (t : ℝ)) * x) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun x : ℝ => Real.exp (-(6 : ℝ) * (α * (t : ℝ)) * x)) 1 (a := -1) (b := 0)
      simpa using h
    rw [hsub] at hstep
    exact (int_exp_neg_lin_lower hs (by norm_num)).trans hstep
  · have hstep : fracZ2Inner α ys ≤
        ∫ θ in (-1 : ℝ)..0, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * (θ + 1)) := by
      unfold fracZ2Inner
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcontZ.intervalIntegrable_of_Icc (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0) fun θ hθ => ?_
      apply Real.exp_le_exp.mpr
      have hk := (klDiv_bounds_class2 hθ).1
      have he := (empK2_bounds ht hb hθ).1
      nlinarith
    have hsub : ∫ θ in (-1 : ℝ)..0, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * (θ + 1)) =
        ∫ x in (0 : ℝ)..1, Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * x) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun x : ℝ => Real.exp (-(1 / 128 : ℝ) * (α * (t : ℝ)) * x)) 1 (a := -1) (b := 0)
      simpa using h
    rw [hsub] at hstep
    have hup := int_exp_neg_lin_upper hs0 (c := (1 / 128 : ℝ)) (by norm_num)
    rw [show (1 / 128 : ℝ)⁻¹ = 128 by norm_num] at hup
    exact hstep.trans hup

/-! ### 6. Main theorems about the fractional posterior itself -/

lemma fracZ_pos_1 {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : 0 < α) (hs : 1 ≤ α * (t : ℝ))
    {ys : Fin t → Fin 3} (hb : EmpBalanced ys) : 0 < fracZ α ys 0 1 := by
  rw [fracZ_factor1 ht]
  have h1 := (fracZ1Inner_bounds ht hα hs hb).1
  have hsq : 0 < (Real.sqrt (α * (t : ℝ)))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) h1)

lemma fracZ_pos_2 {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : 0 < α) (hs : 1 ≤ α * (t : ℝ))
    {ys : Fin t → Fin 3} (hb : EmpBalanced ys) : 0 < fracZ α ys (-1) 0 := by
  rw [fracZ_factor2 ht]
  have h2 := (fracZ2Inner_bounds ht hα hs hb).1
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) h2)

/-- Exact non-asymptotic bounds on the fractional posterior odds ratio `fracPost2 / fracPost1`. -/
theorem fracPost_odds_bounds {t : ℕ} (ht : 0 < t) {α : ℝ} (hα : 0 < α) (hs : 1 ≤ α * (t : ℝ))
    {ys : Fin t → Fin 3} (hb : EmpBalanced ys) :
    (Real.exp (-6) / 129) * Real.exp (-α * Real.log 2 * walkSum ys) * (Real.sqrt (α * (t : ℝ)))⁻¹
      ≤ fracPost2 α ys / fracPost1 α ys ∧
    fracPost2 α ys / fracPost1 α ys
      ≤ (128 * Real.exp (3 / 2)) * Real.exp (-α * Real.log 2 * walkSum ys) *
        (Real.sqrt (α * (t : ℝ)))⁻¹ := by
  have hs0 : 0 < α * (t : ℝ) := by linarith
  have hsq : 0 < Real.sqrt (α * (t : ℝ)) := Real.sqrt_pos.mpr hs0
  have hz1p := fracZ_pos_1 ht hα hs hb
  have hz2p := fracZ_pos_2 ht hα hs hb
  have hratio : fracPost2 α ys / fracPost1 α ys =
      Real.exp (-α * Real.log 2 * walkSum ys) * (fracZ2Inner α ys / fracZ1Inner α ys) := by
    unfold fracPost1 fracPost2
    have hsum : fracZ α ys (-1) 0 + fracZ α ys 0 1 ≠ 0 := (add_pos hz2p hz1p).ne'
    rw [div_div_div_cancel_right₀ hsum, fracZ_factor2 ht, fracZ_factor1 ht]
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    have hllr := llr_eq_log_two_walk ys
    rw [← mul_sub, show ∑ s : Fin t, Real.log (Q2 (ys s)) - ∑ s : Fin t, Real.log (Q1 (ys s)) =
      -(∑ s : Fin t, Real.log (Q1 (ys s)) - ∑ s : Fin t, Real.log (Q2 (ys s))) by ring, hllr]
    ring
  rw [hratio]
  have ⟨h1lo, h1hi⟩ := fracZ1Inner_bounds ht hα hs hb
  have ⟨h2lo, h2hi⟩ := fracZ2Inner_bounds ht hα hs hb
  have h1lo_pos : 0 < Real.exp (-(3 / 2 : ℝ)) * (Real.sqrt (α * (t : ℝ)))⁻¹ := by positivity
  have h1hi_pos : 0 < 129 * (Real.sqrt (α * (t : ℝ)))⁻¹ := by positivity
  have h1p : 0 < fracZ1Inner α ys := lt_of_lt_of_le h1lo_pos h1lo
  have h2lo_pos : 0 < Real.exp (-6) * (α * (t : ℝ))⁻¹ := by positivity
  have hinv_ratio : (α * (t : ℝ))⁻¹ / (Real.sqrt (α * (t : ℝ)))⁻¹ = (Real.sqrt (α * (t : ℝ)))⁻¹ := by
    have hsq' : Real.sqrt (α * (t : ℝ)) * Real.sqrt (α * (t : ℝ)) = α * (t : ℝ) :=
      Real.mul_self_sqrt hs0.le
    field_simp [hs0.ne', hsq.ne']
    linarith
  constructor
  · have hqlo : (Real.exp (-6) / 129) * (Real.sqrt (α * (t : ℝ)))⁻¹ ≤
        fracZ2Inner α ys / fracZ1Inner α ys := by
      calc (Real.exp (-6) / 129) * (Real.sqrt (α * (t : ℝ)))⁻¹
          = (Real.exp (-6) * (α * (t : ℝ))⁻¹) / (129 * (Real.sqrt (α * (t : ℝ)))⁻¹) := by
              rw [show (Real.exp (-6) * (α * (t : ℝ))⁻¹) / (129 * (Real.sqrt (α * (t : ℝ)))⁻¹) =
                (Real.exp (-6) / 129) * ((α * (t : ℝ))⁻¹ / (Real.sqrt (α * (t : ℝ)))⁻¹) by ring,
                hinv_ratio]
        _ ≤ fracZ2Inner α ys / fracZ1Inner α ys :=
              div_le_div₀ (by linarith [h2lo_pos, h2lo]) h2lo h1p h1hi
    calc (Real.exp (-6) / 129) * Real.exp (-α * Real.log 2 * walkSum ys) * (Real.sqrt (α * (t : ℝ)))⁻¹
        = Real.exp (-α * Real.log 2 * walkSum ys) * ((Real.exp (-6) / 129) * (Real.sqrt (α * (t : ℝ)))⁻¹) := by ring
      _ ≤ Real.exp (-α * Real.log 2 * walkSum ys) * (fracZ2Inner α ys / fracZ1Inner α ys) :=
            mul_le_mul_of_nonneg_left hqlo (Real.exp_pos _).le
  · have hqhi : fracZ2Inner α ys / fracZ1Inner α ys ≤
        (128 * Real.exp (3 / 2)) * (Real.sqrt (α * (t : ℝ)))⁻¹ := by
      calc fracZ2Inner α ys / fracZ1Inner α ys
          ≤ (128 * (α * (t : ℝ))⁻¹) / (Real.exp (-(3 / 2 : ℝ)) * (Real.sqrt (α * (t : ℝ)))⁻¹) :=
              div_le_div₀ (by positivity) h2hi h1lo_pos h1lo
        _ = (128 / Real.exp (-(3 / 2 : ℝ))) * ((α * (t : ℝ))⁻¹ / (Real.sqrt (α * (t : ℝ)))⁻¹) := by ring
        _ = (128 * Real.exp (3 / 2)) * (Real.sqrt (α * (t : ℝ)))⁻¹ := by
              rw [hinv_ratio, Real.exp_neg, div_inv_eq_mul]
    calc Real.exp (-α * Real.log 2 * walkSum ys) * (fracZ2Inner α ys / fracZ1Inner α ys)
        ≤ Real.exp (-α * Real.log 2 * walkSum ys) * ((128 * Real.exp (3 / 2)) * (Real.sqrt (α * (t : ℝ)))⁻¹) :=
            mul_le_mul_of_nonneg_left hqhi (Real.exp_pos _).le
      _ = (128 * Real.exp (3 / 2)) * Real.exp (-α * Real.log 2 * walkSum ys) * (Real.sqrt (α * (t : ℝ)))⁻¹ := by ring

/-- Reading 1 (non-selection): Whenever the scaled between-class random walk exceeds
`(1/2) * log (α_t * t) + M` infinitely often in both directions (as holds a.s. for every
fixed `α ∈ (0, 1)` and for WBIC `α_t = 1 / log t`), the fractional posterior visits both
classes with probability arbitrarily close to `1` (and `0`), so neither class is selected. -/
theorem fracPost_no_selection
    {ys : ∀ t : ℕ, Fin t → Fin 3} {α : ℕ → ℝ}
    (hα_pos : ∀ t, 0 < α t)
    (hbal : ∀ᶠ t in atTop, 0 < t ∧ 1 ≤ α t * (t : ℝ) ∧ EmpBalanced (ys t))
    (hpos : ∀ M : ℝ, ∃ᶠ t in atTop,
      α t * Real.log 2 * walkSum (ys t) - (1 / 2) * Real.log (α t * (t : ℝ)) ≥ M)
    (hneg : ∀ M : ℝ, ∃ᶠ t in atTop,
      -α t * Real.log 2 * walkSum (ys t) - (1 / 2) * Real.log (α t * (t : ℝ)) ≥ M) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, fracPost1 (α t) (ys t) > 1 - ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ t in atTop, fracPost2 (α t) (ys t) > 1 - ε) := by
  constructor
  · intro ε hε
    have hC : 0 < 128 * Real.exp (3 / 2) := by positivity
    let M : ℝ := Real.log ((128 * Real.exp (3 / 2)) / ε) + 1
    have hfreq := (hpos M).and_eventually hbal
    exact hfreq.mono fun t ⟨hwalk, ht, hs, hb⟩ => by
      have hz1 := fracZ_pos_1 ht (hα_pos t) hs hb
      have hz2 := fracZ_pos_2 ht (hα_pos t) hs hb
      have hup := (fracPost_odds_bounds ht (hα_pos t) hs hb).2
      have hpos1 : 0 < fracPost1 (α t) (ys t) := div_pos hz1 (add_pos hz2 hz1)
      have hsum1 : fracPost1 (α t) (ys t) + fracPost2 (α t) (ys t) = 1 := by
        unfold fracPost1 fracPost2; field_simp [(add_pos hz2 hz1).ne']; ring
      have hs0 : 0 < α t * (t : ℝ) := by linarith
      have hsq_eq : (Real.sqrt (α t * (t : ℝ)))⁻¹ =
          Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le, Real.rpow_def_of_pos hs0]; ring_nf
      have hR_lt : fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t) < ε := by
        calc fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t)
            ≤ (128 * Real.exp (3 / 2)) * Real.exp (-α t * Real.log 2 * walkSum (ys t)) *
                Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
                  rw [← hsq_eq]; exact hup
          _ = (128 * Real.exp (3 / 2)) *
                Real.exp (-(α t * Real.log 2 * walkSum (ys t) +
                  (1 / 2 : ℝ) * Real.log (α t * (t : ℝ)))) := by
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ < (128 * Real.exp (3 / 2)) *
                Real.exp (-Real.log ((128 * Real.exp (3 / 2)) / ε)) := by
                  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hC
                  have hlog_nn : 0 ≤ Real.log (α t * (t : ℝ)) := Real.log_nonneg hs
                  dsimp [M] at hwalk
                  linarith
          _ = ε := by
                  rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
                  field_simp [hC.ne', hε.ne']
      have h2_lt : fracPost2 (α t) (ys t) < ε := by
        have h1_le : fracPost1 (α t) (ys t) ≤ 1 := by
          linarith [show 0 < fracPost2 (α t) (ys t) from div_pos hz2 (add_pos hz2 hz1)]
        have := (div_lt_iff₀ hpos1).mp hR_lt
        nlinarith
      linarith
  · intro ε hε
    have hc : 0 < Real.exp (-6) / 129 := by positivity
    let M : ℝ := Real.log (1 / (ε * (Real.exp (-6) / 129))) + 1
    have hfreq := (hneg M).and_eventually hbal
    exact hfreq.mono fun t ⟨hwalk, ht, hs, hb⟩ => by
      have hz1 := fracZ_pos_1 ht (hα_pos t) hs hb
      have hz2 := fracZ_pos_2 ht (hα_pos t) hs hb
      have hlo := (fracPost_odds_bounds ht (hα_pos t) hs hb).1
      have hpos1 : 0 < fracPost1 (α t) (ys t) := div_pos hz1 (add_pos hz2 hz1)
      have hpos2 : 0 < fracPost2 (α t) (ys t) := div_pos hz2 (add_pos hz2 hz1)
      have hsum1 : fracPost1 (α t) (ys t) + fracPost2 (α t) (ys t) = 1 := by
        unfold fracPost1 fracPost2; field_simp [(add_pos hz2 hz1).ne']; ring
      have hs0 : 0 < α t * (t : ℝ) := by linarith
      have hsq_eq : (Real.sqrt (α t * (t : ℝ)))⁻¹ =
          Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le, Real.rpow_def_of_pos hs0]; ring_nf
      have hR_gt : ε⁻¹ < fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t) := by
        calc ε⁻¹
            = (Real.exp (-6) / 129) *
                Real.exp (Real.log (1 / (ε * (Real.exp (-6) / 129)))) := by
                  rw [Real.exp_log (div_pos one_pos (mul_pos hε hc))]
                  field_simp [hε.ne', hc.ne']
          _ < (Real.exp (-6) / 129) *
                Real.exp (-α t * Real.log 2 * walkSum (ys t) -
                  (1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
                  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc
                  dsimp [M] at hwalk
                  linarith
          _ = (Real.exp (-6) / 129) * Real.exp (-α t * Real.log 2 * walkSum (ys t)) *
                Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
                  rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t) := by
                  rw [← hsq_eq]; exact hlo
      have h1_lt : fracPost1 (α t) (ys t) < ε := by
        have h2_le : fracPost2 (α t) (ys t) ≤ 1 := by linarith
        have := (lt_div_iff₀ hpos1).mp hR_gt
        have hmul := mul_lt_mul_of_pos_left this hε
        rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at hmul
        nlinarith
      linarith

/-- Reading 2 (selection): When the inverse temperature `α_t` decays fast enough that
`(1/2) * log (α_t * t) - α_t * log 2 * |S_t| → +∞` (e.g. `α_t = t^(-γ)` for `γ ∈ [1/2, 1)`),
the fractional posterior concentrates on Class 1 (`λ₁ = 1/2 < 1 = λ₂`):
`fracPost1 (α_t) (ys t) → 1` and `fracPost2 (α_t) (ys t) → 0`. -/
theorem fracPost_selects_class1
    {ys : ∀ t : ℕ, Fin t → Fin 3} {α : ℕ → ℝ}
    (hα_pos : ∀ t, 0 < α t)
    (hbal : ∀ᶠ t in atTop, 0 < t ∧ 1 ≤ α t * (t : ℝ) ∧ EmpBalanced (ys t))
    (hdom : Tendsto (fun t => (1 / 2 : ℝ) * Real.log (α t * (t : ℝ)) -
      α t * Real.log 2 * |walkSum (ys t)|) atTop atTop) :
    Tendsto (fun t => fracPost1 (α t) (ys t)) atTop (𝓝 1) ∧
    Tendsto (fun t => fracPost2 (α t) (ys t)) atTop (𝓝 0) := by
  have hR : Tendsto (fun t => fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hC : 0 < 128 * Real.exp (3 / 2) := by positivity
    have hE := (tendsto_atTop.mp hdom) (Real.log ((128 * Real.exp (3 / 2)) / ε) + 1)
    rw [← Filter.eventually_atTop]
    filter_upwards [hbal, hE] with t ⟨ht, hs, hb⟩ hlarge
    have hz1 := fracZ_pos_1 ht (hα_pos t) hs hb
    have hz2 := fracZ_pos_2 ht (hα_pos t) hs hb
    have hnonneg : 0 ≤ fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t) :=
      div_nonneg (div_pos hz2 (add_pos hz2 hz1)).le (div_pos hz1 (add_pos hz2 hz1)).le
    have hup := (fracPost_odds_bounds ht (hα_pos t) hs hb).2
    have hs0 : 0 < α t * (t : ℝ) := by linarith
    have hsq_eq : (Real.sqrt (α t * (t : ℝ)))⁻¹ =
        Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs0.le, Real.rpow_def_of_pos hs0]; ring_nf
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hbound : fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t) < ε := by
      calc fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t)
          ≤ (128 * Real.exp (3 / 2)) * Real.exp (-α t * Real.log 2 * walkSum (ys t)) *
              Real.exp (-(1 / 2 : ℝ) * Real.log (α t * (t : ℝ))) := by
                rw [← hsq_eq]; exact hup
        _ = (128 * Real.exp (3 / 2)) *
              Real.exp (-((1 / 2 : ℝ) * Real.log (α t * (t : ℝ)) +
                α t * Real.log 2 * walkSum (ys t))) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ (128 * Real.exp (3 / 2)) *
              Real.exp (-((1 / 2 : ℝ) * Real.log (α t * (t : ℝ)) -
                α t * Real.log 2 * |walkSum (ys t)|)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
                have hneg_w : -|walkSum (ys t)| ≤ walkSum (ys t) := neg_abs_le _
                have hlog2 : 0 ≤ α t * Real.log 2 :=
                  mul_nonneg (hα_pos t).le (Real.log_nonneg (by norm_num))
                nlinarith
        _ < (128 * Real.exp (3 / 2)) *
              Real.exp (-Real.log ((128 * Real.exp (3 / 2)) / ε)) := by
                refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hC
                linarith
        _ = ε := by
                rw [Real.exp_neg, Real.exp_log (div_pos hC hε)]
                field_simp [hC.ne', hε.ne']
    exact hbound
  have h1 : Tendsto (fun t => fracPost1 (α t) (ys t)) atTop (𝓝 1) := by
    have heq : (fun t => fracPost1 (α t) (ys t)) =ᶠ[atTop]
        (fun t => (1 + fracPost2 (α t) (ys t) / fracPost1 (α t) (ys t))⁻¹) := by
      filter_upwards [hbal] with t ⟨ht, hs, hb⟩
      have hz1 := fracZ_pos_1 ht (hα_pos t) hs hb
      have hz2 := fracZ_pos_2 ht (hα_pos t) hs hb
      have hp1 : fracPost1 (α t) (ys t) ≠ 0 := (div_pos hz1 (add_pos hz2 hz1)).ne'
      have hsum : fracPost1 (α t) (ys t) + fracPost2 (α t) (ys t) = 1 := by
        unfold fracPost1 fracPost2; field_simp [(add_pos hz2 hz1).ne']; ring
      field_simp [hp1]
      linarith
    refine Filter.Tendsto.congr' heq.symm ?_
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hR).inv₀ (by norm_num)
  have h2 : Tendsto (fun t => fracPost2 (α t) (ys t)) atTop (𝓝 0) := by
    have heq : (fun t => fracPost2 (α t) (ys t)) =ᶠ[atTop]
        (fun t => 1 - fracPost1 (α t) (ys t)) := by
      filter_upwards [hbal] with t ⟨ht, hs, hb⟩
      have hz1 := fracZ_pos_1 ht (hα_pos t) hs hb
      have hz2 := fracZ_pos_2 ht (hα_pos t) hs hb
      unfold fracPost1 fracPost2
      field_simp [(add_pos hz2 hz1).ne']
      ring
    refine Filter.Tendsto.congr' heq.symm ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  exact ⟨h1, h2⟩

end JinFractional

/-! ### 7. Almost-sure theorems for i.i.d. uniform draws `Y_s ~ (1/3, 1/3, 1/3)` -/

namespace JinFractional

open ProbabilityTheory MeasureTheory

/-- Elementary quadratic upper bound: `exp x ≤ 1 + x + x^2` for all `|x| ≤ 1`. -/
lemma exp_le_one_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hx' := abs_le.mp hx
  have h1 : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + y + y ^ 2 - Real.exp y := by
    have hderiv_g : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t)
        (1 + 2 * y - Real.exp y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t + t ^ 2) ((0 + 1) + (2 : ℕ) * y ^ (2 - 1)) y :=
        h1.add (hasDerivAt_pow 2 y)
      convert h2.sub (Real.hasDerivAt_exp y) using 1; ring
    have hderiv_g' : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + 2 * t - Real.exp t)
        (2 - Real.exp y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + 2 * t) (0 + 2 * 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_id y).const_mul 2)
      convert h1.sub (Real.hasDerivAt_exp y) using 1; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt1 : Real.log 2 < 1 := by
      have : Real.exp (Real.log 2) < Real.exp 1 := by
        rw [Real.exp_log (by norm_num)]; linarith [Real.exp_one_gt_d9]
      exact Real.exp_lt_exp.mp this
    have hg'_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + 2 * y - Real.exp y := by
      intro y hy
      by_cases hyl : y ≤ Real.log 2
      · have hmono : MonotoneOn (fun t : ℝ => 1 + 2 * t - Real.exp t) (Set.Icc 0 (Real.log 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (by fun_prop) (by exact fun t _ => (hderiv_g' t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [(hderiv_g' t).deriv]
          have h1 : t ≤ Real.log 2 := (interior_subset ht).2
          have h2 : Real.exp t ≤ 2 := by
            calc Real.exp t ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h1
              _ = 2 := Real.exp_log (by norm_num)
          linarith
        have h0 := hmono ⟨le_rfl, hlog2_pos.le⟩ ⟨hy.1, hyl⟩ hy.1
        simpa using h0
      · push Not at hyl
        have hanti : AntitoneOn (fun t : ℝ => 1 + 2 * t - Real.exp t) (Set.Icc (Real.log 2) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            (by fun_prop) (by exact fun t _ => (hderiv_g' t).differentiableAt.differentiableWithinAt) ?_
          intro t ht
          rw [(hderiv_g' t).deriv]
          have h1 : Real.log 2 ≤ t := (interior_subset ht).1
          have h2 : (2 : ℝ) ≤ Real.exp t := by
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp t := Real.exp_le_exp.mpr h1
          linarith
        have h1' := hanti ⟨hyl.le, hy.2⟩ ⟨hlog2_lt1.le, le_rfl⟩ hy.2
        have hge : 0 ≤ 1 + 2 * (1 : ℝ) - Real.exp 1 := by linarith [Real.exp_one_lt_d9]
        linarith
    have hmono_g : MonotoneOn (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (by fun_prop) (by exact fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv_g t).deriv]
      exact hg'_nonneg t (interior_subset ht)
    intro y hy
    have h0 := hmono_g ⟨le_rfl, zero_le_one⟩ hy hy.1
    simpa using h0
  by_cases hx0 : 0 ≤ x
  · linarith [h1 x ⟨hx0, hx'.2⟩]
  · push Not at hx0
    have hderiv_g : ∀ y : ℝ, HasDerivAt (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t)
        (1 + 2 * y - Real.exp y) y := by
      intro y
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) (0 + 1) y :=
        (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_id y)
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t + t ^ 2) ((0 + 1) + (2 : ℕ) * y ^ (2 - 1)) y :=
        h1.add (hasDerivAt_pow 2 y)
      convert h2.sub (Real.hasDerivAt_exp y) using 1; ring
    have hanti_g : AntitoneOn (fun t : ℝ => 1 + t + t ^ 2 - Real.exp t) (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (by fun_prop) (by exact fun t _ => (hderiv_g t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hderiv_g t).deriv]
      have ht2 : t ≤ 0 := (interior_subset ht).2
      linarith [Real.add_one_le_exp t]
    have h0 := hanti_g ⟨hx'.1, hx0.le⟩ ⟨by norm_num, le_rfl⟩ hx0.le
    simpa using h0

/-- Sub-Gaussian MGF bound for a single bounded mean-zero random variable `|Z| ≤ 1`. -/
lemma integral_exp_le_of_abs_le_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hmeas : AEStronglyMeasurable Z P)
    (hbd : ∀ ω, |Z ω| ≤ 1) (hmean : ∫ ω, Z ω ∂P = 0)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    ∫ ω, Real.exp (lam * Z ω) ∂P ≤ Real.exp (lam ^ 2) := by
  have hint_Z : Integrable Z P := Integrable.of_bound hmeas 1 (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hbd ω)
  have hint_exp : Integrable (fun ω => Real.exp (lam * Z ω)) P :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul lam))
      (Real.exp 1) (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have h1 : lam * Z ω ≤ |lam * Z ω| := le_abs_self _
        rw [abs_mul] at h1
        nlinarith [hbd ω, abs_nonneg (Z ω)])
  have hint_rhs : Integrable (fun ω => 1 + lam * Z ω + lam ^ 2) P :=
    ((integrable_const (1 : ℝ)).add (hint_Z.const_mul lam)).add (integrable_const (lam ^ 2))
  have hle : ∀ ω, Real.exp (lam * Z ω) ≤ 1 + lam * Z ω + lam ^ 2 := by
    intro ω
    have hprod : |lam * Z ω| ≤ 1 := by
      rw [abs_mul]; nlinarith [hbd ω, abs_nonneg (Z ω), abs_nonneg lam]
    have h1 := exp_le_one_add_sq hprod
    have hsq : (lam * Z ω) ^ 2 ≤ lam ^ 2 := by
      have hzsq : Z ω ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hbd ω)]
      nlinarith [sq_nonneg lam]
    linarith
  calc ∫ ω, Real.exp (lam * Z ω) ∂P
      ≤ ∫ ω, (1 + lam * Z ω + lam ^ 2) ∂P := integral_mono hint_exp hint_rhs hle
    _ = 1 + lam ^ 2 := by
        have hint1 : Integrable (fun ω => 1 + lam * Z ω) P :=
          (integrable_const (1 : ℝ)).add (hint_Z.const_mul lam)
        calc ∫ ω, (1 + lam * Z ω + lam ^ 2) ∂P
            = (∫ ω, (1 + lam * Z ω) ∂P) + ∫ _ω, lam ^ 2 ∂P :=
                integral_add hint1 (integrable_const (lam ^ 2))
          _ = ((∫ _ω, (1 : ℝ) ∂P) + ∫ ω, lam * Z ω ∂P) + ∫ _ω, lam ^ 2 ∂P := by
                rw [integral_add (integrable_const (1 : ℝ)) (hint_Z.const_mul lam)]
          _ = 1 + lam ^ 2 := by
                rw [integral_const, integral_const, integral_const_mul, hmean]
                simp
    _ ≤ Real.exp (lam ^ 2) := by linarith [Real.add_one_le_exp (lam ^ 2)]

/-- Chernoff tail bound for a sum of `t` independent bounded mean-zero variables (`|Z_s| ≤ 1`):
for `0 < t` and `0 ≤ u ≤ 2 * t`, `P(∑_{s < t} Z_s ≥ u) ≤ exp(-u^2 / (4 * t))`. -/
lemma chernoff_upper_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hmeas : ∀ s, Measurable (Z s))
    (hbd : ∀ s ω, |Z s ω| ≤ 1)
    (hmean : ∀ s, ∫ ω, Z s ω ∂P = 0)
    {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * (t : ℝ)) :
    P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ≤
      ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let lam : ℝ := u / (2 * (t : ℝ))
  have hlam0 : 0 ≤ lam := by dsimp [lam]; positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; rw [div_le_one (by positivity)]; exact hu2
  have habs_lam : |lam| ≤ 1 := by rw [abs_of_nonneg hlam0]; exact hlam1
  let f : ℕ → Ω → ℝ := fun s ω => Real.exp (lam * Z s ω)
  have hf_indep : iIndepFun f P :=
    hindep.comp (fun _ x => Real.exp (lam * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const_mul lam))
  have hf_meas_m : ∀ s, Measurable (f s) := fun s =>
    Real.continuous_exp.measurable.comp ((measurable_const_mul lam).comp (hmeas s))
  have hf_meas : ∀ s, AEStronglyMeasurable (f s) P := fun s =>
    (hf_meas_m s).aestronglyMeasurable
  have hprod_eq : (fun ω => Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)) =
      (fun ω => ∏ s ∈ Finset.range t, f s ω) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  have hint_prod : Integrable (fun ω => ∏ s ∈ Finset.range t, f s ω) P :=
    Integrable.of_bound (by
      rw [← hprod_eq]
      exact Real.continuous_exp.comp_aestronglyMeasurable
        ((Finset.measurable_sum _ fun s _ => hmeas s).const_mul lam).aestronglyMeasurable)
      (Real.exp t) (Eventually.of_forall fun ω => by
        rw [← congr_fun hprod_eq ω, Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        calc lam * ∑ s ∈ Finset.range t, Z s ω
            ≤ ∑ s ∈ Finset.range t, lam * Z s ω := by rw [Finset.mul_sum]
          _ ≤ ∑ _s ∈ Finset.range t, (1 : ℝ) := by
                refine Finset.sum_le_sum fun s _ => ?_
                have h1 : lam * Z s ω ≤ |lam * Z s ω| := le_abs_self _
                rw [abs_mul] at h1
                nlinarith [hbd s ω, abs_nonneg (Z s ω)]
          _ = t := by simp)
  have hmgf : ∫ ω, Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω) ∂P ≤
      Real.exp ((t : ℝ) * lam ^ 2) := by
    have hprod_ind : ∀ n : ℕ,
        ∫ ω, (∏ s ∈ Finset.range n, f s ω) ∂P = ∏ s ∈ Finset.range n, ∫ ω, f s ω ∂P := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : (fun ω => ∏ s ∈ Finset.range (n + 1), f s ω) =
            (fun ω => (∏ s ∈ Finset.range n, f s ω) * f n ω) := by
          ext ω; exact Finset.prod_range_succ (fun s => f s ω) n
        have hdisj : Disjoint (Finset.range n) {n} := by
          simp [Finset.mem_range]
        have hind1 : IndepFun (fun ω (s : Finset.range n) => f s ω)
            (fun ω (s : ({n} : Finset ℕ)) => f s ω) P :=
          hf_indep.indepFun_finset (Finset.range n) {n} hdisj hf_meas_m
        have hind : IndepFun (fun ω => ∏ s ∈ Finset.range n, f s ω) (f n) P := by
          have h := hind1.comp
            (φ := fun g : Finset.range n → ℝ => ∏ s : Finset.range n, g s)
            (ψ := fun g : ({n} : Finset ℕ) → ℝ => g ⟨n, Finset.mem_singleton_self n⟩)
            (Finset.measurable_prod _ fun s _ => @measurable_pi_apply (Finset.range n) (fun _ => ℝ) _ s)
            (@measurable_pi_apply ({n} : Finset ℕ) (fun _ => ℝ) _ ⟨n, Finset.mem_singleton_self n⟩)
          convert h using 1
          · ext ω; exact (Finset.prod_attach (Finset.range n) (fun s => f s ω)).symm
          · rfl
        have hmeas_p : AEStronglyMeasurable (fun ω => ∏ s ∈ Finset.range n, f s ω) P :=
          (Finset.measurable_prod _ fun s _ => hf_meas_m s).aestronglyMeasurable
        rw [hstep, Finset.prod_range_succ, ← ih]
        exact hind.integral_mul_eq_mul_integral hmeas_p (hf_meas n)
    rw [hprod_eq, hprod_ind t]
    calc ∏ s ∈ Finset.range t, ∫ ω, f s ω ∂P
        ≤ ∏ _s ∈ Finset.range t, Real.exp (lam ^ 2) := by
            gcongr with s _
            exact integral_exp_le_of_abs_le_one (hmeas s).aestronglyMeasurable (hbd s) (hmean s) habs_lam
      _ = Real.exp ((t : ℝ) * lam ^ 2) := by
            rw [← Real.exp_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ⊆
      {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)} := fun ω hω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam0)
  have hmarkov : Real.exp (lam * u) *
      (P {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)}).toReal ≤
      ∫ ω, Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω) ∂P := by
    rw [← hprod_eq] at hint_prod
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hint_prod (Real.exp (lam * u))
  have hP_le : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
      Real.exp (-(u ^ 2) / (4 * (t : ℝ))) := by
    have hm := measure_mono (μ := P) hsub
    have hfin : P {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)} ≠ ⊤ :=
      measure_ne_top _ _
    have hmR : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
        (P {ω | Real.exp (lam * u) ≤ Real.exp (lam * ∑ s ∈ Finset.range t, Z s ω)}).toReal :=
      ENNReal.toReal_mono hfin hm
    have h1 : Real.exp (lam * u) * (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
        Real.exp ((t : ℝ) * lam ^ 2) :=
      (mul_le_mul_of_nonneg_left hmR (Real.exp_pos _).le).trans (hmarkov.trans hmgf)
    have h2 : (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal ≤
        Real.exp ((t : ℝ) * lam ^ 2 - lam * u) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hexp_eq : (t : ℝ) * lam ^ 2 - lam * u = -(u ^ 2) / (4 * (t : ℝ)) := by
      dsimp [lam]; field_simp [htR.ne']; ring
    rwa [hexp_eq] at h2
  calc P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}
      = ENNReal.ofReal (P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) := ENNReal.ofReal_le_ofReal hP_le

/-- Two-sided Chernoff tail bound for `|∑_{s < t} Z_s|`. -/
lemma chernoff_abs_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ}
    (hindep : iIndepFun Z P)
    (hmeas : ∀ s, Measurable (Z s))
    (hbd : ∀ s ω, |Z s ω| ≤ 1)
    (hmean : ∀ s, ∫ ω, Z s ω ∂P = 0)
    {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * (t : ℝ)) :
    P {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) := by
  have hsub : {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|} ⊆
      {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ∪
      {ω | u ≤ ∑ s ∈ Finset.range t, (-Z s ω)} := by
    intro ω hω
    change u ≤ |∑ s ∈ Finset.range t, Z s ω| at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    by_cases h : 0 ≤ ∑ s ∈ Finset.range t, Z s ω
    · left; rwa [abs_of_nonneg h] at hω
    · right; push Not at h; rwa [abs_of_neg h] at hω
  have hup := chernoff_upper_sum hindep hmeas hbd hmean ht hu0 hu2
  have hneg_indep : iIndepFun (fun s ω => -Z s ω) P :=
    hindep.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hneg_meas : ∀ s, Measurable (fun ω => -Z s ω) := fun s => (hmeas s).neg
  have hneg_bd : ∀ s ω, |-Z s ω| ≤ 1 := fun s ω => by rw [abs_neg]; exact hbd s ω
  have hneg_mean : ∀ s, ∫ ω, -Z s ω ∂P = 0 := fun s => by rw [integral_neg, hmean s, neg_zero]
  have hlo := chernoff_upper_sum hneg_indep hneg_meas hneg_bd hneg_mean ht hu0 hu2
  calc P {ω | u ≤ |∑ s ∈ Finset.range t, Z s ω|}
      ≤ P ({ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} ∪ {ω | u ≤ ∑ s ∈ Finset.range t, (-Z s ω)}) :=
          measure_mono hsub
    _ ≤ P {ω | u ≤ ∑ s ∈ Finset.range t, Z s ω} + P {ω | u ≤ ∑ s ∈ Finset.range t, (-Z s ω)} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) +
          ENNReal.ofReal (Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) := add_le_add hup hlo
    _ = ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (4 * (t : ℝ)))) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf

/-- Relating `empCount` on `Fin t` to a sum of indicators over `Finset.range t`. -/
lemma empCount_eq_sum_range {t : ℕ} (Y : ℕ → Fin 3) (y : Fin 3) :
    empCount (fun s : Fin t => Y s) y =
      ∑ s ∈ Finset.range t, (if Y s = y then (1 : ℝ) else 0) := by
  unfold empCount
  have h1 : ∑ s ∈ Finset.range t, (if Y s = y then (1 : ℝ) else 0) =
      ∑ s : Fin t, (if Y (s : ℕ) = y then (1 : ℝ) else 0) :=
    (Fin.sum_univ_eq_sum_range (fun s => if Y s = y then (1 : ℝ) else 0) t).symm
  rw [h1, Finset.sum_boole]

/-- Almost surely, i.i.d. uniform draws from `Fin 3` satisfy `EmpBalanced` eventually. -/
theorem ae_eventually_empBalanced
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3) :
    ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, EmpBalanced (fun s : Fin t => Y s ω) := by
  have hy_ae : ∀ y : Fin 3,
      ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop,
        |empCount (fun s : Fin t => Y s ω) y / (t : ℝ) - 1 / 3| ≤ (1 / 1584 : ℝ) := by
    intro y
    let Z : ℕ → Ω → ℝ := fun n ω => (if Y n ω = y then (1 : ℝ) else 0) - 1 / 3
    have hZ_indep : iIndepFun Z P :=
      hindep.comp (fun _ z => (if z = y then (1 : ℝ) else 0) - 1 / 3)
        (fun _ => (measurable_of_countable _))
    have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
      (measurable_of_countable (fun z : Fin 3 => (if z = y then (1 : ℝ) else 0) - 1 / 3)).comp
        (hmeas n)
    have hZ_bd : ∀ n ω, |Z n ω| ≤ 1 := fun n ω => by
      dsimp [Z]; split_ifs <;> norm_num
    have hZ_mean : ∀ n, ∫ ω, Z n ω ∂P = 0 := fun n => by
      dsimp [Z]
      have hset : MeasurableSet {ω | Y n ω = y} := (hmeas n) (measurableSet_singleton y)
      have hind_eq : (fun ω => if Y n ω = y then (1 : ℝ) else 0) =
          Set.indicator {ω | Y n ω = y} (fun _ => (1 : ℝ)) := by
        ext ω; by_cases h : Y n ω = y <;> simp [h]
      have hint_ind : Integrable (fun ω => if Y n ω = y then (1 : ℝ) else 0) P :=
        Integrable.of_bound
          ((measurable_of_countable (fun z : Fin 3 => if z = y then (1 : ℝ) else 0)).comp
            (hmeas n)).aestronglyMeasurable 1
          (Eventually.of_forall fun ω => by split_ifs <;> norm_num)
      rw [integral_sub hint_ind (integrable_const (1 / 3 : ℝ)),
          hind_eq, integral_indicator_const _ hset, smul_eq_mul, mul_one,
          integral_const, smul_eq_mul]
      have hp : (P {ω | Y n ω = y}).toReal = 1 / 3 := by rw [hdist n y]; norm_num
      simp [Measure.real, hp]
    let c : ℝ := 1 / (4 * (1584 : ℝ) ^ 2)
    have hc_pos : 0 < c := by positivity
    let A : ℕ → Set Ω := fun t =>
      {ω | (1 / 1584 : ℝ) * (t : ℝ) ≤ |∑ s ∈ Finset.range t, Z s ω|}
    have hA_le : ∀ t : ℕ, P (A t) ≤ ENNReal.ofReal (2 * Real.exp (-c * (t : ℝ))) := by
      intro t
      by_cases ht : t = 0
      · subst ht
        have : P Set.univ ≤ ENNReal.ofReal 2 := by
          rw [measure_univ]; norm_num
        calc P (A 0) ≤ P Set.univ := measure_mono (Set.subset_univ _)
          _ ≤ ENNReal.ofReal 2 := this
          _ = ENNReal.ofReal (2 * Real.exp (-c * ((0 : ℕ) : ℝ))) := by simp
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
        have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
        have hb := chernoff_abs_sum hZ_indep hZ_meas hZ_bd hZ_mean ht_pos
          (u := (1 / 1584 : ℝ) * (t : ℝ)) (by positivity) (by linarith)
        have heq : -(((1 / 1584 : ℝ) * (t : ℝ)) ^ 2) / (4 * (t : ℝ)) = -c * (t : ℝ) := by
          dsimp [c]; field_simp [htR.ne']
        rwa [heq] at hb
    have hsum_ne_top : ∑' t : ℕ, P (A t) ≠ ⊤ := by
      have hgeom : Summable (fun t : ℕ => 2 * (Real.exp (-c)) ^ t) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2
      have hle_sum : ∑' t : ℕ, P (A t) ≤
          ∑' t : ℕ, ENNReal.ofReal (2 * (Real.exp (-c)) ^ t) := by
        refine tsum_le_tsum fun t => ?_
        have h := hA_le t
        rw [show Real.exp (-c * (t : ℝ)) = (Real.exp (-c)) ^ t by
          rw [← Real.exp_nat_mul]; congr 1; ring] at h
        exact h
      exact ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hgeom]
        exact ENNReal.ofReal_ne_top) hle_sum
    have hbc : P (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
    have hae_not : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by
      rw [ae_iff]; simpa using hbc
    filter_upwards [hae_not] with ω hω
    have hω' : ∃ N : ℕ, ∀ t ≥ N, |∑ s ∈ Finset.range t, Z s ω| < (1 / 1584 : ℝ) * (t : ℝ) := by
      have hnot_inf : ¬ ∀ N : ℕ, ∃ t ≥ N, ω ∈ A t := by
        intro hall
        apply hω
        rw [limsup_eq_iInf_iSup_of_nat]
        exact Set.mem_iInter.mpr fun N => by
          rcases hall N with ⟨t, ht, hmem⟩
          exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hmem⟩⟩
      push Not at hnot_inf
      rcases hnot_inf with ⟨N, hN⟩
      exact ⟨N, fun t ht => lt_of_not_ge (hN t ht)⟩
    rcases hω' with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop (max N 1)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right N 1).trans ht)
    have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have hlt := hN t ((le_max_left N 1).trans ht)
    have hsum_eq : ∑ s ∈ Finset.range t, Z s ω =
        empCount (fun s : Fin t => Y s ω) y - (t : ℝ) / 3 := by
      dsimp [Z]
      rw [Finset.sum_sub_distrib, ← empCount_eq_sum_range, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      ring
    rw [hsum_eq] at hlt
    have hdiv : |empCount (fun s : Fin t => Y s ω) y / (t : ℝ) - 1 / 3| =
        |empCount (fun s : Fin t => Y s ω) y - (t : ℝ) / 3| / (t : ℝ) := by
      rw [show empCount (fun s : Fin t => Y s ω) y / (t : ℝ) - 1 / 3 =
        (empCount (fun s : Fin t => Y s ω) y - (t : ℝ) / 3) / (t : ℝ) by field_simp [htR.ne']]
      rw [abs_div, abs_of_pos htR]
    rw [hdiv, div_le_iff₀ htR]
    linarith
  have hall : ∀ᵐ ω ∂P, ∀ y : Fin 3,
      ∀ᶠ t : ℕ in atTop, |empCount (fun s : Fin t => Y s ω) y / (t : ℝ) - 1 / 3| ≤ (1 / 1584 : ℝ) :=
    ae_all_iff.mpr hy_ae
  filter_upwards [hall] with ω hω
  exact eventually_all.mpr hω

/-- Almost-sure selection under decaying fractional power `α_t = t^(-γ)` for every `γ ∈ (1/2, 1)`:
for i.i.d. uniform draws from `Fin 3`, almost surely `fracPost1 → 1` and `fracPost2 → 0`. -/
theorem fracPost_selects_class1_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3)
    {γ : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ => fracPost1 ((t : ℝ) ^ (-γ)) (fun s : Fin t => Y s ω)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℕ => fracPost2 ((t : ℝ) ^ (-γ)) (fun s : Fin t => Y s ω)) atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ := fun n ω =>
    (if Y n ω = 0 then (1 : ℝ) else 0) - (if Y n ω = 1 then (1 : ℝ) else 0)
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ z => (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))
      (fun _ => measurable_of_countable _)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    (measurable_of_countable (fun z : Fin 3 =>
      (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))).comp (hmeas n)
  have hZ_bd : ∀ n ω, |Z n ω| ≤ 1 := fun n ω => by
    dsimp [Z]
    generalize Y n ω = v
    fin_cases v <;> norm_num
  have hZ_mean : ∀ n, ∫ ω, Z n ω ∂P = 0 := fun n => by
    dsimp [Z]
    have hs0 : MeasurableSet {ω | Y n ω = 0} := (hmeas n) (measurableSet_singleton 0)
    have hs1 : MeasurableSet {ω | Y n ω = 1} := (hmeas n) (measurableSet_singleton 1)
    have hi0 : (fun ω => if Y n ω = 0 then (1 : ℝ) else 0) =
        Set.indicator {ω | Y n ω = 0} (fun _ => (1 : ℝ)) := by
      ext ω; by_cases h : Y n ω = 0 <;> simp [h]
    have hi1 : (fun ω => if Y n ω = 1 then (1 : ℝ) else 0) =
        Set.indicator {ω | Y n ω = 1} (fun _ => (1 : ℝ)) := by
      ext ω; by_cases h : Y n ω = 1 <;> simp [h]
    have hint0 : Integrable (fun ω => if Y n ω = 0 then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        ((measurable_of_countable (fun z : Fin 3 => if z = 0 then (1 : ℝ) else 0)).comp
          (hmeas n)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by split_ifs <;> norm_num)
    have hint1 : Integrable (fun ω => if Y n ω = 1 then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        ((measurable_of_countable (fun z : Fin 3 => if z = 1 then (1 : ℝ) else 0)).comp
          (hmeas n)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by split_ifs <;> norm_num)
    rw [integral_sub hint0 hint1,
        hi0, hi1, integral_indicator_const _ hs0, integral_indicator_const _ hs1,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    simp [Measure.real, hdist n 0, hdist n 1]
  have hwalk_eq : ∀ t ω, ∑ s ∈ Finset.range t, Z s ω = walkSum (fun s : Fin t => Y s ω) := by
    intro t ω
    dsimp [Z]
    rw [Finset.sum_sub_distrib, ← empCount_eq_sum_range, ← empCount_eq_sum_range]
    rfl
  let ε : ℝ := (γ - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  let β : ℝ := γ - ε
  have hβ_gt : 1 / 2 < β := by dsimp [β, ε]; linarith
  have hβ_lt : β < 1 := by dsimp [β, ε]; linarith
  let A : ℕ → Set Ω := fun t => {ω | (t : ℝ) ^ β ≤ |∑ s ∈ Finset.range t, Z s ω|}
  have hsum_ne_top : ∑' t : ℕ, P (A t) ≠ ⊤ := by
    have hcomp : ∀ᶠ t : ℕ in atTop,
        2 * Real.exp (-((t : ℝ) ^ (2 * β - 1)) / 4) ≤ (t : ℝ) ^ (-2 : ℝ) := by
      let δ : ℝ := 2 * β - 1
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have htend : Tendsto (fun t : ℕ => (t : ℝ) ^ δ / 4 - 2 * Real.log (t : ℝ) - Real.log 2)
          atTop atTop := by
        have h1 : Tendsto (fun x : ℝ => x ^ δ / 4 - 2 * Real.log x - Real.log 2) atTop atTop := by
          have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) :=
            isLittleO_log_rpow_atTop hδ |>.tendsto_div_nhds_zero
          have heq : (fun x : ℝ => x ^ δ / 4 - 2 * Real.log x - Real.log 2) =ᶠ[atTop]
              (fun x : ℝ => x ^ δ * (1 / 4 - 2 * (Real.log x / x ^ δ)) - Real.log 2) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
            have hne : x ^ δ ≠ 0 := (Real.rpow_pos_of_pos hx δ).ne'
            field_simp [hne]
          refine Filter.Tendsto.congr' heq.symm ?_
          have hmul : Tendsto (fun x : ℝ => x ^ δ * (1 / 4 - 2 * (Real.log x / x ^ δ)))
              atTop atTop := by
            refine Filter.Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
              (tendsto_rpow_atTop hδ) ?_
            simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub (hlog.const_mul 2)
          exact hmul.atTop_add tendsto_const_nhds
        exact h1.comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 1, (tendsto_atTop.mp htend) 0] with t ht hbig
      have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have hlog_ineq : Real.log 2 - (t : ℝ) ^ δ / 4 ≤ -2 * Real.log (t : ℝ) := by linarith
      calc 2 * Real.exp (-((t : ℝ) ^ δ) / 4)
          = Real.exp (Real.log 2 - (t : ℝ) ^ δ / 4) := by
              rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              rw [show -((t : ℝ) ^ δ) / 4 = -((t : ℝ) ^ δ / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
        _ ≤ Real.exp (-2 * Real.log (t : ℝ)) := Real.exp_le_exp.mpr hlog_ineq
        _ = (t : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_def_of_pos htR]; ring_nf
    rcases eventually_atTop.mp hcomp with ⟨N, hN⟩
    have hsumm : Summable (fun t : ℕ => (t : ℝ) ^ (-2 : ℝ)) := by
      have htel : Summable (fun t : ℕ => (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ))) := by
        refine summable_of_sum_range_le (c := 1) (fun t => by positivity) fun m => ?_
        have heq : ∑ t ∈ Finset.range m, (1 : ℝ) / (((t + 1 : ℕ) : ℝ) * ((t + 2 : ℕ) : ℝ)) =
            1 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; field_simp; ring
        rw [heq]
        linarith [show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]
      have hshift : Summable (fun t : ℕ => (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) := by
        refine htel.congr fun t => ?_; push_cast; rfl
      refine Summable.of_norm_bounded_eventually_nat (hshift.mul_left 2) ?_
      filter_upwards [eventually_ge_atTop 4] with t ht
      have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by linarith), Real.rpow_two]
      rw [show (t : ℝ) ^ 2 = (t : ℝ) * (t : ℝ) by ring, ← one_div]
      rw [show 2 * ((1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 2))) =
        2 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htail : Summable (fun t : ℕ => 2 * Real.exp (-((t : ℝ) ^ (2 * β - 1)) / 4)) := by
      refine Summable.of_norm_bounded_eventually_nat hsumm ?_
      filter_upwards [eventually_ge_atTop N] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact hN t ht
    have hle_sum : ∑' t : ℕ, P (A t) ≤
        ∑' t : ℕ, ENNReal.ofReal (2 * Real.exp (-((t : ℝ) ^ (2 * β - 1)) / 4)) := by
      refine tsum_le_tsum fun t => ?_
      by_cases ht : t = 0
      · subst ht
        have : P Set.univ ≤ ENNReal.ofReal (2 * Real.exp (-(0 : ℝ) ^ (2 * β - 1) / 4)) := by
          rw [measure_univ, Real.zero_rpow (by linarith : 2 * β - 1 ≠ 0)]
          simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; norm_num
        exact (measure_mono (Set.subset_univ _)).trans this
      · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
        have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
        have hu2 : (t : ℝ) ^ β ≤ 2 * (t : ℝ) := by
          calc (t : ℝ) ^ β ≤ (t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le htR hβ_lt.le
            _ = (t : ℝ) := Real.rpow_one _
            _ ≤ 2 * (t : ℝ) := by linarith
        have hb := chernoff_abs_sum hZ_indep hZ_meas hZ_bd hZ_mean ht_pos
          (u := (t : ℝ) ^ β) (by positivity) hu2
        have heq : -(((t : ℝ) ^ β) ^ 2) / (4 * (t : ℝ)) = -((t : ℝ) ^ (2 * β - 1)) / 4 := by
          have ht0 : (0 : ℝ) < t := by linarith
          rw [← Real.rpow_natCast ((t : ℝ) ^ β) 2, ← Real.rpow_mul ht0.le]
          push_cast
          rw [show -((t : ℝ) ^ (β * 2)) / (4 * (t : ℝ)) =
              -((t : ℝ) ^ (β * 2) / (t : ℝ)) / 4 by ring]
          rw [← Real.rpow_sub_one ht0.ne']
          congr 3; ring
        rwa [heq] at hb
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) htail]
      exact ENNReal.ofReal_ne_top) hle_sum
  have hbc : P (limsup A atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hae_walk : ∀ᵐ ω ∂P, ∀ᶠ t : ℕ in atTop, |walkSum (fun s : Fin t => Y s ω)| ≤ (t : ℝ) ^ β := by
    have hnot : ∀ᵐ ω ∂P, ω ∉ limsup A atTop := by rw [ae_iff]; simpa using hbc
    filter_upwards [hnot] with ω hω
    have hω' : ∃ N : ℕ, ∀ t ≥ N, |∑ s ∈ Finset.range t, Z s ω| < (t : ℝ) ^ β := by
      have hnot_inf : ¬ ∀ N : ℕ, ∃ t ≥ N, ω ∈ A t := by
        intro hall
        apply hω
        rw [limsup_eq_iInf_iSup_of_nat]
        exact Set.mem_iInter.mpr fun N => by
          rcases hall N with ⟨t, ht, hmem⟩
          exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, hmem⟩⟩
      push Not at hnot_inf
      rcases hnot_inf with ⟨N, hN⟩
      exact ⟨N, fun t ht => lt_of_not_ge (hN t ht)⟩
    rcases hω' with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with t ht
    rw [← hwalk_eq]
    exact (hN t ht).le
  have hae_bal := ae_eventually_empBalanced hindep hmeas hdist
  filter_upwards [hae_bal, hae_walk] with ω hbalω hwalkω
  have hbal_full : ∀ᶠ t : ℕ in atTop,
      0 < t ∧ 1 ≤ (t : ℝ) ^ (-γ) * (t : ℝ) ∧ EmpBalanced (fun s : Fin t => Y s ω) := by
    filter_upwards [eventually_ge_atTop 1, hbalω] with t ht hb
    refine ⟨ht, ?_, hb⟩
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t := by linarith
    rw [show (t : ℝ) ^ (-γ) * (t : ℝ) = (t : ℝ) ^ (1 - γ) by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring]
    exact Real.one_le_rpow htR (by linarith)
  have hdom : Tendsto (fun t : ℕ =>
      (1 / 2 : ℝ) * Real.log ((t : ℝ) ^ (-γ) * (t : ℝ)) -
        (t : ℝ) ^ (-γ) * Real.log 2 * |walkSum (fun s : Fin t => Y s ω)|) atTop atTop := by
    have hlog_inf : Tendsto (fun t : ℕ => ((1 - γ) / 2) * Real.log (t : ℝ) - Real.log 2) atTop atTop := by
      have h1 : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact (h1.const_mul_atTop (by linarith : 0 < (1 - γ) / 2)).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlog_inf
    filter_upwards [eventually_ge_atTop 1, hwalkω] with t ht hw
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hprod : (t : ℝ) ^ (-γ) * (t : ℝ) = (t : ℝ) ^ (1 - γ) := by
      rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
    rw [hprod, Real.log_rpow ht0]
    have hwalk_bd : (t : ℝ) ^ (-γ) * |walkSum (fun s : Fin t => Y s ω)| ≤ 1 := by
      calc (t : ℝ) ^ (-γ) * |walkSum (fun s : Fin t => Y s ω)|
          ≤ (t : ℝ) ^ (-γ) * (t : ℝ) ^ β :=
              mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg ht0.le _)
        _ = (t : ℝ) ^ (-ε) := by
              rw [← Real.rpow_add ht0]; congr 1; dsimp [β]; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos htR (by linarith)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hres := fracPost_selects_class1
    (α := fun t : ℕ => if t = 0 then (1 : ℝ) else (t : ℝ) ^ (-γ))
    (fun t => by
      by_cases ht : t = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)) _)
    (by
      filter_upwards [hbal_full] with t ht
      have hne : t ≠ 0 := ht.1.ne'
      simpa [hne] using ht)
    (by
      refine Filter.Tendsto.congr' ?_ hdom
      filter_upwards [eventually_ge_atTop 1] with t ht
      have hne : t ≠ 0 := Nat.pos_iff_ne_zero.mp ht
      simp [hne])
  constructor
  · refine Filter.Tendsto.congr' ?_ hres.1
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [Nat.pos_iff_ne_zero.mp ht]
  · refine Filter.Tendsto.congr' ?_ hres.2
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [Nat.pos_iff_ne_zero.mp ht]

end JinFractional

/-! ### 8. Almost-sure non-selection for fixed `α > 0` (and WBIC `α_t = 1 / log t`) -/

namespace JinFractional

open ProbabilityTheory MeasureTheory

/-- Exact 1st, 2nd, 3rd, and 4th moments of a symmetric uniform `{-1, 0, 1}` step. -/
private lemma step_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Fin 3} (hmeas : Measurable Y)
    (hdist : ∀ y : Fin 3, P {ω | Y ω = y} = 1 / 3) :
    let Z : Ω → ℝ := fun ω => (if Y ω = 0 then 1 else 0) - (if Y ω = 1 then 1 else 0)
    (∫ ω, Z ω ∂P = 0) ∧
    (∫ ω, (Z ω) ^ 2 ∂P = 2 / 3) ∧
    (∫ ω, (Z ω) ^ 3 ∂P = 0) ∧
    (∫ ω, (Z ω) ^ 4 ∂P = 2 / 3) := by
  intro Z
  have hs0 : MeasurableSet {ω | Y ω = 0} := hmeas (measurableSet_singleton 0)
  have hs1 : MeasurableSet {ω | Y ω = 1} := hmeas (measurableSet_singleton 1)
  have hdisj : Disjoint {ω | Y ω = 0} {ω | Y ω = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1
    simp only [Set.mem_ofPred_eq] at h0 h1
    rw [h0] at h1; norm_num at h1
  have h1_int : Integrable (Set.indicator {ω | Y ω = 0} (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator hs0
  have h2_int : Integrable (Set.indicator {ω | Y ω = 1} (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator hs1
  have hZ_eq : Z = fun ω =>
      Set.indicator {ω | Y ω = 0} (fun _ => (1 : ℝ)) ω -
      Set.indicator {ω | Y ω = 1} (fun _ => (1 : ℝ)) ω := by
    ext ω; dsimp [Z]; by_cases h0 : Y ω = 0 <;> by_cases h1 : Y ω = 1 <;> simp [h0, h1]
  have hZ2_eq : (fun ω => (Z ω) ^ 2) = fun ω =>
      Set.indicator {ω | Y ω = 0} (fun _ => (1 : ℝ)) ω +
      Set.indicator {ω | Y ω = 1} (fun _ => (1 : ℝ)) ω := by
    ext ω; dsimp [Z]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h0 : Y ω = 0 <;> by_cases h1 : Y ω = 1
    · exfalso; rw [h0] at h1; norm_num at h1
    · simp [h0]
    · simp [h1]
    · simp [h0, h1]
  have hZ3_eq : (fun ω => (Z ω) ^ 3) = Z := by
    ext ω; dsimp [Z]; generalize Y ω = v; fin_cases v <;> norm_num
  have hZ4_eq : (fun ω => (Z ω) ^ 4) = fun ω => (Z ω) ^ 2 := by
    ext ω; dsimp [Z]; generalize Y ω = v; fin_cases v <;> norm_num
  have hI0 : ∫ ω, Set.indicator {ω | Y ω = 0} (fun _ => (1 : ℝ)) ω ∂P = 1 / 3 := by
    rw [integral_indicator_const _ hs0, smul_eq_mul, mul_one]; simp [Measure.real, hdist 0]
  have hI1 : ∫ ω, Set.indicator {ω | Y ω = 1} (fun _ => (1 : ℝ)) ω ∂P = 1 / 3 := by
    rw [integral_indicator_const _ hs1, smul_eq_mul, mul_one]; simp [Measure.real, hdist 1]
  have hEZ : ∫ ω, Z ω ∂P = 0 := by
    rw [hZ_eq, integral_sub h1_int h2_int, hI0, hI1]; ring
  have hEZ2 : ∫ ω, (Z ω) ^ 2 ∂P = 2 / 3 := by
    rw [hZ2_eq, integral_add h1_int h2_int, hI0, hI1]; ring
  exact ⟨hEZ, hEZ2, by rw [hZ3_eq, hEZ], by rw [hZ4_eq, hEZ2]⟩

/-- Moment identities for any finite block sum of i.i.d. uniform `{-1, 0, 1}` steps:
`E[S] = 0`, `E[S^2] = (2/3) * |I|`, `E[S^3] = 0`, and `E[S^4] ≤ 2 * |I|^2`. -/
private lemma block_moments
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3)
    (I : Finset ℕ) :
    let Z : ℕ → Ω → ℝ := fun n ω =>
      (if Y n ω = 0 then 1 else 0) - (if Y n ω = 1 then 1 else 0)
    let S : Ω → ℝ := fun ω => ∑ s ∈ I, Z s ω
    (∫ ω, S ω ∂P = 0) ∧
    (∫ ω, (S ω) ^ 2 ∂P = (2 / 3 : ℝ) * (I.card : ℝ)) ∧
    (∫ ω, (S ω) ^ 3 ∂P = 0) ∧
    (∫ ω, (S ω) ^ 4 ∂P ≤ 2 * (I.card : ℝ) ^ 2) := by
  intro Z S
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ z => (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))
      (fun _ => measurable_of_countable _)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    (measurable_of_countable (fun z : Fin 3 =>
      (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))).comp (hmeas n)
  have hZ_bd : ∀ n ω, |Z n ω| ≤ 1 := fun n ω => by
    dsimp [Z]; generalize Y n ω = v; fin_cases v <;> norm_num
  have hpow_int : ∀ (f : Ω → ℝ) (m : ℕ) (B : ℝ),
      AEStronglyMeasurable f P → (∀ ω, |f ω| ≤ B) → Integrable (fun ω => (f ω) ^ m) P :=
    fun f m B hf hB => Integrable.of_bound (hf.pow m) (B ^ m) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) m)
  classical
  induction I using Finset.induction_on with
  | empty => simp [S]
  | insert a J ha ih =>
    rcases ih with ⟨ih1, ih2, ih3, ih4⟩
    let SJ : Ω → ℝ := fun ω => ∑ s ∈ J, Z s ω
    have hS_eq : ∀ ω, ∑ s ∈ insert a J, Z s ω = SJ ω + Z a ω := fun ω => by
      rw [Finset.sum_insert ha]; ring
    have hSJ_meas : Measurable SJ := Finset.measurable_sum J fun s _ => hZ_meas s
    have hSJ_bd : ∀ ω, |SJ ω| ≤ (J.card : ℝ) := fun ω => by
      calc |∑ s ∈ J, Z s ω|
          ≤ ∑ s ∈ J, |Z s ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ J, (1 : ℝ) := Finset.sum_le_sum fun s _ => hZ_bd s ω
        _ = J.card := by simp
    have hdisj : Disjoint J {a} := Finset.disjoint_singleton_right.mpr ha
    have hind_raw : IndepFun (fun ω (s : J) => Z s ω) (fun ω (s : ({a} : Finset ℕ)) => Z s ω) P :=
      hZ_indep.indepFun_finset J {a} hdisj hZ_meas
    have hind_SJ : IndepFun SJ (Z a) P := by
      have h := hind_raw.comp
        (φ := fun g : J → ℝ => ∑ s : J, g s)
        (ψ := fun g : ({a} : Finset ℕ) → ℝ => g ⟨a, Finset.mem_singleton_self a⟩)
        (Finset.measurable_sum _ fun s _ => @measurable_pi_apply J (fun _ => ℝ) _ s)
        (@measurable_pi_apply ({a} : Finset ℕ) (fun _ => ℝ) _ ⟨a, Finset.mem_singleton_self a⟩)
      convert h using 1
      · ext ω; exact (Finset.sum_attach J (fun s => Z s ω)).symm
      · rfl
    have hmul_eq : ∀ p q : ℕ,
        ∫ ω, (SJ ω) ^ p * (Z a ω) ^ q ∂P =
          (∫ ω, (SJ ω) ^ p ∂P) * (∫ ω, (Z a ω) ^ q ∂P) := fun p q => by
      have h := hind_SJ.comp (measurable_id.pow_const p) (measurable_id.pow_const q)
      exact h.integral_mul_eq_mul_integral
        (hSJ_meas.pow_const p).aestronglyMeasurable ((hZ_meas a).pow_const q).aestronglyMeasurable
    have ⟨hX1, hX2, hX3, hX4⟩ := step_moments (hmeas a) (hdist a)
    have hpi : ∀ p q : ℕ, Integrable (fun ω => (SJ ω) ^ p * (Z a ω) ^ q) P := fun p q =>
      Integrable.of_bound
        ((hSJ_meas.pow_const p).mul ((hZ_meas a).pow_const q)).aestronglyMeasurable
        ((J.card : ℝ) ^ p * 1 ^ q) (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hSJ_bd ω) p)
            (pow_le_pow_left₀ (abs_nonneg _) (hZ_bd a ω) q) (by positivity) (by positivity))
    change (∫ ω, ∑ s ∈ insert a J, Z s ω ∂P = 0) ∧
      (∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 2 ∂P = (2 / 3 : ℝ) * ((insert a J).card : ℝ)) ∧
      (∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 3 ∂P = 0) ∧
      (∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 4 ∂P ≤ 2 * ((insert a J).card : ℝ) ^ 2)
    have hcard : ((insert a J).card : ℝ) = (J.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    have h1 : ∫ ω, ∑ s ∈ insert a J, Z s ω ∂P = 0 := by
      have : (fun ω => ∑ s ∈ insert a J, Z s ω) = fun ω => SJ ω + Z a ω := funext hS_eq
      have hSJ_int : Integrable SJ P := by
        simpa using hpow_int SJ 1 J.card hSJ_meas.aestronglyMeasurable hSJ_bd
      have hZa_int : Integrable (Z a) P := by
        simpa using hpow_int (Z a) 1 1 (hZ_meas a).aestronglyMeasurable (hZ_bd a)
      rw [this, integral_add hSJ_int hZa_int, ih1, hX1]
      ring
    have ih1' : ∫ ω, SJ ω ∂P = 0 := ih1
    have ih2' : ∫ ω, (SJ ω) ^ 2 ∂P = (2 / 3 : ℝ) * (J.card : ℝ) := ih2
    have ih3' : ∫ ω, (SJ ω) ^ 3 ∂P = 0 := ih3
    have ih4' : ∫ ω, (SJ ω) ^ 4 ∂P ≤ 2 * (J.card : ℝ) ^ 2 := ih4
    have hX1' : ∫ ω, Z a ω ∂P = 0 := hX1
    have hX2' : ∫ ω, (Z a ω) ^ 2 ∂P = 2 / 3 := hX2
    have hX3' : ∫ ω, (Z a ω) ^ 3 ∂P = 0 := hX3
    have hX4' : ∫ ω, (Z a ω) ^ 4 ∂P = 2 / 3 := hX4
    have h2 : ∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 2 ∂P = (2 / 3 : ℝ) * ((insert a J).card : ℝ) := by
      have hexp : (fun ω => (∑ s ∈ insert a J, Z s ω) ^ 2) =
          fun ω => ((SJ ω) ^ 2 * (Z a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (Z a ω) ^ 1)) +
            (SJ ω) ^ 0 * (Z a ω) ^ 2 := by
        ext ω; rw [hS_eq ω]; ring
      rw [hexp]
      calc ∫ ω, ((SJ ω) ^ 2 * (Z a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (Z a ω) ^ 1) +
              (SJ ω) ^ 0 * (Z a ω) ^ 2) ∂P
          = (∫ ω, ((SJ ω) ^ 2 * (Z a ω) ^ 0 + 2 * ((SJ ω) ^ 1 * (Z a ω) ^ 1)) ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (Z a ω) ^ 2 ∂P :=
                integral_add ((hpi 2 0).add ((hpi 1 1).const_mul 2)) (hpi 0 2)
        _ = (∫ ω, (SJ ω) ^ 2 * (Z a ω) ^ 0 ∂P +
              2 * ∫ ω, (SJ ω) ^ 1 * (Z a ω) ^ 1 ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (Z a ω) ^ 2 ∂P := by
                rw [integral_add (hpi 2 0) ((hpi 1 1).const_mul 2), integral_const_mul]
        _ = (2 / 3 : ℝ) * ((insert a J).card : ℝ) := by
                rw [hmul_eq 2 0, hmul_eq 1 1, hmul_eq 0 2]
                simp only [pow_zero, pow_one, integral_const, smul_eq_mul, Measure.real,
                  measure_univ, ENNReal.toReal_one, one_mul, mul_one]
                rw [ih1', ih2', hX1', hX2', hcard]; ring
    have h3 : ∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 3 ∂P = 0 := by
      have hexp : (fun ω => (∑ s ∈ insert a J, Z s ω) ^ 3) =
          fun ω => (((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1)) +
            3 * ((SJ ω) ^ 1 * (Z a ω) ^ 2)) + (SJ ω) ^ 0 * (Z a ω) ^ 3 := by
        ext ω; rw [hS_eq ω]; ring
      rw [hexp]
      calc ∫ ω, ((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1) +
              3 * ((SJ ω) ^ 1 * (Z a ω) ^ 2) + (SJ ω) ^ 0 * (Z a ω) ^ 3) ∂P
          = (∫ ω, ((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1) +
              3 * ((SJ ω) ^ 1 * (Z a ω) ^ 2)) ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (Z a ω) ^ 3 ∂P :=
                integral_add (((hpi 3 0).add ((hpi 2 1).const_mul 3)).add ((hpi 1 2).const_mul 3)) (hpi 0 3)
        _ = ((∫ ω, (SJ ω) ^ 3 * (Z a ω) ^ 0 ∂P +
              3 * ∫ ω, (SJ ω) ^ 2 * (Z a ω) ^ 1 ∂P) +
              3 * ∫ ω, (SJ ω) ^ 1 * (Z a ω) ^ 2 ∂P) +
              ∫ ω, (SJ ω) ^ 0 * (Z a ω) ^ 3 ∂P := by
                have hA : ∫ ω, ((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1) +
                    3 * ((SJ ω) ^ 1 * (Z a ω) ^ 2)) ∂P =
                    (∫ ω, ((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1)) ∂P) +
                    ∫ ω, 3 * ((SJ ω) ^ 1 * (Z a ω) ^ 2) ∂P :=
                  integral_add ((hpi 3 0).add ((hpi 2 1).const_mul 3)) ((hpi 1 2).const_mul 3)
                have hB : ∫ ω, ((SJ ω) ^ 3 * (Z a ω) ^ 0 + 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1)) ∂P =
                    (∫ ω, (SJ ω) ^ 3 * (Z a ω) ^ 0 ∂P) +
                    ∫ ω, 3 * ((SJ ω) ^ 2 * (Z a ω) ^ 1) ∂P :=
                  integral_add (hpi 3 0) ((hpi 2 1).const_mul 3)
                rw [hA, hB, integral_const_mul, integral_const_mul]
        _ = 0 := by
                rw [hmul_eq 3 0, hmul_eq 2 1, hmul_eq 1 2, hmul_eq 0 3]
                simp only [pow_zero, pow_one, integral_const, smul_eq_mul, Measure.real,
                  measure_univ, ENNReal.toReal_one, one_mul, mul_one]
                rw [ih1', ih3', hX1', hX3']; ring
    have h4 : ∫ ω, (∑ s ∈ insert a J, Z s ω) ^ 4 ∂P ≤ 2 * ((insert a J).card : ℝ) ^ 2 := by
      have hexp : (fun ω => (∑ s ∈ insert a J, Z s ω) ^ 4) =
          fun ω => ((((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1)) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2)) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3)) +
            (SJ ω) ^ 0 * (Z a ω) ^ 4 := by
        ext ω; rw [hS_eq ω]; ring
      rw [hexp]
      have hval : ∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3) +
            (SJ ω) ^ 0 * (Z a ω) ^ 4) ∂P =
          (∫ ω, (SJ ω) ^ 4 ∂P) + (8 / 3 : ℝ) * (J.card : ℝ) + 2 / 3 := by
        have h1' : ∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3) +
            (SJ ω) ^ 0 * (Z a ω) ^ 4) ∂P =
          (∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3)) ∂P) +
            ∫ ω, (SJ ω) ^ 0 * (Z a ω) ^ 4 ∂P :=
          integral_add (f := fun ω => (SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3))
            (g := fun ω => (SJ ω) ^ 0 * (Z a ω) ^ 4)
            ((((hpi 4 0).add ((hpi 3 1).const_mul 4)).add ((hpi 2 2).const_mul 6)).add
              ((hpi 1 3).const_mul 4)) (hpi 0 4)
        have h2' : ∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2) + 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3)) ∂P =
          (∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2)) ∂P) +
            4 * ∫ ω, (SJ ω) ^ 1 * (Z a ω) ^ 3 ∂P := by
          rw [← integral_const_mul]
          exact integral_add (f := fun ω => (SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2))
            (g := fun ω => 4 * ((SJ ω) ^ 1 * (Z a ω) ^ 3))
            (((hpi 4 0).add ((hpi 3 1).const_mul 4)).add ((hpi 2 2).const_mul 6))
            ((hpi 1 3).const_mul 4)
        have h3' : ∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1) +
            6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2)) ∂P =
          (∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1)) ∂P) +
            6 * ∫ ω, (SJ ω) ^ 2 * (Z a ω) ^ 2 ∂P := by
          rw [← integral_const_mul]
          exact integral_add (f := fun ω => (SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1))
            (g := fun ω => 6 * ((SJ ω) ^ 2 * (Z a ω) ^ 2))
            ((hpi 4 0).add ((hpi 3 1).const_mul 4)) ((hpi 2 2).const_mul 6)
        have h4' : ∫ ω, ((SJ ω) ^ 4 * (Z a ω) ^ 0 + 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1)) ∂P =
          (∫ ω, (SJ ω) ^ 4 * (Z a ω) ^ 0 ∂P) +
            4 * ∫ ω, (SJ ω) ^ 3 * (Z a ω) ^ 1 ∂P := by
          rw [← integral_const_mul]
          exact integral_add (f := fun ω => (SJ ω) ^ 4 * (Z a ω) ^ 0)
            (g := fun ω => 4 * ((SJ ω) ^ 3 * (Z a ω) ^ 1))
            (hpi 4 0) ((hpi 3 1).const_mul 4)
        rw [h1', h2', h3', h4', hmul_eq 4 0, hmul_eq 3 1, hmul_eq 2 2, hmul_eq 1 3, hmul_eq 0 4]
        simp only [pow_zero, pow_one, integral_const, smul_eq_mul, Measure.real,
          measure_univ, ENNReal.toReal_one, one_mul, mul_one]
        rw [ih1', ih2', ih3', hX1', hX2', hX3', hX4']; ring
      rw [hval, hcard]
      have hsq : (2 : ℝ) * ((J.card : ℝ) + 1) ^ 2 = 2 * (J.card : ℝ) ^ 2 + 4 * (J.card : ℝ) + 2 := by ring
      have hcard_nn : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
      linarith [ih4', hsq, hcard_nn]
    exact ⟨h1, h2, h3, h4⟩

/-- Exact symmetry of the distribution of any finite block sum of i.i.d. uniform `{-1, 0, 1}` steps:
`P(S_I = k) = P(S_I = -k)` for every integer `k`. -/
private lemma block_pmf_symm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3)
    (I : Finset ℕ) (k : ℤ) :
    let Z : ℕ → Ω → ℤ := fun n ω =>
      (if Y n ω = 0 then (1 : ℤ) else 0) - (if Y n ω = 1 then (1 : ℤ) else 0)
    P {ω | ∑ s ∈ I, Z s ω = k} = P {ω | ∑ s ∈ I, Z s ω = -k} := by
  intro Z
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ z => (if z = 0 then (1 : ℤ) else 0) - (if z = 1 then (1 : ℤ) else 0))
      (fun _ => measurable_of_countable _)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    (measurable_of_countable (fun z : Fin 3 =>
      (if z = 0 then (1 : ℤ) else 0) - (if z = 1 then (1 : ℤ) else 0))).comp (hmeas n)
  have hZ_dist : ∀ n (v : ℤ), v ∈ ({-1, 0, 1} : Finset ℤ) → P {ω | Z n ω = v} = 1 / 3 := by
    intro n v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · convert hdist n 1 using 2; ext ω; dsimp [Z]; generalize Y n ω = w; fin_cases w <;> simp
    · convert hdist n 2 using 2; ext ω; dsimp [Z]; generalize Y n ω = w; fin_cases w <;> simp
    · convert hdist n 0 using 2; ext ω; dsimp [Z]; generalize Y n ω = w; fin_cases w <;> simp
  classical
  induction I using Finset.induction_on generalizing k with
  | empty =>
    simp only [Finset.sum_empty]
    by_cases hk : (0 : ℤ) = k
    · subst hk; simp
    · have hk' : (0 : ℤ) ≠ -k := by omega
      simp [hk, hk']
  | insert a J ha ih =>
    let SJ : Ω → ℤ := fun ω => ∑ s ∈ J, Z s ω
    have hdisj : Disjoint J {a} := Finset.disjoint_singleton_right.mpr ha
    have hind_raw : IndepFun (fun ω (s : J) => Z s ω) (fun ω (s : ({a} : Finset ℕ)) => Z s ω) P :=
      hZ_indep.indepFun_finset J {a} hdisj hZ_meas
    have hind_SJ : IndepFun SJ (Z a) P := by
      have h := hind_raw.comp
        (φ := fun g : J → ℤ => ∑ s : J, g s)
        (ψ := fun g : ({a} : Finset ℕ) → ℤ => g ⟨a, Finset.mem_singleton_self a⟩)
        (measurable_of_countable _) (measurable_of_countable _)
      convert h using 1
      · ext ω; exact (Finset.sum_attach J (fun s => Z s ω)).symm
      · rfl
    have hdecomp : ∀ m : ℤ,
        P {ω | ∑ s ∈ insert a J, Z s ω = m} =
          P {ω | SJ ω = m - 1} * P {ω | Z a ω = 1} +
          P {ω | SJ ω = m} * P {ω | Z a ω = 0} +
          P {ω | SJ ω = m + 1} * P {ω | Z a ω = -1} := by
      intro m
      have hset : {ω | ∑ s ∈ insert a J, Z s ω = m} =
          ({ω | SJ ω = m - 1 ∧ Z a ω = 1} ∪ {ω | SJ ω = m ∧ Z a ω = 0}) ∪
          {ω | SJ ω = m + 1 ∧ Z a ω = -1} := by
        ext ω
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_insert ha]
        have hZa : Z a ω = -1 ∨ Z a ω = 0 ∨ Z a ω = 1 := by
          dsimp [Z]; generalize Y a ω = w; fin_cases w <;> simp
        rcases hZa with h | h | h <;> simp [SJ, h] <;> omega
      have hmeas_int : ∀ c d : ℤ, MeasurableSet {ω | SJ ω = c ∧ Z a ω = d} := fun c d =>
        ((Finset.measurable_sum J fun s _ => hZ_meas s) (measurableSet_singleton c)).inter
          ((hZ_meas a) (measurableSet_singleton d))
      have hd1 : Disjoint {ω | SJ ω = m - 1 ∧ Z a ω = 1} {ω | SJ ω = m ∧ Z a ω = 0} := by
        rw [Set.disjoint_left]; intro ω h1 h2; linarith [h1.2, h2.2]
      have hd2 : Disjoint ({ω | SJ ω = m - 1 ∧ Z a ω = 1} ∪ {ω | SJ ω = m ∧ Z a ω = 0})
          {ω | SJ ω = m + 1 ∧ Z a ω = -1} := by
        rw [Set.disjoint_left]; intro ω h1 h2
        rcases h1 with h1 | h1 <;> linarith [h1.2, h2.2]
      rw [hset, measure_union hd2 (hmeas_int _ _), measure_union hd1 (hmeas_int _ _)]
      have hmul : ∀ c d : ℤ,
          P {ω | SJ ω = c ∧ Z a ω = d} = P {ω | SJ ω = c} * P {ω | Z a ω = d} := fun c d => by
        exact hind_SJ.measure_inter_preimage_eq_mul {c} {d}
          (measurableSet_singleton c) (measurableSet_singleton d)
      rw [hmul, hmul, hmul]
    rw [hdecomp k, hdecomp (-k),
        hZ_dist a 1 (by decide), hZ_dist a 0 (by decide), hZ_dist a (-1) (by decide),
        ih (k - 1), ih k, ih (k + 1)]
    rw [show -(k - 1) = -k + 1 by ring, show -(k + 1) = -k - 1 by ring]
    ring

/-- Paley–Zygmund + symmetry tail lower bound for any nonempty finite block `I`:
`P(S_I ≥ √(|I| / 3)) ≥ 1/36` and `P(S_I ≤ -√(|I| / 3)) ≥ 1/36`. -/
private lemma block_tail_lower
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3)
    {I : Finset ℕ} (hI : I.Nonempty) :
    let Z : ℕ → Ω → ℝ := fun n ω =>
      (if Y n ω = 0 then 1 else 0) - (if Y n ω = 1 then 1 else 0)
    ENNReal.ofReal (1 / 48) ≤ P {ω | Real.sqrt ((I.card : ℝ) / 3) ≤ ∑ s ∈ I, Z s ω} ∧
    ENNReal.ofReal (1 / 48) ≤ P {ω | ∑ s ∈ I, Z s ω ≤ -Real.sqrt ((I.card : ℝ) / 3)} := by
  intro Z
  let S : Ω → ℝ := fun ω => ∑ s ∈ I, Z s ω
  let ZI : ℕ → Ω → ℤ := fun n ω =>
    (if Y n ω = 0 then (1 : ℤ) else 0) - (if Y n ω = 1 then (1 : ℤ) else 0)
  let SI : Ω → ℤ := fun ω => ∑ s ∈ I, ZI s ω
  have hS_cast : ∀ ω, S ω = (SI ω : ℝ) := fun ω => by
    dsimp [S, SI, Z, ZI]; push_cast
    refine Finset.sum_congr rfl fun s _ => by split_ifs <;> norm_num
  have hSI_meas : Measurable SI := Finset.measurable_sum I fun s _ =>
    (measurable_of_countable (fun z : Fin 3 =>
      (if z = 0 then (1 : ℤ) else 0) - (if z = 1 then (1 : ℤ) else 0))).comp (hmeas s)
  have hS_meas : Measurable S := by
    have : S = fun ω => (SI ω : ℝ) := funext hS_cast
    rw [this]; exact (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp hSI_meas
  have ⟨_, hE2, _, hE4⟩ := block_moments hindep hmeas hdist I
  have hn_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr hI.card_pos
  let u : ℝ := Real.sqrt ((I.card : ℝ) / 3)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (I.card : ℝ) / 3 := Real.sq_sqrt (by positivity)
  -- Step 1: Paley–Zygmund lower bound P(|S| ≥ u) ≥ 1/18 via E[S^2] ≤ u^2 + √(E[S^4] * P(|S| ≥ u))
  have hE2_abs : P {ω | u ≤ |S ω|} ≥ ENNReal.ofReal (1 / 24) := by
    let E : Set Ω := {ω | u ≤ |S ω|}
    have hE_meas : MeasurableSet E := (continuous_abs.measurable.comp hS_meas) measurableSet_Ici
    have hS_bd : ∀ ω, |S ω| ≤ (I.card : ℝ) := fun ω => by
      calc |∑ s ∈ I, Z s ω|
          ≤ ∑ s ∈ I, |Z s ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s ∈ I, (1 : ℝ) := Finset.sum_le_sum fun s _ => by
              dsimp [Z]; generalize Y s ω = v; fin_cases v <;> norm_num
        _ = I.card := by simp
    have hS2_int : Integrable (fun ω => (S ω) ^ 2) P :=
      Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable ((I.card : ℝ) ^ 2)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 2)
    have hS4_int : Integrable (fun ω => (S ω) ^ 4) P :=
      Integrable.of_bound (hS_meas.pow_const 4).aestronglyMeasurable ((I.card : ℝ) ^ 4)
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) 4)
    have hind_int : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const 1).indicator hE_meas
    let p : ℝ := (P E).toReal
    have hp_nn : 0 ≤ p := ENNReal.toReal_nonneg
    have hkey : ∀ t : ℝ, 0 < t →
        (I.card : ℝ) / 3 ≤ 2 * t * (I.card : ℝ) ^ 2 + (1 / (4 * t)) * p := by
      intro t ht
      have hpt : ∀ ω, (S ω) ^ 2 ≤ u ^ 2 + t * (S ω) ^ 4 +
          (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω := by
        intro ω
        by_cases hω : ω ∈ E
        · simp only [Set.indicator_of_mem hω, mul_one]
          have : 0 ≤ (Real.sqrt t * (S ω) ^ 2 - 1 / (2 * Real.sqrt t)) ^ 2 := sq_nonneg _
          have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
          have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
          have hexp : (Real.sqrt t * (S ω) ^ 2 - 1 / (2 * Real.sqrt t)) ^ 2 =
              t * (S ω) ^ 4 - (S ω) ^ 2 + 1 / (4 * t) := by
            field_simp [hst_ne]; rw [hst]; ring
          nlinarith [sq_nonneg u]
        · simp only [Set.indicator_of_notMem hω, mul_zero, add_zero]
          have hlt : |S ω| < u := lt_of_not_ge hω
          have hsq : (S ω) ^ 2 ≤ u ^ 2 := by nlinarith [abs_nonneg (S ω), sq_abs (S ω)]
          nlinarith [sq_nonneg ((S ω) ^ 2)]
      have hI := integral_mono hS2_int
        (((integrable_const (u ^ 2)).add (hS4_int.const_mul t)).add (hind_int.const_mul (1 / (4 * t))))
        hpt
      rw [hE2] at hI
      have hrhs : ∫ ω, (u ^ 2 + t * (S ω) ^ 4 + (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P =
          u ^ 2 + t * ∫ ω, (S ω) ^ 4 ∂P + (1 / (4 * t)) * p := by
        calc ∫ ω, (u ^ 2 + t * (S ω) ^ 4 + (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P
            = (∫ ω, (u ^ 2 + t * (S ω) ^ 4) ∂P) +
                ∫ ω, (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω ∂P :=
                  integral_add ((integrable_const (u ^ 2)).add (hS4_int.const_mul t))
                    (hind_int.const_mul (1 / (4 * t)))
          _ = ((∫ _ω, u ^ 2 ∂P) + t * ∫ ω, (S ω) ^ 4 ∂P) +
                (1 / (4 * t)) * ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
                  rw [integral_add (integrable_const (u ^ 2)) (hS4_int.const_mul t),
                      integral_const_mul, integral_const_mul]
          _ = u ^ 2 + t * ∫ ω, (S ω) ^ 4 ∂P + (1 / (4 * t)) * p := by
                  rw [integral_const, integral_indicator_const _ hE_meas]
                  simp [Measure.real, p]
      have hI' : (2 / 3 : ℝ) * (I.card : ℝ) ≤
          ∫ ω, (u ^ 2 + t * (S ω) ^ 4 + (1 / (4 * t)) * E.indicator (fun _ => (1 : ℝ)) ω) ∂P := hI
      rw [hrhs, hu_sq] at hI'
      nlinarith [hE4]
    have hp_ge : 1 / 24 ≤ p := by
      have h := hkey (1 / (24 * (I.card : ℝ))) (by positivity)
      have h1 : 2 * (1 / (24 * (I.card : ℝ))) * (I.card : ℝ) ^ 2 = (I.card : ℝ) / 12 := by
        field_simp [hn_pos.ne']; ring
      have h2 : 1 / (4 * (1 / (24 * (I.card : ℝ)))) = 6 * (I.card : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [h1, h2] at h
      have h3 : (I.card : ℝ) / 4 ≤ 6 * (I.card : ℝ) * p := by linarith
      nlinarith
    calc ENNReal.ofReal (1 / 24) ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp_ge
      _ = P E := ENNReal.ofReal_toReal (measure_ne_top _ _)
  -- Step 2: Symmetry P(S ≥ u) = P(S ≤ -u) by summing block_pmf_symm over finitely many integers
  have hsymm : P {ω | u ≤ S ω} = P {ω | S ω ≤ -u} := by
    let K : Finset ℤ := Finset.Icc (-(I.card : ℤ)) (I.card : ℤ)
    have hSI_mem : ∀ ω, SI ω ∈ K := fun ω => by
      simp only [K, Finset.mem_Icc]
      have hbd : ∀ s ∈ I, -1 ≤ ZI s ω ∧ ZI s ω ≤ 1 := fun s _ => by
        dsimp [ZI]; generalize Y s ω = v; fin_cases v <;> simp
      constructor
      · calc -(I.card : ℤ) = ∑ _s ∈ I, (-1 : ℤ) := by simp
          _ ≤ ∑ s ∈ I, ZI s ω := Finset.sum_le_sum fun s hs => (hbd s hs).1
      · calc ∑ s ∈ I, ZI s ω ≤ ∑ _s ∈ I, (1 : ℤ) := Finset.sum_le_sum fun s hs => (hbd s hs).2
          _ = I.card := by simp
    let Kpos : Finset ℤ := K.filter (fun k => u ≤ (k : ℝ))
    let Kneg : Finset ℤ := K.filter (fun k => (k : ℝ) ≤ -u)
    have hdisj_f : ∀ (F : Finset ℤ),
        P {ω | SI ω ∈ F} = ∑ k ∈ F, P {ω | SI ω = k} := by
      intro F
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | insert c G hc ih =>
        have hset : {ω | SI ω ∈ insert c G} = {ω | SI ω = c} ∪ {ω | SI ω ∈ G} := by
          ext ω; simp [Finset.mem_insert]
        have hd : Disjoint {ω | SI ω = c} {ω | SI ω ∈ G} := by
          rw [Set.disjoint_left]; intro ω h1 h2
          simp only [Set.mem_ofPred_eq] at h1 h2
          rw [h1] at h2; exact hc h2
        have hmG : MeasurableSet {ω | SI ω ∈ G} :=
          hSI_meas G.finite_toSet.measurableSet
        rw [hset, measure_union hd hmG, Finset.sum_insert hc, ih]
    have h1 : {ω | u ≤ S ω} = {ω | SI ω ∈ Kpos} := by
      ext ω; simp [Kpos, hS_cast ω, hSI_mem ω]
    have h2 : {ω | S ω ≤ -u} = {ω | SI ω ∈ Kneg} := by
      ext ω; simp [Kneg, hS_cast ω, hSI_mem ω]
    rw [h1, h2, hdisj_f Kpos, hdisj_f Kneg]
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Kpos, Kneg, K, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, by push_cast; linarith [hk.2]⟩
    · intro k₁ _ k₂ _ h; omega
    · intro k hk
      refine ⟨-k, ?_, by ring⟩
      simp only [Kpos, Kneg, K, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, by push_cast; linarith [hk.2]⟩
    · intro k _; exact block_pmf_symm hindep hmeas hdist I k
  have hunion : {ω | u ≤ |S ω|} ⊆ {ω | u ≤ S ω} ∪ {ω | S ω ≤ -u} := by
    intro ω hω
    change u ≤ |S ω| at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : 0 ≤ S ω
    · left; rwa [abs_of_nonneg h] at hω
    · right; push Not at h; rw [abs_of_neg h] at hω; linarith
  have htwo : ENNReal.ofReal (1 / 24) ≤ P {ω | u ≤ S ω} + P {ω | u ≤ S ω} :=
    hE2_abs.trans ((measure_mono hunion).trans ((measure_union_le _ _).trans_eq (by rw [hsymm])))
  have hhalf : ENNReal.ofReal (1 / 48) ≤ P {ω | u ≤ S ω} := by
    have h2eq : ENNReal.ofReal (1 / 24) = ENNReal.ofReal (1 / 48) + ENNReal.ofReal (1 / 48) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h2eq] at htwo
    by_contra hlt; push Not at hlt
    exact (not_lt_of_ge htwo) (ENNReal.add_lt_add hlt hlt)
  exact ⟨hhalf, hsymm ▸ hhalf⟩

/-- Almost-sure non-selection for any fixed fractional power `α > 0`:
for i.i.d. uniform draws from `Fin 3`, almost surely both classes reach posterior mass
arbitrarily close to `1` (and `0`) infinitely often, so neither class is selected. -/
theorem fracPost_no_selection_fixed_alpha_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Fin 3}
    (hindep : iIndepFun Y P)
    (hmeas : ∀ n, Measurable (Y n))
    (hdist : ∀ n y, P {ω | Y n ω = y} = 1 / 3)
    {α : ℝ} (hα : 0 < α) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop, fracPost1 α (fun s : Fin t => Y s ω) > 1 - ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℕ in atTop, fracPost2 α (fun s : Fin t => Y s ω) > 1 - ε) := by
  let Z : ℕ → Ω → ℝ := fun n ω =>
    (if Y n ω = 0 then 1 else 0) - (if Y n ω = 1 then 1 else 0)
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ z => (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))
      (fun _ => measurable_of_countable _)
  have hZ_meas : ∀ n, Measurable (Z n) := fun n =>
    (measurable_of_countable (fun z : Fin 3 =>
      (if z = 0 then (1 : ℝ) else 0) - (if z = 1 then (1 : ℝ) else 0))).comp (hmeas n)
  have hZ_bd : ∀ n ω, |Z n ω| ≤ 1 := fun n ω => by
    dsimp [Z]; generalize Y n ω = v; fin_cases v <;> norm_num
  have hZ_mean : ∀ n, ∫ ω, Z n ω ∂P = 0 := fun n =>
    (step_moments (hmeas n) (hdist n)).1
  have hwalk_eq : ∀ t ω, ∑ s ∈ Finset.range t, Z s ω = walkSum (fun s : Fin t => Y s ω) := by
    intro t ω; dsimp [Z]
    rw [Finset.sum_sub_distrib, ← empCount_eq_sum_range, ← empCount_eq_sum_range]; rfl
  -- Super-exponential block schedule t_k = 2^(3^k), so t_k^2 = o(t_{k+1})
  let tk : ℕ → ℕ := fun k => 2 ^ (3 ^ k)
  let Ik : ℕ → Finset ℕ := fun k => Finset.Ico (tk k) (tk (k + 1))
  let Bk : ℕ → Ω → ℝ := fun k ω => ∑ s ∈ Ik k, Z s ω
  have htk_pos : ∀ k, 0 < tk k := fun k => by dsimp [tk]; positivity
  have htk_mono : StrictMono tk := fun a b hab =>
    Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) hab)
  have hIk_ne : ∀ k, (Ik k).Nonempty := fun k =>
    Finset.nonempty_Ico.mpr (htk_mono (Nat.lt_succ_self k))
  have hIk_card : ∀ k, (Ik k).card = tk (k + 1) - tk k := fun k => Nat.card_Ico _ _
  have hIk_disj : Pairwise (fun a b => Disjoint (Ik a) (Ik b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Ik, Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hab with h | h
    · have : tk (a + 1) ≤ tk b := htk_mono.monotone (Nat.succ_le_of_lt h)
      omega
    · have : tk (b + 1) ≤ tk a := htk_mono.monotone (Nat.succ_le_of_lt h)
      omega
  have hBk_meas : ∀ k, Measurable (Bk k) := fun k => Finset.measurable_sum _ fun s _ => hZ_meas s
  -- Lower bound events E^+ and E^-
  let Ep : ℕ → Set Ω := fun k => {ω | Real.sqrt (((Ik k).card : ℝ) / 3) ≤ Bk k ω}
  let Em : ℕ → Set Ω := fun k => {ω | Bk k ω ≤ -Real.sqrt (((Ik k).card : ℝ) / 3)}
  have hEp_meas : ∀ k, MeasurableSet (Ep k) := fun k => (hBk_meas k) measurableSet_Ici
  have hEm_meas : ∀ k, MeasurableSet (Em k) := fun k => (hBk_meas k) measurableSet_Iic
  have hind_of_blocks : ∀ (E : ℕ → Set Ω) (B : ℕ → Set ℝ),
      (∀ k, MeasurableSet (B k)) → (∀ k, E k = (Bk k) ⁻¹' B k) → iIndepSet E P := by
    intro E B hBm hEB
    have hprod_pre : ∀ (s : Finset ℕ) (C : ℕ → Set ℝ), (∀ k ∈ s, MeasurableSet (C k)) →
        P (⋂ k ∈ s, (Bk k) ⁻¹' C k) = ∏ k ∈ s, P ((Bk k) ⁻¹' C k) := by
      intro s C hCm
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert ha,
            ← ih (fun k hk => hCm k (Finset.mem_insert_of_mem hk))]
        let U : Finset ℕ := t.biUnion Ik
        have hdisj : Disjoint (Ik a) U := by
          rw [Finset.disjoint_left]; intro x hxa hxt
          rcases Finset.mem_biUnion.mp hxt with ⟨b, hbt, hxb⟩
          have hne : a ≠ b := fun h => ha (h ▸ hbt)
          exact Finset.disjoint_left.mp (hIk_disj hne) hxa hxb
        have hind_raw := hZ_indep.indepFun_finset (Ik a) U hdisj hZ_meas
        let φ : (Ik a → ℝ) → ℝ := fun g => ∑ s : Ik a, g s
        let Sset : Set (U → ℝ) := {g | ∀ k : t,
          (∑ s ∈ (Ik k.1).attach, g ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩) ∈ C k.1}
        have hφ_m : Measurable φ :=
          Finset.measurable_sum _ fun s _ => @measurable_pi_apply (Ik a) (fun _ => ℝ) _ s
        have hSset_m : MeasurableSet Sset := by
          have heq : Sset = ⋂ k : t,
              (fun g : U → ℝ => ∑ s ∈ (Ik k.1).attach,
                g ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩) ⁻¹' C k.1 := by
            ext g; simp [Sset]
          rw [heq]
          refine MeasurableSet.iInter fun k => ?_
          have hsm : Measurable (fun g : U → ℝ => ∑ s ∈ (Ik k.1).attach,
              g ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩) :=
            Finset.measurable_sum _ fun s _ =>
              @measurable_pi_apply U (fun _ => ℝ) _ ⟨s.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, s.2⟩⟩
          exact hsm (hCm k.1 (Finset.mem_insert_of_mem k.2))
        have hpre1 : (Bk a) ⁻¹' C a = (fun ω (s : Ik a) => Z s ω) ⁻¹' (φ ⁻¹' C a) := by
          ext ω; simp only [Set.mem_preimage, φ, Bk, Finset.univ_eq_attach]
          rw [Finset.sum_attach (Ik a) (fun s => Z s ω)]
        have hpre2 : (⋂ k ∈ t, (Bk k) ⁻¹' C k) = (fun ω (s : U) => Z s ω) ⁻¹' Sset := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Sset]
          constructor
          · intro h k; convert h k.1 k.2 using 1; dsimp [Bk]; exact Finset.sum_attach (Ik k.1) (fun s => Z s ω)
          · intro h k hk; convert h ⟨k, hk⟩ using 1; dsimp [Bk]; exact (Finset.sum_attach (Ik k) (fun s => Z s ω)).symm
        rw [hpre1, hpre2]
        exact hind_raw.measure_inter_preimage_eq_mul (φ ⁻¹' C a) Sset
          (hφ_m (hCm a (Finset.mem_insert_self a t))) hSset_m
    rw [iIndepSet_iff]
    intro s f hf
    have hex : ∀ k : ℕ, k ∈ s → ∃ C : Set ℝ, MeasurableSet C ∧ f k = (Bk k) ⁻¹' C := by
      intro k hk
      have hfk := hf k hk
      have hgen : ∀ A : Set Ω, MeasurableSet[MeasurableSpace.generateFrom {E k}] A →
          ∃ C : Set ℝ, MeasurableSet C ∧ A = (Bk k) ⁻¹' C := by
        intro A hA
        induction hA with
        | basic A' hA' =>
          have hEq : A' = E k := hA'
          exact ⟨B k, hBm k, hEq ▸ hEB k⟩
        | empty => exact ⟨∅, MeasurableSet.empty, rfl⟩
        | compl A' _ ih =>
          rcases ih with ⟨C, hCm, hAC⟩
          exact ⟨Cᶜ, hCm.compl, by rw [hAC]; rfl⟩
        | iUnion g _ ih =>
          choose C hCm hgC using ih
          exact ⟨⋃ n, C n, MeasurableSet.iUnion hCm, by ext ω; simp [hgC]⟩
      exact hgen (f k) hfk
    classical
    let C : ℕ → Set ℝ := fun k =>
      if hk : k ∈ s then (hex k hk).choose else Set.univ
    have hCm : ∀ k ∈ s, MeasurableSet (C k) := fun k hk => by
      dsimp [C]; simp only [hk, ↓reduceDIte]; exact (hex k hk).choose_spec.1
    have hfeq : ∀ k ∈ s, f k = (Bk k) ⁻¹' C k := fun k hk => by
      dsimp [C]; simp only [hk, ↓reduceDIte]; exact (hex k hk).choose_spec.2
    have h1 : (⋂ k ∈ s, f k) = ⋂ k ∈ s, (Bk k) ⁻¹' C k :=
      Set.iInter₂_congr hfeq
    have h2 : ∏ k ∈ s, P (f k) = ∏ k ∈ s, P ((Bk k) ⁻¹' C k) :=
      Finset.prod_congr rfl fun k hk => by rw [hfeq k hk]
    rw [h1, h2]
    exact hprod_pre s C hCm
  have hEp_indep : iIndepSet Ep P :=
    hind_of_blocks Ep (fun k => Set.Ici (Real.sqrt (((Ik k).card : ℝ) / 3)))
      (fun _ => measurableSet_Ici) (fun _ => rfl)
  have hEm_indep : iIndepSet Em P :=
    hind_of_blocks Em (fun k => Set.Iic (-Real.sqrt (((Ik k).card : ℝ) / 3)))
      (fun _ => measurableSet_Iic) (fun _ => rfl)
  have hEp_inf : ∑' k : ℕ, P (Ep k) = ⊤ := by
    have hle : ∑' _k : ℕ, ENNReal.ofReal (1 / 48 : ℝ) ≤ ∑' k : ℕ, P (Ep k) :=
      tsum_le_tsum fun k => (block_tail_lower hindep hmeas hdist (hIk_ne k)).1
    have htop : ∑' _k : ℕ, ENNReal.ofReal (1 / 48 : ℝ) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
    exact top_unique (htop ▸ hle)
  have hEm_inf : ∑' k : ℕ, P (Em k) = ⊤ := by
    have hle : ∑' _k : ℕ, ENNReal.ofReal (1 / 48 : ℝ) ≤ ∑' k : ℕ, P (Em k) :=
      tsum_le_tsum fun k => (block_tail_lower hindep hmeas hdist (hIk_ne k)).2
    have htop : ∑' _k : ℕ, ENNReal.ofReal (1 / 48 : ℝ) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
    exact top_unique (htop ▸ hle)
  have hlim_meas : ∀ (E : ℕ → Set Ω), (∀ k, MeasurableSet (E k)) → MeasurableSet (limsup E atTop) :=
    fun E hE => by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
        MeasurableSet.iUnion fun _ => hE k
  have hae_Ep : ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ Ep k := by
    have h1 : P (limsup Ep atTop) = 1 :=
      measure_limsup_eq_one hEp_meas hEp_indep hEp_inf
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ᶠ k : ℕ in atTop, ω ∈ Ep k} = (limsup Ep atTop)ᶜ := by
      ext ω; simp [limsup_eq_iInf_iSup_of_nat, Filter.frequently_atTop]
    rw [hcompl, measure_compl (hlim_meas Ep hEp_meas) (measure_ne_top _ _), h1, measure_univ, tsub_self]
  have hae_Em : ∀ᵐ ω ∂P, ∃ᶠ k : ℕ in atTop, ω ∈ Em k := by
    have h1 : P (limsup Em atTop) = 1 :=
      measure_limsup_eq_one hEm_meas hEm_indep hEm_inf
    rw [ae_iff]
    have hcompl : {ω | ¬ ∃ᶠ k : ℕ in atTop, ω ∈ Em k} = (limsup Em atTop)ᶜ := by
      ext ω; simp [limsup_eq_iInf_iSup_of_nat, Filter.frequently_atTop]
    rw [hcompl, measure_compl (hlim_meas Em hEm_meas) (measure_ne_top _ _), h1, measure_univ, tsub_self]
  -- Chernoff upper bound on S_{t_k}: |S_{t_k}| ≤ t_k^(3/4) eventually a.s. (since t_k^(3/4) = o(√t_{k+1})!)
  let Ak : ℕ → Set Ω := fun k => {ω | ((tk k : ℝ) ^ (3 / 4 : ℝ)) ≤ |∑ s ∈ Finset.range (tk k), Z s ω|}
  have hAk_ne_top : ∑' k : ℕ, P (Ak k) ≠ ⊤ := by
    have hle : ∑' k : ℕ, P (Ak k) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4)) := by
      refine tsum_le_tsum fun k => ?_
      have ht_pos : 0 < tk k := htk_pos k
      have htR : (1 : ℝ) ≤ tk k := by exact_mod_cast ht_pos
      have ht0 : (0 : ℝ) < tk k := by linarith
      have hu2 : (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (tk k : ℝ) := by
        calc (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le htR (by norm_num)
          _ = tk k := Real.rpow_one _
          _ ≤ 2 * tk k := by linarith
      have hb := chernoff_abs_sum hZ_indep hZ_meas hZ_bd hZ_mean ht_pos
        (u := (tk k : ℝ) ^ (3 / 4 : ℝ)) (by positivity) hu2
      have heq : -(((tk k : ℝ) ^ (3 / 4 : ℝ)) ^ 2) / (4 * (tk k : ℝ)) =
          -((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4 := by
        rw [← Real.rpow_natCast ((tk k : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul ht0.le]
        push_cast
        rw [show -((tk k : ℝ) ^ ((3 / 4 : ℝ) * 2)) / (4 * (tk k : ℝ)) =
            -((tk k : ℝ) ^ ((3 / 4 : ℝ) * 2) / (tk k : ℝ)) / 4 by ring]
        rw [← Real.rpow_sub_one ht0.ne']
        congr 3; ring
      rwa [heq] at hb
    have hgeom : Summable (fun k : ℕ => 2 * (Real.exp (-(1 / 4 : ℝ))) ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left 2
    have htail : Summable (fun k : ℕ => 2 * Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4)) := by
      refine Summable.of_norm_bounded_eventually_nat hgeom ?_
      filter_upwards [eventually_ge_atTop 2] with k hk
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (k : ℝ) ≤ (tk k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (tk k : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (tk k : ℝ) from (Real.sqrt_eq_rpow _).symm]
        apply Real.le_sqrt_of_sq_le
        have h1 : ∀ n : ℕ, 2 ≤ n → n ^ 2 ≤ 3 ^ n := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm : m ≤ 1
            · interval_cases m <;> norm_num at hn
              omega
            · have hm2 : 2 ≤ m := by omega
              have hstep : (m + 1) ^ 2 ≤ 3 * m ^ 2 := by nlinarith
              calc (m + 1) ^ 2 ≤ 3 * m ^ 2 := hstep
                _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 (ih hm2)
                _ = 3 ^ (m + 1) := by ring
        have hnat : k ^ 2 ≤ 2 ^ (3 ^ k) := le_trans (h1 k hk) (Nat.lt_two_pow_self.le)
        exact_mod_cast hnat
      have hexp : Real.exp (-((tk k : ℝ) ^ (1 / 2 : ℝ)) / 4) ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) htail]
      exact ENNReal.ofReal_ne_top) hle
  have hae_Ak : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop,
      |∑ s ∈ Finset.range (tk k), Z s ω| ≤ (tk k : ℝ) ^ (3 / 4 : ℝ) := by
    have hbc : P (limsup Ak atTop) = 0 := measure_limsup_atTop_eq_zero hAk_ne_top
    have hnot : ∀ᵐ ω ∂P, ω ∉ limsup Ak atTop := by rw [ae_iff]; simpa using hbc
    filter_upwards [hnot] with ω hω
    have hnot_inf : ¬ ∀ N : ℕ, ∃ k ≥ N, ω ∈ Ak k := by
      intro hall; apply hω; rw [limsup_eq_iInf_iSup_of_nat]
      exact Set.mem_iInter.mpr fun N => by
        rcases hall N with ⟨k, hk, hmem⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hmem⟩⟩
    push Not at hnot_inf
    rcases hnot_inf with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (lt_of_not_ge (hN k hk)).le
  -- Combine into fracPost_no_selection!
  have hae_bal := ae_eventually_empBalanced hindep hmeas hdist
  filter_upwards [hae_bal, hae_Ep, hae_Em, hae_Ak] with ω hbalω hEpω hEmω hAkω
  have hbal_full : ∀ᶠ t : ℕ in atTop,
      0 < t ∧ 1 ≤ α * (t : ℝ) ∧ EmpBalanced (fun s : Fin t => Y s ω) := by
    have hαt : ∀ᶠ t : ℕ in atTop, 1 ≤ α * (t : ℝ) := by
      have : Tendsto (fun t : ℕ => α * (t : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hα
      exact (tendsto_atTop.mp this) 1
    filter_upwards [eventually_ge_atTop 1, hαt, hbalω] with t ht h1 hb
    exact ⟨ht, h1, hb⟩
  have htk_tendsto : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop,
      α * Real.log 2 * ((1 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ)) -
        (1 / 2 : ℝ) * Real.log (α * (tk (k + 1) : ℝ)) ≥ M := by
    intro M
    have hlog_div : Tendsto (fun x : ℝ => Real.log (α * x) / Real.sqrt x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun x : ℝ => Real.log α / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      refine Filter.Tendsto.congr' ?_ (by simpa using h2.add h1)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.log_mul hα.ne' hx.ne', add_div, Real.sqrt_eq_rpow]
      norm_num
    have hmain : Tendsto (fun x : ℝ =>
        α * Real.log 2 * ((1 / 4 : ℝ) * Real.sqrt x) - (1 / 2 : ℝ) * Real.log (α * x)) atTop atTop := by
      have hc : 0 < α * Real.log 2 / 4 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have heq : (fun x : ℝ => α * Real.log 2 * ((1 / 4 : ℝ) * Real.sqrt x) - (1 / 2 : ℝ) * Real.log (α * x)) =ᶠ[atTop]
          (fun x : ℝ => Real.sqrt x * (α * Real.log 2 / 4 - (1 / 2 : ℝ) * (Real.log (α * x) / Real.sqrt x))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp [hne]
      refine Filter.Tendsto.congr' heq.symm ?_
      refine Filter.Tendsto.atTop_mul_pos hc Real.tendsto_sqrt_atTop ?_
      have hsub := (tendsto_const_nhds (x := α * Real.log 2 / 4)).sub (hlog_div.const_mul (1 / 2))
      simpa [one_div] using hsub
    have hsub : Tendsto (fun k : ℕ => (tk (k + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (htk_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    exact (tendsto_atTop.mp (hmain.comp hsub)) M
  have hsum_split : ∀ k ω, ∑ s ∈ Finset.range (tk (k + 1)), Z s ω =
      ∑ s ∈ Finset.range (tk k), Z s ω + Bk k ω := by
    intro k ω
    have hle : tk k ≤ tk (k + 1) := (htk_mono (Nat.lt_succ_self k)).le
    have := Finset.sum_range_add_sum_Ico (fun s => Z s ω) hle
    exact this.symm
  have htk_ev : ∀ᶠ k : ℕ in atTop,
      (1 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) ≤
        Real.sqrt (((Ik k).card : ℝ) / 3) - (tk k : ℝ) ^ (3 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hcard_lo : (1 / 2 : ℝ) * (tk (k + 1) : ℝ) ≤ ((Ik k).card : ℝ) := by
      rw [hIk_card k]
      have hle : 2 * tk k ≤ tk (k + 1) := by
        dsimp [tk]
        have h3k : 3 ^ k ≥ 1 := Nat.one_le_pow k 3 (by norm_num)
        have : 3 ^ k + 1 ≤ 3 ^ (k + 1) := by
          rw [pow_succ]; omega
        calc 2 * 2 ^ (3 ^ k) = 2 ^ (3 ^ k + 1) := by ring
          _ ≤ 2 ^ (3 ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) this
      have hcast : ((tk (k + 1) - tk k : ℕ) : ℝ) = (tk (k + 1) : ℝ) - (tk k : ℝ) :=
        Nat.cast_sub (htk_mono (Nat.lt_succ_self k)).le
      rw [hcast]
      have hleR : 2 * (tk k : ℝ) ≤ (tk (k + 1) : ℝ) := by exact_mod_cast hle
      linarith
    have hsq_lo : (1 / 3 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) ≤ Real.sqrt (((Ik k).card : ℝ) / 3) := by
      rw [show (1 / 3 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) = Real.sqrt ((1 / 9 : ℝ) * (tk (k + 1) : ℝ)) by
        rw [Real.sqrt_mul (by norm_num)]; norm_num]
      apply Real.sqrt_le_sqrt; linarith
    have hsmall : (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 12 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) := by
      have h1 : (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) := by
        calc (tk k : ℝ) ^ (3 / 4 : ℝ) ≤ (tk k : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast htk_pos k) (by norm_num)
          _ = tk k := Real.rpow_one _
      have h2 : 12 * (tk k : ℝ) ≤ Real.sqrt (tk (k + 1) : ℝ) := by
        apply Real.le_sqrt_of_sq_le
        have hnat : 144 * (tk k) ^ 2 ≤ tk (k + 1) := by
          dsimp [tk]
          rw [show (2 ^ (3 ^ k)) ^ 2 = 2 ^ (2 * 3 ^ k) by rw [← pow_mul]; ring_nf]
          calc 144 * 2 ^ (2 * 3 ^ k) ≤ 2 ^ 8 * 2 ^ (2 * 3 ^ k) :=
                Nat.mul_le_mul_right _ (by norm_num)
            _ = 2 ^ (2 * 3 ^ k + 8) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ (3 ^ (k + 1)) := by
                apply Nat.pow_le_pow_right (by norm_num)
                have h3 : 27 ≤ 3 ^ k := by
                  calc 27 = 3 ^ 3 := by norm_num
                    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
                rw [pow_succ]; omega
        have : (12 * (tk k : ℝ)) ^ 2 = (144 * (tk k) ^ 2 : ℕ) := by push_cast; ring
        rw [this]; exact_mod_cast hnat
      linarith
    linarith
  refine fracPost_no_selection (fun _ => hα) hbal_full ?_ ?_
  · intro M
    have hfreq := hEpω.and_eventually (hAkω.and (htk_ev.and (htk_tendsto M)))
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    rcases hfreq N with ⟨k, hk, hmem, hak, hgr, hbig⟩
    refine ⟨tk (k + 1), ?_, ?_⟩
    · have h1 : k + 1 ≤ 3 ^ (k + 1) := by
        have := Nat.lt_pow_self (a := 3) (n := k + 1) (by norm_num)
        exact this.le
      have h2 : 3 ^ (k + 1) < tk (k + 1) := Nat.lt_two_pow_self
      omega
    · rw [← hwalk_eq, hsum_split]
      have hB_lo : Real.sqrt (((Ik k).card : ℝ) / 3) ≤ Bk k ω := hmem
      have hS_lo : -((tk k : ℝ) ^ (3 / 4 : ℝ)) ≤ ∑ s ∈ Finset.range (tk k), Z s ω :=
        (abs_le.mp hak).1
      have hwalk_lo : (1 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ) ≤
          ∑ s ∈ Finset.range (tk k), Z s ω + Bk k ω := by linarith
      have hlog2_nn : 0 ≤ α * Real.log 2 := mul_nonneg hα.le (Real.log_nonneg (by norm_num))
      nlinarith
  · intro M
    have hfreq := hEmω.and_eventually (hAkω.and (htk_ev.and (htk_tendsto M)))
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro N
    rcases hfreq N with ⟨k, hk, hmem, hak, hgr, hbig⟩
    refine ⟨tk (k + 1), ?_, ?_⟩
    · have h1 : k + 1 ≤ 3 ^ (k + 1) := by
        have := Nat.lt_pow_self (a := 3) (n := k + 1) (by norm_num)
        exact this.le
      have h2 : 3 ^ (k + 1) < tk (k + 1) := Nat.lt_two_pow_self
      omega
    · rw [← hwalk_eq, hsum_split]
      have hB_hi : Bk k ω ≤ -Real.sqrt (((Ik k).card : ℝ) / 3) := hmem
      have hS_hi : ∑ s ∈ Finset.range (tk k), Z s ω ≤ (tk k : ℝ) ^ (3 / 4 : ℝ) :=
        (abs_le.mp hak).2
      have hwalk_hi : ∑ s ∈ Finset.range (tk k), Z s ω + Bk k ω ≤
          -((1 / 4 : ℝ) * Real.sqrt (tk (k + 1) : ℝ)) := by linarith
      have hlog2_nn : 0 ≤ α * Real.log 2 := mul_nonneg hα.le (Real.log_nonneg (by norm_num))
      nlinarith

end JinFractional

#print axioms JinFractional.klDiv_eq_zero_iff
#print axioms JinFractional.klDiv_bounds_class1
#print axioms JinFractional.klDiv_bounds_class2
#print axioms JinFractional.fracPost_odds_bounds
#print axioms JinFractional.fracPost_no_selection
#print axioms JinFractional.fracPost_selects_class1
#print axioms JinFractional.ae_eventually_empBalanced
#print axioms JinFractional.fracPost_selects_class1_ae
#print axioms JinFractional.fracPost_no_selection_fixed_alpha_ae
