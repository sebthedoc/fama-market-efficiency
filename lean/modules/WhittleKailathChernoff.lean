import Mathlib

set_option autoImplicit false

/-!
# Wave 107 — Standalone Lean 4 Module `#50`: `WhittleKailathChernoff.lean`

Formal verification of the exact mathematical core of Carbon Flaw #5's fix in `T4PP-G2`
(`wave104-t4ppg2-spred-fixed/W104_SPRED_FIXED.md`): continuous-time innovation
Whittle–Kailath Chernoff / saddlepoint rate theory and the two-sided asymptotic sandwich
for the effective sample size `n_eff^Q(H; V) = 2 V² I_Q(V; H)`.

## Contents

1. **Section 1 — Exact Whittle–Kailath Chernoff & Saddlepoint Rate**
   - `eQ d₁ d₀ = (d₁ - d₀)² / (8 * (d₁ + d₀))`, `lambdaStar d₁ d₀ = (3 d₁ + d₀) / (4 (d₁ + d₀))`.
   - `psiQ lam d₁ d₀ = ((1 - lam) d₁ + lam d₀ - √((1 - lam) d₁² + lam d₀²)) / 2`.
   - `kQ d₁ d₀ = (d₁ - d₀)² / (4 * d₀)` (exact KL rate).
   - Nonnegativity `0 ≤ eQ d₁ d₀`, exact zero characterization `eQ d₁ d₀ = 0 ↔ d₁ = d₀`,
     positivity for `d₁ ≠ d₀`, symmetry, homogeneity, and `√c · √γ · √V` scaling.
   - `lambdaStar ∈ (1/4, 3/4)` and exact sum-of-squares identity
     `eQ d₁ d₀ + psiQ lam d₁ d₀ = (2 √((1 - lam) d₁² + lam d₀²) - (d₁ + d₀))² / (8 (d₁ + d₀))`,
     proving `-psiQ (lambdaStar d₁ d₀) d₁ d₀ = eQ d₁ d₀`, global optimality on `[0, 1]`,
     and uniqueness of the maximizer when `d₁ ≠ d₀`.
   - Exact relation to KL rate: `eQ d₁ d₀ = d₀ / (2 (d₁ + d₀)) * kQ d₁ d₀` and `eQ d₁ d₀ < kQ d₁ d₀ / 2`.

2. **Section 2 — Strict Monotonicity of `e_Q*(d₁, d₀)` in `|d₁ - d₀|`**
   - `eQ_eq_abs_diff`: `eQ d₁ d₀ = |d₁ - d₀|² / (8 * (d₁ + d₀))`.
   - `eQ_strictMono_abs_diff_fixed_sum`: for fixed positive sum `d₁ + d₀ = d₁' + d₀'`,
     `|d₁ - d₀| < |d₁' - d₀'| → eQ d₁ d₀ < eQ d₁' d₀'`.
   - `eQ_strictMono_abs_diff_sum_le`: for `0 < d₁' + d₀' ≤ d₁ + d₀`,
     `|d₁ - d₀| < |d₁' - d₀'| → eQ d₁ d₀ < eQ d₁' d₀'`.
   - `eQ_strictMono_above` and `eQ_strictAnti_below`: moving `d₁` strictly away from a fixed
     baseline `d₀ > 0` strictly increases `e_Q*(d₁, d₀)`.
   - `eQ_strictMono_abs_diff_same_side`: on the same side of `d₀`, `|d₁ - d₀| < |d₁' - d₀|`
     strictly implies `eQ d₁ d₀ < eQ d₁' d₀`.

3. **Section 3 — Two-Sided Asymptotic Sandwich for `n_eff^Q(H; V)`**
   - `dOf a γ V = √(a² + γ V)`.
   - `nEffQ a γ V H = γ² V² / (4 d(V)³) * (H - (1 - exp(-2 d(V) H)) / (2 d(V)))`.
   - `asympLead γ V H = (√γ * H / 4) * √V`.
   - `sandwichRatio a γ V H = nEffQ a γ V H / asympLead γ V H`.
   - `sandwichLB a γ V H = (1 + a² / (γ V))^(-3/2) * (1 - 1 / (2 H √(γ V)))`.
   - Exact factorization of `sandwichRatio` and exact proof that for all `a ≥ 0, γ > 0, V > 0, H > 0`:
     `sandwichLB a γ V H ≤ sandwichRatio a γ V H ≤ 1` (with strict upper bound `< 1`).
   - Equivalent multiplicative form on `nEffQ`, positivity `0 < nEffQ`, and Witness 5 (`a = 3/10, γ = 22`)
     specialization.
-/

namespace Fama.WhittleKailathChernoff

/-! ## Section 1: Exact Whittle–Kailath Chernoff & Saddlepoint Rate -/

/-- Exact Whittle–Kailath Chernoff exponent rate `e_Q*(d₁, d₀)`. -/
noncomputable def eQ (d₁ d₀ : ℝ) : ℝ :=
  (d₁ - d₀) ^ 2 / (8 * (d₁ + d₀))

/-- Unique optimal Chernoff tilt parameter `λ*(d₁, d₀)`. -/
noncomputable def lambdaStar (d₁ d₀ : ℝ) : ℝ :=
  (3 * d₁ + d₀) / (4 * (d₁ + d₀))

/-- Exact Whittle–Kailath Rényi / CGF rate `ψ_Q(λ; d₁, d₀)`. -/
noncomputable def psiQ (lam d₁ d₀ : ℝ) : ℝ :=
  ((1 - lam) * d₁ + lam * d₀ - Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2)) / 2

/-- Exact Kullback–Leibler rate `k_Q(d₁ ‖ d₀) = (d₁ - d₀)² / (4 d₀)`. -/
noncomputable def kQ (d₁ d₀ : ℝ) : ℝ :=
  (d₁ - d₀) ^ 2 / (4 * d₀)

/-- `e_Q*` is symmetric in `(d₁, d₀)`. -/
theorem eQ_symm (d₁ d₀ : ℝ) : eQ d₁ d₀ = eQ d₀ d₁ := by
  unfold eQ
  ring

/-- `e_Q*(d₁, d₀)` is nonnegative for all positive `d₁, d₀`. -/
theorem eQ_nonneg {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) : 0 ≤ eQ d₁ d₀ := by
  unfold eQ
  have hden : 0 < 8 * (d₁ + d₀) := by linarith
  exact div_nonneg (sq_nonneg (d₁ - d₀)) hden.le

/-- `e_Q*(d₁, d₀) = 0` if and only if `d₁ = d₀`, for all positive `d₁, d₀`. -/
theorem eQ_eq_zero_iff {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) :
    eQ d₁ d₀ = 0 ↔ d₁ = d₀ := by
  unfold eQ
  have hden : 8 * (d₁ + d₀) ≠ 0 := by linarith
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have h0 : d₁ - d₀ = 0 := sq_eq_zero_iff.mp h
      linarith
    · exact absurd h hden
  · intro heq
    left
    simp [heq]

/-- `e_Q*(d₁, d₀)` is strictly positive whenever `d₁, d₀ > 0` and `d₁ ≠ d₀`. -/
theorem eQ_pos_of_ne {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) (hne : d₁ ≠ d₀) :
    0 < eQ d₁ d₀ := by
  unfold eQ
  have hnum : 0 < (d₁ - d₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hden : 0 < 8 * (d₁ + d₀) := by linarith
  exact div_pos hnum hden

/-- Degree-1 positive homogeneity of `e_Q*`. -/
theorem eQ_homog {t : ℝ} (ht : 0 < t) (d₁ d₀ : ℝ) :
    eQ (t * d₁) (t * d₀) = t * eQ d₁ d₀ := by
  unfold eQ
  have hsub : t * d₁ - t * d₀ = t * (d₁ - d₀) := by ring
  have hadd : t * d₁ + t * d₀ = t * (d₁ + d₀) := by ring
  rw [hsub, hadd]
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]

/-- Asymptotic `√c · √γ · √V` scaling of `e_Q*` when `d₁ = √(c γ V)` and `d₀ = √(γ V)`. -/
theorem eQ_sqrt_scaling {c γ V : ℝ} (_hc : 0 < c) (hγ : 0 < γ) (hV : 0 < V) :
    eQ (Real.sqrt (c * γ * V)) (Real.sqrt (γ * V)) =
      (Real.sqrt c - 1) ^ 2 / (8 * (Real.sqrt c + 1)) * Real.sqrt γ * Real.sqrt V := by
  have h1 : Real.sqrt (c * γ * V) = Real.sqrt (γ * V) * Real.sqrt c := by
    rw [show c * γ * V = (γ * V) * c by ring, Real.sqrt_mul (mul_pos hγ hV).le c]
  have h2 : Real.sqrt (γ * V) = Real.sqrt (γ * V) * 1 := by ring
  have hpos : 0 < Real.sqrt (γ * V) := Real.sqrt_pos.mpr (mul_pos hγ hV)
  rw [h1]
  conv_lhs => arg 2; rw [h2]
  rw [eQ_homog hpos (Real.sqrt c) 1]
  rw [Real.sqrt_mul hγ.le V]
  unfold eQ
  ring

/-- The optimal tilt `λ*(d₁, d₀)` lies strictly inside `(1/4, 3/4)` for all `d₁, d₀ > 0`. -/
theorem lambdaStar_mem_Ioo {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) :
    (1 : ℝ) / 4 < lambdaStar d₁ d₀ ∧ lambdaStar d₁ d₀ < 3 / 4 := by
  unfold lambdaStar
  have hden : 0 < 4 * (d₁ + d₀) := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hden]
    linarith
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- Sum-of-squares gap identity between `e_Q*(d₁, d₀)` and `-ψ_Q(λ; d₁, d₀)`. -/
theorem eQ_add_psiQ_eq_sq {lam d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    eQ d₁ d₀ + psiQ lam d₁ d₀ =
      (2 * Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) - (d₁ + d₀)) ^ 2 /
        (8 * (d₁ + d₀)) := by
  unfold eQ psiQ
  have harg : 0 ≤ (1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2 := by
    have h1 : 0 ≤ (1 - lam) * d₁ ^ 2 := mul_nonneg (by linarith) (sq_nonneg d₁)
    have h2 : 0 ≤ lam * d₀ ^ 2 := mul_nonneg hlam0 (sq_nonneg d₀)
    linarith
  have hsq : (Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2)) ^ 2 =
      (1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2 := Real.sq_sqrt harg
  have hden : 8 * (d₁ + d₀) ≠ 0 := by linarith
  field_simp [hden]
  set S := Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2)
  have hS_eq : Real.sqrt (d₁ ^ 2 * (1 - lam) + d₀ ^ 2 * lam) = S := by
    dsimp [S]; congr 1; ring
  rw [hS_eq]
  have hpoly :
      (d₁ - d₀) ^ 2 + 4 * (d₁ + d₀) * ((1 - lam) * d₁ + lam * d₀) =
        4 * ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) + (d₁ + d₀) ^ 2 := by ring
  calc
    (d₁ - d₀) ^ 2 * 2 + 8 * (d₁ + d₀) * (d₁ * (1 - lam) + d₀ * lam - S)
        = 2 * ((d₁ - d₀) ^ 2 + 4 * (d₁ + d₀) * ((1 - lam) * d₁ + lam * d₀)) - 8 * (d₁ + d₀) * S := by
          ring
    _ = 2 * (4 * ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) + (d₁ + d₀) ^ 2) - 8 * (d₁ + d₀) * S := by
          rw [hpoly]
    _ = 2 * (4 * S ^ 2 + (d₁ + d₀) ^ 2) - 8 * (d₁ + d₀) * S := by
          rw [← hsq]
    _ = 2 * (S * 2 - (d₁ + d₀)) ^ 2 := by
          ring

/-- At `λ = λ*(d₁, d₀)`, the negated Rényi rate equals `e_Q*(d₁, d₀)` exactly. -/
theorem neg_psiQ_at_lambdaStar {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) :
    -psiQ (lambdaStar d₁ d₀) d₁ d₀ = eQ d₁ d₀ := by
  have ⟨hlo, hhi⟩ := lambdaStar_mem_Ioo hd₁ hd₀
  have hgap := eQ_add_psiQ_eq_sq hd₁ hd₀ (by linarith) (by linarith)
  have hsum_pos : 0 < d₁ + d₀ := by linarith
  have harg :
      (1 - lambdaStar d₁ d₀) * d₁ ^ 2 + lambdaStar d₁ d₀ * d₀ ^ 2 =
        ((d₁ + d₀) / 2) ^ 2 := by
    unfold lambdaStar
    have hden : 4 * (d₁ + d₀) ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [harg, Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (d₁ + d₀) / 2)] at hgap
  have hzero : 2 * ((d₁ + d₀) / 2) - (d₁ + d₀) = 0 := by ring
  rw [hzero] at hgap
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hgap
  linarith

/-- Global optimality: `-ψ_Q(λ; d₁, d₀) ≤ e_Q*(d₁, d₀)` for all `λ ∈ [0, 1]`. -/
theorem neg_psiQ_le_eQ {lam d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    -psiQ lam d₁ d₀ ≤ eQ d₁ d₀ := by
  have hgap := eQ_add_psiQ_eq_sq hd₁ hd₀ hlam0 hlam1
  have hden : 0 < 8 * (d₁ + d₀) := by linarith
  have hnn : 0 ≤ eQ d₁ d₀ + psiQ lam d₁ d₀ := by
    rw [hgap]
    exact div_nonneg (sq_nonneg _) hden.le
  linarith

/-- Uniqueness of the optimal Chernoff tilt `λ*` whenever `d₁ ≠ d₀`. -/
theorem neg_psiQ_eq_eQ_iff {lam d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) (hne : d₁ ≠ d₀)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    -psiQ lam d₁ d₀ = eQ d₁ d₀ ↔ lam = lambdaStar d₁ d₀ := by
  constructor
  · intro heq
    have hgap := eQ_add_psiQ_eq_sq hd₁ hd₀ hlam0 hlam1
    have hsum_pos : 0 < d₁ + d₀ := by linarith
    have hzero_div :
        (2 * Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) - (d₁ + d₀)) ^ 2 /
          (8 * (d₁ + d₀)) = 0 := by
      linarith
    have hden_ne : 8 * (d₁ + d₀) ≠ 0 := by linarith
    have hsq_zero : (2 * Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) - (d₁ + d₀)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero_div).resolve_right hden_ne
    have hsqrt_eq : Real.sqrt ((1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2) = (d₁ + d₀) / 2 := by
      have hlin := sq_eq_zero_iff.mp hsq_zero
      linarith
    have harg_nn : 0 ≤ (1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2 := by
      have h1 : 0 ≤ (1 - lam) * d₁ ^ 2 := mul_nonneg (by linarith) (sq_nonneg d₁)
      have h2 : 0 ≤ lam * d₀ ^ 2 := mul_nonneg hlam0 (sq_nonneg d₀)
      linarith
    have harg_eq : (1 - lam) * d₁ ^ 2 + lam * d₀ ^ 2 = ((d₁ + d₀) / 2) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt harg_nn]
    have hdiff_ne : d₁ - d₀ ≠ 0 := sub_ne_zero.mpr hne
    have hsum_ne : d₁ + d₀ ≠ 0 := hsum_pos.ne'
    unfold lambdaStar
    have hden4 : 4 * (d₁ + d₀) ≠ 0 := by linarith
    field_simp [hden4]
    have hmul : 4 * (lam * (d₁ + d₀)) * (d₁ - d₀) = (3 * d₁ + d₀) * (d₁ - d₀) := by
      nlinarith [harg_eq]
    have := mul_right_cancel₀ hdiff_ne hmul
    linarith
  · rintro rfl
    exact neg_psiQ_at_lambdaStar hd₁ hd₀

/-- Exact relation between the Chernoff rate `e_Q*` and the KL rate `k_Q`. -/
theorem eQ_eq_ratio_mul_kQ {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) :
    eQ d₁ d₀ = d₀ / (2 * (d₁ + d₀)) * kQ d₁ d₀ := by
  unfold eQ kQ
  have h1 : d₀ ≠ 0 := hd₀.ne'
  have h2 : d₁ + d₀ ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- The Chernoff rate is strictly below half the KL rate when `d₁ ≠ d₀`. -/
theorem eQ_lt_half_kQ {d₁ d₀ : ℝ} (hd₁ : 0 < d₁) (hd₀ : 0 < d₀) (hne : d₁ ≠ d₀) :
    eQ d₁ d₀ < kQ d₁ d₀ / 2 := by
  rw [eQ_eq_ratio_mul_kQ hd₁ hd₀]
  have hk_pos : 0 < kQ d₁ d₀ := by
    unfold kQ
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)
  have hratio_lt : d₀ / (2 * (d₁ + d₀)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  nlinarith

/-! ## Section 2: Strict Monotonicity of `e_Q*(d₁, d₀)` in `|d₁ - d₀|` -/

/-- Rewriting `e_Q*(d₁, d₀)` explicitly in terms of `|d₁ - d₀|`. -/
theorem eQ_eq_abs_diff (d₁ d₀ : ℝ) :
    eQ d₁ d₀ = |d₁ - d₀| ^ 2 / (8 * (d₁ + d₀)) := by
  unfold eQ
  rw [sq_abs]

/-- Strict monotonicity in `|d₁ - d₀|` when the positive sum `d₁ + d₀` is fixed. -/
theorem eQ_strictMono_abs_diff_fixed_sum {d₁ d₀ d₁' d₀' : ℝ}
    (hd₁ : 0 < d₁) (hd₀ : 0 < d₀)
    (hsum : d₁ + d₀ = d₁' + d₀')
    (habs : |d₁ - d₀| < |d₁' - d₀'|) :
    eQ d₁ d₀ < eQ d₁' d₀' := by
  rw [eQ_eq_abs_diff d₁ d₀, eQ_eq_abs_diff d₁' d₀', ← hsum]
  have hden : 0 < 8 * (d₁ + d₀) := by linarith
  have hsq : |d₁ - d₀| ^ 2 < |d₁' - d₀'| ^ 2 := by
    nlinarith [abs_nonneg (d₁ - d₀)]
  exact div_lt_div_of_pos_right hsq hden

/-- Strict monotonicity in `|d₁ - d₀|` whenever `0 < d₁' + d₀' ≤ d₁ + d₀`. -/
theorem eQ_strictMono_abs_diff_sum_le {d₁ d₀ d₁' d₀' : ℝ}
    (hd₁' : 0 < d₁') (hd₀' : 0 < d₀')
    (hsum : d₁' + d₀' ≤ d₁ + d₀)
    (habs : |d₁ - d₀| < |d₁' - d₀'|) :
    eQ d₁ d₀ < eQ d₁' d₀' := by
  rw [eQ_eq_abs_diff d₁ d₀, eQ_eq_abs_diff d₁' d₀']
  have hden' : 0 < 8 * (d₁' + d₀') := by linarith
  have hden : 0 < 8 * (d₁ + d₀) := by linarith
  have hsq : |d₁ - d₀| ^ 2 < |d₁' - d₀'| ^ 2 := by
    nlinarith [abs_nonneg (d₁ - d₀)]
  have hstep1 : |d₁ - d₀| ^ 2 / (8 * (d₁ + d₀)) ≤ |d₁ - d₀| ^ 2 / (8 * (d₁' + d₀')) := by
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden' (by linarith)
  have hstep2 : |d₁ - d₀| ^ 2 / (8 * (d₁' + d₀')) < |d₁' - d₀'| ^ 2 / (8 * (d₁' + d₀')) :=
    div_lt_div_of_pos_right hsq hden'
  linarith

/-- Strict monotonicity in `d₁` above the baseline `d₀ > 0`. -/
theorem eQ_strictMono_above {d₀ d₁ d₁' : ℝ} (hd₀ : 0 < d₀) (h1 : d₀ ≤ d₁) (hlt : d₁ < d₁') :
    eQ d₁ d₀ < eQ d₁' d₀ := by
  unfold eQ
  have hden1 : 0 < 8 * (d₁ + d₀) := by linarith
  have hden2 : 0 < 8 * (d₁' + d₀) := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hnum : (d₁' - d₀) ^ 2 * (d₁ + d₀) - (d₁ - d₀) ^ 2 * (d₁' + d₀) =
      (d₁' - d₁) * ((d₁' * d₁ - d₀ ^ 2) + d₀ * ((d₁ - d₀) + (d₁' - d₀))) := by ring
  have hfac_pos : 0 < (d₁' * d₁ - d₀ ^ 2) + d₀ * ((d₁ - d₀) + (d₁' - d₀)) := by nlinarith
  nlinarith

/-- Strict antitonicity in `d₁` below the baseline `d₀` (increasing `|d₁ - d₀|`). -/
theorem eQ_strictAnti_below {d₀ d₁ d₁' : ℝ} (hd₁' : 0 < d₁') (hlt : d₁' < d₁) (h1 : d₁ ≤ d₀) :
    eQ d₁ d₀ < eQ d₁' d₀ := by
  apply eQ_strictMono_abs_diff_sum_le hd₁' (by linarith) (by linarith)
  rw [abs_of_nonpos (by linarith : d₁ - d₀ ≤ 0), abs_of_nonpos (by linarith : d₁' - d₀ ≤ 0)]
  linarith

/-- Strict monotonicity in `|d₁ - d₀|` for any two positive points on the same side of `d₀`. -/
theorem eQ_strictMono_abs_diff_same_side {d₀ d₁ d₁' : ℝ}
    (hd₀ : 0 < d₀) (_hd₁ : 0 < d₁) (hd₁' : 0 < d₁')
    (hsame : 0 ≤ (d₁ - d₀) * (d₁' - d₀))
    (habs : |d₁ - d₀| < |d₁' - d₀|) :
    eQ d₁ d₀ < eQ d₁' d₀ := by
  by_cases heq : d₁ = d₀
  · rw [heq, (eQ_eq_zero_iff hd₀ hd₀).mpr rfl]
    have hne' : d₁' ≠ d₀ := by
      intro h
      rw [heq, h] at habs
      exact lt_irrefl _ habs
    exact eQ_pos_of_ne hd₁' hd₀ hne'
  by_cases h1 : d₀ ≤ d₁
  · have hgt : 0 < d₁ - d₀ := by
      have : d₀ < d₁ := lt_of_le_of_ne h1 (Ne.symm heq)
      linarith
    have h2 : d₀ ≤ d₁' := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hlt : d₁ < d₁' := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at habs
      linarith
    exact eQ_strictMono_above hd₀ h1 hlt
  · push Not at h1
    have h2 : d₁' ≤ d₀ := by
      by_contra hgt
      push Not at hgt
      nlinarith
    have hlt : d₁' < d₁ := by
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at habs
      linarith
    exact eQ_strictAnti_below hd₁' hlt h1.le

/-! ## Section 3: Two-Sided Asymptotic Sandwich for `n_eff^Q(H; V)` -/

/-- Effective continuous-time innovation decay rate `d(V) = √(a² + γ V)`. -/
noncomputable def dOf (a γ V : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + γ * V)

/-- Exact continuous-time effective sample size `n_eff^Q(H; V) = 2 V² I_Q(V; H)`. -/
noncomputable def nEffQ (a γ V H : ℝ) : ℝ :=
  γ ^ 2 * V ^ 2 / (4 * (dOf a γ V) ^ 3) *
    (H - (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V))

/-- Asymptotic leading term `(√γ · H / 4) · √V`. -/
noncomputable def asympLead (γ V H : ℝ) : ℝ :=
  (Real.sqrt γ * H / 4) * Real.sqrt V

/-- Ratio `n_eff^Q(H; V) / ((√γ · H / 4) · √V)`. -/
noncomputable def sandwichRatio (a γ V H : ℝ) : ℝ :=
  nEffQ a γ V H / asympLead γ V H

/-- Analytic lower-bound factor `(1 + a²/(γ V))^(-3/2) * (1 - 1 / (2 H √(γ V)))`. -/
noncomputable def sandwichLB (a γ V H : ℝ) : ℝ :=
  (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) * (1 - 1 / (2 * H * Real.sqrt (γ * V)))

/-- Positivity of `d(V) = √(a² + γ V)` for `γ, V > 0`. -/
theorem dOf_pos {a γ V : ℝ} (hγ : 0 < γ) (hV : 0 < V) : 0 < dOf a γ V := by
  unfold dOf
  exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg a])

/-- Monotonicity lower bound `√(γ V) ≤ d(V)`. -/
theorem sqrt_mul_le_dOf (a γ V : ℝ) : Real.sqrt (γ * V) ≤ dOf a γ V := by
  unfold dOf
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])

/-- Positivity of the asymptotic leading term `(√γ · H / 4) · √V`. -/
theorem asympLead_pos {γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    0 < asympLead γ V H := by
  unfold asympLead
  have h1 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have h2 : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  positivity

/-- Algebraic identity equating `(1 + a²/(γ V))^(-3/2)` to `(√(γ V) / d(V))³`. -/
theorem rpow_neg_three_halves_eq {a γ V : ℝ} (hγ : 0 < γ) (hV : 0 < V) :
    (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) =
      (Real.sqrt (γ * V)) ^ 3 / (dOf a γ V) ^ 3 := by
  have hgV : 0 < γ * V := mul_pos hγ hV
  have hbase_eq : 1 + a ^ 2 / (γ * V) = (a ^ 2 + γ * V) / (γ * V) := by
    field_simp [hgV.ne']
    ring
  have hbase_pos : 0 < (a ^ 2 + γ * V) / (γ * V) := by
    exact div_pos (by nlinarith [sq_nonneg a]) hgV
  rw [hbase_eq]
  rw [show (-(3 : ℝ) / 2) = -(((3 : ℕ) : ℝ) / 2) by norm_num]
  rw [Real.rpow_neg hbase_pos.le]
  have hhalf : ((a ^ 2 + γ * V) / (γ * V)) ^ (((3 : ℕ) : ℝ) / 2) =
      (Real.sqrt ((a ^ 2 + γ * V) / (γ * V))) ^ 3 := by
    rw [show (((3 : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num]
    rw [Real.rpow_mul hbase_pos.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hhalf, Real.sqrt_div (by nlinarith [sq_nonneg a]), div_pow, inv_div]
  rfl

/-- `(1 + a²/(γ V))^(-3/2)` is strictly positive for `γ, V > 0`. -/
theorem rpow_neg_three_halves_pos {a γ V : ℝ} (hγ : 0 < γ) (hV : 0 < V) :
    0 < (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) := by
  rw [rpow_neg_three_halves_eq hγ hV]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr (mul_pos hγ hV)) 3) (pow_pos (dOf_pos hγ hV) 3)

/-- `(1 + a²/(γ V))^(-3/2) ≤ 1` for all `a : ℝ` and `γ, V > 0`. -/
theorem rpow_neg_three_halves_le_one {a γ V : ℝ} (hγ : 0 < γ) (hV : 0 < V) :
    (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) ≤ 1 := by
  rw [rpow_neg_three_halves_eq hγ hV]
  have hd_pos : 0 < dOf a γ V := dOf_pos hγ hV
  have hle : Real.sqrt (γ * V) ≤ dOf a γ V := sqrt_mul_le_dOf a γ V
  have hpow_le : (Real.sqrt (γ * V)) ^ 3 ≤ (dOf a γ V) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 3
  exact (div_le_one (pow_pos hd_pos 3)).mpr hpow_le

/-- Exact factorization of `sandwichRatio` into the spectral factor and transient factor. -/
theorem sandwichRatio_eq_factor {a γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichRatio a γ V H =
      (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) *
        (1 - (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H)) := by
  unfold sandwichRatio nEffQ asympLead
  rw [rpow_neg_three_halves_eq hγ hV]
  have hd_pos : 0 < dOf a γ V := dOf_pos hγ hV
  have hsg_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hsgV_eq : Real.sqrt (γ * V) = Real.sqrt γ * Real.sqrt V := Real.sqrt_mul hγ.le V
  rw [hsgV_eq]
  have hsg_sq : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsV_sq : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV.le
  have hd_ne : dOf a γ V ≠ 0 := hd_pos.ne'
  have hsg_ne : Real.sqrt γ ≠ 0 := hsg_pos.ne'
  have hsV_ne : Real.sqrt V ≠ 0 := hsV_pos.ne'
  have hH_ne : H ≠ 0 := hH.ne'
  field_simp [hd_ne, hsg_ne, hsV_ne, hH_ne]
  rw [show γ ^ 2 = (Real.sqrt γ) ^ 4 by nlinarith [hsg_sq]]
  rw [show V ^ 2 = (Real.sqrt V) ^ 4 by nlinarith [hsV_sq]]
  ring

/-- Elementary exponential bound: `1 - exp(-x) < x` for all `x > 0`. -/
private lemma one_sub_exp_neg_lt_self {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) < x := by
  have h : 1 + (-x) < Real.exp (-x) := Real.add_one_lt_exp (by linarith : -x ≠ 0) |> fun h => by linarith
  linarith

/-- Elementary exponential bound: `0 < 1 - exp(-x) < 1` for all `x > 0`. -/
private lemma one_sub_exp_neg_mem_Ioo {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) < 1 := by
  constructor
  · have : Real.exp (-x) < 1 := by
      simpa using Real.exp_lt_exp.mpr (by linarith : -x < 0)
    linarith
  · have : 0 < Real.exp (-x) := Real.exp_pos (-x)
    linarith

/-- Strict lower bound of the exact sandwich: `sandwichLB ≤ sandwichRatio`. -/
theorem sandwich_lower_bound {a γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichLB a γ V H ≤ sandwichRatio a γ V H := by
  rw [sandwichRatio_eq_factor hγ hV hH]
  unfold sandwichLB
  have hfac_pos : 0 < (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) :=
    rpow_neg_three_halves_pos hγ hV
  have hd_pos : 0 < dOf a γ V := dOf_pos hγ hV
  have hx0_pos : 0 < 2 * H * Real.sqrt (γ * V) := by
    have := Real.sqrt_pos.mpr (mul_pos hγ hV)
    positivity
  have hx_pos : 0 < 2 * dOf a γ V * H := by positivity
  have hx0_le_x : 2 * H * Real.sqrt (γ * V) ≤ 2 * dOf a γ V * H := by
    have hle := sqrt_mul_le_dOf a γ V
    nlinarith
  have hnum_lt : 1 - Real.exp (-2 * dOf a γ V * H) < 1 := by
    have harg : -2 * dOf a γ V * H = -(2 * dOf a γ V * H) := by ring
    rw [harg]
    exact (one_sub_exp_neg_mem_Ioo hx_pos).2
  have hstep1 : (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H) ≤
      1 / (2 * dOf a γ V * H) :=
    div_le_div_of_nonneg_right hnum_lt.le hx_pos.le
  have hstep2 : 1 / (2 * dOf a γ V * H) ≤ 1 / (2 * H * Real.sqrt (γ * V)) :=
    div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hx0_pos hx0_le_x
  have htrans : 1 - 1 / (2 * H * Real.sqrt (γ * V)) ≤
      1 - (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H) := by linarith
  exact mul_le_mul_of_nonneg_left htrans hfac_pos.le

/-- Strict upper bound of the exact sandwich: `sandwichRatio < 1`. -/
theorem sandwich_upper_strict {a γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichRatio a γ V H < 1 := by
  rw [sandwichRatio_eq_factor hγ hV hH]
  have hfac_pos : 0 < (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) :=
    rpow_neg_three_halves_pos hγ hV
  have hfac_le : (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) ≤ 1 :=
    rpow_neg_three_halves_le_one hγ hV
  have hx_pos : 0 < 2 * dOf a γ V * H := by
    have := dOf_pos (a := a) hγ hV
    positivity
  have hnum_pos : 0 < 1 - Real.exp (-2 * dOf a γ V * H) := by
    have harg : -2 * dOf a γ V * H = -(2 * dOf a γ V * H) := by ring
    rw [harg]
    exact (one_sub_exp_neg_mem_Ioo hx_pos).1
  have hdiv_pos : 0 < (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H) :=
    div_pos hnum_pos hx_pos
  have htrans_lt : 1 - (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H) < 1 := by
    linarith
  nlinarith

/-- Non-strict upper bound of the exact sandwich: `sandwichRatio ≤ 1`. -/
theorem sandwich_upper_bound {a γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichRatio a γ V H ≤ 1 :=
  (sandwich_upper_strict hγ hV hH).le

/-- Combined two-sided asymptotic sandwich theorem for all positive parameters. -/
theorem sandwich_bounds {a γ V H : ℝ} (_ha : 0 < a) (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichLB a γ V H ≤ sandwichRatio a γ V H ∧ sandwichRatio a γ V H ≤ 1 :=
  ⟨sandwich_lower_bound (a := a) hγ hV hH, sandwich_upper_bound (a := a) hγ hV hH⟩

/-- Strict positivity of `n_eff^Q(H; V)` for all `γ, V, H > 0`. -/
theorem nEffQ_pos {a γ V H : ℝ} (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    0 < nEffQ a γ V H := by
  have hratio_pos : 0 < sandwichRatio a γ V H := by
    rw [sandwichRatio_eq_factor hγ hV hH]
    have hfac_pos : 0 < (1 + a ^ 2 / (γ * V)) ^ (-(3 : ℝ) / 2) :=
      rpow_neg_three_halves_pos hγ hV
    have hx_pos : 0 < 2 * dOf a γ V * H := by
      have := dOf_pos (a := a) hγ hV
      positivity
    have hlt : 1 - Real.exp (-2 * dOf a γ V * H) < 2 * dOf a γ V * H := by
      have harg : -2 * dOf a γ V * H = -(2 * dOf a γ V * H) := by ring
      rw [harg]
      exact one_sub_exp_neg_lt_self hx_pos
    have hdiv_lt : (1 - Real.exp (-2 * dOf a γ V * H)) / (2 * dOf a γ V * H) < 1 :=
      (div_lt_one hx_pos).mpr hlt
    exact mul_pos hfac_pos (by linarith)
  have hlead_pos : 0 < asympLead γ V H := asympLead_pos hγ hV hH
  have : nEffQ a γ V H = sandwichRatio a γ V H * asympLead γ V H := by
    unfold sandwichRatio
    exact (div_mul_cancel₀ _ hlead_pos.ne').symm
  rw [this]
  exact mul_pos hratio_pos hlead_pos

/-- Multiplicative form of the asymptotic sandwich directly on `n_eff^Q(H; V)`. -/
theorem sandwich_nEffQ_bounds {a γ V H : ℝ}
    (ha : 0 < a) (hγ : 0 < γ) (hV : 0 < V) (hH : 0 < H) :
    sandwichLB a γ V H * asympLead γ V H ≤ nEffQ a γ V H ∧
      nEffQ a γ V H ≤ asympLead γ V H := by
  have ⟨hlb, hub⟩ := sandwich_bounds ha hγ hV hH
  have hlead_pos : 0 < asympLead γ V H := asympLead_pos hγ hV hH
  have heq : nEffQ a γ V H = sandwichRatio a γ V H * asympLead γ V H := by
    unfold sandwichRatio
    exact (div_mul_cancel₀ _ hlead_pos.ne').symm
  rw [heq]
  constructor
  · exact mul_le_mul_of_nonneg_right hlb hlead_pos.le
  · nlinarith

/-- Witness 5 canonical parameter `a = 3/10`. -/
noncomputable def w5_a : ℝ := 3 / 10

/-- Witness 5 canonical parameter `γ = 22`. -/
def w5_gamma : ℝ := 22

/-- Specialization of the exact two-sided asymptotic sandwich to Witness 5 (`a = 0.3, γ = 22`). -/
theorem witness5_sandwich_bounds {V H : ℝ} (hV : 0 < V) (hH : 0 < H) :
    sandwichLB w5_a w5_gamma V H ≤ sandwichRatio w5_a w5_gamma V H ∧
      sandwichRatio w5_a w5_gamma V H ≤ 1 :=
  sandwich_bounds (by unfold w5_a; norm_num) (by unfold w5_gamma; norm_num) hV hH

end Fama.WhittleKailathChernoff
