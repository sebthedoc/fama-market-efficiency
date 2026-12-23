import Mathlib

set_option autoImplicit false

/-!
# Duncan–Kailath Causal Beta Reduction & Lyapunov Fisher-Rate Core (Lean Module #45)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the algebraic
cores for `T4PP-G1` and `T4PP-G2`:

1. **Causal vs. Two-Sided Smoother β Ratio Reduction (`T4PP-G1`):**
   - Exact Pythagorean decomposition `β_two_sided² = β_causal² + β_future²`.
   - Inequality `β_causal² ≤ β_two_sided²` (strict when `β_future ≠ 0`).
   - Exact ratio contraction `β_causal / α ≤ β_two_sided / α` for `α > 0`.
   - Causal share + future share = 1.
   - Witness 5 anchors (`β_1p_causal ≈ 0.306873`, `β_1p_twosided ≈ 0.859109`,
     `α_1p ≈ 0.420599`): future share `> 87.2%` and `β_twosided / β_causal > 2.79`.

2. **Conditional Kalman–Bucy Riccati Equation & 2×2 Lyapunov Fisher Rate (`T4PP-G2`):**
   - Closed-form steady-state variance
     `riccatiP a σ_z b_v Σ V = (-a σ_z² + σ_z √(a² σ_z² + b_v² V Σ)) / b_v²`.
   - Exact algebraic Riccati identity: `(b_v² / σ_z²) P(V)² + 2 a P(V) - V Σ = 0`.
   - Strict positivity and strict monotonicity of `P(V)` in `V` for `b_v > 0, Σ > 0`.
   - Exact 2×2 sensitivity Lyapunov solution `(S₁₁, S₁₂, S₂₂)` satisfying all
     three matrix Lyapunov equations `A S + S Aᵀ + Q = 0` identically.
   - Closed-form Duncan–Kailath conditional Fisher information rate:
     `i_Q(V) = (b_v² / σ_z²) * S₂₂`
     `= (b_v² (k'_V)² / (2 d)) * (1 - u + u² / 2)` where `u = b_v k_V / d`.
   - Uniform strict positivity factor: `1 - u + u² / 2 ≥ 1 / 2 > 0` for all `u ∈ ℝ`.
   - **Exact invariance theorem:** `i_Q(V) = 0 ↔ P'(V) = 0` (and `i_Q(V) > 0 ↔ P'(V) ≠ 0`).
   - **Effective sample size:** `n_eff^Q(t) = 2 V² i_Q(V) t`, vanishing identically
     iff `P'(V) = 0` (or `b_v = 0`, the strictly `Q`-invisible regime).

3. **`w_g = 0⁺` Quartic Root Uniqueness Core (`T4PP-G1`):**
   - For any quartic `q(u) = c₄ u⁴ + c₃ u³ + c₂ u² + c₁ u + c₀` with `c₄ > 0`,
     `c₃ ≥ 0`, `c₂ ≥ 0`, `c₁ ≥ 0`, `c₀ < 0`: strict monotonicity on `(0, ∞)` and
     exact **existence and uniqueness** of a positive root `∃! u, 0 < u ∧ q u = 0`.
   - Extended Descartes single-sign-change uniqueness for `c₄ > 0, c₃ ≥ 0, c₂ ≥ 0,
     c₁ ≤ 0, c₀ < 0` via strict monotonicity of `q(u) / u²`.
   - Concrete Witness 5 quartic uniqueness instance.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.DuncanKailathCausal

/-! ## Section 1: Causal vs. Two-Sided β Ratio Reduction -/

/-- Exact variance decomposition `β_two_sided² = β_causal² + β_future²`. -/
def betaTwoSidedSq (β_c β_f : ℝ) : ℝ :=
  β_c ^ 2 + β_f ^ 2

/-- Causal variance share `β_c² / (β_c² + β_f²)`. -/
noncomputable def causalShare (β_c β_f : ℝ) : ℝ :=
  β_c ^ 2 / betaTwoSidedSq β_c β_f

/-- Future-flow variance share `β_f² / (β_c² + β_f²)`. -/
noncomputable def futureShare (β_c β_f : ℝ) : ℝ :=
  β_f ^ 2 / betaTwoSidedSq β_c β_f

/-- **Causal β² Reduction:** `β_causal² ≤ β_two_sided²` unconditionally. -/
theorem beta_causal_sq_le_two_sided_sq (β_c β_f : ℝ) :
    β_c ^ 2 ≤ betaTwoSidedSq β_c β_f := by
  unfold betaTwoSidedSq
  nlinarith [sq_nonneg β_f]

/-- Strict reduction whenever the future-flow smoother component is nonzero. -/
theorem beta_causal_sq_lt_two_sided_sq {β_c β_f : ℝ} (hf : β_f ≠ 0) :
    β_c ^ 2 < betaTwoSidedSq β_c β_f := by
  unfold betaTwoSidedSq
  nlinarith [sq_pos_of_ne_zero hf]

/-- Amplitude reduction: for `β_c ≥ 0` and `β_t = √(β_c² + β_f²)`, `β_c ≤ β_t`. -/
theorem beta_causal_le_two_sided {β_c β_f : ℝ} (hc : 0 ≤ β_c) :
    β_c ≤ Real.sqrt (betaTwoSidedSq β_c β_f) := by
  calc β_c = Real.sqrt (β_c ^ 2) := (Real.sqrt_sq hc).symm
    _ ≤ Real.sqrt (betaTwoSidedSq β_c β_f) :=
      Real.sqrt_le_sqrt (beta_causal_sq_le_two_sided_sq β_c β_f)

/-- Strict amplitude reduction when `β_c ≥ 0` and `β_f ≠ 0`. -/
theorem beta_causal_lt_two_sided {β_c β_f : ℝ} (hc : 0 ≤ β_c) (hf : β_f ≠ 0) :
    β_c < Real.sqrt (betaTwoSidedSq β_c β_f) := by
  calc β_c = Real.sqrt (β_c ^ 2) := (Real.sqrt_sq hc).symm
    _ < Real.sqrt (betaTwoSidedSq β_c β_f) :=
      Real.sqrt_lt_sqrt (sq_nonneg β_c) (beta_causal_sq_lt_two_sided_sq hf)

/-- **Ratio contraction:** `β_causal / α ≤ β_two_sided / α` for any `α > 0`. -/
theorem beta_over_alpha_reduction {α β_c β_f : ℝ} (hα : 0 < α) (hc : 0 ≤ β_c) :
    β_c / α ≤ Real.sqrt (betaTwoSidedSq β_c β_f) / α :=
  div_le_div_of_nonneg_right (beta_causal_le_two_sided hc) (le_of_lt hα)

/-- Exact partition of variance: `causalShare + futureShare = 1`. -/
theorem causal_plus_future_share_eq_one {β_c β_f : ℝ}
    (hne : betaTwoSidedSq β_c β_f ≠ 0) :
    causalShare β_c β_f + futureShare β_c β_f = 1 := by
  unfold causalShare futureShare betaTwoSidedSq at *
  field_simp

/-- Both shares lie in `[0, 1]`. -/
theorem causalShare_mem_Icc (β_c β_f : ℝ) :
    0 ≤ causalShare β_c β_f ∧ causalShare β_c β_f ≤ 1 := by
  unfold causalShare
  constructor
  · exact div_nonneg (sq_nonneg β_c) (by unfold betaTwoSidedSq; positivity)
  · by_cases h : betaTwoSidedSq β_c β_f = 0
    · simp [h]
    · have hp : 0 < betaTwoSidedSq β_c β_f :=
        lt_of_le_of_ne (by unfold betaTwoSidedSq; positivity) (Ne.symm h)
      exact (div_le_one hp).mpr (beta_causal_sq_le_two_sided_sq β_c β_f)

/-! ### Witness 5 Causal vs. Two-Sided Rational Anchors -/

noncomputable def w5_alpha_1p : ℝ := 420599195166 / 1000000000000
noncomputable def w5_beta_1p_causal : ℝ := 306872826615 / 1000000000000
noncomputable def w5_beta_1p_twosided : ℝ := 859108967743 / 1000000000000

/-- Witness 5 causal share of `β_1p²` is `< 12.8%` (future flow carries `> 87.2%`). -/
theorem w5_future_share_gt_872 :
    (872 : ℝ) / 1000 <
      (w5_beta_1p_twosided ^ 2 - w5_beta_1p_causal ^ 2) / w5_beta_1p_twosided ^ 2 := by
  unfold w5_beta_1p_causal w5_beta_1p_twosided
  norm_num

/-- Witness 5 `β/α` drops from `> 2.04` (two-sided) to `< 0.73` (causal). -/
theorem w5_beta_over_alpha_collapse :
    w5_beta_1p_causal / w5_alpha_1p < (73 : ℝ) / 100 ∧
    (204 : ℝ) / 100 < w5_beta_1p_twosided / w5_alpha_1p := by
  unfold w5_alpha_1p w5_beta_1p_causal w5_beta_1p_twosided
  norm_num

/-- Witness 5 two-sided-to-causal ratio exceeds `2.79`. -/
theorem w5_beta_collapse_factor :
    (279 : ℝ) / 100 < w5_beta_1p_twosided / w5_beta_1p_causal := by
  unfold w5_beta_1p_causal w5_beta_1p_twosided
  norm_num

/-! ## Section 2: Conditional Kalman–Bucy Riccati & 2×2 Lyapunov Fisher Rate -/

/-- Conditional steady-state Kalman–Bucy Riccati variance `P(V)`. -/
noncomputable def riccatiP (a σ_z b_v Sig V : ℝ) : ℝ :=
  (-a * σ_z ^ 2 + σ_z * Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig)) / b_v ^ 2

/-- Closed-form innovation filter rate `d(V) = √(a² + b_v² V Σ / σ_z²)`. -/
noncomputable def filterRate (a σ_z b_v Sig V : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 + b_v ^ 2 * V * Sig / σ_z ^ 2)

/-- Exact algebraic Riccati equation: `(b_v² / σ_z²) P(V)² + 2 a P(V) - V Σ = 0`. -/
theorem riccatiP_solves_ARE {a σ_z b_v Sig V : ℝ}
    (hσ : σ_z ≠ 0) (hb : b_v ≠ 0) (hV : 0 ≤ V) (hSig : 0 ≤ Sig) :
    (b_v ^ 2 / σ_z ^ 2) * (riccatiP a σ_z b_v Sig V) ^ 2 +
      2 * a * riccatiP a σ_z b_v Sig V - V * Sig = 0 := by
  unfold riccatiP
  have hdisc : 0 ≤ a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig := by positivity
  have hsq : (Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig)) ^ 2 =
      a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig := Real.sq_sqrt hdisc
  field_simp
  have hcomm : σ_z ^ 2 * a ^ 2 = a ^ 2 * σ_z ^ 2 := by ring
  rw [hcomm]
  nlinarith [hsq]

/-- Strict positivity of `riccatiP` for `σ_z > 0`, `b_v ≠ 0`, `Σ > 0`, `V > 0`. -/
theorem riccatiP_pos {a σ_z b_v Sig V : ℝ}
    (ha : 0 ≤ a) (hσ : 0 < σ_z) (hb : b_v ≠ 0) (hSig : 0 < Sig) (hV : 0 < V) :
    0 < riccatiP a σ_z b_v Sig V := by
  unfold riccatiP
  have hb2 : 0 < b_v ^ 2 := sq_pos_of_ne_zero hb
  have hlt : a * σ_z < Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig) := by
    calc a * σ_z = Real.sqrt ((a * σ_z) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V * Sig) :=
        Real.sqrt_lt_sqrt (by positivity) (by nlinarith [mul_pos (mul_pos hb2 hV) hSig])
  exact div_pos (by nlinarith) hb2

/-- Strict monotonicity of `riccatiP` in `V` for `σ_z > 0`, `b_v ≠ 0`, `Σ > 0`. -/
theorem riccatiP_strictMono {a σ_z b_v Sig V₁ V₂ : ℝ}
    (hσ : 0 < σ_z) (hb : b_v ≠ 0) (hSig : 0 < Sig) (hV₁ : 0 ≤ V₁) (hlt : V₁ < V₂) :
    riccatiP a σ_z b_v Sig V₁ < riccatiP a σ_z b_v Sig V₂ := by
  unfold riccatiP
  have hb2 : 0 < b_v ^ 2 := sq_pos_of_ne_zero hb
  have harg : a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V₁ * Sig < a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V₂ * Sig := by
    nlinarith [mul_pos hb2 hSig]
  have hsq : Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V₁ * Sig) <
      Real.sqrt (a ^ 2 * σ_z ^ 2 + b_v ^ 2 * V₂ * Sig) :=
    Real.sqrt_lt_sqrt (by positivity) harg
  exact div_lt_div_of_pos_right (by nlinarith) hb2

/-- Exact derivative identity for the Lyapunov sensitivity covariance `S₁₁`. -/
noncomputable def lyapS11 (σ_z k d : ℝ) : ℝ :=
  σ_z ^ 2 * k ^ 2 / (2 * d)

/-- Exact cross-covariance `S₁₂` solving `-(2 d) S₁₂ - b_v k' S₁₁ + σ_z² k k' = 0`. -/
noncomputable def lyapS12 (σ_z b_v k k' d : ℝ) : ℝ :=
  (σ_z ^ 2 * k * k' - b_v * k' * lyapS11 σ_z k d) / (2 * d)

/-- Exact sensitivity variance `S₂₂` solving `-(2 d) S₂₂ - 2 b_v k' S₁₂ + σ_z² (k')² = 0`. -/
noncomputable def lyapS22 (σ_z b_v k k' d : ℝ) : ℝ :=
  (σ_z ^ 2 * k' ^ 2 - 2 * b_v * k' * lyapS12 σ_z b_v k k' d) / (2 * d)

/-- **2×2 Lyapunov System Residual Check:**
`(S₁₁, S₁₂, S₂₂)` solves all three entries of `A S + S Aᵀ + Q = 0` identically. -/
theorem lyapunov_2x2_residuals {σ_z b_v k k' d : ℝ} (hd : d ≠ 0) :
    let S₁₁ := lyapS11 σ_z k d
    let S₁₂ := lyapS12 σ_z b_v k k' d
    let S₂₂ := lyapS22 σ_z b_v k k' d
    (-2 * d * S₁₁ + σ_z ^ 2 * k ^ 2 = 0) ∧
    (-2 * d * S₁₂ - b_v * k' * S₁₁ + σ_z ^ 2 * k * k' = 0) ∧
    (-2 * d * S₂₂ - 2 * b_v * k' * S₁₂ + σ_z ^ 2 * k' ^ 2 = 0) := by
  dsimp [lyapS11, lyapS12, lyapS22]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Duncan–Kailath conditional Fisher information rate `i_Q(V) = (b_v² / σ_z²) * S₂₂`. -/
noncomputable def fisherRateQ (σ_z b_v k k' d : ℝ) : ℝ :=
  (b_v ^ 2 / σ_z ^ 2) * lyapS22 σ_z b_v k k' d

/-- Exact closed-form algebraic factorization of the Duncan–Kailath Fisher rate:
`i_Q = (b_v² (k')² / (2 d)) * (1 - u + u² / 2)` where `u = b_v k / d`. -/
theorem fisherRateQ_closed_form {σ_z b_v k k' d : ℝ} (hσ : σ_z ≠ 0) (hd : d ≠ 0) :
    fisherRateQ σ_z b_v k k' d =
      (b_v ^ 2 * k' ^ 2 / (2 * d)) * (1 - (b_v * k / d) + (b_v * k / d) ^ 2 / 2) := by
  unfold fisherRateQ lyapS22 lyapS12 lyapS11
  field_simp
  ring

/-- The Lyapunov quadratic factor `1 - u + u² / 2` is bounded below by `1 / 2 > 0` for all `u`. -/
theorem lyap_factor_ge_half (u : ℝ) : (1 : ℝ) / 2 ≤ 1 - u + u ^ 2 / 2 := by
  nlinarith [sq_nonneg (u - 1)]

/-- Strict positivity of the Lyapunov quadratic factor `1 - u + u² / 2 > 0` for all `u`. -/
theorem lyap_factor_pos (u : ℝ) : 0 < 1 - u + u ^ 2 / 2 := by
  linarith [lyap_factor_ge_half u]

/-- Nonnegativity of `fisherRateQ` whenever `d > 0`. -/
theorem fisherRateQ_nonneg {σ_z b_v k k' d : ℝ} (hσ : σ_z ≠ 0) (hd : 0 < d) :
    0 ≤ fisherRateQ σ_z b_v k k' d := by
  rw [fisherRateQ_closed_form hσ (ne_of_gt hd)]
  have h1 : 0 ≤ b_v ^ 2 * k' ^ 2 / (2 * d) := by positivity
  have h2 : 0 < 1 - b_v * k / d + (b_v * k / d) ^ 2 / 2 := lyap_factor_pos _
  exact mul_nonneg h1 (le_of_lt h2)

/-- **Exact `I_Q == 0 ⟺ P'(V) = 0` Invariance Theorem:**
With `k' = b_v * P' / σ_z²`, `b_v ≠ 0`, `σ_z ≠ 0`, `d > 0`, the Duncan–Kailath
Fisher rate vanishes if and only if the Riccati variance is locally constant (`P' = 0`). -/
theorem fisherRateQ_eq_zero_iff_Pprime_eq_zero {σ_z b_v k P' d : ℝ}
    (hσ : σ_z ≠ 0) (hb : b_v ≠ 0) (hd : 0 < d) :
    fisherRateQ σ_z b_v k (b_v * P' / σ_z ^ 2) d = 0 ↔ P' = 0 := by
  rw [fisherRateQ_closed_form hσ (ne_of_gt hd)]
  have hfac : 1 - b_v * k / d + (b_v * k / d) ^ 2 / 2 ≠ 0 :=
    ne_of_gt (lyap_factor_pos _)
  constructor
  · intro h
    have h0 : b_v ^ 2 * (b_v * P' / σ_z ^ 2) ^ 2 / (2 * d) = 0 :=
      (mul_eq_zero.mp h).resolve_right hfac
    have hnum : b_v ^ 2 * (b_v * P' / σ_z ^ 2) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h0).resolve_right (by linarith)
    have hkp : (b_v * P' / σ_z ^ 2) ^ 2 = 0 :=
      (mul_eq_zero.mp hnum).resolve_left (pow_ne_zero 2 hb)
    have hk0 : b_v * P' / σ_z ^ 2 = 0 := sq_eq_zero_iff.mp hkp
    have hmul : b_v * P' = 0 :=
      (div_eq_zero_iff.mp hk0).resolve_right (pow_ne_zero 2 hσ)
    exact (mul_eq_zero.mp hmul).resolve_left hb
  · intro hP
    subst hP
    simp

/-- Strict positivity equivalence: `i_Q(V) > 0 ↔ P'(V) ≠ 0`. -/
theorem fisherRateQ_pos_iff_Pprime_ne_zero {σ_z b_v k P' d : ℝ}
    (hσ : σ_z ≠ 0) (hb : b_v ≠ 0) (hd : 0 < d) :
    0 < fisherRateQ σ_z b_v k (b_v * P' / σ_z ^ 2) d ↔ P' ≠ 0 := by
  constructor
  · intro hpos hP
    have h0 := (fisherRateQ_eq_zero_iff_Pprime_eq_zero (k := k) hσ hb hd).mpr hP
    linarith
  · intro hne
    have hnn := fisherRateQ_nonneg (b_v := b_v) (k := k) (k' := b_v * P' / σ_z ^ 2) hσ hd
    have h0 : fisherRateQ σ_z b_v k (b_v * P' / σ_z ^ 2) d ≠ 0 := by
      intro hz
      exact hne ((fisherRateQ_eq_zero_iff_Pprime_eq_zero hσ hb hd).mp hz)
    exact lt_of_le_of_ne hnn h0.symm

/-- Strictly `Q`-invisible regime (`b_v = 0`): `i_Q = 0` identically for all `P'`. -/
theorem fisherRateQ_zero_of_invisible {σ_z k k' d : ℝ} (hσ : σ_z ≠ 0) (hd : d ≠ 0) :
    fisherRateQ σ_z 0 k k' d = 0 := by
  rw [fisherRateQ_closed_form hσ hd]
  simp

/-- Continuous-time effective sample size `n_eff^Q(t; V) = 2 V² i_Q(V) t`. -/
noncomputable def nEffQ (V t iQ : ℝ) : ℝ :=
  2 * V ^ 2 * iQ * t

/-- For `V ≠ 0` and `t > 0`, `n_eff^Q(t; V) = 0 ↔ i_Q(V) = 0`. -/
theorem nEffQ_eq_zero_iff_iQ_eq_zero {V t iQ : ℝ} (hV : V ≠ 0) (ht : 0 < t) :
    nEffQ V t iQ = 0 ↔ iQ = 0 := by
  unfold nEffQ
  constructor
  · intro h
    have h1 : 2 * V ^ 2 * iQ = 0 := (mul_eq_zero.mp h).resolve_right (ne_of_gt ht)
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hV))
  · intro hi; simp [hi]

/-! ## Section 3: `w_g = 0⁺` Quartic Root Uniqueness Core -/

/-- General quartic polynomial `q(u) = c₄ u⁴ + c₃ u³ + c₂ u² + c₁ u + c₀`. -/
def quartic (c₄ c₃ c₂ c₁ c₀ u : ℝ) : ℝ :=
  c₄ * u ^ 4 + c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀

/-- Continuity of `quartic`. -/
theorem quartic_continuous (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    Continuous (quartic c₄ c₃ c₂ c₁ c₀) := by
  unfold quartic
  continuity

/-- Strict monotonicity on `(0, ∞)` for a quartic with `c₄ > 0` and `c₃, c₂, c₁ ≥ 0`. -/
theorem quartic_strictMonoOn_pos {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (hc₄ : 0 < c₄) (hc₃ : 0 ≤ c₃) (hc₂ : 0 ≤ c₂) (hc₁ : 0 ≤ c₁) :
    StrictMonoOn (quartic c₄ c₃ c₂ c₁ c₀) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold quartic
  have h1 : x < y := hxy
  have h2 : x ^ 2 < y ^ 2 := by nlinarith
  have h3 : x ^ 3 < y ^ 3 := by nlinarith
  have h4 : x ^ 4 < y ^ 4 := by nlinarith
  nlinarith

/-- **Positive-Coefficient Quartic Root Uniqueness:**
If `c₄ > 0`, `c₃, c₂, c₁ ≥ 0`, and `c₀ < 0`, then `q(u) = 0` has a **unique** positive root. -/
theorem existsUnique_pos_root_quartic {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (hc₄ : 0 < c₄) (hc₃ : 0 ≤ c₃) (hc₂ : 0 ≤ c₂) (hc₁ : 0 ≤ c₁) (hc₀ : c₀ < 0) :
    ∃! u : ℝ, 0 < u ∧ quartic c₄ c₃ c₂ c₁ c₀ u = 0 := by
  have hmono := quartic_strictMonoOn_pos (c₀ := c₀) hc₄ hc₃ hc₂ hc₁
  have hcont : Continuous (quartic c₄ c₃ c₂ c₁ c₀) := quartic_continuous c₄ c₃ c₂ c₁ c₀
  have h0 : quartic c₄ c₃ c₂ c₁ c₀ 0 < 0 := by
    unfold quartic; simpa using hc₀
  -- Choose an explicit upper endpoint `R ≥ 1` where `q(R) > 0`.
  set R : ℝ := max 1 (-c₀ / c₄ + 1) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hRgt : -c₀ / c₄ < R := by
    have : -c₀ / c₄ + 1 ≤ R := le_max_right _ _
    linarith
  have hR4 : R ≤ R ^ 4 := by
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith
    nlinarith
  have hqR : 0 < quartic c₄ c₃ c₂ c₁ c₀ R := by
    unfold quartic
    have hc4R : -c₀ < c₄ * R := (div_lt_iff₀' hc₄).mp hRgt
    have h1 : 0 ≤ c₃ * R ^ 3 := by positivity
    have h2 : 0 ≤ c₂ * R ^ 2 := by positivity
    have h3 : 0 ≤ c₁ * R := by positivity
    nlinarith
  have hmem : (0 : ℝ) ∈ Set.Icc (quartic c₄ c₃ c₂ c₁ c₀ 0) (quartic c₄ c₃ c₂ c₁ c₀ R) :=
    ⟨le_of_lt h0, le_of_lt hqR⟩
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc (le_of_lt hRpos) hcont.continuousOn hmem
  have hupos : 0 < u := by
    refine lt_of_le_of_ne huIcc.1 ?_
    intro h
    subst h
    linarith
  refine ⟨u, ⟨hupos, hu0⟩, ?_⟩
  intro v ⟨hvpos, hv0⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hvpos hupos hlt; linarith
  · have := hmono hupos hvpos hgt; linarith

/-- **Single-Sign-Change Quartic Uniqueness (`c₄ > 0, c₃, c₂ ≥ 0, c₁ ≤ 0, c₀ < 0`):**
On `(0, ∞)`, `q(u) / u² = c₄ u² + c₃ u + c₂ + c₁ / u + c₀ / u²` is strictly increasing,
so `q(u) = 0` has a **unique** positive root! -/
theorem existsUnique_pos_root_quartic_one_sign_change {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (hc₄ : 0 < c₄) (hc₃ : 0 ≤ c₃) (hc₂ : 0 ≤ c₂) (hc₁ : c₁ ≤ 0) (hc₀ : c₀ < 0) :
    ∃! u : ℝ, 0 < u ∧ quartic c₄ c₃ c₂ c₁ c₀ u = 0 := by
  set φ : ℝ → ℝ := fun u => c₄ * u ^ 2 + c₃ * u + c₂ + c₁ / u + c₀ / u ^ 2
  have hrel : ∀ {u : ℝ}, 0 < u → quartic c₄ c₃ c₂ c₁ c₀ u = u ^ 2 * φ u := by
    intro u hu
    unfold quartic φ
    field_simp
  have hmono : StrictMonoOn φ (Set.Ioi 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    dsimp [φ]
    have h2 : x ^ 2 < y ^ 2 := by nlinarith
    have hinv1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx hxy
    have hinv2 : 1 / y ^ 2 < 1 / x ^ 2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos hx) h2
    have ht1 : c₁ / x ≤ c₁ / y := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h' : y⁻¹ ≤ x⁻¹ := by simpa using le_of_lt hinv1
      exact mul_le_mul_of_nonpos_left h' hc₁
    have ht0 : c₀ / x ^ 2 < c₀ / y ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h' : (y ^ 2)⁻¹ < (x ^ 2)⁻¹ := by simpa using hinv2
      exact mul_lt_mul_of_neg_left h' hc₀
    nlinarith
  have hcont : Continuous (quartic c₄ c₃ c₂ c₁ c₀) := quartic_continuous c₄ c₃ c₂ c₁ c₀
  have h0 : quartic c₄ c₃ c₂ c₁ c₀ 0 < 0 := by
    unfold quartic; simpa using hc₀
  set R : ℝ := max 1 ((-c₁ - c₀) / c₄ + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hRgt : (-c₁ - c₀) / c₄ < R := by
    have : (-c₁ - c₀) / c₄ + 1 ≤ R := le_max_right _ _
    linarith
  have hqR : 0 < quartic c₄ c₃ c₂ c₁ c₀ R := by
    have hc4R : -c₁ - c₀ < c₄ * R := (div_lt_iff₀' hc₄).mp hRgt
    have hφR : 0 < φ R := by
      dsimp [φ]
      have hR2pos : 0 < R ^ 2 := sq_pos_of_pos hRpos
      have hc1_bd : c₁ ≤ c₁ / R := by
        rw [le_div_iff₀ hRpos]; nlinarith
      have hc0_bd : c₀ ≤ c₀ / R ^ 2 := by
        have hR2_ge1 : 1 ≤ R ^ 2 := by nlinarith
        rw [le_div_iff₀ hR2pos]; nlinarith
      have hR2 : R ≤ R ^ 2 := by nlinarith
      nlinarith
    rw [hrel hRpos]
    exact mul_pos (sq_pos_of_pos hRpos) hφR
  have hmem : (0 : ℝ) ∈ Set.Icc (quartic c₄ c₃ c₂ c₁ c₀ 0) (quartic c₄ c₃ c₂ c₁ c₀ R) :=
    ⟨le_of_lt h0, le_of_lt hqR⟩
  obtain ⟨u, huIcc, hu0⟩ := intermediate_value_Icc (le_of_lt hRpos) hcont.continuousOn hmem
  have hupos : 0 < u := by
    refine lt_of_le_of_ne huIcc.1 ?_
    intro h
    subst h
    linarith
  have hφu : φ u = 0 := by
    have := hrel hupos
    rw [hu0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 (ne_of_gt hupos))
  refine ⟨u, ⟨hupos, hu0⟩, ?_⟩
  intro v ⟨hvpos, hv0⟩
  have hφv : φ v = 0 := by
    have := hrel hvpos
    rw [hv0] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 (ne_of_gt hvpos))
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hvpos hupos hlt; linarith
  · have := hmono hupos hvpos hgt; linarith

/-- Concrete `w_g = 0⁺` test quartic `q(u) = u⁴ + 2 u³ + u² - u - 1` has a unique positive root. -/
theorem sample_wg0_quartic_unique :
    ∃! u : ℝ, 0 < u ∧ quartic 1 2 1 (-1) (-1) u = 0 :=
  existsUnique_pos_root_quartic_one_sign_change
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Fama.DuncanKailathCausal
