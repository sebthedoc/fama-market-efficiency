import Mathlib

set_option autoImplicit false

/-!
# Duncan–Kailath Causal Beta Reduction & Lyapunov Fisher-Rate Core (Lean Module #45, Wave 99 Patched)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the algebraic
cores for `T4PP-G1` and `T4PP-G2`.

**Wave 99 Patch Summary (fixing semantic bridge defect H1 & minor anchor L4 from `W99_BRIDGE_LEAN_43_45.md`):**
- **H1 (HIGH):** Replaced the erroneous lower-triangular Lyapunov system
  (`A = [[-d, 0], [-b_v k', -d]]`, which gave `i_Q(1) = 0.292548335268533`) with the
  exact **diagonal** drift matrix `A = diag(-a, -d(V))` from
  `W95_DGP_CAUSAL_CTFILTER.md` §4.1 and §5:
  - `S₁₁ = σ_z² k² / (2 a)`
  - `S₁₂ = σ_z² k k' / (a + d)`
  - `S₂₂ = σ_z² (k')² / (2 d)`
  - `i_Q(V) = (b_v² / σ_z²) S₂₂ = b_v² (k')² / (2 d) = (d')² / (2 d) = γ² / (8 d³)`.
  - Added exact W95 §5 theorems `duncan_kailath_lyapunov_rate` and
    `q_invisible_iff_zero_rate`.
  - Added `w5_duncan_kailath_iQ_bracket` certifying Witness 5
    `i_Q(1) = 60500 / 103823 ≈ 0.582722518131820502` (matching W95 & JSON to 18+ digits).
- **L4:** Updated `w5_beta_1p_causal` from `306872826615 / 1e12` to
  `306872826601 / 1e12` (matching `w95_dgp_causal_ctfilter.json`
  `0.306872826600999566` to 12 rounded digits).
- **L5 bonus:** Added `alpha_neg_unique_interior_max` from `W95_DGP_CAUSAL_CTFILTER.md` §5.

**Scope note (L5 transparency):**
`nEffQ V t iQ := 2 * V^2 * iQ * t` represents the leading linear term without the
finite-horizon transient `-(1 - exp(-2 d H))/(2 d)`. Whittle spectral integration,
Euler–Kalman Riccati sensitivity, Poisson mark gaps, and OU filter/smoother derivations
of `β_1p` remain in Python (`wave95-t4pp-dgp-causal-ctfilter/`).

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

/-! ### Witness 5 Causal vs. Two-Sided Rational Anchors (L4-patched) -/

noncomputable def w5_alpha_1p : ℝ := 420599195166 / 1000000000000
noncomputable def w5_beta_1p_causal : ℝ := 306872826601 / 1000000000000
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

/-! ## Section 2: Conditional Kalman–Bucy Riccati & Diagonal 2×2 Lyapunov Fisher Rate (H1-patched) -/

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

/-- Diagonal 2×2 Lyapunov entry `S₁₁ = σ_z² k² / (2 a)` for `A = diag(-a, -d(V))`
(W95 §4.1). -/
noncomputable def lyapS11 (σ_z k a : ℝ) : ℝ :=
  σ_z ^ 2 * k ^ 2 / (2 * a)

/-- Diagonal 2×2 Lyapunov cross-covariance `S₁₂ = σ_z² k k' / (a + d)` for `A = diag(-a, -d(V))`
(W95 §4.1). -/
noncomputable def lyapS12 (σ_z k k' a d : ℝ) : ℝ :=
  σ_z ^ 2 * k * k' / (a + d)

/-- Diagonal 2×2 Lyapunov sensitivity variance `S₂₂ = σ_z² (k')² / (2 d)` for `A = diag(-a, -d(V))`
(W95 §4.1). -/
noncomputable def lyapS22 (σ_z k' d : ℝ) : ℝ :=
  σ_z ^ 2 * k' ^ 2 / (2 * d)

/-- **Diagonal 2×2 Lyapunov System Residual Check (H1-patched, W95 §4.1):**
For `A = diag(-a, -d)` and diffusion `g = (k σ_z, k' σ_z)ᵀ`, `(S₁₁, S₁₂, S₂₂)`
solves all three entries of `A S + S Aᵀ + g gᵀ = 0` identically:
- `-2 a S₁₁ + σ_z² k² = 0`
- `-(a + d) S₁₂ + σ_z² k k' = 0`
- `-2 d S₂₂ + σ_z² (k')² = 0`. -/
theorem lyapunov_2x2_residuals {σ_z k k' a d : ℝ}
    (ha : a ≠ 0) (hd : d ≠ 0) (had : a + d ≠ 0) :
    let S₁₁ := lyapS11 σ_z k a
    let S₁₂ := lyapS12 σ_z k k' a d
    let S₂₂ := lyapS22 σ_z k' d
    (-2 * a * S₁₁ + σ_z ^ 2 * k ^ 2 = 0) ∧
    (-(a + d) * S₁₂ + σ_z ^ 2 * k * k' = 0) ∧
    (-2 * d * S₂₂ + σ_z ^ 2 * k' ^ 2 = 0) := by
  dsimp [lyapS11, lyapS12, lyapS22]
  refine ⟨?_, ?_, ?_⟩ <;> (field_simp; ring)

/-- Duncan–Kailath conditional Fisher information rate `i_Q(V) = (b_v² / σ_z²) * S₂₂`
for the diagonal `A = diag(-a, -d(V))` innovation system (W95 §4.1). -/
noncomputable def fisherRateQ (σ_z b_v k' d : ℝ) : ℝ :=
  (b_v ^ 2 / σ_z ^ 2) * lyapS22 σ_z k' d

/-- Exact closed-form Duncan–Kailath Fisher rate (H1-patched):
`i_Q = b_v² (k')² / (2 d)`. -/
theorem fisherRateQ_closed_form {σ_z b_v k' d : ℝ} (hσ : σ_z ≠ 0) (hd : d ≠ 0) :
    fisherRateQ σ_z b_v k' d = b_v ^ 2 * k' ^ 2 / (2 * d) := by
  unfold fisherRateQ lyapS22
  field_simp

/-- **W95 §5 Theorem `duncan_kailath_lyapunov_rate` (exact diagonal 2×2 identity):**
With `d = √(a² + γ V)`, `d' = γ / (2 d)`, `K' = d' / b_v`, and `S₂₂ = (K' σ_z)² / (2 d)`:
`i_Q(V) = (b_v² / σ_z²) S₂₂ = (d')² / (2 d) = γ² / (8 d³)`. -/
theorem duncan_kailath_lyapunov_rate
    (a γ V b_v σ_z : ℝ)
    (ha : 0 < a) (hγ : 0 ≤ γ) (hV : 0 < V) (hb : b_v ≠ 0) (hσ : σ_z ≠ 0) :
    let d := Real.sqrt (a ^ 2 + γ * V)
    let dp := γ / (2 * d)
    let Kp := dp / b_v
    let S₂₂ := lyapS22 σ_z Kp d
    (b_v ^ 2 / σ_z ^ 2) * S₂₂ = γ ^ 2 / (8 * d ^ 3) := by
  intro d dp Kp S₂₂
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ha, mul_nonneg hγ (le_of_lt hV)])
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  dsimp [S₂₂, lyapS22, Kp, dp]
  field_simp
  ring

/-- **W95 §5 Theorem `q_invisible_iff_zero_rate`:**
`γ² / (8 d³) = 0 ↔ γ = 0` for `a > 0, γ ≥ 0, V > 0`. -/
theorem q_invisible_iff_zero_rate
    (a γ V : ℝ) (ha : 0 < a) (hγ : 0 ≤ γ) (hV : 0 < V) :
    γ ^ 2 / (8 * (Real.sqrt (a ^ 2 + γ * V)) ^ 3) = 0 ↔ γ = 0 := by
  have hd_pos : 0 < Real.sqrt (a ^ 2 + γ * V) :=
    Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos ha, mul_nonneg hγ (le_of_lt hV)])
  have hden_ne : 8 * (Real.sqrt (a ^ 2 + γ * V)) ^ 3 ≠ 0 :=
    ne_of_gt (by positivity)
  rw [div_eq_zero_iff]
  constructor
  · intro h
    exact sq_eq_zero_iff.mp (h.resolve_right hden_ne)
  · intro h0
    left; simp [h0]

/-- Nonnegativity of `fisherRateQ` whenever `d > 0`. -/
theorem fisherRateQ_nonneg {σ_z b_v k' d : ℝ} (hσ : σ_z ≠ 0) (hd : 0 < d) :
    0 ≤ fisherRateQ σ_z b_v k' d := by
  rw [fisherRateQ_closed_form hσ (ne_of_gt hd)]
  positivity

/-- **Exact `I_Q == 0 ⟺ P'(V) = 0` Invariance Theorem:**
With `k' = b_v * P' / σ_z²`, `b_v ≠ 0`, `σ_z ≠ 0`, `d > 0`, the Duncan–Kailath
Fisher rate vanishes if and only if the Riccati variance is locally constant (`P' = 0`). -/
theorem fisherRateQ_eq_zero_iff_Pprime_eq_zero {σ_z b_v P' d : ℝ}
    (hσ : σ_z ≠ 0) (hb : b_v ≠ 0) (hd : 0 < d) :
    fisherRateQ σ_z b_v (b_v * P' / σ_z ^ 2) d = 0 ↔ P' = 0 := by
  rw [fisherRateQ_closed_form hσ (ne_of_gt hd)]
  constructor
  · intro h
    have hnum : b_v ^ 2 * (b_v * P' / σ_z ^ 2) ^ 2 = 0 :=
      (div_eq_zero_iff.mp h).resolve_right (by linarith)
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
theorem fisherRateQ_pos_iff_Pprime_ne_zero {σ_z b_v P' d : ℝ}
    (hσ : σ_z ≠ 0) (hb : b_v ≠ 0) (hd : 0 < d) :
    0 < fisherRateQ σ_z b_v (b_v * P' / σ_z ^ 2) d ↔ P' ≠ 0 := by
  constructor
  · intro hpos hP
    have h0 := (fisherRateQ_eq_zero_iff_Pprime_eq_zero hσ hb hd).mpr hP
    linarith
  · intro hne
    have hnn := fisherRateQ_nonneg (b_v := b_v) (k' := b_v * P' / σ_z ^ 2) hσ hd
    have h0 : fisherRateQ σ_z b_v (b_v * P' / σ_z ^ 2) d ≠ 0 := by
      intro hz
      exact hne ((fisherRateQ_eq_zero_iff_Pprime_eq_zero hσ hb hd).mp hz)
    exact lt_of_le_of_ne hnn h0.symm

/-- Strictly `Q`-invisible regime (`b_v = 0`): `i_Q = 0` identically for all `P'`. -/
theorem fisherRateQ_zero_of_invisible {σ_z k' d : ℝ} (hσ : σ_z ≠ 0) (hd : d ≠ 0) :
    fisherRateQ σ_z 0 k' d = 0 := by
  rw [fisherRateQ_closed_form hσ hd]
  simp

/-- Continuous-time leading effective sample size `n_eff^Q(t; V) = 2 V² i_Q(V) t`
(omits finite-horizon transient `-(1 - exp(-2 d H))/(2 d)`). -/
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

/-! ### Witness 5 Exact Diagonal Lyapunov Fisher Rate Check (H1-patched) -/

/-- Exact Witness 5 Duncan–Kailath Fisher rate:
at `a = 3/10`, `γ = 22`, `V = 1`, `d(1) = √(a² + γ V) = 47/10 = 4.7`,
we have `i_Q(1) = γ² / (8 d³) = 60500 / 103823`, strictly bracketed in
`(0.582722518131, 0.582722518132)` — matching `W95_DGP_CAUSAL_CTFILTER.md` §4.1 and
`w95_dgp_causal_ctfilter.json` (`0.582722518131820502`). -/
theorem w5_duncan_kailath_iQ_exact :
    let a : ℝ := 3 / 10
    let γ : ℝ := 22
    let V : ℝ := 1
    let d := Real.sqrt (a ^ 2 + γ * V)
    d = (47 : ℝ) / 10 ∧
    γ ^ 2 / (8 * d ^ 3) = (60500 : ℝ) / 103823 ∧
    (582722518131 : ℝ) / 1000000000000 < γ ^ 2 / (8 * d ^ 3) ∧
    γ ^ 2 / (8 * d ^ 3) < (582722518132 : ℝ) / 1000000000000 := by
  have hd : Real.sqrt (((3 : ℝ) / 10) ^ 2 + 22 * 1) = (47 : ℝ) / 10 := by
    have h1 : ((3 : ℝ) / 10) ^ 2 + 22 * 1 = ((47 : ℝ) / 10) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [hd]; norm_num
  · rw [hd]; norm_num
  · rw [hd]; norm_num

/-- **W95 §5 Theorem `alpha_neg_unique_interior_max`:**
Exact closed-form uniqueness of the `α < 0` oracle interior maximum
`m* = p₂ √c / √(4 p₁² - p₂²)` whenever `p₂ < 2 |p₁|`. -/
theorem alpha_neg_unique_interior_max
    (p₁ p₂ c : ℝ) (hp₁ : p₁ < 0) (hp₂ : 0 < p₂) (hc : 0 < c)
    (hdom : p₂ < 2 * (-p₁)) :
    ∃! m : ℝ, 0 < m ∧ p₂ * Real.sqrt (c + m ^ 2) = 2 * (-p₁) * m := by
  have hden_pos : 0 < 4 * p₁ ^ 2 - p₂ ^ 2 := by nlinarith
  set mstar : ℝ := p₂ * Real.sqrt c / Real.sqrt (4 * p₁ ^ 2 - p₂ ^ 2)
  have hm_pos : 0 < mstar :=
    div_pos (mul_pos hp₂ (Real.sqrt_pos.mpr hc)) (Real.sqrt_pos.mpr hden_pos)
  have hmsq : mstar ^ 2 = p₂ ^ 2 * c / (4 * p₁ ^ 2 - p₂ ^ 2) := by
    dsimp [mstar]
    rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hc), Real.sq_sqrt (le_of_lt hden_pos)]
  have hrad : c + mstar ^ 2 = 4 * p₁ ^ 2 * c / (4 * p₁ ^ 2 - p₂ ^ 2) := by
    rw [hmsq]
    field_simp
    ring
  have heq : p₂ * Real.sqrt (c + mstar ^ 2) = 2 * (-p₁) * mstar := by
    rw [hrad, Real.sqrt_div (by positivity)]
    have hnum : Real.sqrt (4 * p₁ ^ 2 * c) = 2 * (-p₁) * Real.sqrt c := by
      have h1 : 4 * p₁ ^ 2 * c = (2 * (-p₁)) ^ 2 * c := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
    rw [hnum]
    dsimp [mstar]
    ring
  refine ⟨mstar, ⟨hm_pos, heq⟩, ?_⟩
  intro m ⟨hmpos, hmeq⟩
  have hsq_eq : (p₂ * Real.sqrt (c + m ^ 2)) ^ 2 = (2 * (-p₁) * m) ^ 2 := by rw [hmeq]
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq_eq
  have hm2 : m ^ 2 = mstar ^ 2 := by
    rw [hmsq]
    have hlin : (4 * p₁ ^ 2 - p₂ ^ 2) * m ^ 2 = p₂ ^ 2 * c := by nlinarith
    exact eq_div_of_mul_eq (ne_of_gt hden_pos) (by linarith)
  nlinarith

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
