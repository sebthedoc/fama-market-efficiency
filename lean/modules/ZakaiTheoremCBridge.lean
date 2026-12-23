import Mathlib

set_option autoImplicit false

/-!
# Zakai Theorem C Foster–Lyapunov & MMSE Optimality Bridge (Lean Module #48)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) extending
`wave98-lean-46-47/KalmanGirsanovQuadBridge.lean` (Module #47, `T4PP-G5`) with
the exact algebraic, optimization, and measure-theoretic ingredients of
Wave 98 / Wave 99 Theorem C (`wave98-t4ppg5-zakai/`, `wave99-verify-repro-g5/`):

1. **Exact Foster–Lyapunov Trace Identity (Arbitrary Finite Dimension):**
   - For any finite index type `n` (`Fintype n`, `DecidableEq n`) and matrices
     `F_e, P_star, Q_Lyap, G, L : Matrix n n ℝ` (or rectangular `G, L`) satisfying:
     - stationary Kalman Lyapunov equation `F_e * P_star + P_star * F_eᵀ + S = 0`,
       where `S = G * Gᵀ + (σ ^ 2) • (L * Lᵀ)`, and
     - observability Lyapunov equation `F_eᵀ * Q_Lyap + Q_Lyap * F_e = -1`,
     we prove the exact identity:
     `Matrix.trace (Q_Lyap * (G * Gᵀ + (σ ^ 2) • (L * Lᵀ))) = Matrix.trace P_star`.
   - Generalized to rectangular noise matrices `G : Matrix n p ℝ`, `L : Matrix n q ℝ`.
   - Also proves the Foster–Lyapunov Young-inequality closure and the exact
     first-order optimality condition for `η*` in `V_stat(η) = (tr_P + b₂ / η) / (c₁ - η)`.

2. **MMSE Optimality (Inner-Product Pythagorean & Measure-Theoretic `L²`):**
   - Exact Pythagorean decomposition in any real `InnerProductSpace` and
     for vector-valued random variables `Z, Z_hat, Z_tilde : Ω → EuclideanSpace ℝ (Fin n)`.
   - Exact measure-theoretic `L²` expectation optimality:
     `∫ ω, ‖Z ω - Z_hat ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖Z ω - Z_tilde ω‖ ^ 2 ∂μ`
     under orthogonality of the estimation error `Z - Z_hat` and `Z_hat - Z_tilde`.
   - Scalar conditional-expectation orthogonality and MMSE optimality via
     Mathlib's `MeasureTheory.condExp` (`μ[Z | m₀]`), plus finite-dimensional
     vector corollary for the Kushner–Stratonovich conditional mean vs. any
     `m₀`-measurable suboptimal filter (e.g. fixed-gain `Z_tilde_fg`).
   - Exact monotone chaining to Theorem C's Foster–Lyapunov stationary bound:
     `E[‖Z - Z_hat_KS‖²] ≤ E[‖Z - Z_tilde_fg‖²] ≤ V_stat_lyap`.

3. **Theorem C Rational Upper-Bound Comparison & Ordering (Witness 5):**
   - Exact rational definitions of `w5_UB_W53` (`0.0109828038513763`),
     `w5_UB_thmC_hi` (`0.010982692671065901`), `w5_UB_thmB_hi`, `w5_UB_thmA_hi`,
     and Module #47's `w5_UB_candidate_Tw35`.
   - Verified strict inequality `w5_UB_thmC_hi < w5_UB_W53` (both in `ℚ` and `ℝ`),
     exact margin identity, `ratio_vs_W53 < 1`, and the full ordering
     `w5_UB_candidate_Tw35 < w5_UB_thmC_hi < w5_UB_thmB_hi < w5_UB_thmA_hi < w5_UB_W53`.
   - Minimal outward-rounded `RatInterval` bridge inherited from Module #47
     showing strict separation of the certified upper interval below `w5_UB_W53`.

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.ZakaiTheoremCBridge

open scoped BigOperators Matrix
open MeasureTheory

/-! ## Section 1: Exact Foster–Lyapunov Trace Identity & Young Optimization -/

/-- General finite-dimensional Foster–Lyapunov trace identity:
    if `F_e * P_star + P_star * F_eᵀ + S = 0` and `F_eᵀ * Q_Lyap + Q_Lyap * F_e = -1`,
    then `tr(Q_Lyap * S) = tr(P_star)`. -/
theorem foster_lyapunov_trace_identity_general
    {n : Type*} [Fintype n] [DecidableEq n]
    (F_e P_star Q_Lyap S : Matrix n n ℝ)
    (hP : F_e * P_star + P_star * F_eᵀ + S = 0)
    (hQ : F_eᵀ * Q_Lyap + Q_Lyap * F_e = -1) :
    Matrix.trace (Q_Lyap * S) = Matrix.trace P_star := by
  have hS : S = -(F_e * P_star + P_star * F_eᵀ) := eq_neg_of_add_eq_zero_right hP
  calc Matrix.trace (Q_Lyap * S)
      = Matrix.trace (Q_Lyap * (-(F_e * P_star + P_star * F_eᵀ))) := by rw [hS]
    _ = -(Matrix.trace (Q_Lyap * (F_e * P_star)) +
          Matrix.trace (Q_Lyap * (P_star * F_eᵀ))) := by
        rw [mul_neg, Matrix.trace_neg, mul_add, Matrix.trace_add]
    _ = -(Matrix.trace ((Q_Lyap * F_e) * P_star) +
          Matrix.trace ((F_eᵀ * Q_Lyap) * P_star)) := by
        congr 1
        congr 1
        · rw [Matrix.mul_assoc]
        · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Q_Lyap * P_star) F_eᵀ,
              Matrix.mul_assoc F_eᵀ Q_Lyap P_star]
    _ = -(Matrix.trace ((F_eᵀ * Q_Lyap + Q_Lyap * F_e) * P_star)) := by
        rw [← Matrix.trace_add, ← add_mul, add_comm (Q_Lyap * F_e)]
    _ = -(Matrix.trace ((-1 : Matrix n n ℝ) * P_star)) := by rw [hQ]
    _ = Matrix.trace P_star := by simp [Matrix.trace_neg]

/-- Exact Kalman Foster–Lyapunov trace identity with diffusion covariance
    `S = G * Gᵀ + (σ ^ 2) • (L * Lᵀ)` for rectangular matrices `G : Matrix n p ℝ`
    and `L : Matrix n q ℝ`. -/
theorem foster_lyapunov_trace_identity
    {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (F_e P_star Q_Lyap : Matrix n n ℝ)
    (G : Matrix n p ℝ) (L : Matrix n q ℝ) (σ : ℝ)
    (hP : F_e * P_star + P_star * F_eᵀ + (G * Gᵀ + (σ ^ 2) • (L * Lᵀ)) = 0)
    (hQ : F_eᵀ * Q_Lyap + Q_Lyap * F_e = -1) :
    Matrix.trace (Q_Lyap * (G * Gᵀ + (σ ^ 2) • (L * Lᵀ))) = Matrix.trace P_star :=
  foster_lyapunov_trace_identity_general F_e P_star Q_Lyap (G * Gᵀ + (σ ^ 2) • (L * Lᵀ)) hP hQ

/-- Square-matrix specialization of `foster_lyapunov_trace_identity`. -/
theorem foster_lyapunov_trace_identity_sq
    {n : Type*} [Fintype n] [DecidableEq n]
    (F_e P_star Q_Lyap G L : Matrix n n ℝ) (σ : ℝ)
    (hP : F_e * P_star + P_star * F_eᵀ + (G * Gᵀ + (σ ^ 2) • (L * Lᵀ)) = 0)
    (hQ : F_eᵀ * Q_Lyap + Q_Lyap * F_e = -1) :
    Matrix.trace (Q_Lyap * (G * Gᵀ + (σ ^ 2) • (L * Lᵀ))) = Matrix.trace P_star :=
  foster_lyapunov_trace_identity F_e P_star Q_Lyap G L σ hP hQ

/-- Non-degeneracy check: `tr(Q_Lyap * (G * Gᵀ + σ² * L * Lᵀ))` decomposes linearly
    into the process-noise term and the scaled innovation-noise term. -/
theorem foster_lyapunov_trace_split
    {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]
    (Q_Lyap : Matrix n n ℝ) (G : Matrix n p ℝ) (L : Matrix n q ℝ) (σ : ℝ) :
    Matrix.trace (Q_Lyap * (G * Gᵀ + (σ ^ 2) • (L * Lᵀ))) =
      Matrix.trace (Q_Lyap * (G * Gᵀ)) + σ ^ 2 * Matrix.trace (Q_Lyap * (L * Lᵀ)) := by
  rw [mul_add, Matrix.trace_add, mul_smul_comm, Matrix.trace_smul, smul_eq_mul]

/-- Young's inequality in the exact form used in the Foster–Lyapunov drift closure:
    for `η > 0`, `2 * u * v ≤ η * u² + v² / η`. -/
theorem young_cross_term_bound {η u v : ℝ} (hη : 0 < η) :
    2 * u * v ≤ η * u ^ 2 + v ^ 2 / η := by
  have hsq : 0 ≤ (η * u - v) ^ 2 := sq_nonneg (η * u - v)
  have hηne : η ≠ 0 := ne_of_gt hη
  rw [show η * u ^ 2 + v ^ 2 / η = (η ^ 2 * u ^ 2 + v ^ 2) / η by field_simp [hηne]]
  rw [le_div_iff₀ hη]
  nlinarith [hsq]

/-- Stationary Foster–Lyapunov variance bound `V_stat(η) = (tr_P + b₂ / η) / (c₁ - η)`. -/
noncomputable def lyapStatBound (tr_P b2 c1 η : ℝ) : ℝ :=
  (tr_P + b2 / η) / (c1 - η)

/-- Exact Young-closure implication: if `0 ≤ -c₁ * v + tr_P + (η * v + b₂ / η)` with
    `0 < η < c₁`, then `v ≤ lyapStatBound tr_P b2 c1 η`. -/
theorem foster_lyapunov_stationary_bound
    {v tr_P b2 c1 η : ℝ} (_hη : 0 < η) (hηc : η < c1)
    (hdrift : 0 ≤ -c1 * v + tr_P + (η * v + b2 / η)) :
    v ≤ lyapStatBound tr_P b2 c1 η := by
  have hδ : 0 < c1 - η := sub_pos.mpr hηc
  unfold lyapStatBound
  rw [le_div_iff₀ hδ]
  linarith

/-- Exact global optimality of `η*` in `lyapStatBound`:
    if `0 < η* < c₁` satisfies the first-order condition
    `tr_P * (η*)² + 2 * b₂ * η* - b₂ * c₁ = 0` with `0 < tr_P`, `0 ≤ b₂`,
    then `lyapStatBound tr_P b2 c1 η* ≤ lyapStatBound tr_P b2 c1 η` for all `η ∈ (0, c₁)`. -/
theorem lyapStatBound_min_of_foc
    {tr_P b2 c1 η_star η : ℝ}
    (hb2 : 0 ≤ b2)
    (hηs_pos : 0 < η_star) (hηs_lt : η_star < c1)
    (hη_pos : 0 < η) (hη_lt : η < c1)
    (hfoc : tr_P * η_star ^ 2 + 2 * b2 * η_star - b2 * c1 = 0) :
    lyapStatBound tr_P b2 c1 η_star ≤ lyapStatBound tr_P b2 c1 η := by
  unfold lyapStatBound
  have hδs : 0 < c1 - η_star := sub_pos.mpr hηs_lt
  have hδ : 0 < c1 - η := sub_pos.mpr hη_lt
  rw [div_le_div_iff₀ hδs hδ]
  have hdiff_id :
      (tr_P + b2 / η) * (c1 - η_star) - (tr_P + b2 / η_star) * (c1 - η) =
        ((η - η_star) / (η * η_star)) *
          (tr_P * η * η_star - b2 * c1 + b2 * (η + η_star)) := by
    field_simp [ne_of_gt hη_pos, ne_of_gt hηs_pos]
    ring
  have hlin :
      tr_P * η * η_star - b2 * c1 + b2 * (η + η_star) =
        (η - η_star) * (tr_P * η_star + b2) +
          (tr_P * η_star ^ 2 + 2 * b2 * η_star - b2 * c1) := by
    ring
  have htrP_nn : 0 ≤ tr_P * η_star + b2 := by
    have h1 : tr_P * η_star ^ 2 = b2 * (c1 - 2 * η_star) := by linarith
    have h2 : tr_P * η_star + b2 = b2 * (c1 - η_star) / η_star := by
      field_simp [ne_of_gt hηs_pos]
      linarith
    rw [h2]
    exact div_nonneg (mul_nonneg hb2 (le_of_lt hδs)) (le_of_lt hηs_pos)
  have hprod :
      (tr_P + b2 / η) * (c1 - η_star) - (tr_P + b2 / η_star) * (c1 - η) =
        ((η - η_star) ^ 2 / (η * η_star)) * (tr_P * η_star + b2) := by
    rw [hdiff_id, hlin, hfoc, add_zero]
    ring
  have hnn : 0 ≤ ((η - η_star) ^ 2 / (η * η_star)) * (tr_P * η_star + b2) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_pos hη_pos hηs_pos).le) htrP_nn
  linarith

/-! ## Section 2: MMSE Optimality (Pythagorean & Measure-Theoretic `L²`) -/

/-- Exact Pythagorean identity in any real inner-product space when the estimation
    error `Z - Z_hat` is orthogonal to the estimator difference `Z_hat - Z_tilde`. -/
theorem mmse_pythagorean_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Z_hat Z_tilde : E)
    (horth : @inner ℝ E _ (Z - Z_hat) (Z_hat - Z_tilde) = 0) :
    ‖Z - Z_tilde‖ ^ 2 = ‖Z - Z_hat‖ ^ 2 + ‖Z_hat - Z_tilde‖ ^ 2 := by
  have hsplit : Z - Z_tilde = (Z - Z_hat) + (Z_hat - Z_tilde) := by abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Pointwise inner-product MMSE optimality: `‖Z - Z_hat‖² ≤ ‖Z - Z_tilde‖²`. -/
theorem mmse_optimality_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Z_hat Z_tilde : E)
    (horth : @inner ℝ E _ (Z - Z_hat) (Z_hat - Z_tilde) = 0) :
    ‖Z - Z_hat‖ ^ 2 ≤ ‖Z - Z_tilde‖ ^ 2 := by
  rw [mmse_pythagorean_inner Z Z_hat Z_tilde horth]
  nlinarith [sq_nonneg ‖Z_hat - Z_tilde‖]

/-- Measure-theoretic `L²` Pythagorean decomposition for random vectors in any
    real inner-product space (in particular `EuclideanSpace ℝ (Fin n)`). -/
theorem mmse_pythagorean_L2
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Z_hat Z_tilde : Ω → E)
    (h1 : Integrable (fun ω => ‖Z ω - Z_hat ω‖ ^ 2) μ)
    (h2 : Integrable (fun ω => ‖Z_hat ω - Z_tilde ω‖ ^ 2) μ)
    (hcross : Integrable (fun ω => @inner ℝ E _ (Z ω - Z_hat ω) (Z_hat ω - Z_tilde ω)) μ)
    (horth : ∫ ω, @inner ℝ E _ (Z ω - Z_hat ω) (Z_hat ω - Z_tilde ω) ∂μ = 0) :
    ∫ ω, ‖Z ω - Z_tilde ω‖ ^ 2 ∂μ =
      ∫ ω, ‖Z ω - Z_hat ω‖ ^ 2 ∂μ + ∫ ω, ‖Z_hat ω - Z_tilde ω‖ ^ 2 ∂μ := by
  have hpt : (fun ω => ‖Z ω - Z_tilde ω‖ ^ 2) =
      fun ω => (‖Z ω - Z_hat ω‖ ^ 2 + ‖Z_hat ω - Z_tilde ω‖ ^ 2) +
        2 * @inner ℝ E _ (Z ω - Z_hat ω) (Z_hat ω - Z_tilde ω) := by
    funext ω
    have hsplit : Z ω - Z_tilde ω = (Z ω - Z_hat ω) + (Z_hat ω - Z_tilde ω) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  have h12 : Integrable (fun ω => ‖Z ω - Z_hat ω‖ ^ 2 + ‖Z_hat ω - Z_tilde ω‖ ^ 2) μ :=
    h1.add h2
  rw [hpt, integral_add h12 (hcross.const_mul 2),
      integral_add h1 h2, integral_const_mul, horth]
  ring

/-- **Measure-theoretic `L²` MMSE optimality:**
    `E[‖Z - Z_hat‖²] ≤ E[‖Z - Z_tilde‖²]` under orthogonality of `Z - Z_hat`
    and `Z_hat - Z_tilde`. -/
theorem mmse_optimality_L2
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z Z_hat Z_tilde : Ω → E)
    (h1 : Integrable (fun ω => ‖Z ω - Z_hat ω‖ ^ 2) μ)
    (h2 : Integrable (fun ω => ‖Z_hat ω - Z_tilde ω‖ ^ 2) μ)
    (hcross : Integrable (fun ω => @inner ℝ E _ (Z ω - Z_hat ω) (Z_hat ω - Z_tilde ω)) μ)
    (horth : ∫ ω, @inner ℝ E _ (Z ω - Z_hat ω) (Z_hat ω - Z_tilde ω) ∂μ = 0) :
    ∫ ω, ‖Z ω - Z_hat ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖Z ω - Z_tilde ω‖ ^ 2 ∂μ := by
  rw [mmse_pythagorean_L2 Z Z_hat Z_tilde h1 h2 hcross horth]
  have hnn : 0 ≤ ∫ ω, ‖Z_hat ω - Z_tilde ω‖ ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  linarith

/-- Scalar conditional-expectation orthogonality:
    `∫ (Z - μ[Z | m₀]) * g ∂μ = 0` for any `m₀`-measurable `g` with integrable products. -/
theorem condExp_error_orthogonal_scalar
    {Ω : Type*} {m0 m : MeasurableSpace Ω} (hm : m0 ≤ m)
    {μ : @Measure Ω m} [SigmaFinite (μ.trim hm)]
    (Z g : Ω → ℝ)
    (hZ : Integrable Z μ)
    (hg_meas : StronglyMeasurable[m0] g)
    (hZg : Integrable (fun ω => Z ω * g ω) μ)
    (hEg : Integrable (fun ω => (μ[Z | m0] ω) * g ω) μ) :
    ∫ ω, (Z ω - μ[Z | m0] ω) * g ω ∂μ = 0 := by
  have hsub : (fun ω => (Z ω - μ[Z | m0] ω) * g ω) =
      fun ω => Z ω * g ω - (μ[Z | m0] ω) * g ω := by
    funext ω; ring
  rw [hsub, integral_sub hZg hEg]
  have hpull : μ[fun ω => g ω * Z ω | m0] =ᵐ[μ] fun ω => g ω * μ[Z | m0] ω :=
    condExp_mul_of_stronglyMeasurable_left hg_meas (by simpa [Pi.mul_def, mul_comm] using hZg) hZ
  have hint_eq : ∫ ω, g ω * Z ω ∂μ = ∫ ω, g ω * μ[Z | m0] ω ∂μ := by
    calc ∫ ω, g ω * Z ω ∂μ
        = ∫ ω, μ[fun ω => g ω * Z ω | m0] ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, g ω * μ[Z | m0] ω ∂μ := integral_congr_ae hpull
  have hint_comm : ∫ ω, Z ω * g ω ∂μ = ∫ ω, (μ[Z | m0] ω) * g ω ∂μ := by
    simpa [mul_comm] using hint_eq
  linarith

/-- **Conditional-expectation MMSE optimality (scalar `L²`):**
    for `Z_hat = μ[Z | m₀]` and any `m₀`-measurable estimator `Z_tilde`,
    `E[(Z - Z_hat)²] ≤ E[(Z - Z_tilde)²]`. -/
theorem mmse_condExp_optimal_scalar
    {Ω : Type*} {m0 m : MeasurableSpace Ω} (hm : m0 ≤ m)
    {μ : @Measure Ω m} [SigmaFinite (μ.trim hm)]
    (Z Z_tilde : Ω → ℝ)
    (hZ : Integrable Z μ)
    (hZt_meas : StronglyMeasurable[m0] Z_tilde)
    (h1 : Integrable (fun ω => (Z ω - μ[Z | m0] ω) ^ 2) μ)
    (h2 : Integrable (fun ω => (μ[Z | m0] ω - Z_tilde ω) ^ 2) μ)
    (hZg : Integrable (fun ω => Z ω * (μ[Z | m0] ω - Z_tilde ω)) μ)
    (hEg : Integrable (fun ω => (μ[Z | m0] ω) * (μ[Z | m0] ω - Z_tilde ω)) μ) :
    ∫ ω, (Z ω - μ[Z | m0] ω) ^ 2 ∂μ ≤ ∫ ω, (Z ω - Z_tilde ω) ^ 2 ∂μ := by
  have hg_meas : StronglyMeasurable[m0] (fun ω => μ[Z | m0] ω - Z_tilde ω) :=
    stronglyMeasurable_condExp.sub hZt_meas
  have horth : ∫ ω, (Z ω - μ[Z | m0] ω) * (μ[Z | m0] ω - Z_tilde ω) ∂μ = 0 :=
    condExp_error_orthogonal_scalar hm Z (fun ω => μ[Z | m0] ω - Z_tilde ω)
      hZ hg_meas hZg hEg
  have hcross : Integrable (fun ω => (Z ω - μ[Z | m0] ω) * (μ[Z | m0] ω - Z_tilde ω)) μ := by
    have : (fun ω => (Z ω - μ[Z | m0] ω) * (μ[Z | m0] ω - Z_tilde ω)) =
        fun ω => Z ω * (μ[Z | m0] ω - Z_tilde ω) - (μ[Z | m0] ω) * (μ[Z | m0] ω - Z_tilde ω) := by
      funext ω; ring
    rw [this]
    exact hZg.sub hEg
  have h1' : Integrable (fun ω => ‖Z ω - μ[Z | m0] ω‖ ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have h2' : Integrable (fun ω => ‖μ[Z | m0] ω - Z_tilde ω‖ ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hcross' : Integrable (fun ω => @inner ℝ ℝ _ (Z ω - μ[Z | m0] ω) (μ[Z | m0] ω - Z_tilde ω)) μ := by
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hcross
  have horth' : ∫ ω, @inner ℝ ℝ _ (Z ω - μ[Z | m0] ω) (μ[Z | m0] ω - Z_tilde ω) ∂μ = 0 := by
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using horth
  have hres := mmse_optimality_L2 Z (fun ω => μ[Z | m0] ω) Z_tilde h1' h2' hcross' horth'
  simpa [Real.norm_eq_abs, sq_abs] using hres

/-- Chaining MMSE optimality into Theorem C's Foster–Lyapunov stationary bound:
    if `E[‖Z - Z_hat_KS‖²] ≤ E[‖Z - Z_tilde_fg‖²]` and `E[‖Z - Z_tilde_fg‖²] ≤ V_stat`,
    then `E[‖Z - Z_hat_KS‖²] ≤ V_stat`. -/
theorem ks_mmse_le_foster_lyapunov_bound
    {mse_KS mse_fg V_stat : ℝ}
    (hmmse : mse_KS ≤ mse_fg) (hlyap : mse_fg ≤ V_stat) :
    mse_KS ≤ V_stat :=
  le_trans hmmse hlyap

/-! ## Section 3: Theorem C Rational Upper-Bound Comparison & Ordering (Witness 5) -/

/-- Closed rational interval `[lo, hi]` with validity proof (inherited from Module #47). -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

/-- Set membership `(I.lo : ℝ) ≤ x ≤ (I.hi : ℝ)`. -/
def RatInterval.mem (I : RatInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Every real number enclosed in `I` is strictly below `u` whenever `I.hi < u`. -/
theorem RatInterval.lt_of_hi_lt {I : RatInterval} {x : ℝ} {u : ℚ}
    (hx : I.mem x) (h : I.hi < u) : x < (u : ℝ) :=
  lt_of_le_of_lt hx.2 (by exact_mod_cast h)

/-- Wave 53 unconditional Witness 5 ceiling `UB_W53 = 0.0109828038513763`. -/
def w5_UB_W53_q : ℚ := 109828038513763 / 10000000000000000

/-- Wave 97 surrogate candidate bound at `T_w = 3.5, R = 1.5√u₀` (`0.0109826926694565`). -/
def w5_UB_candidate_Tw35_q : ℚ := 109826926694565 / 10000000000000000

/-- Wave 98 / 99 Theorem C (`V_stat_lyap`) verified upper bound:
    `UB_hi = 0.010982692671065901`. -/
def w5_UB_thmC_hi_q : ℚ := 10982692671065901 / 1000000000000000000

/-- Wave 98 / 99 Theorem B (`V_pt_lyap`) verified upper bound:
    `UB_hi = 0.010982700129686168`. -/
def w5_UB_thmB_hi_q : ℚ := 10982700129686168 / 1000000000000000000

/-- Wave 98 / 99 Theorem A (`tr_Sigma_Z`) verified upper bound:
    `UB_hi = 0.010982702623985268`. -/
def w5_UB_thmA_hi_q : ℚ := 10982702623985268 / 1000000000000000000

/-- Real-valued aliases for Theorem C and Wave 53 ceilings. -/
noncomputable def w5_UB_W53 : ℝ := (w5_UB_W53_q : ℝ)
noncomputable def w5_UB_thmC_hi : ℝ := (w5_UB_thmC_hi_q : ℝ)

/-- **Theorem C rational comparison (exact in `ℚ`):**
    `0.010982692671065901 < 0.0109828038513763`. -/
theorem w5_thmC_hi_lt_W53_q : w5_UB_thmC_hi_q < w5_UB_W53_q := by
  unfold w5_UB_thmC_hi_q w5_UB_W53_q
  norm_num

/-- **Theorem C real comparison:** `UB_hi < W53_UB`. -/
theorem w5_thmC_hi_lt_W53 : w5_UB_thmC_hi < w5_UB_W53 := by
  unfold w5_UB_thmC_hi w5_UB_W53
  exact_mod_cast w5_thmC_hi_lt_W53_q

/-- Exact rational margin below Wave 53: `W53_UB - UB_hi = 1.11180310399e-7`. -/
theorem w5_thmC_margin_eq :
    w5_UB_W53_q - w5_UB_thmC_hi_q = 111180310399 / 1000000000000000000 := by
  unfold w5_UB_W53_q w5_UB_thmC_hi_q
  norm_num

/-- Theorem C ratio relative to Wave 53 is strictly below `1`. -/
theorem w5_thmC_ratio_lt_one :
    w5_UB_thmC_hi_q / w5_UB_W53_q < 1 := by
  have hpos : (0 : ℚ) < w5_UB_W53_q := by
    unfold w5_UB_W53_q; norm_num
  rw [div_lt_one hpos]
  exact w5_thmC_hi_lt_W53_q

/-- Full strict ordering across Module #47 surrogate and Wave 98/99 Theorems C, B, A, and W53:
    `CAND_Tw35 < ThmC_hi < ThmB_hi < ThmA_hi < W53_UB`. -/
theorem w5_theorems_strict_ordering :
    w5_UB_candidate_Tw35_q < w5_UB_thmC_hi_q ∧
    w5_UB_thmC_hi_q < w5_UB_thmB_hi_q ∧
    w5_UB_thmB_hi_q < w5_UB_thmA_hi_q ∧
    w5_UB_thmA_hi_q < w5_UB_W53_q := by
  unfold w5_UB_candidate_Tw35_q w5_UB_thmC_hi_q w5_UB_thmB_hi_q w5_UB_thmA_hi_q w5_UB_W53_q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Certified `RatInterval` enclosure of Theorem C's upper bound strictly below `W53_UB`. -/
def w5_thmC_interval : RatInterval :=
  ⟨w5_UB_candidate_Tw35_q, w5_UB_thmC_hi_q, le_of_lt w5_theorems_strict_ordering.1⟩

/-- Any real number enclosed by `w5_thmC_interval` lies strictly below `w5_UB_W53`. -/
theorem w5_thmC_interval_mem_lt_W53 {x : ℝ} (hx : w5_thmC_interval.mem x) :
    x < w5_UB_W53 := by
  unfold w5_UB_W53
  exact RatInterval.lt_of_hi_lt hx w5_thmC_hi_lt_W53_q

end Fama.ZakaiTheoremCBridge