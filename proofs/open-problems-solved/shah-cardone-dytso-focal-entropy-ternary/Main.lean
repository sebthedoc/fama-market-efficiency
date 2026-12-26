import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proof of Conjecture 1 (Shah, Cardone, Dytso, AISTATS 2026)

Source: Jaimin Shah, Martina Cardone, and Alex Dytso,
"Functional Properties of the Focal-Entropy", AISTATS 2026 / arXiv:2603.02533v1,
Section 4.3, p. 8:

> **Conjecture 1.** Let |S| = 3. Then, for all γ > 0, it holds that
> p_min > p_{γ,a}, i.e., d_3 < 0 (i.e., the over-suppression regime is absent
> for |S| = 3).

By Remark 2 (eqs. 32–33, p. 6) and eq. 11 (p. 4), for any minimizer
q = (q₁, q₂, q₃) with q₁ ≥ q₂ ≥ q₃ > 0 and q₁ + q₂ + q₃ = 1, the focal-entropy
function is
  φ_γ(q) = -q L'_γ(q) = (1 - q)^(γ - 1) * (1 - q - γ * q * log q) > 0,
and the corresponding data distribution is p_i = β * q_i / φ_γ(q_i) where
β = (∑ q_v / φ_γ(q_v))⁻¹. Thus d_3 = p_3 - q_3 < 0 iff
  φ_γ(q₃) * (q₁ / φ_γ(q₁) + q₂ / φ_γ(q₂) + q₃ / φ_γ(q₃)) > 1.

We prove this inequality in full generality for ALL γ > 0 and ALL non-uniform
q₁ ≥ q₂ ≥ q₃ > 0 with q₁ + q₂ + q₃ = 1, with zero sorry and standard axioms only.
-/

noncomputable section

open Real Set Filter Topology

namespace FocalEntropyTernary

/-- The paper's auxiliary function `φ_γ(q) = -q L'_γ(q)` (eq. 11, p. 4). -/
def phi (γ q : ℝ) : ℝ :=
  (1 - q) ^ (γ - 1) * (1 - q - γ * q * Real.log q)

/-- Denominator factor `D(γ, q) = 1 - q - γ q log q`. -/
def D (γ q : ℝ) : ℝ :=
  1 - q - γ * q * Real.log q

/-- Inverse slope function `g(γ, q) = q / φ_γ(q) = 1 / (-L'_γ(q))` (Remark 2). -/
def g (γ q : ℝ) : ℝ :=
  q / phi γ q

/-- Numerator factor of `g'(γ, q)`. -/
def N (γ q : ℝ) : ℝ :=
  (1 - q) ^ 2 + 2 * γ * q * (1 - q) + γ * (γ - 1) * q ^ 2 * (-Real.log q)

/-- Exact first derivative of `g(γ, ·)`. -/
def gp (γ q : ℝ) : ℝ :=
  (1 - q) ^ (-γ) * N γ q / (D γ q) ^ 2

/-- Coefficient of `γ^0` in `P / γ`. -/
def c0 (q : ℝ) : ℝ :=
  (1 - q) * ((1 - q) * (5 - 2 * q) + 2 * Real.log q)

/-- Coefficient of `γ^1` in `P / γ`. -/
def c1 (q : ℝ) : ℝ :=
  q * (1 - q) * (5 * (1 - q) + (1 - 3 * q) * (-Real.log q))

/-- Coefficient of `γ^2` in `P / γ`. -/
def c2 (q : ℝ) : ℝ :=
  q ^ 2 * (-Real.log q) * (4 * (1 - q) - q * (-Real.log q))

/-- Coefficient of `γ^3` in `P / γ`. -/
def c3 (q : ℝ) : ℝ :=
  q ^ 3 * (-Real.log q) ^ 2

/-- Polynomial-in-`(γ, -log q)` factor governing the sign of `g''(γ, q)`. -/
def P (γ q : ℝ) : ℝ :=
  γ * (c0 q + c1 q * γ + c2 q * γ ^ 2 + c3 q * γ ^ 3)

/-! ### Elementary logarithmic inequalities -/

lemma log_one_div (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  rw [one_div, Real.log_inv]

lemma neg_log_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < -Real.log q := by
  linarith [Real.log_neg hq0 hq1]

lemma q_mul_neg_log_le {q : ℝ} (hq0 : 0 < q) : q * (-Real.log q) ≤ 1 - q := by
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hq0)
  rw [log_one_div] at h
  have hmul := mul_le_mul_of_nonneg_left h hq0.le
  have : q * (1 / q - 1) = 1 - q := by field_simp
  linarith

lemma log_48_lt_4 : Real.log 48 < 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 48)]
  have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2.718 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

lemma log_7_gt_194 : (1.94 : ℝ) < Real.log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 7)]
  have he : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < (2.7183 : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have h06 : (1.06 : ℝ) ≤ Real.exp (0.06 : ℝ) := by
    linarith [Real.add_one_le_exp (0.06 : ℝ)]
  have hprod : Real.exp (1.94 : ℝ) * Real.exp (0.06 : ℝ) = Real.exp 2 := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp (1.94 : ℝ) * (1.06 : ℝ) ≤ Real.exp 2 := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left h06 (Real.exp_pos _).le
  have h2 : (2.7183 : ℝ) ^ 2 < 7 * (1.06 : ℝ) := by norm_num
  linarith

lemma log_7_lt_195 : Real.log 7 < (1.95 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 7)]
  have he : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2 : (2.7182 : ℝ) ^ 2 < Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have h05 : (0.95 : ℝ) ≤ Real.exp (-0.05 : ℝ) := by
    linarith [Real.add_one_le_exp (-0.05 : ℝ)]
  have hprod : Real.exp 2 * Real.exp (-0.05 : ℝ) = Real.exp (1.95 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp 2 * (0.95 : ℝ) ≤ Real.exp (1.95 : ℝ) := by
    rw [← hprod]
    exact mul_le_mul_of_nonneg_left h05 (Real.exp_pos _).le
  have h2 : (7 : ℝ) < (2.7182 : ℝ) ^ 2 * (0.95 : ℝ) := by norm_num
  linarith

lemma log_3_gt_109 : (1.09 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
  have he : Real.exp 1 < (2.7183 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h09 : (1.09 : ℝ) ≤ Real.exp (0.09 : ℝ) := by
    linarith [Real.add_one_le_exp (0.09 : ℝ)]
  have hprod : Real.exp (1.09 : ℝ) = Real.exp 1 * Real.exp (0.09 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  -- Wait: e^1.09 * e^(-0.09) = e, so e^1.09 * 0.91 ≤ e!
  have h09' : (0.91 : ℝ) ≤ Real.exp (-0.09 : ℝ) := by
    linarith [Real.add_one_le_exp (-0.09 : ℝ)]
  have hprod' : Real.exp (1.09 : ℝ) * Real.exp (-0.09 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 : Real.exp (1.09 : ℝ) * (0.91 : ℝ) ≤ Real.exp 1 := by
    rw [← hprod']
    exact mul_le_mul_of_nonneg_left h09' (Real.exp_pos _).le
  linarith

lemma log_3_lt_110 : Real.log 3 < (1.10 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
  have he : (2.7182 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsum : (1.105 : ℝ) ≤ Real.exp (0.10 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.10) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h ⊢
    linarith
  have hprod : Real.exp (1.10 : ℝ) = Real.exp 1 * Real.exp (0.10 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hprod]
  nlinarith

lemma tendsto_mul_log_zero_nhdsGT :
    Tendsto (fun q : ℝ => q * Real.log q) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto (fun q : ℝ => -2 * Real.sqrt q) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by simpa using Real.continuous_sqrt.tendsto 0
    have h : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := h0.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (-2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsqrt tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with q hq
    have hr0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq.1
    have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.1.le
    have hlog : Real.log q = 2 * Real.log (Real.sqrt q) := by
      have : Real.log (Real.sqrt q * Real.sqrt q) = Real.log (Real.sqrt q) + Real.log (Real.sqrt q) :=
        Real.log_mul hr0.ne' hr0.ne'
      rw [hsq] at this; linarith
    have hbound : Real.sqrt q * (-Real.log (Real.sqrt q)) ≤ 1 - Real.sqrt q :=
      q_mul_neg_log_le hr0
    have h1 : q * (-Real.log q) = 2 * Real.sqrt q * (Real.sqrt q * (-Real.log (Real.sqrt q))) := by
      calc q * (-Real.log q) = (Real.sqrt q * Real.sqrt q) * (-(2 * Real.log (Real.sqrt q))) := by
              rw [hsq, hlog]
        _ = 2 * Real.sqrt q * (Real.sqrt q * (-Real.log (Real.sqrt q))) := by ring
    have h2 : q * (-Real.log q) ≤ 2 * Real.sqrt q := by
      rw [h1]
      have : Real.sqrt q * (-Real.log (Real.sqrt q)) ≤ 1 := by linarith
      nlinarith
    linarith
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with q hq
    exact mul_nonpos_of_nonneg_of_nonpos hq.1.le (Real.log_neg hq.1 hq.2).le

/-! ### Basic positivity and exact derivatives of `g` -/

lemma D_pos {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < D γ q := by
  unfold D
  have hnl : 0 < -Real.log q := neg_log_pos hq0 hq1
  have hterm : 0 < γ * q * (-Real.log q) := by positivity
  linarith

lemma phi_pos {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < phi γ q := by
  unfold phi
  have h1 : 0 < (1 - q) ^ (γ - 1) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : 0 < D γ q := D_pos hγ hq0 hq1
  exact mul_pos h1 h2

lemma g_eq_div_D {γ q : ℝ} (hq1 : q < 1) :
    g γ q = q * (1 - q) ^ (1 - γ) / D γ q := by
  unfold g phi D
  have h1q : 0 < 1 - q := by linarith
  have hpow : ((1 - q) ^ (γ - 1))⁻¹ = (1 - q) ^ (1 - γ) := by
    rw [← Real.rpow_neg h1q.le]
    congr 1; ring
  rw [div_eq_mul_inv q ((1 - q) ^ (γ - 1) * (1 - q - γ * q * Real.log q)),
      mul_inv, hpow, div_eq_mul_inv (q * (1 - q) ^ (1 - γ))]
  ring

lemma N_pos {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < N γ q := by
  unfold N
  have h1q : 0 < 1 - q := by linarith
  have hnl : 0 < -Real.log q := neg_log_pos hq0 hq1
  by_cases h1 : 1 ≤ γ
  · have ht1 : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1q
    have ht2 : 0 < 2 * γ * q * (1 - q) := by positivity
    have ht3 : 0 ≤ γ * (γ - 1) * q ^ 2 * (-Real.log q) := by
      have : 0 ≤ γ - 1 := by linarith
      positivity
    linarith
  · push Not at h1
    have hql : q * (-Real.log q) ≤ 1 - q := q_mul_neg_log_le hq0
    have hc : 0 ≤ γ * (1 - γ) * q := by
      have : 0 < 1 - γ := by linarith
      positivity
    have hmul : γ * (1 - γ) * q * (q * (-Real.log q)) ≤ γ * (1 - γ) * q * (1 - q) :=
      mul_le_mul_of_nonneg_left hql hc
    have ht1 : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1q
    have hpos : 0 < γ * (1 + γ) * q * (1 - q) := by positivity
    linarith

lemma gp_pos {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < gp γ q := by
  unfold gp
  have h1 : 0 < (1 - q) ^ (-γ) := Real.rpow_pos_of_pos (by linarith) _
  have h2 : 0 < N γ q := N_pos hγ hq0 hq1
  have h3 : 0 < (D γ q) ^ 2 := sq_pos_of_pos (D_pos hγ hq0 hq1)
  positivity

lemma hasDerivAt_D {γ q : ℝ} (hq0 : 0 < q) :
    HasDerivAt (D γ) (-1 - γ + γ * (-Real.log q)) q := by
  unfold D
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => γ * x * Real.log x) (γ * Real.log q + γ) q := by
    have hmul : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log q + q * q⁻¹) q :=
      (hasDerivAt_id q).mul (Real.hasDerivAt_log hq0.ne')
    have hmul' := hmul.const_mul γ
    refine (hmul'.congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)).congr_deriv ?_
    field_simp
  refine (h1.sub h2).congr_deriv ?_
  ring

lemma hasDerivAt_g {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (g γ) (gp γ q) q := by
  have h1q : 0 < 1 - q := by linarith
  have hDpos : 0 < D γ q := D_pos hγ hq0 hq1
  have hD : HasDerivAt (D γ) (-1 - γ + γ * (-Real.log q)) q := hasDerivAt_D hq0
  have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (1 - γ)) (-(1 - γ) * (1 - q) ^ (-γ)) q := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    have hr := hsub.rpow_const (p := 1 - γ) (Or.inl h1q.ne')
    refine hr.congr_deriv ?_
    have : (1 - γ) - 1 = -γ := by ring
    rw [this]; ring
  have hsplit : (1 - q) ^ (1 - γ) = (1 - q) * (1 - q) ^ (-γ) := by
    have h := Real.rpow_add h1q 1 (-γ)
    rw [Real.rpow_one] at h
    have heq : 1 + -γ = 1 - γ := by ring
    rwa [heq] at h
  have hnum : HasDerivAt (fun x : ℝ => x * (1 - x) ^ (1 - γ))
      ((1 - q) ^ (-γ) * (1 - (2 - γ) * q)) q := by
    have hmul := (hasDerivAt_id q).mul hpow
    refine hmul.congr_deriv ?_
    simp only [id_eq]
    rw [hsplit]; ring
  have hquot := hnum.div hD hDpos.ne'
  have heq : (fun x : ℝ => g γ x) =ᶠ[𝓝 q]
      (fun x : ℝ => x * (1 - x) ^ (1 - γ) / D γ x) := by
    filter_upwards [Iio_mem_nhds hq1] with x hx
    exact g_eq_div_D hx
  refine (hquot.congr_of_eventuallyEq heq).congr_deriv ?_
  unfold gp N D
  rw [hsplit]
  field_simp
  ring

lemma hasDerivAt_N {γ q : ℝ} (hq0 : 0 < q) :
    HasDerivAt (N γ)
      (-2 * (1 - q) + 2 * γ * (1 - 2 * q) + γ * (γ - 1) * q * (2 * (-Real.log q) - 1)) q := by
  unfold N
  have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - q)) q := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    exact (hsub.pow 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 2 * γ * x * (1 - x)) (2 * γ * (1 - 2 * q)) q := by
    have ha : HasDerivAt (fun x : ℝ => 2 * γ * x) (2 * γ) q :=
      ((hasDerivAt_id q).const_mul (2 * γ)).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    exact (ha.mul hb).congr_deriv (by simp; ring)
  have h3 : HasDerivAt (fun x : ℝ => γ * (γ - 1) * x ^ 2 * (-Real.log x))
      (γ * (γ - 1) * q * (2 * (-Real.log q) - 1)) q := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q :=
      ((hasDerivAt_id q).pow 2).congr_deriv (by simp)
    have hb : HasDerivAt (fun x : ℝ => -Real.log x) (-q⁻¹) q :=
      (Real.hasDerivAt_log hq0.ne').neg
    have hmul := (ha.mul hb).const_mul (γ * (γ - 1))
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp; ring)).congr_deriv ?_
    field_simp
    ring
  exact (h1.add h2).add h3

lemma hasDerivAt_gp {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (gp γ) (gp γ q * P γ q / ((1 - q) * D γ q * N γ q)) q := by
  have h1q : 0 < 1 - q := by linarith
  have hDpos : 0 < D γ q := D_pos hγ hq0 hq1
  have hNpos : 0 < N γ q := N_pos hγ hq0 hq1
  have hpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (-γ)) (γ * (1 - q) ^ (-γ - 1)) q := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    exact (hsub.rpow_const (p := -γ) (Or.inl h1q.ne')).congr_deriv (by ring)
  have hN := hasDerivAt_N (γ := γ) hq0
  have hD := hasDerivAt_D (γ := γ) hq0
  have hD2 : HasDerivAt (fun x : ℝ => (D γ x) ^ 2)
      (2 * D γ q * (-1 - γ + γ * (-Real.log q))) q :=
    (hD.pow 2).congr_deriv (by ring)
  have hnum := hpow.mul hN
  have hquot := hnum.div hD2 (pow_ne_zero 2 hDpos.ne')
  refine (hquot.congr_of_eventuallyEq (Eventually.of_forall fun x => by
    unfold gp; simp)).congr_deriv ?_
  have hcancel : gp γ q * P γ q / ((1 - q) * D γ q * N γ q) =
      (1 - q) ^ (-γ - 1) * P γ q / (D γ q) ^ 3 := by
    have hsplit : (1 - q) ^ (-γ) = (1 - q) * (1 - q) ^ (-γ - 1) := by
      have h := Real.rpow_add h1q 1 (-γ - 1)
      rw [Real.rpow_one] at h
      have heq : 1 + (-γ - 1) = -γ := by ring
      rwa [heq] at h
    unfold gp
    rw [hsplit]
    field_simp [h1q.ne', hDpos.ne', hNpos.ne']
  rw [hcancel]
  have hsplit : (1 - q) ^ (-γ) = (1 - q) * (1 - q) ^ (-γ - 1) := by
    have h := Real.rpow_add h1q 1 (-γ - 1)
    rw [Real.rpow_one] at h
    have heq : 1 + (-γ - 1) = -γ := by ring
    rwa [heq] at h
  simp only [Pi.mul_apply]
  rw [hsplit]
  unfold P c0 c1 c2 c3 D N
  field_simp [hDpos.ne']
  ring

/-! ### Positivity of `P` on `[1/7, 1)` and monotonicity of `P / (γ(1-q))` on `(0, 1/7]` -/

lemma c1_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < c1 q := by
  unfold c1
  have h1q : 0 < 1 - q := by linarith
  have hnl : 0 < -Real.log q := neg_log_pos hq0 hq1
  have hinner : 0 < 5 * (1 - q) + (1 - 3 * q) * (-Real.log q) := by
    by_cases h : q ≤ 1 / 3
    · nlinarith
    · push Not at h
      have hql : q * (-Real.log q) ≤ 1 - q := q_mul_neg_log_le hq0
      have hmul : (3 * q - 1) * (q * (-Real.log q)) ≤ (3 * q - 1) * (1 - q) :=
        mul_le_mul_of_nonneg_left hql (by linarith)
      nlinarith
  positivity

lemma c2_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < c2 q := by
  unfold c2
  have h1q : 0 < 1 - q := by linarith
  have hnl : 0 < -Real.log q := neg_log_pos hq0 hq1
  have hql : q * (-Real.log q) ≤ 1 - q := q_mul_neg_log_le hq0
  have hinner : 0 < 4 * (1 - q) - q * (-Real.log q) := by linarith
  positivity

lemma c3_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : 0 < c3 q := by
  unfold c3
  have hnl : 0 < -Real.log q := neg_log_pos hq0 hq1
  positivity

/-- `f0 q = (1 - q) * (5 - 2 q) + 2 log q = c0 q / (1 - q)`. -/
def f0 (q : ℝ) : ℝ :=
  (1 - q) * (5 - 2 * q) + 2 * Real.log q

lemma hasDerivAt_f0 {q : ℝ} (hq0 : 0 < q) :
    HasDerivAt f0 ((4 * q ^ 2 - 7 * q + 2) / q) q := by
  unfold f0
  have ha : HasDerivAt (fun x : ℝ => (1 - x) * (5 - 2 * x)) (-7 + 4 * q) q := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q :=
      ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 5 - 2 * x) (-2) q :=
      ((hasDerivAt_const q (5 : ℝ)).sub ((hasDerivAt_id q).const_mul 2)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by simp; ring)
  have hb : HasDerivAt (fun x : ℝ => 2 * Real.log x) (2 * q⁻¹) q :=
    (Real.hasDerivAt_log hq0.ne').const_mul 2
  refine (ha.add hb).congr_deriv ?_
  field_simp
  ring

lemma f0_inv7_pos : 0 < f0 (1 / 7) := by
  unfold f0
  rw [log_one_div 7]
  linarith [log_7_lt_195]

lemma f0_pos_on_ge_inv7 {q : ℝ} (hq : 1 / 7 ≤ q) (hq1 : q < 1) : 0 < f0 q := by
  set s := Real.sqrt 17
  set qm := (7 - s) / 8
  have hs_lo : (4 : ℝ) < s := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : s < (4.2 : ℝ) := by
    rw [show (4.2 : ℝ) = Real.sqrt (4.2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_sq : s ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hqm_lo : 1 / 7 < qm := by dsimp [qm]; linarith
  have hqm_hi : qm < 1 := by dsimp [qm]; linarith
  have hcont_f0 : ∀ x ∈ Icc (1 / 7 : ℝ) 1, ContinuousWithinAt f0 (Icc (1 / 7) 1) x := fun x hx =>
    (hasDerivAt_f0 (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f0 (Icc (1 / 7) qm) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_f0 (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_f0 hx0).deriv]
      have hquad : 0 < 4 * x ^ 2 - 7 * x + 2 := by
        have hfact : 4 * x ^ 2 - 7 * x + 2 = 4 * (x - qm) * (x - (7 + s) / 8) := by
          dsimp [qm]; nlinarith [hs_sq]
        have hf1 : x - qm < 0 := by linarith [hx.2]
        have hf2 : x - (7 + s) / 8 < 0 := by linarith [hx.2, hs_lo]
        rw [hfact]
        nlinarith [mul_pos_of_neg_of_neg hf1 hf2]
      exact div_pos hquad hx0
  have hanti : StrictAntiOn f0 (Icc qm 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_f0 (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      rw [(hasDerivAt_f0 hx0).deriv]
      have hquad : 4 * x ^ 2 - 7 * x + 2 < 0 := by
        have hfact : 4 * x ^ 2 - 7 * x + 2 = 4 * (x - qm) * (x - (7 + s) / 8) := by
          dsimp [qm]; nlinarith [hs_sq]
        have hf1 : 0 < x - qm := by linarith [hx.1]
        have hf2 : x - (7 + s) / 8 < 0 := by linarith [hx.2, hs_lo]
        rw [hfact]
        nlinarith [mul_neg_of_pos_of_neg hf1 hf2]
      exact div_neg_of_neg_of_pos hquad hx0
  by_cases hle : q ≤ qm
  · have := hmono.monotoneOn ⟨le_rfl, hqm_lo.le⟩ ⟨hq, hle⟩ hq
    linarith [f0_inv7_pos]
  · push Not at hle
    have h1 : f0 1 = 0 := by unfold f0; simp
    have := hanti ⟨hle.le, hq1.le⟩ ⟨hqm_hi.le, le_rfl⟩ hq1
    linarith

lemma c0_pos_on_ge_inv7 {q : ℝ} (hq : 1 / 7 ≤ q) (hq1 : q < 1) : 0 < c0 q := by
  have heq : c0 q = (1 - q) * f0 q := by unfold c0 f0; ring
  rw [heq]
  exact mul_pos (by linarith) (f0_pos_on_ge_inv7 hq hq1)

lemma P_pos_on_ge_inv7 {γ q : ℝ} (hγ : 0 < γ) (hq : 1 / 7 ≤ q) (hq1 : q < 1) : 0 < P γ q := by
  have hq0 : 0 < q := by linarith
  unfold P
  have h0 := c0_pos_on_ge_inv7 hq hq1
  have h1 := c1_pos hq0 hq1
  have h2 := c2_pos hq0 hq1
  have h3 := c3_pos hq0 hq1
  have ht1 : 0 < c1 q * γ := by positivity
  have ht2 : 0 < c2 q * γ ^ 2 := by positivity
  have ht3 : 0 < c3 q * γ ^ 3 := by positivity
  exact mul_pos hγ (by linarith)

lemma f0_strictMono_on_inv7 : StrictMonoOn f0 (Ioc 0 (1 / 7)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (hasDerivAt_f0 hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_f0 hx.1).deriv]
    have hquad : 0 < 4 * x ^ 2 - 7 * x + 2 := by nlinarith [hx.1, hx.2, sq_nonneg x]
    exact div_pos hquad hx.1

lemma c1_div_strictMono_on_inv7 : StrictMonoOn (fun q => c1 q / (1 - q)) (Ioc 0 (1 / 7)) := by
  set h := fun q : ℝ => 5 * q * (1 - q) + q * (1 - 3 * q) * (-Real.log q)
  have heq : ∀ q ∈ Ioc (0 : ℝ) (1 / 7), c1 q / (1 - q) = h q := by
    intro q hq
    have h1q : (1 - q) ≠ 0 := by linarith [hq.2]
    unfold c1; dsimp [h]; field_simp
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt h (4 - 7 * x + (1 - 6 * x) * (-Real.log x)) x := by
    intro x hx0
    dsimp [h]
    have ha : HasDerivAt (fun t : ℝ => 5 * t * (1 - t)) (5 - 10 * x) x := by
      have h1 : HasDerivAt (fun t : ℝ => 5 * t) 5 x :=
        ((hasDerivAt_id x).const_mul (5 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hb : HasDerivAt (fun t : ℝ => t * (1 - 3 * t)) (1 - 6 * x) x := by
      have h2 : HasDerivAt (fun t : ℝ => 1 - 3 * t) (-3) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 3)).congr_deriv (by ring)
      exact ((hasDerivAt_id x).mul h2).congr_deriv (by simp only [id_eq]; ring)
    have hc : HasDerivAt (fun t : ℝ => -Real.log t) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').neg
    refine (ha.add (hb.mul hc)).congr_deriv ?_
    field_simp
    ring
  refine StrictMonoOn.congr ?_ (fun q hq => (heq q hq).symm)
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (hderiv x hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hderiv x hx.1).deriv]
    have hnl : 0 < -Real.log x := neg_log_pos hx.1 (by linarith [hx.2])
    nlinarith [hx.2]

lemma c2_div_strictMono_on_inv7 : StrictMonoOn (fun q => c2 q / (1 - q)) (Ioc 0 (1 / 7)) := by
  set h := fun q : ℝ => 4 * q ^ 2 * (-Real.log q) - q ^ 3 * (-Real.log q) ^ 2 / (1 - q)
  have heq : ∀ q ∈ Ioc (0 : ℝ) (1 / 7), c2 q / (1 - q) = h q := by
    intro q hq
    have h1q : (1 - q) ≠ 0 := by linarith [hq.2]
    unfold c2; dsimp [h]; field_simp [h1q]; ring
  have hderiv : ∀ x : ℝ, 0 < x → x < 1 →
      HasDerivAt h
        (x * (4 * (2 * (-Real.log x) - 1) -
          x * (-Real.log x) * ((3 - 2 * x) * (-Real.log x) - 2 * (1 - x)) / (1 - x) ^ 2)) x := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := by linarith
    dsimp [h]
    have hnl_d : HasDerivAt (fun t : ℝ => -Real.log t) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx0.ne').neg
    have ht1 : HasDerivAt (fun t : ℝ => 4 * t ^ 2 * (-Real.log t))
        (4 * x * (2 * (-Real.log x) - 1)) x := by
      have hp : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x :=
        (((hasDerivAt_id x).pow 2).const_mul 4).congr_deriv (by simp; ring)
      refine (hp.mul hnl_d).congr_deriv ?_
      field_simp; ring
    have hnum : HasDerivAt (fun t : ℝ => t ^ 3 * (-Real.log t) ^ 2)
        (x ^ 2 * (-Real.log x) * (3 * (-Real.log x) - 2)) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
        ((hasDerivAt_id x).pow 3).congr_deriv (by simp)
      have hlp : HasDerivAt (fun t : ℝ => (-Real.log t) ^ 2) (2 * (-Real.log x) * (-x⁻¹)) x :=
        (hnl_d.pow 2).congr_deriv (by ring)
      refine (hp.mul hlp).congr_deriv ?_
      field_simp; ring
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    have ht2 := hnum.div hden h1x.ne'
    refine (ht1.sub ht2).congr_deriv ?_
    field_simp; ring
  refine StrictMonoOn.congr ?_ (fun q hq => (heq q hq).symm)
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (hderiv x hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    have h1x : 0 < 1 - x := by linarith
    set l := -Real.log x
    have hl_gt : (1.94 : ℝ) < l := by
      have : Real.log x < Real.log (1 / 7 : ℝ) := Real.log_lt_log hx0 hx.2
      rw [log_one_div 7] at this
      dsimp [l]; linarith [log_7_gt_194]
    rw [(hderiv x hx0 hx1).deriv]
    have hxl : x * l ≤ 1 - x := q_mul_neg_log_le hx0
    have hbound : x * l * ((3 - 2 * x) * l - 2 * (1 - x)) / (1 - x) ^ 2 ≤ 3 * l / (1 - x) := by
      have hnum1 : x * l * ((3 - 2 * x) * l - 2 * (1 - x)) ≤ x * l * (3 * l) := by
        have hsub : (3 - 2 * x) * l - 2 * (1 - x) ≤ 3 * l := by nlinarith
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      have hnum2 : x * l * (3 * l) ≤ (1 - x) * (3 * l) :=
        mul_le_mul_of_nonneg_right hxl (by linarith)
      have h12 : x * l * ((3 - 2 * x) * l - 2 * (1 - x)) ≤ (1 - x) * (3 * l) :=
        le_trans hnum1 hnum2
      calc x * l * ((3 - 2 * x) * l - 2 * (1 - x)) / (1 - x) ^ 2
          ≤ (1 - x) * (3 * l) / (1 - x) ^ 2 :=
            div_le_div_of_nonneg_right h12 (sq_nonneg _)
        _ = 3 * l / (1 - x) := by field_simp
    have h3l : 3 * l / (1 - x) ≤ (7 / 2 : ℝ) * l := by
      rw [div_le_iff₀ h1x]
      nlinarith [hx.2]
    have hpos_in : 0 < 4 * (2 * l - 1) - x * l * ((3 - 2 * x) * l - 2 * (1 - x)) / (1 - x) ^ 2 := by
      linarith
    exact mul_pos hx0 hpos_in

lemma c3_div_strictMono_on_inv7 : StrictMonoOn (fun q => c3 q / (1 - q)) (Ioc 0 (1 / 7)) := by
  have heq : ∀ q ∈ Ioc (0 : ℝ) (1 / 7), c3 q / (1 - q) = (q * (q * (-Real.log q)) ^ 2) / (1 - q) := by
    intro q _; unfold c3; ring
  refine StrictMonoOn.congr ?_ (fun q hq => (heq q hq).symm)
  have hql_mono : StrictMonoOn (fun q : ℝ => q * (-Real.log q)) (Ioc 0 (1 / 7)) := by
    have hderiv : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun t : ℝ => t * (-Real.log t)) (-Real.log x - 1) x := by
      intro x hx0
      have h := (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne').neg
      refine h.congr_deriv ?_; simp only [id_eq, Pi.neg_apply]; field_simp; ring
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · intro x hx
      exact (hderiv x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hderiv x hx.1).deriv]
      have : Real.log x < Real.log (1 / 7 : ℝ) := Real.log_lt_log hx.1 hx.2
      rw [log_one_div 7] at this
      linarith [log_7_gt_194]
  intro a ha b hb hab
  have ha0 : 0 < a := ha.1
  have hb0 : 0 < b := hb.1
  have h1a : 0 < 1 - a := by linarith [ha.2]
  have h1b : 0 < 1 - b := by linarith [hb.2]
  have hqla : 0 < a * (-Real.log a) := mul_pos ha0 (neg_log_pos ha0 (by linarith [ha.2]))
  have hqlb : a * (-Real.log a) < b * (-Real.log b) := hql_mono ha hb hab
  have hnum : a * (a * (-Real.log a)) ^ 2 < b * (b * (-Real.log b)) ^ 2 := by
    have hsq : (a * (-Real.log a)) ^ 2 < (b * (-Real.log b)) ^ 2 :=
      pow_lt_pow_left₀ hqlb hqla.le (by norm_num)
    nlinarith [sq_pos_of_pos hqla]
  have hden : 1 - b < 1 - a := by linarith
  have hb_num_pos : 0 < b * (b * (-Real.log b)) ^ 2 := by
    have hqlb_pos : 0 < b * (-Real.log b) := lt_trans hqla hqlb
    positivity
  calc a * (a * (-Real.log a)) ^ 2 / (1 - a)
      < b * (b * (-Real.log b)) ^ 2 / (1 - a) := div_lt_div_of_pos_right hnum h1a
    _ < b * (b * (-Real.log b)) ^ 2 / (1 - b) := div_lt_div_of_pos_left hb_num_pos h1b hden

lemma P_div_strictMono_on_inv7 {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (fun q => P γ q / (γ * (1 - q))) (Ioc 0 (1 / 7)) := by
  have heq : ∀ q ∈ Ioc (0 : ℝ) (1 / 7),
      P γ q / (γ * (1 - q)) =
        f0 q + γ * (c1 q / (1 - q)) + γ ^ 2 * (c2 q / (1 - q)) + γ ^ 3 * (c3 q / (1 - q)) := by
    intro q hq
    have h1q : (1 - q) ≠ 0 := by linarith [hq.2]
    unfold P c0 f0
    field_simp
  refine StrictMonoOn.congr ?_ (fun q hq => (heq q hq).symm)
  intro a ha b hb hab
  have h0 := f0_strictMono_on_inv7 ha hb hab
  have h1 := c1_div_strictMono_on_inv7 ha hb hab
  have h2 := c2_div_strictMono_on_inv7 ha hb hab
  have h3 := c3_div_strictMono_on_inv7 ha hb hab
  nlinarith [sq_pos_of_pos hγ, pow_pos hγ 3]

/-! ### Step 1a: `g'(γ, 1/3) > 1` for all `γ > 0` -/

lemma one_lt_gp_one_third {γ : ℝ} (hγ : 0 < γ) : 1 < gp γ (1 / 3) := by
  unfold gp
  have hDpos : 0 < D γ (1 / 3) := D_pos hγ (by norm_num) (by norm_num)
  rw [one_lt_div (sq_pos_of_pos hDpos)]
  set l3 := Real.log 3
  set l2 := Real.log 2
  set l32 := Real.log (3 / 2)
  have hl3_def : -Real.log (1 / 3 : ℝ) = l3 := by rw [log_one_div 3]; ring
  have hl32_eq : l32 = l3 - l2 := by
    dsimp [l32, l3, l2]; rw [Real.log_div (by norm_num) (by norm_num)]
  have hl3_pos : 0 < l3 := Real.log_pos (by norm_num)
  have hl32_pos : 0 < l32 := Real.log_pos (by norm_num)
  have hD_eq : D γ (1 / 3) = (2 + γ * l3) / 3 := by
    unfold D; rw [show Real.log (1 / 3 : ℝ) = -l3 from log_one_div 3]; ring
  have hN_eq : N γ (1 / 3) = (4 + 4 * γ + γ * (γ - 1) * l3) / 9 := by
    unfold N; rw [hl3_def]; ring
  rw [hD_eq, hN_eq]
  have hrpow : (1 - (1 / 3 : ℝ)) ^ (-γ) = Real.exp (γ * l32) := by
    rw [show (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    dsimp [l32]; ring_nf
  rw [hrpow]
  have hexp : 1 + γ * l32 ≤ Real.exp (γ * l32) := by
    linarith [Real.add_one_le_exp (γ * l32)]
  have hnum_pos : 0 < 4 + 4 * γ + γ * (γ - 1) * l3 := by
    have : 0 < N γ (1 / 3) := N_pos hγ (by norm_num) (by norm_num)
    rw [hN_eq] at this; linarith
  have h48 : 0 < 4 - l3 - 4 * l2 := by
    have hlog48 : l3 + 4 * l2 = Real.log 48 := by
      dsimp [l3, l2]
      have : (48 : ℝ) = 3 * 2 ^ 4 := by norm_num
      rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    linarith [log_48_lt_4]
  have hl2_lt : l2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hc2_pos : 0 < l3 + l32 * (4 - l3) - l3 ^ 2 := by
    nlinarith [hl32_eq, log_3_gt_109, log_3_lt_110]
  have hpoly : (2 + γ * l3) ^ 2 < (1 + γ * l32) * (4 + 4 * γ + γ * (γ - 1) * l3) := by
    have hdiff : (1 + γ * l32) * (4 + 4 * γ + γ * (γ - 1) * l3) - (2 + γ * l3) ^ 2 =
        γ * (4 - l3 - 4 * l2) + γ ^ 2 * (l3 + l32 * (4 - l3) - l3 ^ 2) + γ ^ 3 * (l32 * l3) := by
      rw [hl32_eq]; ring
    have h1 : 0 < γ * (4 - l3 - 4 * l2) := by positivity
    have h2 : 0 < γ ^ 2 * (l3 + l32 * (4 - l3) - l3 ^ 2) := by positivity
    have h3 : 0 < γ ^ 3 * (l32 * l3) := by positivity
    linarith
  have hmul : (1 + γ * l32) * (4 + 4 * γ + γ * (γ - 1) * l3) ≤
      Real.exp (γ * l32) * (4 + 4 * γ + γ * (γ - 1) * l3) :=
    mul_le_mul_of_nonneg_right hexp hnum_pos.le
  linarith

/-! ### Step 1b: Monotonicity comparison `g'(q₂) < g'(q₁)` for `0 < q₂ < q₁ < 1, 1/3 ≤ q₁` -/

lemma tendsto_gp_zero {γ : ℝ} (_hγ : 0 < γ) :
    Tendsto (gp γ) (𝓝[>] 0) (𝓝 1) := by
  have hql : Tendsto (fun q : ℝ => q * (-Real.log q)) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_neg] using tendsto_mul_log_zero_nhdsGT.neg
  have hq0 : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hq2l : Tendsto (fun q : ℝ => q ^ 2 * (-Real.log q)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun q : ℝ => q * (q * (-Real.log q))) (𝓝[>] 0) (𝓝 (0 * 0)) :=
      hq0.mul hql
    simpa [sq, mul_assoc] using h
  have h1q : Tendsto (fun q : ℝ => 1 - q) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq0
  have hpow : Tendsto (fun q : ℝ => (1 - q) ^ (-γ)) (𝓝[>] 0) (𝓝 1) := by
    have h := h1q.rpow_const (p := -γ) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
    simpa using h
  have hD : Tendsto (D γ) (𝓝[>] 0) (𝓝 1) := by
    have heq : D γ = fun q : ℝ => 1 - q + γ * (q * (-Real.log q)) := by
      ext q; unfold D; ring
    rw [heq]
    simpa using h1q.add (hql.const_mul γ)
  have hN : Tendsto (N γ) (𝓝[>] 0) (𝓝 1) := by
    have heq : N γ = fun q : ℝ => (1 - q) ^ 2 + 2 * γ * (q * (1 - q)) +
        γ * (γ - 1) * (q ^ 2 * (-Real.log q)) := by
      ext q; unfold N; ring
    rw [heq]
    have ht1 : Tendsto (fun q : ℝ => (1 - q) ^ 2) (𝓝[>] 0) (𝓝 1) := by
      simpa using h1q.pow 2
    have ht2 : Tendsto (fun q : ℝ => 2 * γ * (q * (1 - q))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hq0.mul h1q).const_mul (2 * γ)
    have ht3 : Tendsto (fun q : ℝ => γ * (γ - 1) * (q ^ 2 * (-Real.log q))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hq2l.const_mul (γ * (γ - 1))
    simpa using (ht1.add ht2).add ht3
  have hnum : Tendsto (fun q : ℝ => (1 - q) ^ (-γ) * N γ q) (𝓝[>] 0) (𝓝 1) := by
    simpa using hpow.mul hN
  have hden : Tendsto (fun q : ℝ => (D γ q) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using hD.pow 2
  have hdiv : Tendsto (fun q : ℝ => (1 - q) ^ (-γ) * N γ q / (D γ q) ^ 2) (𝓝[>] 0) (𝓝 (1 / 1)) :=
    hnum.div hden (by norm_num)
  rw [div_one] at hdiv
  exact hdiv

lemma gp_strictMono_on_ge_one_third {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (gp γ) (Ico (1 / 3) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro x hx
    exact (hasDerivAt_gp hγ (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := hx.2
    rw [(hasDerivAt_gp hγ hx0 hx1).deriv]
    have hgp := gp_pos hγ hx0 hx1
    have hP := P_pos_on_ge_inv7 hγ (by linarith [hx.1] : 1 / 7 ≤ x) hx1
    have hD := D_pos hγ hx0 hx1
    have hN := N_pos hγ hx0 hx1
    positivity

lemma gp_lt_gp_one_third {γ q : ℝ} (hγ : 0 < γ) (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    gp γ q < gp γ (1 / 3) := by
  by_cases hP : P γ q < 0
  · have hPneg : ∀ x ∈ Ioc (0 : ℝ) q, P γ x < 0 := by
      intro x hx
      have hle : P γ x / (γ * (1 - x)) ≤ P γ q / (γ * (1 - q)) := by
        by_cases hq7 : q ≤ 1 / 7
        · exact (P_div_strictMono_on_inv7 hγ).monotoneOn ⟨hx.1, by linarith [hx.2]⟩ ⟨hq0, hq7⟩ hx.2
        · push Not at hq7
          have := P_pos_on_ge_inv7 hγ hq7.le (by linarith : q < 1)
          linarith
      have hq_den : 0 < γ * (1 - q) := by nlinarith
      have hx_den : 0 < γ * (1 - x) := by nlinarith [hx.2]
      have : P γ q / (γ * (1 - q)) < 0 := div_neg_of_neg_of_pos hP hq_den
      have : P γ x / (γ * (1 - x)) < 0 := lt_of_le_of_lt hle this
      have heq_x : P γ x = (P γ x / (γ * (1 - x))) * (γ * (1 - x)) := (div_mul_cancel₀ _ hx_den.ne').symm
      rw [heq_x]; exact mul_neg_of_neg_of_pos this hx_den
    have hanti : StrictAntiOn (gp γ) (Ioc 0 q) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      · intro x hx
        exact (hasDerivAt_gp hγ hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_gp hγ hx.1 (by linarith [hx.2])).deriv]
        have hgp := gp_pos hγ hx.1 (by linarith [hx.2])
        have hPx := hPneg x ⟨hx.1, hx.2.le⟩
        have hD := D_pos hγ hx.1 (by linarith [hx.2])
        have hN := N_pos hγ hx.1 (by linarith [hx.2])
        have hden : 0 < (1 - x) * D γ x * N γ x := by
          have : 0 < 1 - x := by linarith [hx.2]
          positivity
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hgp hPx) hden
    have hmid : q / 2 ∈ Ioc (0 : ℝ) q := ⟨by linarith, by linarith⟩
    have hlt_mid : gp γ q < gp γ (q / 2) := hanti hmid ⟨hq0, le_rfl⟩ (by linarith)
    have hle_one : gp γ (q / 2) ≤ 1 := by
      have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), gp γ (q / 2) ≤ gp γ x := by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < q / 2)] with x hx
        exact (hanti ⟨hx.1, by linarith [hx.2]⟩ hmid hx.2).le
      exact ge_of_tendsto (tendsto_gp_zero hγ) hev
    linarith [one_lt_gp_one_third hγ]
  · push Not at hP
    have hPpos : ∀ x ∈ Ioc q (1 / 3), 0 < P γ x := by
      intro x hx
      by_cases hx7 : x ≤ 1 / 7
      · have hq7 : q ≤ 1 / 7 := by linarith [hx.1]
        have hlt := P_div_strictMono_on_inv7 hγ ⟨hq0, hq7⟩ ⟨by linarith [hx.1], hx7⟩ hx.1
        have hq_den : 0 < γ * (1 - q) := by nlinarith
        have hx_den : 0 < γ * (1 - x) := by nlinarith [hx.2]
        have hge0 : 0 ≤ P γ q / (γ * (1 - q)) := div_nonneg hP hq_den.le
        have hpos : 0 < P γ x / (γ * (1 - x)) := lt_of_le_of_lt hge0 hlt
        have heq_x : P γ x = (P γ x / (γ * (1 - x))) * (γ * (1 - x)) := (div_mul_cancel₀ _ hx_den.ne').symm
        rw [heq_x]; exact mul_pos hpos hx_den
      · push Not at hx7
        exact P_pos_on_ge_inv7 hγ hx7.le (by linarith [hx.2])
    have hmono : StrictMonoOn (gp γ) (Icc q (1 / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        exact (hasDerivAt_gp hγ (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hx1 : x < 1 := by linarith [hx.2]
        rw [(hasDerivAt_gp hγ hx0 hx1).deriv]
        have hgp := gp_pos hγ hx0 hx1
        have hPx := hPpos x ⟨hx.1, hx.2.le⟩
        have hD := D_pos hγ hx0 hx1
        have hN := N_pos hγ hx0 hx1
        positivity
    exact hmono ⟨le_rfl, hq1.le⟩ ⟨hq1.le, le_rfl⟩ hq1

lemma gp_lt_gp {γ q2 q1 : ℝ} (hγ : 0 < γ) (hq2 : 0 < q2) (h12 : q2 < q1)
    (hq1_lo : 1 / 3 ≤ q1) (hq1_hi : q1 < 1) : gp γ q2 < gp γ q1 := by
  by_cases h : q2 < 1 / 3
  · calc gp γ q2 < gp γ (1 / 3) := gp_lt_gp_one_third hγ hq2 h
      _ ≤ gp γ q1 := (gp_strictMono_on_ge_one_third hγ).monotoneOn
          ⟨le_rfl, by norm_num⟩ ⟨hq1_lo, hq1_hi⟩ hq1_lo
  · push Not at h
    exact gp_strictMono_on_ge_one_third hγ ⟨h, by linarith⟩ ⟨hq1_lo, hq1_hi⟩ h12

/-! ### Step 1: Symmetrized Jensen inequality for `g` -/

lemma g_sym_jensen {γ q1 q2 : ℝ} (hγ : 0 < γ)
    (hq2 : 0 < q2) (h12 : q2 ≤ q1) (hq1 : q1 < 1) (hm_lo : 1 / 3 ≤ (q1 + q2) / 2) :
    2 * g γ ((q1 + q2) / 2) ≤ g γ q1 + g γ q2 := by
  set m := (q1 + q2) / 2
  set t := (q1 - q2) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith
  set F : ℝ → ℝ := fun s => g γ (m + s) + g γ (m - s)
  have hF_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt F (gp γ (m + s) - gp γ (m - s)) s := by
    intro s hs
    have hplus : HasDerivAt (fun x : ℝ => g γ (m + x)) (gp γ (m + s)) s := by
      have h1 : HasDerivAt (fun x : ℝ => m + x) 1 s :=
        ((hasDerivAt_const s m).add (hasDerivAt_id s)).congr_deriv (by ring)
      exact ((hasDerivAt_g hγ (by dsimp [m, t] at *; linarith [hs.1])
        (by dsimp [m, t] at *; linarith [hs.2])).comp s h1).congr_deriv (by ring)
    have hminus : HasDerivAt (fun x : ℝ => g γ (m - x)) (-gp γ (m - s)) s := by
      have h1 : HasDerivAt (fun x : ℝ => m - x) (-1) s :=
        ((hasDerivAt_const s m).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact ((hasDerivAt_g hγ (by dsimp [m, t] at *; linarith [hs.2])
        (by dsimp [m, t] at *; linarith [hs.1])).comp s h1).congr_deriv (by ring)
    exact (hplus.add hminus).congr_deriv (by ring)
  have hmono : StrictMonoOn F (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro s hs
      exact (hF_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hF_deriv s ⟨hs.1.le, hs.2.le⟩).deriv]
      have hms_pos : 0 < m - s := by dsimp [m, t] at *; linarith [hs.2]
      have hlt_ms : m - s < m + s := by linarith [hs.1]
      have hge_13 : 1 / 3 ≤ m + s := by dsimp [m] at *; linarith [hs.1]
      have hlt_1 : m + s < 1 := by dsimp [m, t] at *; linarith [hs.2]
      linarith [gp_lt_gp hγ hms_pos hlt_ms hge_13 hlt_1]
  have hle := hmono.monotoneOn ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [F] at hle
  have h0 : m + 0 = m := by ring
  have h0' : m - 0 = m := by ring
  have hmt1 : m + t = q1 := by dsimp [m, t]; ring
  have hmt2 : m - t = q2 := by dsimp [m, t]; ring
  rw [h0, h0', hmt1, hmt2] at hle
  linarith

/-! ### Step 2: Strict midpoint inequality (strengthening Proposition 3(5)) -/

/-- Numerator `g_u(0)` of `f'_u(0)` in Appendix A.3, eq. (87). -/
def gu0 (u : ℝ) : ℝ :=
  2 * u * (1 - u) * Real.log 2 - (1 - u ^ 2) * Real.log (1 + u) +
    2 * (1 - u) * Real.log (1 - u) - u * (1 + u) * Real.log u

lemma hasDerivAt_gu0 {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt gu0
      (2 * (1 - 2 * u) * Real.log 2 + 2 * u * Real.log (1 + u) -
        2 * Real.log (1 - u) - (1 + 2 * u) * Real.log u - 4) u := by
  unfold gu0
  have h1u : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have hlog_1pu : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + u)⁻¹ u := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    exact ((Real.hasDerivAt_log h1pu.ne').comp u hadd).congr_deriv (by ring)
  have hlog_1mu : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1u.ne').comp u hsub).congr_deriv (by ring)
  have ht1 : HasDerivAt (fun x : ℝ => 2 * x * (1 - x) * Real.log 2)
      (2 * (1 - 2 * u) * Real.log 2) u := by
    have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u :=
      ((hasDerivAt_id u).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    exact ((ha.mul hb).mul_const (Real.log 2)).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * Real.log (1 + x))
      (-2 * u * Real.log (1 + u) + (1 - u)) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)).congr_deriv (by simp)
    refine (ha.mul hlog_1pu).congr_deriv ?_
    field_simp [h1pu.ne']; ring
  have ht3 : HasDerivAt (fun x : ℝ => 2 * (1 - x) * Real.log (1 - x))
      (-2 * Real.log (1 - u) - 2) u := by
    have ha : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 2).congr_deriv (by ring)
    refine (ha.mul hlog_1mu).congr_deriv ?_
    field_simp [h1u.ne']; ring
  have ht4 : HasDerivAt (fun x : ℝ => x * (1 + x) * Real.log x)
      ((1 + 2 * u) * Real.log u + (1 + u)) u := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    have ha : HasDerivAt (fun x : ℝ => x * (1 + x)) (1 + 2 * u) u :=
      ((hasDerivAt_id u).mul hadd).congr_deriv (by simp only [id_eq]; ring)
    refine (ha.mul (Real.hasDerivAt_log hu0.ne')).congr_deriv ?_
    field_simp [hu0.ne']
  refine (((ht1.sub ht2).add ht3).sub ht4).congr_deriv ?_
  ring

lemma hasDerivAt_gu0' {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt
      (fun x : ℝ => 2 * (1 - 2 * x) * Real.log 2 + 2 * x * Real.log (1 + x) -
        2 * Real.log (1 - x) - (1 + 2 * x) * Real.log x - 4)
      ((1 - 5 * u ^ 2 - 2 * u * (1 - u ^ 2) * Real.log ((1 + u) / (4 * u))) / (u * (u ^ 2 - 1))) u := by
  have h1u : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have ht1 : HasDerivAt (fun x : ℝ => 2 * (1 - 2 * x) * Real.log 2) (-4 * Real.log 2) u :=
    ((((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul 2)).const_mul 2).mul_const
      (Real.log 2)).congr_deriv (by ring)
  have hlog_1pu : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + u)⁻¹ u := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) 1 u := (hasDerivAt_id u).const_add 1
    exact ((Real.hasDerivAt_log h1pu.ne').comp u hadd).congr_deriv (by ring)
  have hlog_1mu : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 - u)⁻¹) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_log h1u.ne').comp u hsub).congr_deriv (by ring)
  have ht2 : HasDerivAt (fun x : ℝ => 2 * x * Real.log (1 + x))
      (2 * Real.log (1 + u) + 2 * u / (1 + u)) u := by
    have ha : HasDerivAt (fun x : ℝ => 2 * x) 2 u :=
      ((hasDerivAt_id u).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine (ha.mul hlog_1pu).congr_deriv ?_; field_simp [h1pu.ne']
  have ht3 : HasDerivAt (fun x : ℝ => 2 * Real.log (1 - x)) (-2 / (1 - u)) u := by
    refine (hlog_1mu.const_mul 2).congr_deriv ?_; field_simp [h1u.ne']
  have ht4 : HasDerivAt (fun x : ℝ => (1 + 2 * x) * Real.log x)
      (2 * Real.log u + (1 + 2 * u) / u) u := by
    have ha : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 u :=
      ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
    refine (ha.mul (Real.hasDerivAt_log hu0.ne')).congr_deriv ?_; field_simp [hu0.ne']
  refine ((((ht1.add ht2).sub ht3).sub ht4).sub (hasDerivAt_const u (4 : ℝ))).congr_deriv ?_
  have hlog : Real.log ((1 + u) / (4 * u)) = Real.log (1 + u) - 2 * Real.log 2 - Real.log u := by
    rw [Real.log_div h1pu.ne' (by positivity), Real.log_mul (by norm_num) hu0.ne']
    have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; ring
  rw [hlog]
  have hne_u2 : u ^ 2 - 1 ≠ 0 := by nlinarith
  have hne_u : u ≠ 0 := hu0.ne'
  have hne_1pu : 1 + u ≠ 0 := h1pu.ne'
  have hne_1mu : 1 - u ≠ 0 := h1u.ne'
  field_simp [hne_u2, hne_u, hne_1pu, hne_1mu]
  ring

lemma gu0_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 3) : 0 ≤ gu0 u := by
  set gu0' : ℝ → ℝ := fun x =>
    2 * (1 - 2 * x) * Real.log 2 + 2 * x * Real.log (1 + x) -
      2 * Real.log (1 - x) - (1 + 2 * x) * Real.log x - 4
  have hgu0'_anti : StrictAntiOn gu0' (Ioo 0 (1 / 3)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro x hx
      exact (hasDerivAt_gu0' hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_gu0' hx.1 (by linarith [hx.2])).deriv]
      have hlog : Real.log ((1 + x) / (4 * x)) ≤ (1 + x) / (4 * x) - 1 :=
        Real.log_le_sub_one_of_pos (by have := hx.1; positivity)
      have hnum : 0 < 1 - 5 * x ^ 2 - 2 * x * (1 - x ^ 2) * Real.log ((1 + x) / (4 * x)) := by
        have hfac : 0 ≤ 2 * x * (1 - x ^ 2) := by nlinarith [hx.1, hx.2]
        have hmul := mul_le_mul_of_nonneg_left hlog hfac
        have heq : 2 * x * (1 - x ^ 2) * ((1 + x) / (4 * x) - 1) =
            (1 - x ^ 2) * (1 - 3 * x) / 2 := by
          have : x ≠ 0 := hx.1.ne'
          field_simp; ring
        have hpos : 0 < (1 - 9 * x ^ 2) + 3 * x * (1 - x ^ 2) := by
          nlinarith [hx.1, hx.2]
        linarith
      have hden : x * (x ^ 2 - 1) < 0 := by nlinarith [hx.1, hx.2]
      exact div_neg_of_pos_of_neg hnum hden
  have hgu0_13 : gu0 (1 / 3) = 0 := by
    unfold gu0
    have hl1 : Real.log (1 + (1 / 3 : ℝ)) = 2 * Real.log 2 - Real.log 3 := by
      rw [show (1 + (1 / 3 : ℝ)) = 2 ^ 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
          Real.log_pow]; norm_num
    have hl2 : Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 - Real.log 3 := by
      rw [show (1 - (1 / 3 : ℝ)) = 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    have hl3 : Real.log (1 / 3 : ℝ) = -Real.log 3 := log_one_div 3
    rw [hl1, hl2, hl3]; ring
  have hgu0_lim : Tendsto gu0 (𝓝[>] 0) (𝓝 0) := by
    unfold gu0
    have hq0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlog1 : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        (by simpa using tendsto_const_nhds.add hq0 : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] 0) (𝓝 1))
      simpa [Function.comp_def] using h
    have hlog2 : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
        (by simpa using tendsto_const_nhds.sub hq0 : Tendsto (fun x : ℝ => 1 - x) (𝓝[>] 0) (𝓝 1))
      simpa [Function.comp_def] using h
    have ht1 : Tendsto (fun x : ℝ => 2 * x * (1 - x) * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hq0.const_mul 2).mul (tendsto_const_nhds.sub hq0)).mul_const (Real.log 2)
    have ht2 : Tendsto (fun x : ℝ => (1 - x ^ 2) * Real.log (1 + x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.sub (hq0.pow 2)).mul hlog1
    have ht3 : Tendsto (fun x : ℝ => 2 * (1 - x) * Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.sub hq0).const_mul 2).mul hlog2
    have ht4 : Tendsto (fun x : ℝ => x * (1 + x) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun x : ℝ => x * (1 + x) * Real.log x) =
          (fun x : ℝ => (1 + x) * (x * Real.log x)) := by ext x; ring
      rw [heq]
      simpa using (tendsto_const_nhds.add hq0).mul tendsto_mul_log_zero_nhdsGT
    simpa using ((ht1.sub ht2).add ht3).sub ht4
  by_contra hneg
  push Not at hneg
  have hu_lt : u < 1 / 3 := by
    by_contra heq; push Not at heq
    have : u = 1 / 3 := le_antisymm hu1 heq
    rw [this, hgu0_13] at hneg
    linarith
  have hmem : ∀ᶠ x in 𝓝[>] (0 : ℝ), gu0 u < gu0 x :=
    hgu0_lim.eventually (Ioi_mem_nhds hneg)
  have hIoo : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) u := Ioo_mem_nhdsGT hu0
  obtain ⟨δ, ⟨hδ0, hδu⟩, hδgt⟩ := (hIoo.and hmem).exists
  have hcont : ContinuousOn gu0 (Icc δ (1 / 3)) := fun x hx =>
    (hasDerivAt_gu0 (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo δ (1 / 3), HasDerivAt gu0 (gu0' x) x := fun x hx =>
    hasDerivAt_gu0 (by linarith [hx.1]) (by linarith [hx.2])
  obtain ⟨a, ha, ha_eq⟩ := exists_hasDerivAt_eq_slope gu0 gu0' hδu
    (hcont.mono (Icc_subset_Icc_right hu_lt.le))
    (fun x hx => hdiff x ⟨hx.1, by linarith [hx.2]⟩)
  obtain ⟨b, hb, hb_eq⟩ := exists_hasDerivAt_eq_slope gu0 gu0' hu_lt
    (hcont.mono (Icc_subset_Icc_left hδu.le))
    (fun x hx => hdiff x ⟨by linarith [hx.1], hx.2⟩)
  have ha_neg : gu0' a < 0 := by
    rw [ha_eq]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hb_pos : 0 < gu0' b := by
    rw [hb_eq]; exact div_pos (by linarith [hgu0_13]) (by linarith)
  have hab : a < b := by linarith [ha.2, hb.1]
  have hanti := hgu0'_anti ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], hb.2⟩ hab
  linarith

lemma phi_midpoint_strict {γ u : ℝ} (hγ : 0 < γ) (hu0 : 0 < u) (hu1 : u < 1 / 3) :
    phi γ ((1 - u) / 2) < phi γ u := by
  set m := (1 - u) / 2
  have hm0 : 0 < m := by dsimp [m]; linarith
  have hm1 : m < 1 := by dsimp [m]; linarith
  have h1u : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  set su := (1 + u) / (1 - u)
  set tu := (1 - u) / u
  set Su := Real.log (1 + su) / su
  set Tu := Real.log (1 + tu) / tu
  have hsu_pos : 0 < su := by positivity
  have htu_pos : 0 < tu := by positivity
  have h2su_gt : 1 < 2 / su := by
    dsimp [su]
    rw [one_lt_div (by positivity)]
    rw [div_lt_iff₀ h1u]; linarith
  have hTu_pos : 0 < Tu := by
    dsimp [Tu]; exact div_pos (Real.log_pos (by linarith)) htu_pos
  have hlog2su_pos : 0 < Real.log (2 / su) := Real.log_pos h2su_gt
  have h1su : 1 + su = 2 / (1 - u) := by dsimp [su]; field_simp; ring
  have h1tu : 1 + tu = 1 / u := by dsimp [tu]; field_simp; ring
  have hD_u : D γ u = (1 - u) * (1 + γ * Tu) := by
    unfold D; dsimp [Tu]; rw [h1tu, log_one_div u]; dsimp [tu]; field_simp; ring
  have hD_m : D γ m = (1 + u) / 2 * (1 + γ * Su) := by
    unfold D; dsimp [Su]; rw [h1su]
    have h1m : 1 - m = (1 + u) / 2 := by dsimp [m]; ring
    rw [h1m]
    have hlogm : Real.log m = -Real.log (2 / (1 - u)) := by
      rw [← log_one_div]; dsimp [m]; congr 1; field_simp
    rw [hlogm]; dsimp [su, m]; field_simp; ring
  have hphi_u : phi γ u = (1 - u) ^ γ * (1 + γ * Tu) := by
    change (1 - u) ^ (γ - 1) * D γ u = (1 - u) ^ γ * (1 + γ * Tu)
    rw [hD_u]
    have hsplit : (1 - u) ^ γ = (1 - u) ^ (γ - 1) * (1 - u) := by
      have h := Real.rpow_add h1u (γ - 1) 1
      rw [Real.rpow_one] at h
      have : γ - 1 + 1 = γ := by ring
      rwa [this] at h
    rw [hsplit]; ring
  have hphi_m : phi γ m = ((1 + u) / 2) ^ γ * (1 + γ * Su) := by
    have h1m : 1 - m = (1 + u) / 2 := by dsimp [m]; ring
    change (1 - m) ^ (γ - 1) * D γ m = ((1 + u) / 2) ^ γ * (1 + γ * Su)
    rw [hD_m, h1m]
    have hsplit : ((1 + u) / 2) ^ γ = ((1 + u) / 2) ^ (γ - 1) * ((1 + u) / 2) := by
      have h := Real.rpow_add (by positivity : (0 : ℝ) < (1 + u) / 2) (γ - 1) 1
      rw [Real.rpow_one] at h
      have : γ - 1 + 1 = γ := by ring
      rwa [this] at h
    rw [hsplit]; ring
  rw [hphi_u, hphi_m]
  have hf0 : 0 ≤ Real.log (2 / su) + Tu - Su := by
    have hrel : Real.log (2 / su) + Tu - Su = gu0 u / (1 - u ^ 2) := by
      dsimp [Tu, Su]
      rw [h1tu, h1su, log_one_div u, Real.log_div (by norm_num) h1u.ne']
      have h2su_eq : 2 / su = 2 * (1 - u) / (1 + u) := by dsimp [su]; field_simp
      rw [h2su_eq, Real.log_div (by positivity) h1pu.ne', Real.log_mul (by norm_num) h1u.ne']
      unfold gu0; dsimp [tu, su]
      have hne_1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [hu0.ne', h1u.ne', h1pu.ne', hne_1u2]
      ring
    rw [hrel]
    exact div_nonneg (gu0_nonneg hu0 hu1.le) (by nlinarith)
  have hpow_gt : 1 + γ * Real.log (2 / su) < (2 / su) ^ γ := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 / su)]
    have h := Real.add_one_lt_exp (mul_ne_zero (ne_of_gt hlog2su_pos) (ne_of_gt hγ))
    linarith
  have hkey : 1 + γ * Su < (2 / su) ^ γ * (1 + γ * Tu) := by
    have h1 : (1 + γ * Real.log (2 / su)) * (1 + γ * Tu) < (2 / su) ^ γ * (1 + γ * Tu) :=
      mul_lt_mul_of_pos_right hpow_gt (by positivity)
    have h2 : 1 + γ * Su ≤ (1 + γ * Real.log (2 / su)) * (1 + γ * Tu) := by
      nlinarith [mul_pos hγ hγ, mul_pos hTu_pos hlog2su_pos]
    linarith
  have hratio : (1 - u) ^ γ = ((1 + u) / 2) ^ γ * (2 / su) ^ γ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; dsimp [su]; field_simp
  rw [hratio, mul_assoc]
  exact mul_lt_mul_of_pos_left hkey (Real.rpow_pos_of_pos (by positivity) γ)

/-! ### Main Theorem: Conjecture 1 (Shah, Cardone, Dytso, AISTATS 2026) -/

/-- **Main Theorem (Conjecture 1, AISTATS 2026 / arXiv:2603.02533v1, Sec. 4.3, p. 8).**
For all `γ > 0` and all non-uniform ternary distributions `q₁ ≥ q₂ ≥ q₃ > 0` with
`q₁ + q₂ + q₃ = 1` (i.e., `q₃ < 1/3`),
  `φ_γ(q₃) * (q₁ / φ_γ(q₁) + q₂ / φ_γ(q₂) + q₃ / φ_γ(q₃)) > 1`. -/
theorem conjecture1_ternary {γ q1 q2 q3 : ℝ} (hγ : 0 < γ)
    (hq3 : 0 < q3) (h23 : q3 ≤ q2) (h12 : q2 ≤ q1)
    (hsum : q1 + q2 + q3 = 1) (hnonunif : q3 < 1 / 3) :
    1 < phi γ q3 * (q1 / phi γ q1 + q2 / phi γ q2 + q3 / phi γ q3) := by
  set m := (1 - q3) / 2
  have hm_eq : m = (q1 + q2) / 2 := by dsimp [m]; linarith
  have hm_lo : 1 / 3 ≤ m := by dsimp [m]; linarith
  have hq1_lt : q1 < 1 := by linarith
  have hq2_pos : 0 < q2 := by linarith
  have hm_pos : 0 < m := by linarith
  have hm_lt : m < 1 := by linarith
  have hphi_q3 : 0 < phi γ q3 := phi_pos hγ hq3 (by linarith)
  have hphi_m : 0 < phi γ m := phi_pos hγ hm_pos hm_lt
  have hjensen : 2 * g γ m ≤ g γ q1 + g γ q2 := by
    rw [hm_eq]
    exact g_sym_jensen hγ hq2_pos h12 hq1_lt (by linarith)
  have hmid : phi γ m < phi γ q3 := phi_midpoint_strict hγ hq3 hnonunif
  have hgm : (1 - q3) / phi γ q3 < 2 * g γ m := by
    unfold g
    have : 2 * (m / phi γ m) = (1 - q3) / phi γ m := by dsimp [m]; ring
    rw [this]
    exact div_lt_div_of_pos_left (by linarith) hphi_m hmid
  have hsum_gt : 1 / phi γ q3 < q1 / phi γ q1 + q2 / phi γ q2 + q3 / phi γ q3 := by
    have h1 : (1 - q3) / phi γ q3 < q1 / phi γ q1 + q2 / phi γ q2 := by
      unfold g at hjensen hgm; linarith
    have h2 : (1 - q3) / phi γ q3 + q3 / phi γ q3 = 1 / phi γ q3 := by field_simp; ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hsum_gt hphi_q3
  have : phi γ q3 * (1 / phi γ q3) = 1 := by field_simp
  linarith

/-- Equivalent formulation in the paper's `d_3 = p_3 - q_3 < 0` notation (Remark 2). -/
theorem conjecture1_d3_neg {γ q1 q2 q3 : ℝ} (hγ : 0 < γ)
    (hq3 : 0 < q3) (h23 : q3 ≤ q2) (h12 : q2 ≤ q1)
    (hsum : q1 + q2 + q3 = 1) (hnonunif : q3 < 1 / 3) :
    let β := (q1 / phi γ q1 + q2 / phi γ q2 + q3 / phi γ q3)⁻¹
    let p3 := β * q3 / phi γ q3
    p3 - q3 < 0 := by
  intro β p3
  have hmain := conjecture1_ternary hγ hq3 h23 h12 hsum hnonunif
  have hphi_q3 : 0 < phi γ q3 := phi_pos hγ hq3 (by linarith)
  have hq1_pos : 0 < q1 := by linarith
  have hq2_pos : 0 < q2 := by linarith
  have hphi_q1 : 0 < phi γ q1 := phi_pos hγ hq1_pos (by linarith)
  have hphi_q2 : 0 < phi γ q2 := phi_pos hγ hq2_pos (by linarith)
  have hS_pos : 0 < q1 / phi γ q1 + q2 / phi γ q2 + q3 / phi γ q3 := by positivity
  have hp3 : p3 < q3 := by
    dsimp [p3, β]
    rw [div_lt_iff₀ hphi_q3]
    have : (q1 / phi γ q1 + q2 / phi γ q2 + q3 / phi γ q3)⁻¹ * q3 < q3 * phi γ q3 := by
      rw [inv_mul_lt_iff₀ hS_pos]
      nlinarith
    exact this
  linarith

/-- Concrete anti-vacuity instance satisfying ALL hypotheses of `conjecture1_ternary`:
`γ = 1`, `q = (1/2, 1/3, 1/6)`. -/
theorem conjecture1_ternary_example :
    1 < phi 1 (1 / 6) *
      ((1 / 2) / phi 1 (1 / 2) + (1 / 3) / phi 1 (1 / 3) + (1 / 6) / phi 1 (1 / 6)) :=
  conjecture1_ternary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end FocalEntropyTernary

#print axioms FocalEntropyTernary.conjecture1_ternary
#print axioms FocalEntropyTernary.conjecture1_d3_neg
#print axioms FocalEntropyTernary.conjecture1_ternary_example
