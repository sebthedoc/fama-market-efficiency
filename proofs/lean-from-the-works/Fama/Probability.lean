/-
# Probabilistic versions (Mathlib `variance` and `covariance`)

Errors are real random variables `ε i : Ω → ℝ` on a probability space. Assumptions A1 and A2 of
the paper are stated with Mathlib's `Var[·; μ]` and `cov[·, ·; μ]`, and the identities of
`Fama/Algebra.lean` are transported to the random aggregate `e(w) = ∑ w_i ε_i`.
-/
import Fama.Algebra

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Fama

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted aggregate error `e(w) = ∑ w_i ε_i` (Section 2.2). -/
def agg (w : ι → ℝ) (ε : ι → Ω → ℝ) : Ω → ℝ := fun ω => ∑ i, w i * ε i ω

/-- **Assumption A1** (mean zero, common variance `σ²`, finite second moment). -/
structure A1 (μ : Measure Ω) (ε : ι → Ω → ℝ) (σ : ℝ) : Prop where
  memLp : ∀ i, MemLp (ε i) 2 μ
  mean : ∀ i, μ[ε i] = 0
  var : ∀ i, Var[ε i; μ] = σ ^ 2

/-- **Assumption A2** (equicorrelation `ρ`): `Cov(ε_i, ε_j) = ρ σ²` for `i ≠ j`. -/
def A2 (μ : Measure Ω) (ε : ι → Ω → ℝ) (σ ρ : ℝ) : Prop :=
  ∀ i j, i ≠ j → cov[ε i, ε j; μ] = ρ * σ ^ 2

theorem agg_memLp {ε : ι → Ω → ℝ} (h : ∀ i, MemLp (ε i) 2 μ) (w : ι → ℝ) :
    MemLp (agg w ε) 2 μ :=
  memLp_finsetSum _ fun i _ => (h i).const_mul (w i)

theorem agg_mean {ε : ι → Ω → ℝ} {σ : ℝ} (h : A1 μ ε σ) (w : ι → ℝ) : μ[agg w ε] = 0 := by
  unfold agg
  rw [MeasureTheory.integral_finsetSum _ fun i _ => ((h.memLp i).integrable one_le_two).const_mul (w i)]
  simp [integral_const_mul, h.mean]

/-- Covariance of two aggregates is the bilinear form of the covariance matrix. -/
theorem cov_agg {ε : ι → Ω → ℝ} (h : ∀ i, MemLp (ε i) 2 μ) (v w : ι → ℝ) :
    cov[agg v ε, agg w ε; μ] = bil (fun i j => cov[ε i, ε j; μ]) v w := by
  unfold agg bil
  rw [covariance_fun_sum_fun_sum (fun i => (h i).const_mul (v i)) (fun j => (h j).const_mul (w j))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- Under A1 and A2 the covariance matrix of the errors is the equicorrelated matrix. -/
theorem cov_eq_equicorr {ε : ι → Ω → ℝ} {σ ρ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ ρ) :
    (fun i j => cov[ε i, ε j; μ]) = equicorr σ ρ := by
  funext i j
  unfold equicorr
  split_ifs with hij
  · subst hij; rw [covariance_self (h1.memLp i).aemeasurable, h1.var]
  · exact h2 i j hij

/-- **Lemma 1 (Diversification floor), probabilistic form.**
`Var(e(w)) = σ² [(1-ρ) H(w) + ρ] ≥ ρ σ²` for every weight vector summing to one. -/
theorem lemma1_var {ε : ι → Ω → ℝ} {σ ρ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ ρ)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    Var[agg w ε; μ] = σ ^ 2 * ((1 - ρ) * herf w + ρ) := by
  rw [← covariance_self (agg_memLp h1.memLp w).aemeasurable, cov_agg h1.memLp,
    cov_eq_equicorr h1 h2, lemma1_identity σ ρ w hw]

theorem lemma1_var_floor {ε : ι → Ω → ℝ} {σ ρ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ ρ)
    (hρ : ρ ≤ 1) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ρ * σ ^ 2 ≤ Var[agg w ε; μ] := by
  rw [← covariance_self (agg_memLp h1.memLp w).aemeasurable, cov_agg h1.memLp,
    cov_eq_equicorr h1 h2]
  exact lemma1_floor σ ρ hρ w hw

/-- Under A1 the second moment of the aggregate equals its variance. -/
theorem agg_second_moment {ε : ι → Ω → ℝ} {σ : ℝ} (h1 : A1 μ ε σ) (w : ι → ℝ) :
    ∫ ω, agg w ε ω ^ 2 ∂μ = Var[agg w ε; μ] :=
  (variance_of_integral_eq_zero (agg_memLp h1.memLp w).aemeasurable (agg_mean h1 w)).symm

/-! ## Infinite populations: Theorem 1 (iii), (iv) and the limit `n → ∞` -/

/-- An infinite population of errors `(ε_i)_{i ≥ 1}` (indexed by `ℕ`) satisfying A1 and A2. -/
structure EquicorrSeq (μ : Measure Ω) (ε : ℕ → Ω → ℝ) (σ ρ : ℝ) : Prop where
  memLp : ∀ i, MemLp (ε i) 2 μ
  mean : ∀ i, μ[ε i] = 0
  var : ∀ i, Var[ε i; μ] = σ ^ 2
  cov : ∀ i j, i ≠ j → cov[ε i, ε j; μ] = ρ * σ ^ 2

/-- The mean error `ē_n` of the first `n` investors. -/
noncomputable def meanErr (ε : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  agg (fun _ : Fin n => (1 : ℝ) / n) (fun i => ε i)

theorem EquicorrSeq.restrict {ε : ℕ → Ω → ℝ} {σ ρ : ℝ} (h : EquicorrSeq μ ε σ ρ) (n : ℕ) :
    A1 μ (fun i : Fin n => ε i) σ ∧ A2 μ (fun i : Fin n => ε i) σ ρ :=
  ⟨⟨fun i => h.memLp i, fun i => h.mean i, fun i => h.var i⟩,
    fun i j hij => h.cov i j (fun e => hij (Fin.ext e))⟩

/-- **Theorem 1 (iii)** (for any equicorrelated population, exchangeability not needed):
`E[ē_n²] = σ² ((1-ρ)/n + ρ)`. -/
theorem theorem1_iii {ε : ℕ → Ω → ℝ} {σ ρ : ℝ} (h : EquicorrSeq μ ε σ ρ) (n : ℕ) (hn : 0 < n) :
    ∫ ω, meanErr ε n ω ^ 2 ∂μ = σ ^ 2 * (ρ + (1 - ρ) / n) := by
  obtain ⟨h1, h2⟩ := h.restrict n
  unfold meanErr
  rw [agg_second_moment h1, lemma1_var h1 h2 _ (sum_equal n hn), herf_equal n hn]; ring

/-- **Limit `n → ∞` (Lemma 1 floor as a limit).** `E[ē_n²] → ρ σ²`. -/
theorem mean_sq_tendsto {ε : ℕ → Ω → ℝ} {σ ρ : ℝ} (h : EquicorrSeq μ ε σ ρ) :
    Tendsto (fun n => ∫ ω, meanErr ε n ω ^ 2 ∂μ) atTop (𝓝 (ρ * σ ^ 2)) := by
  refine (mean_error_moment_tendsto σ ρ).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (theorem1_iii h n hn).symm

/-- **Theorem 1 (iv), `L²` part, for equicorrelated populations:** cancellation
(`ē_n → 0` in `L²`) holds if and only if `ρ = 0`. -/
theorem cancellation_iff_rho_zero {ε : ℕ → Ω → ℝ} {σ ρ : ℝ} (hσ : σ ≠ 0)
    (h : EquicorrSeq μ ε σ ρ) :
    Tendsto (fun n => ∫ ω, meanErr ε n ω ^ 2 ∂μ) atTop (𝓝 0) ↔ ρ = 0 := by
  rw [← cancellation_iff σ ρ hσ]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact theorem1_iii h n hn

/-- **Theorem 1 (i), second-moment part:** an infinite equicorrelated population has `ρ ≥ 0`
(a negative common correlation would make `E[ē_n²]` negative for large `n`). -/
theorem rho_nonneg {ε : ℕ → Ω → ℝ} {σ ρ : ℝ} (hσ : σ ≠ 0) (h : EquicorrSeq μ ε σ ρ) :
    0 ≤ ρ := by
  have hlim := mean_sq_tendsto h
  have hnn : ∀ n, 0 ≤ ∫ ω, meanErr ε n ω ^ 2 ∂μ :=
    fun n => integral_nonneg fun ω => sq_nonneg _
  have : 0 ≤ ρ * σ ^ 2 := ge_of_tendsto' hlim hnn
  exact nonneg_of_mul_nonneg_left this (by positivity)

/-! ## Lemma 2 (factor form), probabilistic -/

/-- Errors of the factor model `ε_i = β_i f + u_i`. -/
def factorErr (β : ι → ℝ) (f : Ω → ℝ) (u : ι → Ω → ℝ) : ι → Ω → ℝ :=
  fun i ω => β i * f ω + u i ω

/-- Assumptions of Lemma 2: `f, u_1, …, u_N` pairwise uncorrelated with finite variance. -/
structure FactorModel (μ : Measure Ω) (f : Ω → ℝ) (u : ι → Ω → ℝ) : Prop where
  memLp_f : MemLp f 2 μ
  memLp_u : ∀ i, MemLp (u i) 2 μ
  cov_fu : ∀ i, cov[f, u i; μ] = 0
  cov_uu : ∀ i j, i ≠ j → cov[u i, u j; μ] = 0

theorem FactorModel.memLp {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (β : ι → ℝ)
    (i : ι) : MemLp (factorErr β f u i) 2 μ :=
  (h.memLp_f.const_mul (β i)).add (h.memLp_u i)

theorem FactorModel.cov_err {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (β : ι → ℝ) :
    (fun i j => cov[factorErr β f u i, factorErr β f u j; μ])
      = factorCov β (Var[f; μ]) (fun i => Var[u i; μ]) := by
  funext i j
  have e : ∀ k, factorErr β f u k = (fun ω => β k * f ω) + u k := fun k => rfl
  simp only [e]
  unfold factorCov
  have hf := h.memLp_f
  rw [covariance_add_left (hf.const_mul _) (h.memLp_u i) ((hf.const_mul _).add (h.memLp_u j)),
    covariance_add_right (hf.const_mul _) (hf.const_mul _) (h.memLp_u j),
    covariance_add_right (h.memLp_u i) (hf.const_mul _) (h.memLp_u j),
    covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
    covariance_const_mul_right, covariance_self hf.aemeasurable, h.cov_fu j, covariance_comm,
    h.cov_fu i]
  split_ifs with hij
  · subst hij; rw [covariance_self (h.memLp_u i).aemeasurable]; ring
  · rw [h.cov_uu i j hij]; ring

/-- **Lemma 2 (Factor form), probabilistic.**
`Var(e(w)) = β̄(w)² σ_f² + ∑ w_i² σ_{u,i}² ≥ β̄(w)² σ_f²`. -/
theorem lemma2_var {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (β w : ι → ℝ) :
    Var[agg w (factorErr β f u); μ]
      = betaBar w β ^ 2 * Var[f; μ] + ∑ i, w i ^ 2 * Var[u i; μ] := by
  rw [← covariance_self (agg_memLp (h.memLp β) w).aemeasurable, cov_agg (h.memLp β),
    h.cov_err β, lemma2_identity]

theorem lemma2_var_floor {f : Ω → ℝ} {u : ι → Ω → ℝ} (h : FactorModel μ f u) (β w : ι → ℝ) :
    betaBar w β ^ 2 * Var[f; μ] ≤ Var[agg w (factorErr β f u); μ] := by
  rw [lemma2_var h]
  have : 0 ≤ ∑ i, w i ^ 2 * Var[u i; μ] :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
  linarith

/-! ## Lemma 3 (group correlation), probabilistic -/

/-- **Lemma 3, probabilistic.** For `2k` equicorrelated investors split into two disjoint groups
of `k`, the covariance of the group means is `ρ σ²`, each has variance `σ² (ρ + (1-ρ)/k)`, and
their correlation is `r_k = ρ / (ρ + (1-ρ)/k)`. -/
theorem lemma3_prob {ε : Fin k ⊕ Fin k → Ω → ℝ} {σ ρ : ℝ} (h1 : A1 μ ε σ) (h2 : A2 μ ε σ ρ)
    (hσ : σ ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : 0 < k) :
    cov[agg (leftMean k) ε, agg (rightMean k) ε; μ] = ρ * σ ^ 2 ∧
    Var[agg (leftMean k) ε; μ] = σ ^ 2 * (ρ + (1 - ρ) / k) ∧
    Var[agg (rightMean k) ε; μ] = σ ^ 2 * (ρ + (1 - ρ) / k) ∧
    cov[agg (leftMean k) ε, agg (rightMean k) ε; μ] /
      Real.sqrt (Var[agg (leftMean k) ε; μ] * Var[agg (rightMean k) ε; μ]) = rk ρ k := by
  have hc := cov_agg (μ := μ) h1.memLp
  rw [cov_eq_equicorr h1 h2] at hc
  have hL : Var[agg (leftMean k) ε; μ] = bil (equicorr σ ρ) (leftMean k) (leftMean k) := by
    rw [← covariance_self (agg_memLp h1.memLp _).aemeasurable, hc]
  have hR : Var[agg (rightMean k) ε; μ] = bil (equicorr σ ρ) (rightMean k) (rightMean k) := by
    rw [← covariance_self (agg_memLp h1.memLp _).aemeasurable, hc]
  obtain ⟨v1, v2⟩ := lemma3_var σ ρ k hk
  refine ⟨by rw [hc, lemma3_cov σ ρ k hk], by rw [hL, v1], by rw [hR, v2], ?_⟩
  rw [hc, hL, hR]
  exact lemma3 σ ρ hσ hρ0 hρ1 k hk

end Fama
