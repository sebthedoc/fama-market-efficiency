/-
# Covariance-matrix algebra (paper: Lemma 1, Lemma 2, Lemma 3, Theorem 1 (iii))

Everything in this file is finite-dimensional linear algebra over `ℝ`: a population of errors is
described by its covariance matrix `C i j = E[ε_i ε_j]`, and the second moment of a weighted
aggregate `e(w) = ∑ w_i ε_i` is the quadratic form `∑_i ∑_j w_i w_j C i j`.
The probabilistic counterparts (with Mathlib's `variance` / `covariance`) are in
`Fama/Probability.lean`; they reduce to the statements proved here.
-/
import Mathlib

open Finset Filter Topology

namespace Fama

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bilinear form `∑_i ∑_j v_i w_j C i j` of a covariance matrix `C`. -/
def bil (C : ι → ι → ℝ) (v w : ι → ℝ) : ℝ := ∑ i, ∑ j, v i * w j * C i j

theorem sum_sum_mul (v w : ι → ℝ) : ∑ i, ∑ j, v i * w j = (∑ i, v i) * ∑ j, w j := by
  rw [Finset.sum_mul_sum]

theorem sum_diag (F : ι → ι → ℝ) :
    ∑ i, ∑ j, (if i = j then F i j else 0) = ∑ i, F i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- Equicorrelation covariance matrix (Assumptions A1 and A2): variance `σ²` on the diagonal,
covariance `ρ σ²` off the diagonal. -/
def equicorr (σ ρ : ℝ) (i j : ι) : ℝ := if i = j then σ ^ 2 else ρ * σ ^ 2

/-- Herfindahl index `H(w) = ∑ w_i²`. -/
def herf (w : ι → ℝ) : ℝ := ∑ i, w i ^ 2

/-- Weights in the simplex `Δ_N`. -/
def Simplex (w : ι → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

/-- Bilinear identity for the equicorrelated matrix:
`∑∑ v_i w_j C_ij = σ² (ρ (∑v)(∑w) + (1-ρ) ∑ v_i w_i)`. -/
theorem bil_equicorr (σ ρ : ℝ) (v w : ι → ℝ) :
    bil (equicorr σ ρ) v w
      = σ ^ 2 * (ρ * ((∑ i, v i) * (∑ j, w j)) + (1 - ρ) * ∑ i, v i * w i) := by
  unfold bil equicorr
  have h : ∀ i j, v i * w j * (if i = j then σ ^ 2 else ρ * σ ^ 2)
      = σ ^ 2 * ρ * (v i * w j) + σ ^ 2 * (1 - ρ) * (if i = j then v i * w j else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_diag]
  ring

/-- **Lemma 1 (Diversification floor), identity.** For weights summing to one,
`Var(e(w)) = σ² [(1-ρ) H(w) + ρ]`. -/
theorem lemma1_identity (σ ρ : ℝ) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    bil (equicorr σ ρ) w w = σ ^ 2 * ((1 - ρ) * herf w + ρ) := by
  rw [bil_equicorr, hw, herf]
  simp only [sq]; ring

/-- **Lemma 1 (Diversification floor), bound.** If `ρ ≤ 1` the aggregate second moment is at
least `ρ σ²`, for every number of investors and every weight vector summing to one. -/
theorem lemma1_floor (σ ρ : ℝ) (hρ : ρ ≤ 1) (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    ρ * σ ^ 2 ≤ bil (equicorr σ ρ) w w := by
  rw [lemma1_identity σ ρ w hw]
  have hH : 0 ≤ herf w := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have : 0 ≤ σ ^ 2 * ((1 - ρ) * herf w) :=
    mul_nonneg (sq_nonneg σ) (mul_nonneg (by linarith) hH)
  nlinarith

/-- The Herfindahl index of a weight vector summing to one over `N` investors is at least `1/N`
(Cauchy–Schwarz), so `1/H(w)` is at most `N`. -/
theorem herf_ge_inv_card (w : ι → ℝ) (hw : ∑ i, w i = 1) :
    1 / (Fintype.card ι : ℝ) ≤ herf w := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0, herf]; exact Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hpos
  have key : (∑ i, w i) ^ 2 ≤ (Fintype.card ι : ℝ) * herf w := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) w
    simpa [herf, Finset.card_univ] using this
  rw [hw] at key; rw [div_le_iff₀ hc]; linarith

/-- Equal weights `1/N` have Herfindahl index `1/N`. -/
theorem herf_equal (n : ℕ) (hn : 0 < n) :
    herf (fun _ : Fin n => (1 : ℝ) / n) = 1 / n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [herf, Finset.card_univ]; field_simp

theorem sum_equal (n : ℕ) (hn : 0 < n) : ∑ _i : Fin n, (1 : ℝ) / n = 1 := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **Theorem 1 (iii) / Lemma 1 with equal weights.** The second moment of the mean error of
`n` equicorrelated investors is `σ² (ρ + (1-ρ)/n)`. -/
theorem mean_error_moment (σ ρ : ℝ) (n : ℕ) (hn : 0 < n) :
    bil (equicorr σ ρ) (fun _ : Fin n => (1 : ℝ) / n) (fun _ => 1 / n)
      = σ ^ 2 * (ρ + (1 - ρ) / n) := by
  rw [lemma1_identity σ ρ _ (sum_equal n hn), herf_equal n hn]; ring

theorem mean_error_moment_ge (σ ρ : ℝ) (hρ : ρ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ρ * σ ^ 2 ≤ σ ^ 2 * (ρ + (1 - ρ) / n) := by
  rw [← mean_error_moment σ ρ n hn]; exact lemma1_floor σ ρ hρ _ (sum_equal n hn)

/-- **The limit `n → ∞`.** The second moment of the mean error tends to the floor `ρ σ²`:
adding investors of the same kind never removes the common component. -/
theorem mean_error_moment_tendsto (σ ρ : ℝ) :
    Tendsto (fun n : ℕ => σ ^ 2 * (ρ + (1 - ρ) / n)) atTop (𝓝 (ρ * σ ^ 2)) := by
  have h : Tendsto (fun n : ℕ => (1 - ρ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have := (tendsto_const_nhds (x := ρ)).add h
  simpa [mul_comm] using (tendsto_const_nhds (x := σ ^ 2)).mul this

/-- **Cancellation (Definition 1) holds iff `ρ = 0`** (Theorem 1 (iv), second-moment part,
for any equicorrelated population with `σ > 0`): the mean error tends to zero in `L²` exactly
when the correlation vanishes. -/
theorem cancellation_iff (σ ρ : ℝ) (hσ : σ ≠ 0) :
    Tendsto (fun n : ℕ => σ ^ 2 * (ρ + (1 - ρ) / n)) atTop (𝓝 0) ↔ ρ = 0 := by
  constructor
  · intro h
    have := tendsto_nhds_unique (mean_error_moment_tendsto σ ρ) h
    have hs : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    exact (mul_eq_zero.mp this).resolve_right hs
  · rintro rfl; simpa using mean_error_moment_tendsto σ 0

/-- Effective number of investors `N_eff = 1 / ((1-ρ) H + ρ) ≤ 1/ρ` (text after Lemma 1). -/
theorem neff_le (ρ H : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hH : 0 ≤ H) :
    1 / ((1 - ρ) * H + ρ) ≤ 1 / ρ := by
  apply one_div_le_one_div_of_le hρ
  nlinarith

/-! ## Lemma 2: factor form -/

/-- Covariance matrix of the factor model `ε_i = β_i f + u_i` with pairwise uncorrelated
`f, u_1, …, u_N`: `C i j = β_i β_j σ_f² + [i = j] σ_{u,i}²`. -/
def factorCov (β : ι → ℝ) (σf2 : ℝ) (σu2 : ι → ℝ) (i j : ι) : ℝ :=
  β i * β j * σf2 + if i = j then σu2 i else 0

/-- Weighted mean loading `β̄(w) = ∑ w_i β_i`. -/
def betaBar (w β : ι → ℝ) : ℝ := ∑ i, w i * β i

/-- **Lemma 2 (Factor form), identity.** -/
theorem lemma2_identity (β : ι → ℝ) (σf2 : ℝ) (σu2 : ι → ℝ) (w : ι → ℝ) :
    bil (factorCov β σf2 σu2) w w = betaBar w β ^ 2 * σf2 + ∑ i, w i ^ 2 * σu2 i := by
  unfold bil factorCov betaBar
  have h : ∀ i j, w i * w j * (β i * β j * σf2 + if i = j then σu2 i else 0)
      = σf2 * ((w i * β i) * (w j * β j)) + (if i = j then w i * w j * σu2 i else 0) := by
    intro i j; split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_diag]
  simp only [sq]; ring

/-- **Lemma 2 (Factor form), bound.** With nonnegative idiosyncratic variances, the common
term `β̄(w)² σ_f²` is a floor. -/
theorem lemma2_floor (β : ι → ℝ) (σf2 : ℝ) (σu2 : ι → ℝ) (hu : ∀ i, 0 ≤ σu2 i)
    (w : ι → ℝ) : betaBar w β ^ 2 * σf2 ≤ bil (factorCov β σf2 σu2) w w := by
  rw [lemma2_identity]
  have : 0 ≤ ∑ i, w i ^ 2 * σu2 i := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hu i)
  linarith

/-- **Lemma 2, homogeneous case reduces to Lemma 1**: with `β_i = β`, `σ_{u,i}² = σ_u²` the
factor matrix is the equicorrelated matrix with `σ² = β² σ_f² + σ_u²` and `ρ σ² = β² σ_f²`. -/
theorem lemma2_homogeneous' (β σf2 σu2 σ ρ : ℝ) (hσ2 : σ ^ 2 = β ^ 2 * σf2 + σu2)
    (hρ : ρ * σ ^ 2 = β ^ 2 * σf2) :
    (factorCov (fun _ : ι => β) σf2 (fun _ => σu2)) = equicorr σ ρ := by
  funext i j
  unfold factorCov equicorr
  split_ifs <;> nlinarith

/-- **Opposite loadings** (text after Theorem 2): if the weighted mean loading vanishes, the
common term of Lemma 2 vanishes and only the idiosyncratic part remains. -/
theorem opposite_loadings (β : ι → ℝ) (σf2 : ℝ) (σu2 : ι → ℝ) (w : ι → ℝ)
    (h0 : betaBar w β = 0) :
    bil (factorCov β σf2 σu2) w w = ∑ i, w i ^ 2 * σu2 i := by
  rw [lemma2_identity, h0]; ring

/-! ## Lemma 3: group correlation -/

/-- The equally weighted group mean of the left (`g = 1`) group of `k` investors, inside a
population of `2k` investors indexed by `Fin k ⊕ Fin k`. -/
noncomputable def leftMean (k : ℕ) : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 1 / k) (fun _ => 0)
/-- The equally weighted mean of the right group. -/
noncomputable def rightMean (k : ℕ) : Fin k ⊕ Fin k → ℝ := Sum.elim (fun _ => 0) (fun _ => 1 / k)

theorem sum_leftMean (k : ℕ) (hk : 0 < k) : ∑ i, leftMean k i = 1 := by
  rw [Fintype.sum_sum_type]; simpa [leftMean] using sum_equal k hk
theorem sum_rightMean (k : ℕ) (hk : 0 < k) : ∑ i, rightMean k i = 1 := by
  rw [Fintype.sum_sum_type]; simpa [rightMean] using sum_equal k hk
theorem herf_leftMean (k : ℕ) (hk : 0 < k) : herf (leftMean k) = 1 / k := by
  have := herf_equal k hk; simp [herf, leftMean, Fintype.sum_sum_type] at this ⊢; exact this
theorem herf_rightMean (k : ℕ) (hk : 0 < k) : herf (rightMean k) = 1 / k := by
  have := herf_equal k hk; simp [herf, rightMean, Fintype.sum_sum_type] at this ⊢; exact this

/-- Covariance of the two disjoint group means is `ρ σ²`. -/
theorem lemma3_cov (σ ρ : ℝ) (k : ℕ) (hk : 0 < k) :
    bil (equicorr σ ρ) (leftMean k) (rightMean k) = ρ * σ ^ 2 := by
  rw [bil_equicorr, sum_leftMean k hk, sum_rightMean k hk]
  simp [leftMean, rightMean, Fintype.sum_sum_type]; ring

theorem lemma3_var (σ ρ : ℝ) (k : ℕ) (hk : 0 < k) :
    bil (equicorr σ ρ) (leftMean k) (leftMean k) = σ ^ 2 * (ρ + (1 - ρ) / k) ∧
    bil (equicorr σ ρ) (rightMean k) (rightMean k) = σ ^ 2 * (ρ + (1 - ρ) / k) := by
  refine ⟨?_, ?_⟩
  · rw [lemma1_identity σ ρ _ (sum_leftMean k hk), herf_leftMean k hk]; ring
  · rw [lemma1_identity σ ρ _ (sum_rightMean k hk), herf_rightMean k hk]; ring

/-- Group correlation `r_k = ρ / (ρ + (1-ρ)/k)`. -/
noncomputable def rk (ρ : ℝ) (k : ℝ) : ℝ := ρ / (ρ + (1 - ρ) / k)

/-- **Lemma 3 (Group correlation).** Correlation of the two group means, computed from the
covariance matrix, equals `r_k`. -/
theorem lemma3 (σ ρ : ℝ) (hσ : σ ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℕ) (hk : 0 < k) :
    bil (equicorr σ ρ) (leftMean k) (rightMean k) /
      Real.sqrt (bil (equicorr σ ρ) (leftMean k) (leftMean k) *
                 bil (equicorr σ ρ) (rightMean k) (rightMean k)) = rk ρ k := by
  obtain ⟨h1, h2⟩ := lemma3_var σ ρ k hk
  rw [lemma3_cov σ ρ k hk, h1, h2, rk]
  have hq : 0 ≤ ρ + (1 - ρ) / k := add_nonneg hρ0 (div_nonneg (by linarith) (by positivity))
  rw [Real.sqrt_mul_self (mul_nonneg (sq_nonneg σ) hq)]
  have : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [mul_comm ρ, mul_div_mul_left _ _ this]

/-- Inverse of Lemma 3: `ρ = r_k / (k (1 - r_k) + r_k)`. -/
theorem lemma3_inverse (ρ : ℝ) (k : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hk : 0 < k) :
    ρ = rk ρ k / (k * (1 - rk ρ k) + rk ρ k) := by
  unfold rk
  have hq : 0 < ρ + (1 - ρ) / k := by
    have : 0 ≤ (1 - ρ) / k := div_nonneg (by linarith) hk.le
    linarith
  field_simp
  ring

/-- `r_k` is increasing in `k` when `ρ ∈ (0,1)`. -/
theorem rk_strictMono (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    StrictMonoOn (rk ρ) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  unfold rk
  have h1 : (1 - ρ) / b < (1 - ρ) / a := div_lt_div_of_pos_left (by linarith) ha hab
  have hpa : 0 < ρ + (1 - ρ) / b := by
    have : 0 < (1 - ρ) / b := div_pos (by linarith) hb
    linarith
  exact div_lt_div_of_pos_left hρ hpa (by linarith)

/-- `r_k → 1` as `k → ∞` when `ρ > 0`. -/
theorem rk_tendsto_one (ρ : ℝ) (hρ : 0 < ρ) :
    Tendsto (fun k : ℕ => rk ρ k) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ρ + (1 - ρ) / (n : ℝ)) atTop (𝓝 (ρ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have := (tendsto_const_nhds (x := ρ)).div h (by simp; exact hρ.ne')
  simp only [add_zero, div_self hρ.ne'] at this
  exact this

end Fama
