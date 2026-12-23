import Mathlib

/-!
# BAND_THEOREM, Theorem A:  `net ≤ c (1 - κ / b̄)⁺` for any adapted strategy

(`x⁺ = max x 0`: the plus-part matters when `b̄ < κ`, where `c(1-κ/b̄) < 0` need not bound `net`;
the formal statement is the dichotomy `b̄ > κ ⇒ net ≤ c(1-κ/b̄)`, `b̄ ≤ κ ⇒ net ≤ 0`.)

Deterministic core.  Stochastic/adaptedness steps are reduced to hypotheses:
* (I1) `σ_z² E[λ²] = A` (Itô for `e²` at stationarity, ergodic average),
* (I2) `G = E[x e] = σ_z² E[λ]` (Bayes pricing: `E_t e = 0`, `E[e λ x] = σ_z² E λ²`-type identity),
* `λ ∈ L²(μ)` for a probability measure `μ` (standard integrability),
* `E|x| > 0`, `κ > 0`, `σ_z > 0`; `c = σ_z √A`, `net = G - κ E|x|`, `b̄ = G / E|x|`.
Proved: Cauchy–Schwarz `G ≤ c`, the exact identity `net = G(1-κ/b̄)`, the dichotomy
(`b̄ > κ ⇒ net ≤ c(1-κ/b̄)`, `b̄ ≤ κ ⇒ net ≤ 0`), the corollary `net ≥ F ⇒ b̄ ≥ κ/(1-F/c)`,
equality for constant slope `λ ≥ 0`, and the converse (`G = c`, `c>0` ⇒ `λ` a.e. constant).
-/

open MeasureTheory ProbabilityTheory

namespace Fama.M5.BandA

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Jensen/Cauchy–Schwarz for the slope: `(E λ)² ≤ E λ²`. -/
theorem sq_integral_le (μ : Measure Ω) [IsProbabilityMeasure μ] {lam : Ω → ℝ}
    (h : MemLp lam 2 μ) : (∫ ω, lam ω ∂μ) ^ 2 ≤ ∫ ω, lam ω ^ 2 ∂μ := by
  have := variance_nonneg lam μ
  rw [variance_eq_sub h] at this
  simp only [Pi.pow_apply] at this
  linarith

/-- `G = σ_z² E λ ≤ σ_z √A = c`  (Cauchy–Schwarz, step 1 of Theorem A). -/
theorem gross_le_c (μ : Measure Ω) [IsProbabilityMeasure μ] {lam : Ω → ℝ}
    (h : MemLp lam 2 μ) {σ A G c : ℝ} (hσ : 0 < σ)
    (hI1 : σ ^ 2 * ∫ ω, lam ω ^ 2 ∂μ = A) (hI2 : G = σ ^ 2 * ∫ ω, lam ω ∂μ)
    (hc : c = σ * Real.sqrt A) : G ≤ c := by
  have hs := sq_integral_le μ h
  have hA : 0 ≤ A := by rw [← hI1]; positivity
  have h1 : (σ ^ 2 * ∫ ω, lam ω ∂μ) ^ 2 ≤ (σ * Real.sqrt A) ^ 2 := by
    have e1 : (σ * Real.sqrt A) ^ 2 = σ ^ 2 * A := by rw [mul_pow, Real.sq_sqrt hA]
    rw [e1, ← hI1]
    have : (σ ^ 2 * ∫ ω, lam ω ∂μ) ^ 2 = σ ^ 2 * (σ ^ 2 * (∫ ω, lam ω ∂μ) ^ 2) := by ring
    rw [this]
    have hs2 : 0 ≤ σ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hs2) hs2
  rw [hI2, hc]
  exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2

/-- **Theorem A** (deterministic core). -/
theorem theoremA {G X κ c : ℝ} (hX : 0 < X) (hκ : 0 < κ) (hGc : G ≤ c) :
    (κ < G / X → G - κ * X ≤ c * (1 - κ / (G / X))) ∧ (G / X ≤ κ → G - κ * X ≤ 0) := by
  constructor
  · intro hk
    have hbpos : 0 < G / X := lt_trans hκ hk
    have hGpos : 0 < G := by
      by_contra hn; push Not at hn
      have : G / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg hn hX.le
      linarith
    have hfac : 0 ≤ 1 - κ / (G / X) := by
      rw [sub_nonneg, div_le_one hbpos]; exact hk.le
    have : G - κ * X = G * (1 - κ / (G / X)) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hGc hfac
  · intro hk
    have : G ≤ κ * X := by rwa [div_le_iff₀ hX] at hk
    linarith

/-- `net = G(1 - κ/b̄)` exactly (when `G ≠ 0`). -/
theorem net_eq {G X κ : ℝ} (hX : 0 < X) (hG : G ≠ 0) :
    G - κ * X = G * (1 - κ / (G / X)) := by field_simp

/-- Full Theorem A from the stochastic hypotheses (I1), (I2). -/
theorem theoremA_full (μ : Measure Ω) [IsProbabilityMeasure μ] {lam : Ω → ℝ}
    (h : MemLp lam 2 μ) {σ A G c X κ : ℝ} (hσ : 0 < σ)
    (hI1 : σ ^ 2 * ∫ ω, lam ω ^ 2 ∂μ = A) (hI2 : G = σ ^ 2 * ∫ ω, lam ω ∂μ)
    (hc : c = σ * Real.sqrt A) (hX : 0 < X) (hκ : 0 < κ) :
    (κ < G / X → G - κ * X ≤ c * (1 - κ / (G / X))) ∧ (G / X ≤ κ → G - κ * X ≤ 0) :=
  theoremA hX hκ (gross_le_c μ h hσ hI1 hI2 hc)

/-- Corollary: `net ≥ F` (with `F>0`, `F<c`) forces `b̄ ≥ κ/(1-F/c)`. -/
theorem floor_forces_bbar {G X κ c F : ℝ} (hX : 0 < X) (hκ : 0 < κ) (hGc : G ≤ c)
    (hF : 0 < F) (hFc : F < c) (hnet : F ≤ G - κ * X) : κ / (1 - F / c) ≤ G / X := by
  have hcpos : 0 < c := lt_trans hF hFc
  have hGpos : 0 < G := by nlinarith
  have hbpos : 0 < G / X := div_pos hGpos hX
  have hk : κ < G / X := by
    by_contra hn; push Not at hn
    have : G ≤ κ * X := by rwa [div_le_iff₀ hX] at hn
    linarith
  have h1 := (theoremA hX hκ hGc).1 hk
  have hfac : 0 < 1 - κ / (G / X) := by
    rw [sub_pos, div_lt_one hbpos]; exact hk
  have h2 : F ≤ c * (1 - κ / (G / X)) := le_trans hnet h1
  have h3 : F / c ≤ 1 - κ / (G / X) := by rw [div_le_iff₀ hcpos]; linarith
  have hd : 0 < 1 - F / c := by rw [sub_pos, div_lt_one hcpos]; exact hFc
  have h4 : κ / (G / X) ≤ 1 - F / c := by linarith
  rw [div_le_iff₀ hbpos] at h4
  rw [div_le_iff₀ hd]; linarith

/-- Equality for constant nonnegative slope: `G = c`. -/
theorem eq_of_const (μ : Measure Ω) [IsProbabilityMeasure μ] {l σ A G c : ℝ}
    (hl : 0 ≤ l) (hσ : 0 < σ)
    (hI1 : σ ^ 2 * ∫ _ : Ω, l ^ 2 ∂μ = A) (hI2 : G = σ ^ 2 * ∫ _ : Ω, l ∂μ)
    (hc : c = σ * Real.sqrt A) : G = c := by
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hI1 hI2
  rw [hI2, hc, ← hI1, show σ ^ 2 * l ^ 2 = (σ * l) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- Converse: `G = c` with `E λ ≥ 0` forces `λ` a.e. equal to its mean. -/
theorem const_of_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {lam : Ω → ℝ}
    (h : MemLp lam 2 μ) {σ A G c : ℝ} (hσ : 0 < σ)
    (hI1 : σ ^ 2 * ∫ ω, lam ω ^ 2 ∂μ = A) (hI2 : G = σ ^ 2 * ∫ ω, lam ω ∂μ)
    (hc : c = σ * Real.sqrt A) (hm : 0 ≤ ∫ ω, lam ω ∂μ) (hG : G = c) :
    lam =ᵐ[μ] fun _ => ∫ ω, lam ω ∂μ := by
  have hA : 0 ≤ A := by rw [← hI1]; positivity
  have h1 : (σ ^ 2 * ∫ ω, lam ω ∂μ) ^ 2 = A * σ ^ 2 := by
    rw [← hI2, hG, hc, mul_pow, Real.sq_sqrt hA]; ring
  have h2 : (∫ ω, lam ω ∂μ) ^ 2 = ∫ ω, lam ω ^ 2 ∂μ := by
    have hσ2 : 0 < σ ^ 2 := by positivity
    rw [← hI1] at h1
    have : σ ^ 2 * σ ^ 2 * (∫ ω, lam ω ∂μ) ^ 2 = σ ^ 2 * σ ^ 2 * ∫ ω, lam ω ^ 2 ∂μ := by
      nlinarith [h1]
    exact mul_left_cancel₀ (by positivity) this
  have hv : Var[lam; μ] = 0 := by
    rw [variance_eq_sub h]; simp only [Pi.pow_apply]; linarith
  exact ae_eq_integral_of_variance_eq_zero h hv

end Fama.M5.BandA

#print axioms Fama.M5.BandA.theoremA
#print axioms Fama.M5.BandA.theoremA_full
#print axioms Fama.M5.BandA.floor_forces_bbar
#print axioms Fama.M5.BandA.eq_of_const
#print axioms Fama.M5.BandA.const_of_eq
