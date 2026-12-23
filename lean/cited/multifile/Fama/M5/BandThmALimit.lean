import Fama.M5.BandThmAStoch

/-!
# BAND_THEOREM, Theorem A — the limit `h → 0`

For a *sequence* of discrete models `M n` (step `h n → 0`, common `σ, a, S0`), each stationary
at some time `t n`, with `A_n = σ² E λ_n²`, `V_n = E e_n²`, `Q_n = E[λ_n²(x_n - x̂_n)²]`:

* `Q_n ≤ (E λ_n⁴ + E (x_n - x̂_n)⁴)/2` (AM–GM pointwise; the fourth moments are explicit
  hypotheses), so under uniform fourth-moment bounds `≤ K`, `V_n ≤ K`:
  `|A_n - (S0 - 2aV_n)| ≤ C h_n`, `C = aσ²(1+K) + a²K + K`.
* Hence `A_n - (S0 - 2 a V_n) → 0` (no limit of `A_n`, `V_n` assumed), and if `V_n → V`
  then `σ² E λ_n² → A = S0 - 2aV` : the continuous identity `σ²E[λ²] = S0 - 2aV`.
* Theorem A in the limit: if moreover `E[x_n e_n] → G`, `E|x_n| → X > 0`, then
  `G ≤ σ √A` and `net = G - κX ≤ c(1-κ/b̄)⁺` (`≤ c(1-κ/b̄)` if `b̄ > κ`, `≤ 0` if `b̄ ≤ κ`), `c = σ√A`, `b̄ = G/X`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Fama.M5.BandALimit

open Fama.M5.BandAStoch

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

section single

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Filtration ℕ m0}
  {e lam x xh ξ : ℕ → Ω → ℝ} {σ a h S0 : ℝ}

/-- `Q ≥ 0`. -/
lemma _root_.Fama.M5.BandAStoch.Model.Q_nonneg (_M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
    0 ≤ ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ :=
  integral_nonneg fun ω => sq_nonneg _

/-- `Q ≤ (E λ⁴ + E d⁴)/2`, `d = x - x̂`. -/
theorem _root_.Fama.M5.BandAStoch.Model.Q_le (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ)
    (hd4 : Integrable (fun ω => (x t ω - xh t ω) ^ 4) μ) :
    ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ ≤
      ((∫ ω, lam t ω ^ 4 ∂μ) + ∫ ω, (x t ω - xh t ω) ^ 4 ∂μ) / 2 := by
  have hq : Integrable (fun ω => (lam t ω * (x t ω - xh t ω)) ^ 2) μ := (M.L2_w t).integrable_sq
  have hr : Integrable (fun ω => (lam t ω ^ 4 + (x t ω - xh t ω) ^ 4) / 2) μ :=
    (hl4.add hd4).div_const 2
  have := integral_mono hq hr (fun ω => by
    simp only
    nlinarith [sq_nonneg (lam t ω ^ 2 - (x t ω - xh t ω) ^ 2)])
  rw [integral_div, integral_add hl4 hd4] at this
  exact this

/-- `E λ² ≤ (1 + E λ⁴)/2`. -/
lemma _root_.Fama.M5.BandAStoch.Model.lam2_le (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ) :
    ∫ ω, lam t ω ^ 2 ∂μ ≤ (1 + ∫ ω, lam t ω ^ 4 ∂μ) / 2 := by
  have hr : Integrable (fun ω => (1 + lam t ω ^ 4) / 2) μ :=
    ((integrable_const (1 : ℝ)).add hl4).div_const 2
  have := integral_mono (M.L2_lam t).integrable_sq hr (fun ω => by
    simp only
    nlinarith [sq_nonneg (lam t ω ^ 2 - 1)])
  rw [integral_div, integral_add (integrable_const _) hl4] at this
  simpa using this

/-- Quantitative remainder bound: `0 ≤ A - (S0 - 2aV) ≤ C h`. -/
theorem _root_.Fama.M5.BandAStoch.Model.remainder_le (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) {K : ℝ}
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ)
    (hd4 : Integrable (fun ω => (x t ω - xh t ω) ^ 4) μ)
    (hlK : ∫ ω, lam t ω ^ 4 ∂μ ≤ K) (hdK : ∫ ω, (x t ω - xh t ω) ^ 4 ∂μ ≤ K)
    (hVK : ∫ ω, e t ω ^ 2 ∂μ ≤ K) :
    0 ≤ σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ - (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ) ∧
    σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ - (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ) ≤
      (a * σ ^ 2 * (1 + K) + a ^ 2 * K + K) * h := by
  have hid := M.I1_remainder t hstat
  have hQ := M.Q_le t hl4 hd4
  have hQ0 := M.Q_nonneg t
  have hL := M.lam2_le t hl4
  have hL0 : 0 ≤ ∫ ω, lam t ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hV0 : 0 ≤ ∫ ω, e t ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hh := M.hh
  have ha := M.ha
  have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
  set A := σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ with hA
  set V := ∫ ω, e t ω ^ 2 ∂μ with hV
  set Q := ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ with hQdef
  have hA0 : 0 ≤ A := by positivity
  have hAb : A ≤ σ ^ 2 * (1 + K) / 2 := by
    calc A ≤ σ ^ 2 * ((1 + ∫ ω, lam t ω ^ 4 ∂μ) / 2) := mul_le_mul_of_nonneg_left hL hσ2
      _ ≤ σ ^ 2 * ((1 + K) / 2) := mul_le_mul_of_nonneg_left (by linarith) hσ2
      _ = σ ^ 2 * (1 + K) / 2 := by ring
  have hQK : Q ≤ K := by linarith
  have hrem : A - (S0 - 2 * a * V) = h * (2 * a * A + a ^ 2 * V + Q) := by linarith
  rw [hrem]
  have hK0 : 0 ≤ K := le_trans hV0 hVK
  constructor
  · positivity
  · have h1 : 2 * a * A ≤ a * σ ^ 2 * (1 + K) := by nlinarith
    have h2 : a ^ 2 * V ≤ a ^ 2 * K := mul_le_mul_of_nonneg_left hVK (sq_nonneg a)
    nlinarith

end single

section seq

variable {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {F G : ℕ → Filtration ℕ m0}
  {e lam x xh ξ : ℕ → ℕ → Ω → ℝ} {σ a S0 : ℝ} {h : ℕ → ℝ} {t : ℕ → ℕ}

/-- **Limiting identity (remainder form).**  Along a sequence of stationary models with
`h n → 0` and uniform fourth-moment bounds, `A_n - (S0 - 2aV_n) → 0`. -/
theorem remainder_tendsto
    (M : ∀ n, Model (μ n) (F n) (G n) (e n) (lam n) (x n) (xh n) (ξ n) σ a (h n) S0)
    (hstat : ∀ n, ∫ ω, e n (t n + 1) ω ^ 2 ∂(μ n) = ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) {K : ℝ}
    (hl4 : ∀ n, Integrable (fun ω => lam n (t n) ω ^ 4) (μ n))
    (hd4 : ∀ n, Integrable (fun ω => (x n (t n) ω - xh n (t n) ω) ^ 4) (μ n))
    (hlK : ∀ n, ∫ ω, lam n (t n) ω ^ 4 ∂(μ n) ≤ K)
    (hdK : ∀ n, ∫ ω, (x n (t n) ω - xh n (t n) ω) ^ 4 ∂(μ n) ≤ K)
    (hVK : ∀ n, ∫ ω, e n (t n) ω ^ 2 ∂(μ n) ≤ K)
    (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n) -
      (S0 - 2 * a * ∫ ω, e n (t n) ω ^ 2 ∂(μ n))) atTop (𝓝 0) := by
  have hb : ∀ n, 0 ≤ σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n) -
      (S0 - 2 * a * ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) ∧ _ :=
    fun n => (M n).remainder_le (t n) (hstat n) (hl4 n) (hd4 n) (hlK n) (hdK n) (hVK n)
  have hup : Tendsto (fun n => (a * σ ^ 2 * (1 + K) + a ^ 2 * K + K) * h n) atTop (𝓝 0) := by
    simpa using hh0.const_mul (a * σ ^ 2 * (1 + K) + a ^ 2 * K + K)
  exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2) hup

/-- **Limiting identity**: if `V_n = E e_n² → V` then `σ² E λ_n² → S0 - 2aV`,
i.e. `σ² E[λ²] = A = S0 - 2aV` in the limit `h → 0`. -/
theorem limit_identity
    (M : ∀ n, Model (μ n) (F n) (G n) (e n) (lam n) (x n) (xh n) (ξ n) σ a (h n) S0)
    (hstat : ∀ n, ∫ ω, e n (t n + 1) ω ^ 2 ∂(μ n) = ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) {K V : ℝ}
    (hl4 : ∀ n, Integrable (fun ω => lam n (t n) ω ^ 4) (μ n))
    (hd4 : ∀ n, Integrable (fun ω => (x n (t n) ω - xh n (t n) ω) ^ 4) (μ n))
    (hlK : ∀ n, ∫ ω, lam n (t n) ω ^ 4 ∂(μ n) ≤ K)
    (hdK : ∀ n, ∫ ω, (x n (t n) ω - xh n (t n) ω) ^ 4 ∂(μ n) ≤ K)
    (hVK : ∀ n, ∫ ω, e n (t n) ω ^ 2 ∂(μ n) ≤ K)
    (hh0 : Tendsto h atTop (𝓝 0))
    (hV : Tendsto (fun n => ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 V)) :
    Tendsto (fun n => σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 (S0 - 2 * a * V)) := by
  have h1 := remainder_tendsto M hstat hl4 hd4 hlK hdK hVK hh0
  have h2 : Tendsto (fun n => S0 - 2 * a * ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop
      (𝓝 (S0 - 2 * a * V)) := tendsto_const_nhds.sub (hV.const_mul _)
  simpa using h1.add h2

/-- **Theorem A in the limit `h → 0`.**  With `A = S0 - 2aV`, `c = σ√A`, `b̄ = G/X`:
`G ≤ c`, and the band conclusion holds for the limiting gross gain `G`, volume `X`. -/
theorem limit_theoremA
    (M : ∀ n, Model (μ n) (F n) (G n) (e n) (lam n) (x n) (xh n) (ξ n) σ a (h n) S0)
    (hstat : ∀ n, ∫ ω, e n (t n + 1) ω ^ 2 ∂(μ n) = ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) {K V Gl X κ : ℝ}
    (hl4 : ∀ n, Integrable (fun ω => lam n (t n) ω ^ 4) (μ n))
    (hd4 : ∀ n, Integrable (fun ω => (x n (t n) ω - xh n (t n) ω) ^ 4) (μ n))
    (hlK : ∀ n, ∫ ω, lam n (t n) ω ^ 4 ∂(μ n) ≤ K)
    (hdK : ∀ n, ∫ ω, (x n (t n) ω - xh n (t n) ω) ^ 4 ∂(μ n) ≤ K)
    (hVK : ∀ n, ∫ ω, e n (t n) ω ^ 2 ∂(μ n) ≤ K)
    (hh0 : Tendsto h atTop (𝓝 0))
    (hV : Tendsto (fun n => ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 V))
    (hGl : Tendsto (fun n => ∫ ω, x n (t n) ω * e n (t n) ω ∂(μ n)) atTop (𝓝 Gl))
    (hXl : Tendsto (fun n => ∫ ω, |x n (t n) ω| ∂(μ n)) atTop (𝓝 X))
    (hX : 0 < X) (hκ : 0 < κ) :
    σ ^ 2 * 0 + (S0 - 2 * a * V) = S0 - 2 * a * V ∧
    Gl ≤ σ * Real.sqrt (S0 - 2 * a * V) ∧
    (κ < Gl / X → Gl - κ * X ≤ σ * Real.sqrt (S0 - 2 * a * V) * (1 - κ / (Gl / X))) ∧
    (Gl / X ≤ κ → Gl - κ * X ≤ 0) := by
  have hA := limit_identity M hstat hl4 hd4 hlK hdK hVK hh0 hV
  have hle : Gl ≤ σ * Real.sqrt (S0 - 2 * a * V) := by
    refine le_of_tendsto_of_tendsto hGl
      ((hA.sqrt).const_mul σ) (Eventually.of_forall fun n => ?_)
    exact Fama.M5.BandA.gross_le_c (μ n) ((M n).L2_lam (t n)) (M n).hσ rfl ((M n).I2 (t n)) rfl
  exact ⟨by ring, hle, Fama.M5.BandA.theoremA hX hκ hle⟩

end seq

/-! ### Non-vacuity (degenerate instance)

`Model` is non-empty: on a one-point space, with all processes `≡ 0`, `S0 = 0`, `a = 0`, `h = 1`,
`σ = 1`, every field (including `bayes_mean`, `bayes_gain`, `condvar`, the `L²` fields) holds, and
stationarity holds.  This only shows the hypotheses are jointly satisfiable; it is *degenerate*
(`λ = 0`, `Σ = 0`).  A non-degenerate instance (`S0 > 0`, `λ ≠ 0`) is the Gaussian–Kalman model,
which is NOT proved here. -/

/-- Constant top filtration on `Unit`. -/
def unitFil : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_top

theorem model_nonempty :
    ∃ (F G : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      Nonempty (Model (Measure.dirac ()) F G (fun _ _ => (0 : ℝ)) (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ => 0) (fun _ _ => 0) (1 : ℝ) 0 1 0) := by
  refine ⟨unitFil, unitFil, ⟨?_⟩⟩
  refine
    { hh := one_pos, hσ := one_pos, ha := le_rfl, hah := by norm_num, hS := le_rfl
      hGF := fun t => le_rfl
      e_adapt := fun t => stronglyMeasurable_const
      x_adapt := fun t => stronglyMeasurable_const
      lam_adapt := fun t => stronglyMeasurable_const
      xh_adapt := fun t => stronglyMeasurable_const
      xh_def := fun t => by simp
      dyn := fun t ω => by simp
      mart := fun t => by simp; exact Filter.Eventually.of_forall fun _ => rfl
      condvar := fun t => by simp
      bayes_mean := fun t => by simp; exact Filter.Eventually.of_forall fun _ => rfl
      bayes_gain := fun t => by simp
      L2_e := fun t => MemLp.zero
      L2_lam := fun t => MemLp.zero
      L2_x := fun t => MemLp.zero
      L2_lx := fun t => by simpa using (MemLp.zero : MemLp (fun _ : Unit => (0:ℝ)) 2 (Measure.dirac ()))
      L2_lxh := fun t => by simpa using (MemLp.zero : MemLp (fun _ : Unit => (0:ℝ)) 2 (Measure.dirac ()))
      L2_ξ := fun t => MemLp.zero }

end Fama.M5.BandALimit

#print axioms Fama.M5.BandAStoch.Model.Q_le
#print axioms Fama.M5.BandAStoch.Model.remainder_le
#print axioms Fama.M5.BandALimit.remainder_tendsto
#print axioms Fama.M5.BandALimit.limit_identity
#print axioms Fama.M5.BandALimit.limit_theoremA
#print axioms Fama.M5.BandALimit.model_nonempty
