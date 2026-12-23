import Fama.M5.BandThmALimit

/-!
# BAND_THEOREM, Theorem A — exact Kalman gain, corrected Bayes-gain hypothesis, non-vacuity

## (B) The Kalman gain and the corrected hypothesis

Gaussian-linear model (step `h`): `v_{t+1} = (1-ah) v_t + η`, insider trades `x_t = β e_t`
(`e_t = v_t - p_t`), market sees `Δy_t = h x_t + σ ε_{t+1}` (`Var ε = h`), `p_t = E[v_t | G_t]`,
`P = Var e_t`.  The exact (discrete) Kalman gain is
`λ_K = (1-ah) β P / (σ² + h β² P)`,
and the error obeys exactly the model dynamics `e_{t+1} = (1-ah) e_t - h λ_K (x_t - x̂_t) + ξ_{t+1}`
with `Var ξ = h (Σ + σ² λ_K²)`, `x̂ = 0`.  But `E[x e | G] = β P` and
`β P = g_K λ_K`, `g_K = (σ² + hβ²P)/(1-ah) = σ²/ρ_K`, `ρ_K = (1-ah)/(1+hβ²P/σ²) < 1`.
So the *literal* `Model.bayes_gain` (`E[x e|G] = σ² λ`) fails for the Kalman filter by exactly the
factor `ρ_K` (it holds only in the limit `h → 0`).

Corrected hypothesis: `E[x e | G] = g λ` with a *Bayes-gain constant* `g > 0` (`g = σ²` is the old
`Model`; the Kalman instance has `g = g_K ≥ σ²`, `g_K → σ²` as `h → 0`).  Structure `ModelR` below.
Exact changes of the conclusions (all proved, no limit):
* (I2)  `E[x e] = g E λ`;
* (I1)  `(2 r g - σ²) E λ² = Σ - (2a - a²h) V + h Q`, `r = 1 - a h`   (old: `g = σ²`);
* Theorem A with `c_g = g √(E λ²)` (`= (g/σ) σ √A`, `A = σ² E λ²`): `G ≤ c_g`,
  `net ≤ c_g (1-κ/b̄)` if `b̄ > κ`, `net ≤ 0` if `b̄ ≤ κ`;
* limit: if `g_n → σ²` and `h_n → 0` (Kalman: automatic), `σ² E λ_n² - (Σ - 2 a V_n) → 0` and the
  band bound holds in the limit with `c = σ √(Σ - 2aV)` — i.e. `limit_theoremA` is recovered exactly.
For finite `h` the Theorem-A constant is inflated by `g/σ² = 1/ρ ≥ 1`.

## (A) Non-vacuity
A non-degenerate instance (`Σ>0`, `a>0`, `λ ≠ 0`, stationary) on the infinite Rademacher
product space (Bernoulli noise, market information trivial) — both for `g = σ²` (the old `Model`)
and for the exact Kalman parameters.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Fama.M5.BandAKalman

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

/-- The corrected stochastic model: `Model` with Bayes-gain constant `g` in
`E[x e | G] = g λ` (the old `Model` is `g = σ²`). -/
structure ModelR (μ : Measure Ω) (F G : Filtration ℕ m0)
    (e lam x xh ξ : ℕ → Ω → ℝ) (σ a h S0 g : ℝ) : Prop where
  hh : 0 < h
  hσ : 0 < σ
  hg : 0 < g
  ha : 0 ≤ a
  hah : 2 * a * h < 1
  hS : 0 ≤ S0
  hGF : ∀ t, G t ≤ F t
  e_adapt : ∀ t, StronglyMeasurable[F t] (e t)
  x_adapt : ∀ t, StronglyMeasurable[F t] (x t)
  lam_adapt : ∀ t, StronglyMeasurable[G t] (lam t)
  xh_adapt : ∀ t, StronglyMeasurable[G t] (xh t)
  xh_def : ∀ t, xh t =ᵐ[μ] μ[x t | G t]
  dyn : ∀ t ω, e (t + 1) ω =
    (1 - a * h) * e t ω - h * (lam t ω * (x t ω - xh t ω)) + ξ (t + 1) ω
  mart : ∀ t, μ[ξ (t + 1) | F t] =ᵐ[μ] 0
  condvar : ∀ t, μ[fun ω => ξ (t + 1) ω ^ 2 | F t] =ᵐ[μ]
    fun ω => h * (S0 + σ ^ 2 * lam t ω ^ 2)
  bayes_mean : ∀ t, μ[e t | G t] =ᵐ[μ] 0
  bayes_gain : ∀ t, μ[fun ω => x t ω * e t ω | G t] =ᵐ[μ] fun ω => g * lam t ω
  L2_e : ∀ t, MemLp (e t) 2 μ
  L2_lam : ∀ t, MemLp (lam t) 2 μ
  L2_x : ∀ t, MemLp (x t) 2 μ
  L2_lx : ∀ t, MemLp (fun ω => lam t ω * x t ω) 2 μ
  L2_lxh : ∀ t, MemLp (fun ω => lam t ω * xh t ω) 2 μ
  L2_ξ : ∀ t, MemLp (ξ t) 2 μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Filtration ℕ m0}
  {e lam x xh ξ : ℕ → Ω → ℝ} {σ a h S0 g : ℝ}

/-- The old `Model` is the case `g = σ²`. -/
theorem Model.toR (M : Fama.M5.BandAStoch.Model μ F G e lam x xh ξ σ a h S0) :
    ModelR μ F G e lam x xh ξ σ a h S0 (σ ^ 2) :=
  { hh := M.hh, hσ := M.hσ, hg := by have := M.hσ; positivity, ha := M.ha, hah := M.hah,
    hS := M.hS, hGF := M.hGF, e_adapt := M.e_adapt, x_adapt := M.x_adapt,
    lam_adapt := M.lam_adapt, xh_adapt := M.xh_adapt, xh_def := M.xh_def, dyn := M.dyn,
    mart := M.mart, condvar := M.condvar, bayes_mean := M.bayes_mean,
    bayes_gain := M.bayes_gain, L2_e := M.L2_e, L2_lam := M.L2_lam, L2_x := M.L2_x,
    L2_lx := M.L2_lx, L2_lxh := M.L2_lxh, L2_ξ := M.L2_ξ }

/-- ... and conversely. -/
theorem ModelR.toModel (M : ModelR μ F G e lam x xh ξ σ a h S0 (σ ^ 2)) :
    Fama.M5.BandAStoch.Model μ F G e lam x xh ξ σ a h S0 :=
  { hh := M.hh, hσ := M.hσ, ha := M.ha, hah := M.hah,
    hS := M.hS, hGF := M.hGF, e_adapt := M.e_adapt, x_adapt := M.x_adapt,
    lam_adapt := M.lam_adapt, xh_adapt := M.xh_adapt, xh_def := M.xh_def, dyn := M.dyn,
    mart := M.mart, condvar := M.condvar, bayes_mean := M.bayes_mean,
    bayes_gain := M.bayes_gain, L2_e := M.L2_e, L2_lam := M.L2_lam, L2_x := M.L2_x,
    L2_lx := M.L2_lx, L2_lxh := M.L2_lxh, L2_ξ := M.L2_ξ }

lemma ModelR.L2_w (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    MemLp (fun ω => lam t ω * (x t ω - xh t ω)) 2 μ := by
  have := (M.L2_lx t).sub (M.L2_lxh t)
  convert this using 1
  ext ω; simp [mul_sub]

/-- `E[e_t w_t] = g E λ_t²`. -/
theorem ModelR.cross_ew (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    ∫ ω, e t ω * (lam t ω * (x t ω - xh t ω)) ∂μ = g * ∫ ω, lam t ω ^ 2 ∂μ := by
  have hGm : G t ≤ m0 := (G.le t)
  have hxe : Integrable (fun ω => x t ω * e t ω) μ := (M.L2_x t).integrable_mul (M.L2_e t)
  have hlxe : Integrable (fun ω => lam t ω * (x t ω * e t ω)) μ := by
    have := (M.L2_lx t).integrable_mul (M.L2_e t)
    convert this using 1; ext ω; simp [mul_assoc]
  have hlxhe : Integrable (fun ω => (lam t ω * xh t ω) * e t ω) μ :=
    (M.L2_lxh t).integrable_mul (M.L2_e t)
  have he1 : Integrable (e t) μ := (M.L2_e t).integrable (by norm_num)
  have hsplit : (fun ω => e t ω * (lam t ω * (x t ω - xh t ω))) =
      fun ω => lam t ω * (x t ω * e t ω) - (lam t ω * xh t ω) * e t ω := by
    ext ω; ring
  rw [hsplit, integral_sub hlxe hlxhe]
  have h1 : ∫ ω, lam t ω * (x t ω * e t ω) ∂μ = g * ∫ ω, lam t ω ^ 2 ∂μ := by
    have hc : μ[fun ω => lam t ω * (x t ω * e t ω) | G t] =ᵐ[μ]
        (lam t) * μ[fun ω => x t ω * e t ω | G t] :=
      condExp_mul_of_stronglyMeasurable_left (M.lam_adapt t) hlxe hxe
    rw [← integral_condExp hGm (f := fun ω => lam t ω * (x t ω * e t ω))]
    have hc' : μ[fun ω => lam t ω * (x t ω * e t ω) | G t] =ᵐ[μ]
        fun ω => lam t ω * (g * lam t ω) := by
      filter_upwards [hc, M.bayes_gain t] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2]
    rw [integral_congr_ae hc', ← integral_const_mul]
    congr 1; ext ω; ring
  have h2 : ∫ ω, (lam t ω * xh t ω) * e t ω ∂μ = 0 := by
    have hsm : StronglyMeasurable[G t] (fun ω => lam t ω * xh t ω) :=
      (M.lam_adapt t).mul (M.xh_adapt t)
    have hc : μ[fun ω => (lam t ω * xh t ω) * e t ω | G t] =ᵐ[μ]
        (fun ω => lam t ω * xh t ω) * μ[e t | G t] :=
      condExp_mul_of_stronglyMeasurable_left hsm hlxhe he1
    rw [← integral_condExp hGm (f := fun ω => (lam t ω * xh t ω) * e t ω)]
    have hc' : μ[fun ω => (lam t ω * xh t ω) * e t ω | G t] =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hc, M.bayes_mean t] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2]; simp
    rw [integral_congr_ae hc']; simp
  rw [h1, h2]; ring

/-- **(I2)** `E[x_t e_t] = g E λ_t`. -/
theorem ModelR.I2 (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    ∫ ω, x t ω * e t ω ∂μ = g * ∫ ω, lam t ω ∂μ := by
  rw [← integral_condExp (G.le t) (f := fun ω => x t ω * e t ω),
    integral_congr_ae (M.bayes_gain t), integral_const_mul]

theorem ModelR.cross_fξ (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    ∫ ω, ((1 - a * h) * e t ω - h * (lam t ω * (x t ω - xh t ω))) * ξ (t + 1) ω ∂μ = 0 := by
  set f : Ω → ℝ := fun ω => (1 - a * h) * e t ω - h * (lam t ω * (x t ω - xh t ω)) with hf
  have hfL2 : MemLp f 2 μ := by
    have := ((M.L2_e t).const_mul (1 - a * h)).sub ((M.L2_w t).const_mul h)
    exact this
  have hfm : StronglyMeasurable[F t] f := by
    have hl : StronglyMeasurable[F t] (lam t) := (M.lam_adapt t).mono (M.hGF t)
    have hxh : StronglyMeasurable[F t] (xh t) := (M.xh_adapt t).mono (M.hGF t)
    exact ((M.e_adapt t).const_mul _).sub ((hl.mul ((M.x_adapt t).sub hxh)).const_mul _)
  have hfξ : Integrable (f * ξ (t + 1)) μ := hfL2.integrable_mul (M.L2_ξ (t + 1))
  have hξ : Integrable (ξ (t + 1)) μ := (M.L2_ξ (t + 1)).integrable (by norm_num)
  have hc := condExp_mul_of_stronglyMeasurable_left hfm hfξ hξ
  have hz : μ[f * ξ (t + 1) | F t] =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [hc, M.mart t] with ω h1 h2
    rw [h1]; simp only [Pi.mul_apply]; rw [h2]; simp
  have := integral_condExp (μ := μ) (F.le t) (f := f * ξ (t + 1))
  rw [integral_congr_ae hz] at this
  simpa using this.symm

/-- One-step second-moment identity (corrected). -/
theorem ModelR.step (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    ∫ ω, e (t + 1) ω ^ 2 ∂μ =
      (1 - a * h) ^ 2 * ∫ ω, e t ω ^ 2 ∂μ
        - 2 * (1 - a * h) * h * (g * ∫ ω, lam t ω ^ 2 ∂μ)
        + h ^ 2 * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ
        + h * (S0 + σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) := by
  have hw := M.L2_w t
  have he := M.L2_e t
  set r : ℝ := 1 - a * h with hr
  have hfL2 : MemLp (fun ω => r * e t ω - h * (lam t ω * (x t ω - xh t ω))) 2 μ :=
    (he.const_mul r).sub (hw.const_mul h)
  have hdyn : (fun ω => e (t + 1) ω ^ 2) = fun ω =>
      (r * e t ω - h * (lam t ω * (x t ω - xh t ω)) + ξ (t + 1) ω) ^ 2 := by
    ext ω; rw [M.dyn t ω]
  rw [hdyn, Fama.M5.BandAStoch.sq_add_int hfL2 (M.L2_ξ (t + 1))]
  have hx' : ∫ ω, (r * e t ω - h * (lam t ω * (x t ω - xh t ω))) * ξ (t + 1) ω ∂μ = 0 :=
    M.cross_fξ t
  rw [hx']
  have hff : ∫ ω, (r * e t ω - h * (lam t ω * (x t ω - xh t ω))) ^ 2 ∂μ =
      r ^ 2 * ∫ ω, e t ω ^ 2 ∂μ
        - 2 * r * h * (g * ∫ ω, lam t ω ^ 2 ∂μ)
        + h ^ 2 * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ := by
    have hA : MemLp (fun ω => r * e t ω) 2 μ := he.const_mul r
    have hB : MemLp (fun ω => -(h * (lam t ω * (x t ω - xh t ω)))) 2 μ :=
      (hw.const_mul h).neg
    have hh := Fama.M5.BandAStoch.sq_add_int hA hB
    have e1 : (fun ω => (r * e t ω - h * (lam t ω * (x t ω - xh t ω))) ^ 2) =
        fun ω => (r * e t ω + -(h * (lam t ω * (x t ω - xh t ω)))) ^ 2 := by
      ext ω; ring
    rw [e1, hh]
    have i1 : ∫ ω, (r * e t ω) ^ 2 ∂μ = r ^ 2 * ∫ ω, e t ω ^ 2 ∂μ := by
      rw [← integral_const_mul]; congr 1; ext ω; ring
    have i2 : ∫ ω, (r * e t ω) * -(h * (lam t ω * (x t ω - xh t ω))) ∂μ =
        -(r * h) * ∫ ω, e t ω * (lam t ω * (x t ω - xh t ω)) ∂μ := by
      rw [← integral_const_mul]; congr 1; ext ω; ring
    have i3 : ∫ ω, (-(h * (lam t ω * (x t ω - xh t ω)))) ^ 2 ∂μ =
        h ^ 2 * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ := by
      rw [← integral_const_mul]; congr 1; ext ω; ring
    rw [i1, i2, i3, M.cross_ew t]; ring
  have hxi : ∫ ω, ξ (t + 1) ω ^ 2 ∂μ = h * (S0 + σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) := by
    have hl2 : Integrable (fun ω => lam t ω ^ 2) μ := (M.L2_lam t).integrable_sq
    rw [← integral_condExp (μ := μ) (F.le t) (f := fun ω => ξ (t + 1) ω ^ 2),
      integral_congr_ae (M.condvar t), integral_const_mul, integral_add (integrable_const _)
        (hl2.const_mul _), integral_const_mul]
    simp
  rw [hff, hxi]; ring

/-- **(I1), corrected**: `(2 r g - σ²) E λ² = Σ - (2a - a²h) V + h Q`, `r = 1 - a h`. -/
theorem ModelR.I1 (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) :
    (2 * (1 - a * h) * g - σ ^ 2) * ∫ ω, lam t ω ^ 2 ∂μ =
      S0 - (2 * a - a ^ 2 * h) * ∫ ω, e t ω ^ 2 ∂μ
        + h * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ := by
  have hs := M.step t
  rw [hstat] at hs
  have hh := M.hh
  apply mul_left_cancel₀ hh.ne'
  linear_combination hs

/-- Remainder form: `σ² E λ² - (Σ - 2aV) = -2 (r g - σ²) E λ² + h (a² V + Q)`. -/
theorem ModelR.I1_remainder (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) :
    σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ - (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ) =
      -2 * ((1 - a * h) * g - σ ^ 2) * ∫ ω, lam t ω ^ 2 ∂μ
        + h * (a ^ 2 * ∫ ω, e t ω ^ 2 ∂μ + ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ) := by
  have := M.I1 t hstat
  linear_combination this

/-- `G = g E λ ≤ g √(E λ²)`. -/
theorem ModelR.gross_le (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ) :
    ∫ ω, x t ω * e t ω ∂μ ≤ g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ) := by
  have hs := Fama.M5.BandA.sq_integral_le μ (M.L2_lam t)
  rw [M.I2 t]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (Real.abs_le_sqrt hs)) M.hg.le

/-- **Theorem A for the corrected model**: `G = g E λ ≤ c_g = g √(E λ²)`, band bound with `c_g`. -/
theorem ModelR.theoremA_stoch (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) {κ : ℝ}
    (hX : 0 < ∫ ω, |x t ω| ∂μ) (hκ : 0 < κ) :
    let Gt := ∫ ω, x t ω * e t ω ∂μ
    let c := g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ)
    let X := ∫ ω, |x t ω| ∂μ
    (2 * (1 - a * h) * g - σ ^ 2) * ∫ ω, lam t ω ^ 2 ∂μ =
        S0 - (2 * a - a ^ 2 * h) * ∫ ω, e t ω ^ 2 ∂μ
          + h * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ ∧
    Gt = g * ∫ ω, lam t ω ∂μ ∧ Gt ≤ c ∧
    (κ < Gt / X → Gt - κ * X ≤ c * (1 - κ / (Gt / X))) ∧ (Gt / X ≤ κ → Gt - κ * X ≤ 0) := by
  intro Gt c X
  have hI2 := M.I2 t
  have hGc : Gt ≤ c := M.gross_le t
  exact ⟨M.I1 t hstat, hI2, hGc, Fama.M5.BandA.theoremA hX hκ hGc⟩

lemma ModelR.Q_le (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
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

lemma ModelR.lam2_le (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ) :
    ∫ ω, lam t ω ^ 2 ∂μ ≤ (1 + ∫ ω, lam t ω ^ 4 ∂μ) / 2 := by
  have hr : Integrable (fun ω => (1 + lam t ω ^ 4) / 2) μ :=
    ((integrable_const (1 : ℝ)).add hl4).div_const 2
  have := integral_mono (M.L2_lam t).integrable_sq hr (fun ω => by
    simp only
    nlinarith [sq_nonneg (lam t ω ^ 2 - 1)])
  rw [integral_div, integral_add (integrable_const _) hl4] at this
  simpa using this

/-- Remainder bound (corrected):
`|σ² E λ² - (Σ - 2aV)| ≤ |r g - σ²| (1+K) + h (a² K + K)`, `K` bounding `E λ⁴, E d⁴, V`. -/
theorem ModelR.remainder_le (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) {K : ℝ}
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ)
    (hd4 : Integrable (fun ω => (x t ω - xh t ω) ^ 4) μ)
    (hlK : ∫ ω, lam t ω ^ 4 ∂μ ≤ K) (hdK : ∫ ω, (x t ω - xh t ω) ^ 4 ∂μ ≤ K)
    (hVK : ∫ ω, e t ω ^ 2 ∂μ ≤ K) :
    |σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ - (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ)| ≤
      |(1 - a * h) * g - σ ^ 2| * (1 + K) + h * (a ^ 2 * K + K) := by
  have hid := M.I1_remainder t hstat
  have hQ := M.Q_le t hl4 hd4
  have hQ0 : 0 ≤ ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ :=
    integral_nonneg fun ω => sq_nonneg _
  have hL := M.lam2_le t hl4
  have hL0 : 0 ≤ ∫ ω, lam t ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hV0 : 0 ≤ ∫ ω, e t ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hh := M.hh
  set L := ∫ ω, lam t ω ^ 2 ∂μ with hLd
  set V := ∫ ω, e t ω ^ 2 ∂μ with hVd
  set Q := ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ with hQd
  set D := (1 - a * h) * g - σ ^ 2 with hD
  have hK0 : 0 ≤ K := le_trans hV0 hVK
  have hL' : L ≤ (1 + K) / 2 := by linarith
  have hQK : Q ≤ K := by linarith
  rw [hid]
  have h1 : |-2 * D * L| ≤ |D| * (1 + K) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hL0]
    have : |(-2 : ℝ)| = 2 := by norm_num
    rw [this]; nlinarith [abs_nonneg D]
  have h3 : 0 ≤ h * (a ^ 2 * V + Q) := by positivity
  have h2 : h * (a ^ 2 * V + Q) ≤ h * (a ^ 2 * K + K) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg a]) hh.le
  calc |-2 * D * L + h * (a ^ 2 * V + Q)| ≤ |-2 * D * L| + |h * (a ^ 2 * V + Q)| := abs_add_le _ _
    _ ≤ |D| * (1 + K) + h * (a ^ 2 * K + K) := by
        rw [abs_of_nonneg h3]; linarith

section seq

variable {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)] {F G : ℕ → Filtration ℕ m0}
  {e lam x xh ξ : ℕ → ℕ → Ω → ℝ} {σ a S0 : ℝ} {h g : ℕ → ℝ} {t : ℕ → ℕ}

/-- **Limit identity (corrected).**  If `g_n → σ²` (Kalman: `g_K → σ²`) and `h_n → 0`,
with uniform fourth-moment bounds, then `σ² E λ_n² - (Σ - 2 a V_n) → 0`; hence if `V_n → V`,
`σ² E λ_n² → Σ - 2aV` (the continuous identity). -/
theorem limit_identity_R
    (M : ∀ n, ModelR (μ n) (F n) (G n) (e n) (lam n) (x n) (xh n) (ξ n) σ a (h n) S0 (g n))
    (hstat : ∀ n, ∫ ω, e n (t n + 1) ω ^ 2 ∂(μ n) = ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) {K V : ℝ}
    (hl4 : ∀ n, Integrable (fun ω => lam n (t n) ω ^ 4) (μ n))
    (hd4 : ∀ n, Integrable (fun ω => (x n (t n) ω - xh n (t n) ω) ^ 4) (μ n))
    (hlK : ∀ n, ∫ ω, lam n (t n) ω ^ 4 ∂(μ n) ≤ K)
    (hdK : ∀ n, ∫ ω, (x n (t n) ω - xh n (t n) ω) ^ 4 ∂(μ n) ≤ K)
    (hVK : ∀ n, ∫ ω, e n (t n) ω ^ 2 ∂(μ n) ≤ K)
    (hh0 : Tendsto h atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 (σ ^ 2)))
    (hV : Tendsto (fun n => ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 V)) :
    Tendsto (fun n => σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 (S0 - 2 * a * V)) := by
  have hb := fun n => (M n).remainder_le (t n) (hstat n) (hl4 n) (hd4 n) (hlK n) (hdK n) (hVK n)
  have hD : Tendsto (fun n => (1 - a * h n) * g n - σ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (1 - a * h n) * g n) atTop (𝓝 ((1 - a * 0) * σ ^ 2)) :=
      (tendsto_const_nhds.sub (hh0.const_mul a)).mul hg0
    rw [show (0 : ℝ) = (1 - a * 0) * σ ^ 2 - σ ^ 2 by ring]
    exact h1.sub_const _
  have hup : Tendsto (fun n => |(1 - a * h n) * g n - σ ^ 2| * (1 + K) +
      h n * (a ^ 2 * K + K)) atTop (𝓝 0) := by
    have h1 := (hD.abs.mul_const (1 + K)).add (hh0.mul_const (a ^ 2 * K + K))
    simpa using h1
  have h1 : Tendsto (fun n => σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n) -
      (S0 - 2 * a * ∫ ω, e n (t n) ω ^ 2 ∂(μ n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n) hup
  have h2 : Tendsto (fun n => S0 - 2 * a * ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop
      (𝓝 (S0 - 2 * a * V)) := tendsto_const_nhds.sub (hV.const_mul _)
  simpa using h1.add h2

/-- **Theorem A in the limit, corrected model**: the original `limit_theoremA` statement is
recovered, with `c = σ √(Σ - 2aV)`. -/
theorem limit_theoremA_R
    (M : ∀ n, ModelR (μ n) (F n) (G n) (e n) (lam n) (x n) (xh n) (ξ n) σ a (h n) S0 (g n))
    (hstat : ∀ n, ∫ ω, e n (t n + 1) ω ^ 2 ∂(μ n) = ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) {K V Gl X κ : ℝ}
    (hl4 : ∀ n, Integrable (fun ω => lam n (t n) ω ^ 4) (μ n))
    (hd4 : ∀ n, Integrable (fun ω => (x n (t n) ω - xh n (t n) ω) ^ 4) (μ n))
    (hlK : ∀ n, ∫ ω, lam n (t n) ω ^ 4 ∂(μ n) ≤ K)
    (hdK : ∀ n, ∫ ω, (x n (t n) ω - xh n (t n) ω) ^ 4 ∂(μ n) ≤ K)
    (hVK : ∀ n, ∫ ω, e n (t n) ω ^ 2 ∂(μ n) ≤ K)
    (hh0 : Tendsto h atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 (σ ^ 2)))
    (hV : Tendsto (fun n => ∫ ω, e n (t n) ω ^ 2 ∂(μ n)) atTop (𝓝 V))
    (hGl : Tendsto (fun n => ∫ ω, x n (t n) ω * e n (t n) ω ∂(μ n)) atTop (𝓝 Gl))
    (hXl : Tendsto (fun n => ∫ ω, |x n (t n) ω| ∂(μ n)) atTop (𝓝 X))
    (hX : 0 < X) (hκ : 0 < κ) :
    Gl ≤ σ * Real.sqrt (S0 - 2 * a * V) ∧
    (κ < Gl / X → Gl - κ * X ≤ σ * Real.sqrt (S0 - 2 * a * V) * (1 - κ / (Gl / X))) ∧
    (Gl / X ≤ κ → Gl - κ * X ≤ 0) := by
  have hA := limit_identity_R M hstat hl4 hd4 hlK hdK hVK hh0 hg0 hV
  have hle : Gl ≤ σ * Real.sqrt (S0 - 2 * a * V) := by
    have hσ0 : 0 < σ := (M 0).hσ
    have hlim : Tendsto (fun n => g n / σ * Real.sqrt (σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n)))
        atTop (𝓝 (σ ^ 2 / σ * Real.sqrt (S0 - 2 * a * V))) := (hg0.div_const σ).mul hA.sqrt
    have hsg : σ ^ 2 / σ = σ := by field_simp
    rw [hsg] at hlim
    refine le_of_tendsto_of_tendsto hGl hlim (Eventually.of_forall fun n => ?_)
    have hσ := (M n).hσ
    have h1 := (M n).gross_le (t n)
    have hL0 : 0 ≤ ∫ ω, lam n (t n) ω ^ 2 ∂(μ n) := integral_nonneg fun ω => sq_nonneg _
    have : Real.sqrt (σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n)) =
        σ * Real.sqrt (∫ ω, lam n (t n) ω ^ 2 ∂(μ n)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    show _ ≤ g n / σ * Real.sqrt (σ ^ 2 * ∫ ω, lam n (t n) ω ^ 2 ∂(μ n))
    rw [this]
    have e2 : g n / σ * (σ * Real.sqrt (∫ ω, lam n (t n) ω ^ 2 ∂(μ n))) =
        g n * Real.sqrt (∫ ω, lam n (t n) ω ^ 2 ∂(μ n)) := by field_simp
    rw [e2]; exact h1
  exact ⟨hle, Fama.M5.BandA.theoremA hX hκ hle⟩

end seq

/-! ### The exact Kalman gain (algebra) -/

section kalman

/-- Exact discrete Kalman gain `λ_K = (1-ah) β P / (σ² + h β² P)`. -/
noncomputable def kGain (σ a h β P : ℝ) : ℝ := (1 - a * h) * β * P / (σ ^ 2 + h * β ^ 2 * P)

/-- Bayes-gain constant of the Kalman filter, `g_K = (σ² + h β² P)/(1 - a h) = σ²/ρ_K`. -/
noncomputable def kG (σ a h β P : ℝ) : ℝ := (σ ^ 2 + h * β ^ 2 * P) / (1 - a * h)

/-- **The Kalman gain realises the corrected Bayes-gain hypothesis exactly**:
`E[x e | G] = β P = g_K λ_K`. -/
theorem kalman_bayes_gain {σ a h β P : ℝ} (hσ : 0 < σ) (hah : a * h < 1) (hh : 0 ≤ h)
    (hP : 0 ≤ P) : kG σ a h β P * kGain σ a h β P = β * P := by
  have h1 : 0 < 1 - a * h := by linarith
  have h2 : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  unfold kG kGain
  rw [div_mul_div_comm, div_eq_iff (mul_pos h1 h2).ne']
  ring

/-- The literal hypothesis `g = σ²` fails for Kalman unless `h β² P = -aσ² h`, i.e. (for `a ≥ 0`)
unless `h β² P = 0 = a h`; in general `g_K ≥ σ²` (`ρ_K ≤ 1`). -/
theorem kG_ge {σ a h β P : ℝ} (ha : 0 ≤ a) (hah : a * h < 1) (hh : 0 ≤ h) (hP : 0 ≤ P) :
    σ ^ 2 ≤ kG σ a h β P := by
  have h1 : 0 < 1 - a * h := by linarith
  unfold kG
  rw [le_div_iff₀ h1]
  nlinarith [mul_nonneg ha hh, sq_nonneg σ, mul_nonneg (mul_nonneg hh (sq_nonneg β)) hP,
    mul_nonneg (mul_nonneg ha hh) (sq_nonneg σ)]

/-- `g_K → σ²` as `h → 0` (so the corrected hypothesis tends to the original one). -/
theorem kG_tendsto {σ a β P : ℝ} {h : ℕ → ℝ} (hh0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => kG σ a (h n) β P) atTop (𝓝 (σ ^ 2)) := by
  unfold kG
  have h1 : Tendsto (fun n => σ ^ 2 + h n * β ^ 2 * P) atTop (𝓝 (σ ^ 2 + 0 * β ^ 2 * P)) :=
    tendsto_const_nhds.add ((hh0.mul_const _).mul_const _)
  have h2 : Tendsto (fun n => 1 - a * h n) atTop (𝓝 (1 - a * 0)) :=
    tendsto_const_nhds.sub (hh0.const_mul a)
  have h3 := h1.div h2 (by norm_num)
  simp only [zero_mul, add_zero, mul_zero, sub_zero, div_one] at h3
  exact h3

/-- Closed-loop error coefficient: `(1-ah) - h β λ_K = (1-ah) σ² / (σ² + hβ²P)` — the Kalman
error recursion `e' = (1-ah) e - λ_K (h β e + σ ε) + η` has exactly the `Model.dyn` form. -/
theorem kalman_closed_loop {σ a h β P : ℝ} (hσ : 0 < σ) (hah : a * h < 1) (hh : 0 ≤ h)
    (hP : 0 ≤ P) :
    (1 - a * h) - h * β * kGain σ a h β P = (1 - a * h) * σ ^ 2 / (σ ^ 2 + h * β ^ 2 * P) := by
  have h2 : 0 < σ ^ 2 + h * β ^ 2 * P := by positivity
  unfold kGain
  field_simp
  ring

end kalman

/-! ### (A) Non-degenerate instance: Rademacher product space, trivial market information -/

section instance_

open scoped ENNReal

/-- Fair coin on `Bool`. -/
noncomputable def bern : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure bern := by
  refine ⟨?_⟩
  simp only [bern, Measure.smul_apply, Measure.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Sign `Bool → {±1}`. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma measurable_sgn : Measurable sgn := measurable_from_top

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> simp [sgn]

lemma integral_sgn : ∫ b, sgn b ∂bern = 0 := by
  unfold bern
  rw [integral_smul_measure, integral_add_measure (Integrable.of_finite) (Integrable.of_finite)]
  simp [sgn]

/-- The sample space of i.i.d. fair coins. -/
abbrev Ωr := ℕ → Bool

/-- The i.i.d. Rademacher product measure. -/
noncomputable def μr : Measure Ωr := Measure.infinitePi (fun _ : ℕ => bern)

instance : IsProbabilityMeasure μr := by unfold μr; infer_instance

/-- `ε_t(ω) = ±1`. -/
def eps (t : ℕ) (ω : Ωr) : ℝ := sgn (ω t)

lemma measurable_eps (t : ℕ) : Measurable (eps t) :=
  measurable_sgn.comp (measurable_pi_apply t)

lemma eps_sq (t : ℕ) (ω : Ωr) : eps t ω ^ 2 = 1 := sgn_sq _

lemma abs_eps (t : ℕ) (ω : Ωr) : |eps t ω| ≤ 1 := by
  unfold eps sgn; split_ifs <;> simp

lemma indep_eps : iIndepFun eps μr :=
  iIndepFun_infinitePi (P := fun _ : ℕ => bern) (X := fun _ => sgn) (fun _ => measurable_sgn)

lemma integral_eps (t : ℕ) : ∫ ω, eps t ω ∂μr = 0 := by
  have : ∫ ω, eps t ω ∂μr = ∫ b, sgn b ∂bern := by
    unfold eps μr
    rw [← integral_map (measurable_pi_apply t).aemeasurable
      measurable_sgn.aestronglyMeasurable, Measure.infinitePi_map_eval]
  rw [this, integral_sgn]

/-- natural filtration of the coin tosses. -/
noncomputable def Fr : Filtration ℕ (inferInstance : MeasurableSpace Ωr) :=
  Filtration.natural eps (fun t => (measurable_eps t).stronglyMeasurable)

/-- trivial market information. -/
def Gbot : Filtration ℕ (inferInstance : MeasurableSpace Ωr) where
  seq _ := ⊥
  mono' _ _ _ := le_rfl
  le' _ := bot_le

lemma eps_adapt {s t : ℕ} (hst : s ≤ t) : StronglyMeasurable[Fr t] (eps s) := by
  have : Measurable[Fr t] (eps s) := by
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun j (_ : j ≤ t) =>
      MeasurableSpace.comap (eps j) inferInstance) s hst
  exact this.stronglyMeasurable

/-- `e_0 = p0 ε_0`, `e_{t+1} = r e_t + c ε_{t+1}`. -/
noncomputable def eS (p0 r c : ℝ) : ℕ → Ωr → ℝ
  | 0, ω => p0 * eps 0 ω
  | t + 1, ω => r * eS p0 r c t ω + c * eps (t + 1) ω

lemma eS_bdd (p0 r c : ℝ) (t : ℕ) : ∃ B, ∀ ω, |eS p0 r c t ω| ≤ B := by
  induction t with
  | zero => exact ⟨|p0|, fun ω => by
      simp only [eS, abs_mul]; nlinarith [abs_eps 0 ω, abs_nonneg p0, abs_nonneg (eps 0 ω)]⟩
  | succ t ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨|r| * B + |c|, fun ω => ?_⟩
    simp only [eS]
    calc |r * eS p0 r c t ω + c * eps (t + 1) ω|
        ≤ |r * eS p0 r c t ω| + |c * eps (t + 1) ω| := abs_add_le _ _
      _ ≤ |r| * B + |c| := by
        rw [abs_mul, abs_mul]
        have := hB ω; have := abs_eps (t + 1) ω
        nlinarith [abs_nonneg r, abs_nonneg c, abs_nonneg (eS p0 r c t ω), abs_nonneg (eps (t + 1) ω)]

lemma eS_adapt (p0 r c : ℝ) (t : ℕ) : StronglyMeasurable[Fr t] (eS p0 r c t) := by
  induction t with
  | zero => exact (eps_adapt le_rfl).const_mul p0
  | succ t ih =>
    have h1 : StronglyMeasurable[Fr (t + 1)] (eS p0 r c t) := ih.mono (Fr.mono (Nat.le_succ t))
    exact (h1.const_mul r).add ((eps_adapt le_rfl).const_mul c)

lemma eS_meas (p0 r c : ℝ) (t : ℕ) : StronglyMeasurable (eS p0 r c t) :=
  (eS_adapt p0 r c t).mono (Fr.le t)

lemma memLp_of_bdd {f : Ωr → ℝ} (hf : StronglyMeasurable f) (B : ℝ) (hB : ∀ ω, |f ω| ≤ B) :
    MemLp f 2 μr :=
  MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using hB ω)

lemma memLp_eS (p0 r c : ℝ) (t : ℕ) : MemLp (eS p0 r c t) 2 μr := by
  obtain ⟨B, hB⟩ := eS_bdd p0 r c t
  exact memLp_of_bdd (eS_meas p0 r c t) B hB

lemma memLp_eps (t : ℕ) : MemLp (eps t) 2 μr :=
  memLp_of_bdd (measurable_eps t).stronglyMeasurable 1 (abs_eps t)

/-- `ε_{t+1}` has zero conditional mean given `F_t`. -/
lemma condExp_eps (t : ℕ) : μr[eps (t + 1) | Fr t] =ᵐ[μr] fun _ => (0 : ℝ) := by
  have := indep_eps.condExp_natural_ae_eq_of_lt
    (fun t => (measurable_eps t).stronglyMeasurable) (Nat.lt_succ_self t)
  have h2 := this
  rw [integral_eps] at h2
  exact h2

lemma cross_eS (p0 r c : ℝ) (t : ℕ) : ∫ ω, eS p0 r c t ω * eps (t + 1) ω ∂μr = 0 := by
  have hint : Integrable (fun ω => eS p0 r c t ω * eps (t + 1) ω) μr :=
    (memLp_eS p0 r c t).integrable_mul (memLp_eps (t + 1))
  have hε : Integrable (eps (t + 1)) μr := (memLp_eps (t + 1)).integrable (by norm_num)
  have hc := condExp_mul_of_stronglyMeasurable_left (eS_adapt p0 r c t) hint hε
  have hz : μr[fun ω => eS p0 r c t ω * eps (t + 1) ω | Fr t] =ᵐ[μr] fun _ => (0 : ℝ) := by
    filter_upwards [hc, condExp_eps t] with ω h1 h2
    have h1' : μr[fun ω => eS p0 r c t ω * eps (t + 1) ω | Fr t] ω =
        eS p0 r c t ω * μr[eps (t + 1) | Fr t] ω := h1
    rw [h1', h2]; simp
  have := integral_condExp (μ := μr) (Fr.le t) (f := fun ω => eS p0 r c t ω * eps (t + 1) ω)
  rw [integral_congr_ae hz] at this
  simpa using this.symm

lemma integral_eS (p0 r c : ℝ) (t : ℕ) : ∫ ω, eS p0 r c t ω ∂μr = 0 := by
  induction t with
  | zero => simp only [eS]; rw [integral_const_mul, integral_eps]; simp
  | succ t ih =>
    simp only [eS]
    rw [integral_add (Integrable.const_mul ((memLp_eS p0 r c t).integrable (by norm_num)) r)
      (Integrable.const_mul ((memLp_eps (t + 1)).integrable (by norm_num)) c),
      integral_const_mul,
      integral_const_mul, ih, integral_eps]; simp

lemma integral_eS_sq (p0 r c : ℝ) (hc : c ^ 2 = p0 ^ 2 * (1 - r ^ 2)) (t : ℕ) :
    ∫ ω, eS p0 r c t ω ^ 2 ∂μr = p0 ^ 2 := by
  induction t with
  | zero =>
    simp only [eS]
    have : (fun ω => (p0 * eps 0 ω) ^ 2) = fun _ => p0 ^ 2 := by ext ω; rw [mul_pow, eps_sq]; ring
    rw [this]; simp
  | succ t ih =>
    have h1 : MemLp (fun ω => r * eS p0 r c t ω) 2 μr := (memLp_eS p0 r c t).const_mul r
    have h2 : MemLp (fun ω => c * eps (t + 1) ω) 2 μr := (memLp_eps (t + 1)).const_mul c
    have hs := Fama.M5.BandAStoch.sq_add_int h1 h2
    have e0 : (fun ω => eS p0 r c (t + 1) ω ^ 2) =
        fun ω => (r * eS p0 r c t ω + c * eps (t + 1) ω) ^ 2 := by ext ω; simp only [eS]
    rw [e0, hs]
    have i1 : ∫ ω, (r * eS p0 r c t ω) ^ 2 ∂μr = r ^ 2 * p0 ^ 2 := by
      rw [← ih, ← integral_const_mul]; congr 1; ext ω; ring
    have i2 : ∫ ω, (r * eS p0 r c t ω) * (c * eps (t + 1) ω) ∂μr = 0 := by
      have : (fun ω => (r * eS p0 r c t ω) * (c * eps (t + 1) ω)) =
          fun ω => (r * c) * (eS p0 r c t ω * eps (t + 1) ω) := by ext ω; ring
      rw [this, integral_const_mul, cross_eS]; simp
    have i3 : ∫ ω, (c * eps (t + 1) ω) ^ 2 ∂μr = c ^ 2 := by
      have : (fun ω => (c * eps (t + 1) ω) ^ 2) = fun _ => c ^ 2 := by
        ext ω; rw [mul_pow, eps_sq]; ring
      rw [this]; simp
    rw [i1, i2, i3, hc]; ring

end instance_


/-- **Generic non-degenerate instance of the corrected model.**  Market information trivial,
`λ ≡ lam` constant, `x_t = β e_t`, `x̂ = 0`, `e_{t+1} = r e_t + c ε_{t+1}` with fair-coin `ε`,
`r = 1 - a h - h β lam`; the algebraic side conditions say `E e_t² ≡ p0²` (stationarity),
`E[x e] = β p0² = g·lam` (Bayes gain) and `c² = h(Σ + σ² lam²)` (conditional variance). -/
theorem instanceR {σ a h β lam g S0 c p0 r : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hg : 0 < g)
    (ha : 0 ≤ a) (hah : 2 * a * h < 1) (hS : 0 ≤ S0) (hr : r = 1 - a * h - h * β * lam)
    (hgl : g * lam = β * p0 ^ 2) (hc1 : c ^ 2 = h * (S0 + σ ^ 2 * lam ^ 2))
    (hc2 : c ^ 2 = p0 ^ 2 * (1 - r ^ 2)) :
    ModelR μr Fr Gbot (eS p0 r c) (fun _ _ => lam) (fun t ω => β * eS p0 r c t ω)
      (fun _ _ => 0) (fun t ω => c * eps t ω) σ a h S0 g ∧
    (∀ t, ∫ ω, eS p0 r c (t + 1) ω ^ 2 ∂μr = ∫ ω, eS p0 r c t ω ^ 2 ∂μr) ∧
    (∀ t, ∫ ω, eS p0 r c t ω ^ 2 ∂μr = p0 ^ 2) := by
  have hV := integral_eS_sq p0 r c hc2
  refine ⟨?_, fun t => by rw [hV, hV], hV⟩
  have hbot : ∀ f : Ωr → ℝ, ∀ t, μr[f | Gbot t] = fun _ => ∫ ω, f ω ∂μr :=
    fun f t => condExp_bot f
  exact
  { hh := hh, hσ := hσ, hg := hg, ha := ha, hah := hah, hS := hS
    hGF := fun t => bot_le
    e_adapt := eS_adapt p0 r c
    x_adapt := fun t => (eS_adapt p0 r c t).const_mul β
    lam_adapt := fun t => stronglyMeasurable_const
    xh_adapt := fun t => stronglyMeasurable_const
    xh_def := fun t => Eventually.of_forall fun ω => by
      show (0 : ℝ) = μr[fun ω => β * eS p0 r c t ω | Gbot t] ω
      rw [hbot, integral_const_mul, integral_eS]; simp
    dyn := fun t ω => by
      show eS p0 r c (t + 1) ω = _
      simp only [eS]; rw [hr]; ring
    mart := fun t => by
      have h1 := condExp_smul c (eps (t + 1)) (Fr t) (μ := μr)
      filter_upwards [h1, condExp_eps t] with ω h1 h2
      have : μr[fun ω => c * eps (t + 1) ω | Fr t] ω = c * μr[eps (t + 1) | Fr t] ω := h1
      show μr[fun ω => c * eps (t + 1) ω | Fr t] ω = 0
      rw [this, h2]; simp
    condvar := fun t => by
      have : (fun ω => (c * eps (t + 1) ω) ^ 2) = fun _ => c ^ 2 := by
        ext ω; rw [mul_pow, eps_sq]; ring
      show μr[fun ω => (c * eps (t + 1) ω) ^ 2 | Fr t] =ᵐ[μr] _
      rw [this, condExp_const (Fr.le t)]
      exact Eventually.of_forall fun ω => hc1
    bayes_mean := fun t => Eventually.of_forall fun ω => by
      show μr[eS p0 r c t | Gbot t] ω = 0
      rw [hbot, integral_eS]
    bayes_gain := fun t => Eventually.of_forall fun ω => by
      show μr[fun ω => (β * eS p0 r c t ω) * eS p0 r c t ω | Gbot t] ω = g * lam
      rw [hbot]
      have : (fun ω => (β * eS p0 r c t ω) * eS p0 r c t ω) = fun ω => β * eS p0 r c t ω ^ 2 := by
        ext ω; ring
      rw [this, integral_const_mul, hV, hgl]
    L2_e := memLp_eS p0 r c
    L2_lam := fun t => memLp_const lam
    L2_x := fun t => (memLp_eS p0 r c t).const_mul β
    L2_lx := fun t => by
      have := (memLp_eS p0 r c t).const_mul (lam * β)
      convert this using 1; ext ω; ring
    L2_lxh := fun t => by simp only [mul_zero]; exact MemLp.zero
    L2_ξ := fun t => (memLp_eps t).const_mul c }

/-- **(A) Non-vacuity of the original `Model`** (`g = σ²`): `σ = 1`, `a = 1/4`, `h = 1`,
`Σ = 1/8 > 0`, `λ ≡ 1/4 ≠ 0`, stationary with `E e_t² = 1/4`, `E[x e] = 1/4 = σ² E λ`. -/
theorem model_nondegenerate :
    ∃ (F G : Filtration ℕ (inferInstance : MeasurableSpace Ωr)) (e lam x xh ξ : ℕ → Ωr → ℝ),
      Fama.M5.BandAStoch.Model μr F G e lam x xh ξ (1 : ℝ) (1 / 4) 1 (1 / 8) ∧
      (0 : ℝ) < 1 / 8 ∧ (0 : ℝ) < 1 / 4 ∧ (∀ t ω, lam t ω = 1 / 4) ∧
      (∀ t, ∫ ω, e (t + 1) ω ^ 2 ∂μr = ∫ ω, e t ω ^ 2 ∂μr) ∧
      (∀ t, ∫ ω, e t ω ^ 2 ∂μr = 1 / 4) := by
  have hc : Real.sqrt (3 / 16) ^ 2 = 3 / 16 := Real.sq_sqrt (by norm_num)
  obtain ⟨M, hs, hV⟩ := instanceR (σ := 1) (a := 1 / 4) (h := 1) (β := 1) (lam := 1 / 4)
    (g := (1 : ℝ) ^ 2) (S0 := 1 / 8) (c := Real.sqrt (3 / 16)) (p0 := 1 / 2) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  refine ⟨_, _, _, _, _, _, _, M.toModel, by norm_num, by norm_num, fun _ _ => rfl, hs, ?_⟩
  intro t; rw [hV]; norm_num

/-- **(A+B) Non-vacuity with the exact Kalman parameters.**  `σ = β = h = 1`, `a = 1/4`,
`P = 1/4`: `λ_K = 3/20`, `g_K = 5/3 > σ² = 1` (so the literal `Model.bayes_gain` FAILS here,
`ρ_K = 3/5`), `Σ = 11/80 > 0`; stationary; `E[x e | G] = 1/4 = g_K λ_K`. -/
theorem modelR_kalman_nondegenerate :
    ∃ (F G : Filtration ℕ (inferInstance : MeasurableSpace Ωr)) (e lam x xh ξ : ℕ → Ωr → ℝ),
      ModelR μr F G e lam x xh ξ (1 : ℝ) (1 / 4) 1 (11 / 80) (kG 1 (1 / 4) 1 1 (1 / 4)) ∧
      (∀ t ω, lam t ω = kGain 1 (1 / 4) 1 1 (1 / 4)) ∧ kGain 1 (1 / 4) 1 1 (1 / 4) = 3 / 20 ∧
      kG 1 (1 / 4) 1 1 (1 / 4) = 5 / 3 ∧
      (∀ t, ∫ ω, e (t + 1) ω ^ 2 ∂μr = ∫ ω, e t ω ^ 2 ∂μr) ∧
      (∀ t, ∫ ω, e t ω ^ 2 ∂μr = 1 / 4) := by
  have hK : kGain 1 (1 / 4) 1 1 (1 / 4) = 3 / 20 := by norm_num [kGain]
  have hG : kG 1 (1 / 4) 1 1 (1 / 4) = 5 / 3 := by norm_num [kG]
  obtain ⟨M, hs, hV⟩ := instanceR (σ := 1) (a := 1 / 4) (h := 1) (β := 1)
    (lam := kGain 1 (1 / 4) 1 1 (1 / 4)) (g := kG 1 (1 / 4) 1 1 (1 / 4)) (S0 := 11 / 80)
    (c := 2 / 5) (p0 := 1 / 2) (r := 3 / 5)
    (by norm_num) (by norm_num) (by rw [hG]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hK]; norm_num) (by rw [hK, hG]; norm_num) (by rw [hK]; norm_num)
    (by norm_num)
  refine ⟨_, _, _, _, _, _, _, M, fun _ _ => rfl, hK, hG, hs, ?_⟩
  intro t; rw [hV]; norm_num

/-! ### The floor in the direction the paper uses -/

/-- **Floor theorem from the discrete model, with the remainder in the right direction.**
Exact two-sided statement for the model: `S0 - 2aV ≤ A` and `A ≤ S0 - 2aV + R` (`R = O(h)`, see
`ModelR.remainder_le`; for the original `Model` also `Model.remainder_le`).  The floor needs an
UPPER bound on `c = σ√A`, i.e. `A ≤ S0 - 2aV + R`; hence with
`c_h = (g/σ) √(S0 - 2aV + R)` we get `G ≤ c_h` and: `net ≥ F`, `0 < F < c_h` ⇒
`b̄ ≥ κ/(1 - F/c_h)`.  As `h → 0` (`R → 0`, `g → σ²`) `c_h → σ √(S0-2aV)`. -/
theorem ModelR.floor_forces_bbar (M : ModelR μ F G e lam x xh ξ σ a h S0 g) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) {K κ Fl : ℝ}
    (hl4 : Integrable (fun ω => lam t ω ^ 4) μ)
    (hd4 : Integrable (fun ω => (x t ω - xh t ω) ^ 4) μ)
    (hlK : ∫ ω, lam t ω ^ 4 ∂μ ≤ K) (hdK : ∫ ω, (x t ω - xh t ω) ^ 4 ∂μ ≤ K)
    (hVK : ∫ ω, e t ω ^ 2 ∂μ ≤ K)
    (hX : 0 < ∫ ω, |x t ω| ∂μ) (hκ : 0 < κ) (hF : 0 < Fl)
    (hFc : Fl < g / σ * Real.sqrt (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ +
      (|(1 - a * h) * g - σ ^ 2| * (1 + K) + h * (a ^ 2 * K + K))))
    (hnet : Fl ≤ (∫ ω, x t ω * e t ω ∂μ) - κ * ∫ ω, |x t ω| ∂μ) :
    κ / (1 - Fl / (g / σ * Real.sqrt (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ +
      (|(1 - a * h) * g - σ ^ 2| * (1 + K) + h * (a ^ 2 * K + K))))) ≤
      (∫ ω, x t ω * e t ω ∂μ) / ∫ ω, |x t ω| ∂μ := by
  have hrem := M.remainder_le t hstat hl4 hd4 hlK hdK hVK
  have hσ := M.hσ
  have h1 := M.gross_le t
  have hup : σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ ≤ S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ +
      (|(1 - a * h) * g - σ ^ 2| * (1 + K) + h * (a ^ 2 * K + K)) := by
    have := le_trans (le_abs_self _) hrem
    linarith
  have hL0 : 0 ≤ ∫ ω, lam t ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hsq : Real.sqrt (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) =
      σ * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hGc : (∫ ω, x t ω * e t ω ∂μ) ≤ g / σ * Real.sqrt (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ +
      (|(1 - a * h) * g - σ ^ 2| * (1 + K) + h * (a ^ 2 * K + K))) := by
    refine le_trans h1 ?_
    have e2 : g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ) =
        g / σ * Real.sqrt (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) := by
      rw [hsq]; field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hup) (div_pos M.hg hσ).le
  exact Fama.M5.BandA.floor_forces_bbar hX hκ hGc hF hFc hnet

end Fama.M5.BandAKalman

#print axioms Fama.M5.BandAKalman.ModelR.I2
#print axioms Fama.M5.BandAKalman.ModelR.I1
#print axioms Fama.M5.BandAKalman.ModelR.theoremA_stoch
#print axioms Fama.M5.BandAKalman.ModelR.remainder_le
#print axioms Fama.M5.BandAKalman.ModelR.floor_forces_bbar
#print axioms Fama.M5.BandAKalman.limit_identity_R
#print axioms Fama.M5.BandAKalman.limit_theoremA_R
#print axioms Fama.M5.BandAKalman.kalman_bayes_gain
#print axioms Fama.M5.BandAKalman.kG_ge
#print axioms Fama.M5.BandAKalman.kG_tendsto
#print axioms Fama.M5.BandAKalman.instanceR
#print axioms Fama.M5.BandAKalman.model_nondegenerate
#print axioms Fama.M5.BandAKalman.modelR_kalman_nondegenerate
