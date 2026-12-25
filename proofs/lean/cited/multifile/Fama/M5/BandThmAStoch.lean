import Fama.M5.BandThmA

/-!
# BAND_THEOREM, Theorem A — discrete-time stochastic discharge of (I1) and (I2)

Explicit model (time step `h > 0`, filtrations `G ≤ F`, `G` = market information,
`F` = insider information):

* `e_t` (price error, `F_t`-adapted), `x_t` (insider trade rate, `F_t`-adapted),
  `λ_t`, `x̂_t` (Bayes slope and market expectation of `x_t`, `G_t`-adapted);
* error dynamics `e_{t+1} = (1 - a h) e_t - h λ_t (x_t - x̂_t) + ξ_{t+1}`,
  `ξ` an `F`-martingale difference with conditional variance `h (Σ + σ² λ_t²)`
  (discrete analogue of `d⟨e⟩ = (Σ + σ_z² λ²) dt`);
* Bayes pricing: `E[e_t | G_t] = 0` and Bayes gain `E[x_t e_t | G_t] = σ² λ_t`;
* stationarity (stated hypothesis): `E e_{t+1}² = E e_t²`.

Proved (all exact, no limit taken):
* (I2)  `E[x_t e_t] = σ² E λ_t`;
* (I1)  `(1 - 2 a h) σ² E λ_t² = Σ - (2a - a² h) V + h Q`, `V = E e_t²`, `Q = E[λ²(x-x̂)²]`,
  i.e. `A = σ² E λ² = (Σ - 2 a V) + h (2 a A + a² V + Q)`: the continuous `A = Σ - 2aV`
  up to the explicit `O(h)` remainder `h(2aA + a²V + Q)`;
* Theorem A for the model: `net ≤ c (1 - κ/b̄)⁺` (i.e. `net ≤ c(1-κ/b̄)` if `b̄ > κ`, `net ≤ 0` if `b̄ ≤ κ`), `c = σ √A`, `A = σ² E λ²`.

What remains: the passage `h → 0` (remainder → 0, giving exactly `A = Σ - 2aV` and the
continuous-time Itô statement), and the Bayes-gain hypothesis itself (that the exact
filter realises `E[x e | G] = σ² λ`), which here is the *definition* of the Bayes slope.
-/

open MeasureTheory ProbabilityTheory

namespace Fama.M5.BandAStoch

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

/-- The stated stochastic model (discrete time, step `h`). -/
structure Model (μ : Measure Ω) (F G : Filtration ℕ m0)
    (e lam x xh ξ : ℕ → Ω → ℝ) (σ a h S0 : ℝ) : Prop where
  hh : 0 < h
  hσ : 0 < σ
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
  bayes_gain : ∀ t, μ[fun ω => x t ω * e t ω | G t] =ᵐ[μ] fun ω => σ ^ 2 * lam t ω
  L2_e : ∀ t, MemLp (e t) 2 μ
  L2_lam : ∀ t, MemLp (lam t) 2 μ
  L2_x : ∀ t, MemLp (x t) 2 μ
  L2_lx : ∀ t, MemLp (fun ω => lam t ω * x t ω) 2 μ
  L2_lxh : ∀ t, MemLp (fun ω => lam t ω * xh t ω) 2 μ
  L2_ξ : ∀ t, MemLp (ξ t) 2 μ

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {F G : Filtration ℕ m0}
  {e lam x xh ξ : ℕ → Ω → ℝ} {σ a h S0 : ℝ}

/-- `w_t = λ_t (x_t - x̂_t)`. -/
lemma Model.L2_w (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
    MemLp (fun ω => lam t ω * (x t ω - xh t ω)) 2 μ := by
  have := (M.L2_lx t).sub (M.L2_lxh t)
  convert this using 1
  ext ω; simp [mul_sub]

/-- `E[e_t w_t] = σ² E λ_t²` (Bayes: `E[eλx] = σ²Eλ²`, `E[eλx̂] = 0`). -/
theorem Model.cross_ew (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
    ∫ ω, e t ω * (lam t ω * (x t ω - xh t ω)) ∂μ = σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ := by
  have hGm : G t ≤ m0 := (G.le t)
  have hxe : Integrable (fun ω => x t ω * e t ω) μ := (M.L2_x t).integrable_mul (M.L2_e t)
  have hlxe : Integrable (fun ω => lam t ω * (x t ω * e t ω)) μ := by
    have := (M.L2_lx t).integrable_mul (M.L2_e t)
    convert this using 1; ext ω; simp [mul_assoc]
  have hlxhe : Integrable (fun ω => (lam t ω * xh t ω) * e t ω) μ :=
    (M.L2_lxh t).integrable_mul (M.L2_e t)
  have he1 : Integrable (e t) μ := (M.L2_e t).integrable (by norm_num)
  -- split
  have hsplit : (fun ω => e t ω * (lam t ω * (x t ω - xh t ω))) =
      fun ω => lam t ω * (x t ω * e t ω) - (lam t ω * xh t ω) * e t ω := by
    ext ω; ring
  rw [hsplit, integral_sub hlxe hlxhe]
  -- term 1
  have h1 : ∫ ω, lam t ω * (x t ω * e t ω) ∂μ = σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ := by
    have hc : μ[fun ω => lam t ω * (x t ω * e t ω) | G t] =ᵐ[μ]
        (lam t) * μ[fun ω => x t ω * e t ω | G t] :=
      condExp_mul_of_stronglyMeasurable_left (M.lam_adapt t) hlxe hxe
    rw [← integral_condExp hGm (f := fun ω => lam t ω * (x t ω * e t ω))]
    have hc' : μ[fun ω => lam t ω * (x t ω * e t ω) | G t] =ᵐ[μ]
        fun ω => lam t ω * (σ ^ 2 * lam t ω) := by
      filter_upwards [hc, M.bayes_gain t] with ω h1 h2
      simp only [Pi.mul_apply] at h1
      rw [h1, h2]
    rw [integral_congr_ae hc', ← integral_const_mul]
    congr 1; ext ω; ring
  -- term 2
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

/-- **(I2)** `G_t = E[x_t e_t] = σ² E λ_t` (tower property + Bayes gain). -/
theorem Model.I2 (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
    ∫ ω, x t ω * e t ω ∂μ = σ ^ 2 * ∫ ω, lam t ω ∂μ := by
  have hxe : Integrable (fun ω => x t ω * e t ω) μ := (M.L2_x t).integrable_mul (M.L2_e t)
  rw [← integral_condExp (G.le t) (f := fun ω => x t ω * e t ω),
    integral_congr_ae (M.bayes_gain t), integral_const_mul]

/-- Orthogonality of the martingale increment to the `F_t`-measurable drift part. -/
theorem Model.cross_fξ (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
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

lemma sq_add_int {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, (f ω + g ω) ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂μ + 2 * ∫ ω, f ω * g ω ∂μ + ∫ ω, g ω ^ 2 ∂μ := by
  have h1 : Integrable (fun ω => f ω ^ 2) μ := hf.integrable_sq
  have h2 : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
  have h3 : Integrable (fun ω => g ω ^ 2) μ := hg.integrable_sq
  have : (fun ω => (f ω + g ω) ^ 2) = fun ω => (f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2 := by
    ext ω; ring
  have h12 : Integrable (fun ω => f ω ^ 2 + 2 * (f ω * g ω)) μ := h1.add (h2.const_mul 2)
  rw [this, integral_add h12 h3, integral_add h1 (h2.const_mul 2), integral_const_mul]

/-- One-step second-moment identity. -/
theorem Model.step (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ) :
    ∫ ω, e (t + 1) ω ^ 2 ∂μ =
      (1 - a * h) ^ 2 * ∫ ω, e t ω ^ 2 ∂μ
        - 2 * (1 - a * h) * h * (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ)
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
  rw [hdyn, sq_add_int hfL2 (M.L2_ξ (t + 1))]
  have hx := M.cross_fξ t
  -- ∫ f ξ = 0
  have hx' : ∫ ω, (r * e t ω - h * (lam t ω * (x t ω - xh t ω))) * ξ (t + 1) ω ∂μ = 0 := hx
  rw [hx']
  -- ∫ f²
  have hff : ∫ ω, (r * e t ω - h * (lam t ω * (x t ω - xh t ω))) ^ 2 ∂μ =
      r ^ 2 * ∫ ω, e t ω ^ 2 ∂μ
        - 2 * r * h * (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ)
        + h ^ 2 * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ := by
    have hA : MemLp (fun ω => r * e t ω) 2 μ := he.const_mul r
    have hB : MemLp (fun ω => -(h * (lam t ω * (x t ω - xh t ω)))) 2 μ :=
      (hw.const_mul h).neg
    have hh := sq_add_int hA hB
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
  -- ∫ ξ²
  have hxi : ∫ ω, ξ (t + 1) ω ^ 2 ∂μ = h * (S0 + σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) := by
    have hl2 : Integrable (fun ω => lam t ω ^ 2) μ := (M.L2_lam t).integrable_sq
    rw [← integral_condExp (μ := μ) (F.le t) (f := fun ω => ξ (t + 1) ω ^ 2),
      integral_congr_ae (M.condvar t), integral_const_mul, integral_add (integrable_const _)
        (hl2.const_mul _), integral_const_mul]
    simp
  rw [hff, hxi]; ring

/-- **(I1)** exact discrete Itô/stationarity identity. -/
theorem Model.I1 (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) :
    (1 - 2 * a * h) * (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) =
      S0 - (2 * a - a ^ 2 * h) * ∫ ω, e t ω ^ 2 ∂μ
        + h * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ := by
  have hs := M.step t
  rw [hstat] at hs
  have hh := M.hh
  apply mul_left_cancel₀ hh.ne'
  linear_combination hs

/-- Same identity in the form `A = (Σ - 2aV) + h (2aA + a²V + Q)`. -/
theorem Model.I1_remainder (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) :
    σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ =
      (S0 - 2 * a * ∫ ω, e t ω ^ 2 ∂μ) +
        h * (2 * a * (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ) + a ^ 2 * ∫ ω, e t ω ^ 2 ∂μ
          + ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ) := by
  have := M.I1 t hstat
  linear_combination this

/-- **Theorem A for the stochastic model** (`A = σ² E λ²`, `c = σ √A`, `G = E[x e]`). -/
theorem Model.theoremA_stoch (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hstat : ∫ ω, e (t + 1) ω ^ 2 ∂μ = ∫ ω, e t ω ^ 2 ∂μ) {κ : ℝ}
    (hX : 0 < ∫ ω, |x t ω| ∂μ) (hκ : 0 < κ) :
    let A := σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ
    let Gt := ∫ ω, x t ω * e t ω ∂μ
    let c := σ * Real.sqrt A
    let X := ∫ ω, |x t ω| ∂μ
    (1 - 2 * a * h) * A = S0 - (2 * a - a ^ 2 * h) * ∫ ω, e t ω ^ 2 ∂μ
        + h * ∫ ω, (lam t ω * (x t ω - xh t ω)) ^ 2 ∂μ ∧
    Gt = σ ^ 2 * ∫ ω, lam t ω ∂μ ∧ Gt ≤ c ∧
    (κ < Gt / X → Gt - κ * X ≤ c * (1 - κ / (Gt / X))) ∧ (Gt / X ≤ κ → Gt - κ * X ≤ 0) := by
  intro A Gt c X
  have hI2 := M.I2 t
  have hGc : Gt ≤ c :=
    Fama.M5.BandA.gross_le_c μ (M.L2_lam t) M.hσ rfl hI2 rfl
  exact ⟨M.I1 t hstat, hI2, hGc, Fama.M5.BandA.theoremA hX hκ hGc⟩

/-- Equality case: `G = c` and `E λ ≥ 0` force the Bayes slope to be a.e. constant. -/
theorem Model.slope_const_of_eq (M : Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hm : 0 ≤ ∫ ω, lam t ω ∂μ)
    (hG : ∫ ω, x t ω * e t ω ∂μ = σ * Real.sqrt (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ)) :
    lam t =ᵐ[μ] fun _ => ∫ ω, lam t ω ∂μ :=
  Fama.M5.BandA.const_of_eq μ (M.L2_lam t) M.hσ rfl (M.I2 t) rfl hm hG

end Fama.M5.BandAStoch

#print axioms Fama.M5.BandAStoch.Model.I2
#print axioms Fama.M5.BandAStoch.Model.I1
#print axioms Fama.M5.BandAStoch.Model.I1_remainder
#print axioms Fama.M5.BandAStoch.Model.theoremA_stoch
#print axioms Fama.M5.BandAStoch.Model.slope_const_of_eq
