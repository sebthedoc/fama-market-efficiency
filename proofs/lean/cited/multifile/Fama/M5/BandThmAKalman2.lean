import Fama.M5.BandThmAKalman

/-!
# BAND_THEOREM, Theorem A — (1) a genuine Gaussian Kalman instance, (2) sharp equality case

## (1) Gaussian-linear Kalman instance of `ModelR` with NON-TRIVIAL market information

Probability space `ΩG = ℕ → ℝ` with the i.i.d. `N(0,1)` product measure `μG`; coordinates `Z i`.
Parameters (`σ = β = h = 1`, `a = 1/4`, stationary error variance `P = 1/4`):

* state error `e_0 = Z_0 / 2`,   `e_{t+1} = (3/5) e_t + ξ_{t+1}`,
  `ξ_{t+1} = c_η Z_{2t+3} - λ Z_{2t+2}`   (`c_η² = Σ = 11/80`, `λ = 3/20`);
  i.e. `ξ = η - λ ε`, `η = c_η Z_{odd}`, `ε_{t+1} = Z_{2t+2}`, all Gaussian;
* insider rate `x_t = e_t` (`β = 1`);
* market observation (order-flow increment) `ν_t = e_t + ε_{t+1}`  (`= h β e_t + σ ε_{t+1}`);
* market information `G_t = σ(ν_s : s < t)`  — NON-TRIVIAL (not `⊥`, not `F_t`);
* insider information `F_t = σ(Z_0, …, Z_{2t+1})`;
* `x̂_t = E[x_t | G_t] = 0`, `λ_t ≡ 3/20 = λ_K` the exact Kalman slope
  (`kGain 1 (1/4) 1 1 (1/4)`), `g = g_K = 5/3 = kG …`.

The essential Gaussian fact is proved (not assumed): `e_t` is INDEPENDENT of `G_t`
(`indep_e_G`; Kalman orthogonality `cov(e_t, ν_s) = 0`, `s < t`, turned into independence by the
Mathlib theorem `IsGaussianProcess.indepFun_of_covariance_eq_zero`).  Hence
`E[e_t | G_t] = 0` (`bayes_mean`), `x̂_t = 0`, and the Bayes gain
`E[x_t e_t | G_t] = E e_t² = 1/4 = g_K λ_K` (`bayes_gain`) are *derived* from the filter.

Not covered (stated exactly): the Kalman slope of the Gaussian model is DETERMINISTIC
(`P_t` is deterministic in a linear Gaussian model), so `λ_t` is constant in `ω`; the
nontriviality of `G` enters through `x̂`, `bayes_mean`, `bayes_gain` (which are conditional
expectations given the nontrivial `G_t`), not through a random `λ`.  Parameters are one numerical
stationary Kalman point (the structure is proved for it; the general-parameter version is the same
computation).  Time step `h = 1` (the `h → 0` limit is not in this file; see `limit_theoremA_R`).

## (2) Equality case without the redundant `hm`
`G = c ⇔ λ a.e. constant ∧ 0 ≤ Eλ` (`G_eq_c_iff`), with the minimal structure `Gain`
(no `a`, no `h`, no `2ah < 1`, no `0 ≤ a`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Fama.M5.BandAKalman2

open Fama.M5.BandAKalman

/-! ### (2) Equality case: sharp iff, minimal hypotheses -/

section Equality

variable {Ω : Type*} [m0 : MeasurableSpace Ω]

/-- Pure slope statement.  `g·Eλ = g·√(Eλ²)` iff `λ` is a.e. constant and `Eλ ≥ 0`.
(`0 ≤ Eλ` need not be assumed in the forward direction: `√ ≥ 0` forces it.) -/
theorem G_eq_c_iff (μ : Measure Ω) [IsProbabilityMeasure μ] {lam : Ω → ℝ}
    (h : MemLp lam 2 μ) {g : ℝ} (hg : 0 < g) :
    g * ∫ ω, lam ω ∂μ = g * Real.sqrt (∫ ω, lam ω ^ 2 ∂μ) ↔
      (lam =ᵐ[μ] fun _ => ∫ ω, lam ω ∂μ) ∧ 0 ≤ ∫ ω, lam ω ∂μ := by
  constructor
  · intro hG
    have h1 : ∫ ω, lam ω ∂μ = Real.sqrt (∫ ω, lam ω ^ 2 ∂μ) := mul_left_cancel₀ hg.ne' hG
    have hm : 0 ≤ ∫ ω, lam ω ∂μ := h1 ▸ Real.sqrt_nonneg _
    refine ⟨?_, hm⟩
    have hI : 0 ≤ ∫ ω, lam ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    have h2 : (∫ ω, lam ω ∂μ) ^ 2 = ∫ ω, lam ω ^ 2 ∂μ := by
      rw [h1, Real.sq_sqrt hI]
    have hv : Var[lam; μ] = 0 := by
      rw [variance_eq_sub h]; simp only [Pi.pow_apply]; linarith
    exact ae_eq_integral_of_variance_eq_zero h hv
  · rintro ⟨hae, hm⟩
    have h3 : ∫ ω, lam ω ^ 2 ∂μ = (∫ ω, lam ω ∂μ) ^ 2 := by
      have : (fun ω => lam ω ^ 2) =ᵐ[μ] fun _ => (∫ ω, lam ω ∂μ) ^ 2 := by
        filter_upwards [hae] with ω hω
        rw [hω]
      rw [integral_congr_ae this]; simp
    rw [h3, Real.sqrt_sq hm]

/-- Minimal hypotheses for the Bayes-gain identity (I2) and the equality case:
no `a`, `h`, `σ`, `S0`, no filtration `F`, no `2ah < 1`, no `0 ≤ a`. -/
structure Gain (μ : Measure Ω) (G : Filtration ℕ m0) (e lam x : ℕ → Ω → ℝ) (g : ℝ) : Prop where
  hg : 0 < g
  L2_e : ∀ t, MemLp (e t) 2 μ
  L2_x : ∀ t, MemLp (x t) 2 μ
  L2_lam : ∀ t, MemLp (lam t) 2 μ
  bayes_gain : ∀ t, μ[fun ω => x t ω * e t ω | G t] =ᵐ[μ] fun ω => g * lam t ω

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Filtration ℕ m0}
  {e lam x : ℕ → Ω → ℝ} {g : ℝ}

/-- Every `ModelR` is a `Gain` (forgetting the unneeded fields). -/
theorem _root_.Fama.M5.BandAKalman.ModelR.toGain {F : Filtration ℕ m0} {xh ξ : ℕ → Ω → ℝ} {σ a h S0 : ℝ}
    (M : ModelR μ F G e lam x xh ξ σ a h S0 g) : Gain μ G e lam x g :=
  ⟨M.hg, M.L2_e, M.L2_x, M.L2_lam, M.bayes_gain⟩

theorem Gain.I2 (M : Gain μ G e lam x g) (t : ℕ) :
    ∫ ω, x t ω * e t ω ∂μ = g * ∫ ω, lam t ω ∂μ := by
  rw [← integral_condExp (G.le t) (f := fun ω => x t ω * e t ω),
    integral_congr_ae (M.bayes_gain t), integral_const_mul]

/-- **True iff**: `G_t = c_g ⇔ λ_t a.e. constant ∧ E λ_t ≥ 0`. -/
theorem Gain.eq_iff (M : Gain μ G e lam x g) (t : ℕ) :
    ∫ ω, x t ω * e t ω ∂μ = g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ) ↔
      (lam t =ᵐ[μ] fun _ => ∫ ω, lam t ω ∂μ) ∧ 0 ≤ ∫ ω, lam t ω ∂μ := by
  rw [M.I2 t]; exact G_eq_c_iff μ (M.L2_lam t) M.hg

/-- Equality case without the (redundant) hypothesis `0 ≤ E λ`. -/
theorem Gain.slope_const_of_eq (M : Gain μ G e lam x g) (t : ℕ)
    (hG : ∫ ω, x t ω * e t ω ∂μ = g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ)) :
    lam t =ᵐ[μ] fun _ => ∫ ω, lam t ω ∂μ :=
  ((M.eq_iff t).1 hG).1

/-- In the equality case the slope mean is automatically `≥ 0`. -/
theorem Gain.nonneg_of_eq (M : Gain μ G e lam x g) (t : ℕ)
    (hG : ∫ ω, x t ω * e t ω ∂μ = g * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ)) :
    0 ≤ ∫ ω, lam t ω ∂μ :=
  ((M.eq_iff t).1 hG).2

/-- The original (`g = σ²`, `c = σ√A`, `A = σ² Eλ²`) form, also without `hm`. -/
theorem slope_const_of_eq_Model {F : Filtration ℕ m0} {xh ξ : ℕ → Ω → ℝ} {σ a h S0 : ℝ}
    (M : Fama.M5.BandAStoch.Model μ F G e lam x xh ξ σ a h S0) (t : ℕ)
    (hG : ∫ ω, x t ω * e t ω ∂μ = σ * Real.sqrt (σ ^ 2 * ∫ ω, lam t ω ^ 2 ∂μ)) :
    (lam t =ᵐ[μ] fun _ => ∫ ω, lam t ω ∂μ) ∧ 0 ≤ ∫ ω, lam t ω ∂μ := by
  have hG' : ∫ ω, x t ω * e t ω ∂μ = σ ^ 2 * Real.sqrt (∫ ω, lam t ω ^ 2 ∂μ) := by
    rw [hG, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq M.hσ.le, ← mul_assoc, ← sq]
  exact ((Fama.M5.BandAKalman.Model.toR M).toGain.eq_iff t).1 hG'

end Equality


/-! ### (1) The Gaussian Kalman instance -/

section Gaussian

/-- Sample space: i.i.d. standard Gaussian coordinates. -/
abbrev ΩG := ℕ → ℝ

/-- The i.i.d. `N(0,1)` product measure. -/
noncomputable def μG : Measure ΩG := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance : IsProbabilityMeasure μG := by unfold μG; infer_instance

/-- The `i`-th coordinate. -/
def Z (i : ℕ) (ω : ΩG) : ℝ := ω i

lemma measurable_Z (i : ℕ) : Measurable (Z i) := measurable_pi_apply i

lemma map_Z (i : ℕ) : μG.map (Z i) = gaussianReal 0 1 := by
  show μG.map (fun ω : ΩG => ω i) = _
  exact Measure.infinitePi_map_eval _ i

lemma indep_Z : iIndepFun Z μG :=
  iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => id)
    (fun _ => measurable_id)

lemma hasGaussianLaw_Z (i : ℕ) : HasGaussianLaw (Z i) μG :=
  ⟨(measurable_Z i).aemeasurable, by rw [map_Z]; infer_instance⟩

lemma memLp_Z (i : ℕ) : MemLp (Z i) 2 μG := (hasGaussianLaw_Z i).memLp_two

lemma integral_Z (i : ℕ) : ∫ ω, Z i ω ∂μG = 0 := by
  have := integral_map (μ := μG) (measurable_Z i).aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [map_Z, integral_id_gaussianReal] at this
  exact this.symm

lemma integral_Z_sq (i : ℕ) : ∫ ω, Z i ω ^ 2 ∂μG = 1 := by
  have h1 := variance_of_integral_eq_zero (measurable_Z i).aemeasurable (integral_Z i)
  have h2 : Var[Z i; μG] = 1 := by
    rw [← variance_id_map (measurable_Z i).aemeasurable, map_Z, variance_id_gaussianReal]
    simp
  rw [← h1]; exact h2

/-- Natural filtration of the coordinates. -/
noncomputable def natG : Filtration ℕ (inferInstance : MeasurableSpace ΩG) :=
  Filtration.natural Z (fun i => (measurable_Z i).stronglyMeasurable)

lemma Z_adapt {j k : ℕ} (hjk : j ≤ k) : StronglyMeasurable[natG k] (Z j) := by
  have : Measurable[natG k] (Z j) := by
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun i (_ : i ≤ k) =>
      MeasurableSpace.comap (Z i) inferInstance) j hjk
  exact this.stronglyMeasurable

/-- A function of coordinates with indices in `T`, all `> k`, is independent of `natG k`. -/
lemma condExp_fresh (k : ℕ) (T : Set ℕ) (hT : ∀ j ∈ T, k < j) {f : ΩG → ℝ}
    (hf : StronglyMeasurable[⨆ j ∈ T, MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)] f) :
    μG[f | natG k] =ᵐ[μG] fun _ => ∫ ω, f ω ∂μG := by
  have hle : (⨆ j ∈ T, MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)) ≤
      (inferInstance : MeasurableSpace ΩG) :=
    iSup₂_le fun j _ => (measurable_Z j).comap_le
  have hind : Indep (⨆ j ∈ T, MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ))
      (natG k) μG := by
    have := indep_iSup_of_disjoint (fun j => (measurable_Z j).comap_le) indep_Z
      (S := T) (T := {j | j ≤ k})
      (Set.disjoint_left.2 fun j hj hj' => absurd (hT j hj) (not_lt.2 hj'))
    exact this
  exact condExp_indep_eq hle (natG.le k) hf hind

lemma Z_meas_T {T : Set ℕ} {a : ℕ} (ha : a ∈ T) :
    StronglyMeasurable[⨆ j ∈ T, MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)]
      (Z a) := by
  have : Measurable[⨆ j ∈ T, MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)]
      (Z a) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ T) =>
      MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)) a ha)
  exact this.stronglyMeasurable

/-- Orthogonality of a fresh coordinate to any `natG k`-measurable `L²` variable. -/
lemma integral_mul_fresh {k j : ℕ} (hkj : k < j) {ζ : ΩG → ℝ}
    (hζ : StronglyMeasurable[natG k] ζ) (hζL : MemLp ζ 2 μG) :
    ∫ ω, ζ ω * Z j ω ∂μG = 0 := by
  have hZ1 : Integrable (Z j) μG := (memLp_Z j).integrable (by norm_num)
  have hint : Integrable (fun ω => ζ ω * Z j ω) μG := hζL.integrable_mul (memLp_Z j)
  have hc := condExp_mul_of_stronglyMeasurable_left hζ hint hZ1
  have hf : μG[Z j | natG k] =ᵐ[μG] fun _ => (0 : ℝ) := by
    have := condExp_fresh k {j} (fun i hi => by rw [Set.mem_singleton_iff.1 hi]; exact hkj)
      (Z_meas_T (T := {j}) (Set.mem_singleton j))
    simpa [integral_Z] using this
  have hz : μG[fun ω => ζ ω * Z j ω | natG k] =ᵐ[μG] fun _ => (0 : ℝ) := by
    filter_upwards [hc, hf] with ω h1 h2
    have h1' : μG[fun ω => ζ ω * Z j ω | natG k] ω = ζ ω * μG[Z j | natG k] ω := h1
    rw [h1', h2]; simp
  have := integral_condExp (μ := μG) (natG.le k) (f := fun ω => ζ ω * Z j ω)
  rw [integral_congr_ae hz] at this
  simpa using this.symm

lemma integral_ZZ (i j : ℕ) : ∫ ω, Z i ω * Z j ω ∂μG = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h | h | h
  · rw [if_neg h.ne]; exact integral_mul_fresh h (Z_adapt le_rfl) (memLp_Z i)
  · subst h; simp only [if_true]; rw [← integral_Z_sq i]; congr 1; ext ω; ring
  · rw [if_neg h.ne']
    have := integral_mul_fresh h (Z_adapt le_rfl) (memLp_Z j)
    rw [← this]; congr 1; ext ω; ring


/-! #### The state, the noise, the observation -/

/-- `c_η = √Σ`, `Σ = 11/80`. -/
noncomputable def cη : ℝ := Real.sqrt (11 / 80)

lemma cη_sq : cη ^ 2 = 11 / 80 := Real.sq_sqrt (by norm_num)

/-- `ξ_t = η_t - λ ε_t`, `η_t = c_η Z_{2t+1}`, `ε_t = Z_{2t}`, `λ = 3/20`. -/
noncomputable def xiG (t : ℕ) (ω : ΩG) : ℝ := cη * Z (2 * t + 1) ω - 3 / 20 * Z (2 * t) ω

/-- State error `e_0 = Z_0/2`, `e_{t+1} = (3/5) e_t + ξ_{t+1}`. -/
noncomputable def eG : ℕ → ΩG → ℝ
  | 0, ω => Z 0 ω / 2
  | t + 1, ω => 3 / 5 * eG t ω + xiG (t + 1) ω

/-- Market observation `ν_t = e_t + ε_{t+1}` (`= hβ e_t + σ ε_{t+1}`). -/
noncomputable def nuG (t : ℕ) (ω : ΩG) : ℝ := eG t ω + Z (2 * t + 2) ω

lemma eG_zero : eG 0 = fun ω => (1 / 2 : ℝ) * Z 0 ω := by
  funext ω; show Z 0 ω / 2 = _; ring

lemma eG_succ (t : ℕ) : eG (t + 1) = fun ω => 3 / 5 * eG t ω + xiG (t + 1) ω := by
  funext ω; rfl

lemma memLp_xi (t : ℕ) : MemLp (xiG t) 2 μG :=
  ((memLp_Z _).const_mul cη).sub ((memLp_Z _).const_mul _)

lemma memLp_eG (t : ℕ) : MemLp (eG t) 2 μG := by
  induction t with
  | zero => rw [eG_zero]; exact (memLp_Z 0).const_mul _
  | succ t ih => rw [eG_succ]; exact (ih.const_mul _).add (memLp_xi _)

lemma memLp_nuG (t : ℕ) : MemLp (nuG t) 2 μG := (memLp_eG t).add (memLp_Z _)

lemma xi_adapt (t : ℕ) : StronglyMeasurable[natG (2 * t + 1)] (xiG t) :=
  ((Z_adapt le_rfl).const_mul cη).sub ((Z_adapt (by omega)).const_mul _)

lemma eG_adapt (t : ℕ) : StronglyMeasurable[natG (2 * t + 1)] (eG t) := by
  induction t with
  | zero => rw [eG_zero]; exact (Z_adapt (by omega : 0 ≤ 2 * 0 + 1)).const_mul _
  | succ t ih =>
    rw [eG_succ]
    exact ((ih.mono (natG.mono (by omega))).const_mul _).add (xi_adapt (t + 1))

lemma nuG_adapt (t : ℕ) : StronglyMeasurable[natG (2 * t + 2)] (nuG t) :=
  ((eG_adapt t).mono (natG.mono (by omega))).add (Z_adapt (by omega))

lemma measurable_eG (t : ℕ) : Measurable (eG t) :=
  ((eG_adapt t).mono (natG.le _)).measurable

lemma measurable_nuG (t : ℕ) : Measurable (nuG t) :=
  ((nuG_adapt t).mono (natG.le _)).measurable

lemma integral_xi (t : ℕ) : ∫ ω, xiG t ω ∂μG = 0 := by
  unfold xiG
  rw [integral_sub (((memLp_Z _).integrable (by norm_num)).const_mul _)
    (((memLp_Z _).integrable (by norm_num)).const_mul _), integral_const_mul,
    integral_const_mul, integral_Z, integral_Z]; simp

lemma integral_eG (t : ℕ) : ∫ ω, eG t ω ∂μG = 0 := by
  induction t with
  | zero =>
    show ∫ ω, Z 0 ω / 2 ∂μG = 0
    rw [integral_div, integral_Z]; simp
  | succ t ih =>
    rw [eG_succ, integral_add (((memLp_eG t).integrable (by norm_num)).const_mul _)
      ((memLp_xi _).integrable (by norm_num)), integral_const_mul, ih, integral_xi]; simp

/-- fresh orthogonality for `ξ_{t+1}`. -/
lemma integral_mul_xi {t k : ℕ} (hk : k ≤ 2 * t + 1) {ζ : ΩG → ℝ}
    (hζ : StronglyMeasurable[natG k] ζ) (hζL : MemLp ζ 2 μG) :
    ∫ ω, ζ ω * xiG (t + 1) ω ∂μG = 0 := by
  have h1 := integral_mul_fresh (k := k) (j := 2 * (t + 1) + 1) (by omega) hζ hζL
  have h2 := integral_mul_fresh (k := k) (j := 2 * (t + 1)) (by omega) hζ hζL
  have i1 : Integrable (fun ω => ζ ω * Z (2 * (t + 1) + 1) ω) μG := hζL.integrable_mul (memLp_Z _)
  have i2 : Integrable (fun ω => ζ ω * Z (2 * (t + 1)) ω) μG := hζL.integrable_mul (memLp_Z _)
  have : (fun ω => ζ ω * xiG (t + 1) ω) =
      fun ω => cη * (ζ ω * Z (2 * (t + 1) + 1) ω) - 3 / 20 * (ζ ω * Z (2 * (t + 1)) ω) := by
    ext ω; simp only [xiG]; ring
  rw [this, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
    integral_const_mul, h1, h2]; simp

/-- bilinear form -/
noncomputable def bil (f g : ΩG → ℝ) : ℝ := ∫ ω, f ω * g ω ∂μG

lemma bil_comm (f g : ΩG → ℝ) : bil f g = bil g f := by
  unfold bil; congr 1; ext ω; ring

/-- the 3-dimensional bilinear expansion (coefficients may be zero). -/
lemma bil3 {A B C : ΩG → ℝ} (hA : MemLp A 2 μG) (hB : MemLp B 2 μG) (hC : MemLp C 2 μG)
    (p q r p' q' r' : ℝ) :
    bil (fun ω => p * A ω + q * B ω + r * C ω) (fun ω => p' * A ω + q' * B ω + r' * C ω) =
      p * p' * bil A A + p * q' * bil A B + p * r' * bil A C +
      q * p' * bil B A + q * q' * bil B B + q * r' * bil B C +
      r * p' * bil C A + r * q' * bil C B + r * r' * bil C C := by
  have iAA : Integrable (fun ω => A ω * A ω) μG := hA.integrable_mul hA
  have iAB : Integrable (fun ω => A ω * B ω) μG := hA.integrable_mul hB
  have iAC : Integrable (fun ω => A ω * C ω) μG := hA.integrable_mul hC
  have iBA : Integrable (fun ω => B ω * A ω) μG := hB.integrable_mul hA
  have iBB : Integrable (fun ω => B ω * B ω) μG := hB.integrable_mul hB
  have iBC : Integrable (fun ω => B ω * C ω) μG := hB.integrable_mul hC
  have iCA : Integrable (fun ω => C ω * A ω) μG := hC.integrable_mul hA
  have iCB : Integrable (fun ω => C ω * B ω) μG := hC.integrable_mul hB
  have iCC : Integrable (fun ω => C ω * C ω) μG := hC.integrable_mul hC
  have iT1 : Integrable (fun ω => (p * p') * (A ω * A ω)) μG := iAA.const_mul _
  have iT2 : Integrable (fun ω => (p * q') * (A ω * B ω)) μG := iAB.const_mul _
  have iT3 : Integrable (fun ω => (p * r') * (A ω * C ω)) μG := iAC.const_mul _
  have iT4 : Integrable (fun ω => (q * p') * (B ω * A ω)) μG := iBA.const_mul _
  have iT5 : Integrable (fun ω => (q * q') * (B ω * B ω)) μG := iBB.const_mul _
  have iT6 : Integrable (fun ω => (q * r') * (B ω * C ω)) μG := iBC.const_mul _
  have iT7 : Integrable (fun ω => (r * p') * (C ω * A ω)) μG := iCA.const_mul _
  have iT8 : Integrable (fun ω => (r * q') * (C ω * B ω)) μG := iCB.const_mul _
  have iT9 : Integrable (fun ω => (r * r') * (C ω * C ω)) μG := iCC.const_mul _
  have iS2 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω)) μG := iT1.add iT2
  have iS3 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω)) μG := iS2.add iT3
  have iS4 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω)) μG := iS3.add iT4
  have iS5 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω)) μG := iS4.add iT5
  have iS6 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω) + (q * r') * (B ω * C ω)) μG := iS5.add iT6
  have iS7 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω) + (q * r') * (B ω * C ω) + (r * p') * (C ω * A ω)) μG := iS6.add iT7
  have iS8 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω) + (q * r') * (B ω * C ω) + (r * p') * (C ω * A ω) + (r * q') * (C ω * B ω)) μG := iS7.add iT8
  have iS9 : Integrable (fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω) + (q * r') * (B ω * C ω) + (r * p') * (C ω * A ω) + (r * q') * (C ω * B ω) + (r * r') * (C ω * C ω)) μG := iS8.add iT9
  unfold bil
  have hrw : (fun ω => (p * A ω + q * B ω + r * C ω) * (p' * A ω + q' * B ω + r' * C ω)) =
      fun ω => (p * p') * (A ω * A ω) + (p * q') * (A ω * B ω) + (p * r') * (A ω * C ω) + (q * p') * (B ω * A ω) + (q * q') * (B ω * B ω) + (q * r') * (B ω * C ω) + (r * p') * (C ω * A ω) + (r * q') * (C ω * B ω) + (r * r') * (C ω * C ω) := by
    ext ω; ring
  rw [hrw]
  rw [integral_add iS8 iT9, integral_add iS7 iT8, integral_add iS6 iT7, integral_add iS5 iT6, integral_add iS4 iT5, integral_add iS3 iT4, integral_add iS2 iT3, integral_add iT1 iT2]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]

/-- `E e_t² = 1/4`. -/
lemma integral_eG_sq (t : ℕ) : ∫ ω, eG t ω * eG t ω ∂μG = 1 / 4 := by
  induction t with
  | zero =>
    have : (fun ω => eG 0 ω * eG 0 ω) = fun ω => (1 / 4 : ℝ) * (Z 0 ω * Z 0 ω) := by
      ext ω; show Z 0 ω / 2 * (Z 0 ω / 2) = _; ring
    rw [this, integral_const_mul, integral_ZZ]; simp
  | succ t ih =>
    -- e_{t+1} = (3/5) e_t + c_η Z_b - λ Z_a
    have hE : (fun ω => eG (t + 1) ω * eG (t + 1) ω) =
        fun ω => (fun ω => (3 / 5 : ℝ) * eG t ω + (-(3 / 20 : ℝ)) * Z (2 * (t + 1)) ω +
          cη * Z (2 * (t + 1) + 1) ω) ω *
        (fun ω => (3 / 5 : ℝ) * eG t ω + (-(3 / 20 : ℝ)) * Z (2 * (t + 1)) ω +
          cη * Z (2 * (t + 1) + 1) ω) ω := by
      ext ω; simp only [eG_succ, xiG]; ring
    have := bil3 (memLp_eG t) (memLp_Z (2 * (t + 1))) (memLp_Z (2 * (t + 1) + 1))
      (3 / 5) (-(3 / 20)) cη (3 / 5) (-(3 / 20)) cη
    unfold bil at this
    rw [hE, this]
    have hAB : ∫ ω, eG t ω * Z (2 * (t + 1)) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eG_adapt t) (memLp_eG t)
    have hAC : ∫ ω, eG t ω * Z (2 * (t + 1) + 1) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eG_adapt t) (memLp_eG t)
    have hBA : ∫ ω, Z (2 * (t + 1)) ω * eG t ω ∂μG = 0 := by
      rw [← hAB]; congr 1; ext ω; ring
    have hCA : ∫ ω, Z (2 * (t + 1) + 1) ω * eG t ω ∂μG = 0 := by
      rw [← hAC]; congr 1; ext ω; ring
    rw [ih, hAB, hAC, hBA, hCA, integral_ZZ, integral_ZZ, integral_ZZ, integral_ZZ]
    have hcη := cη_sq
    simp
    nlinarith [hcη]


/-- Kalman orthogonality (the filter's defining property): `E[e_t ν_s] = 0` for `s < t`. -/
lemma integral_e_nu (s n : ℕ) : ∫ ω, eG (s + 1 + n) ω * nuG s ω ∂μG = 0 := by
  induction n with
  | zero =>
    have hb := bil3 (memLp_eG s) (memLp_Z (2 * (s + 1))) (memLp_Z (2 * (s + 1) + 1))
      (3 / 5) (-(3 / 20)) cη 1 1 0
    have hE : (fun ω => eG (s + 1 + 0) ω * nuG s ω) =
        fun ω => (fun ω => (3 / 5 : ℝ) * eG s ω + (-(3 / 20 : ℝ)) * Z (2 * (s + 1)) ω +
          cη * Z (2 * (s + 1) + 1) ω) ω *
        (fun ω => (1 : ℝ) * eG s ω + 1 * Z (2 * (s + 1)) ω + 0 * Z (2 * (s + 1) + 1) ω) ω := by
      ext ω; simp only [eG_succ, xiG, nuG, Nat.add_zero]; ring
    unfold bil at hb
    rw [hE, hb]
    have hAB : ∫ ω, eG s ω * Z (2 * (s + 1)) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eG_adapt s) (memLp_eG s)
    have hAC : ∫ ω, eG s ω * Z (2 * (s + 1) + 1) ω ∂μG = 0 :=
      integral_mul_fresh (by omega) (eG_adapt s) (memLp_eG s)
    have hBA : ∫ ω, Z (2 * (s + 1)) ω * eG s ω ∂μG = 0 := by
      rw [← hAB]; congr 1; ext ω; ring
    have hCA : ∫ ω, Z (2 * (s + 1) + 1) ω * eG s ω ∂μG = 0 := by
      rw [← hAC]; congr 1; ext ω; ring
    rw [integral_eG_sq, hAB, hAC, hBA, hCA]
    simp only [integral_ZZ]
    norm_num
  | succ n ih =>
    have hE : (fun ω => eG (s + 1 + (n + 1)) ω * nuG s ω) =
        fun ω => (3 / 5 : ℝ) * (eG (s + 1 + n) ω * nuG s ω) +
          nuG s ω * xiG (s + 1 + n + 1) ω := by
      ext ω; rw [show s + 1 + (n + 1) = s + 1 + n + 1 from rfl]; simp only [eG_succ]; ring
    have i1 : Integrable (fun ω => eG (s + 1 + n) ω * nuG s ω) μG :=
      (memLp_eG _).integrable_mul (memLp_nuG s)
    have i2 : Integrable (fun ω => nuG s ω * xiG (s + 1 + n + 1) ω) μG :=
      (memLp_nuG s).integrable_mul (memLp_xi _)
    rw [hE, integral_add (i1.const_mul _) i2, integral_const_mul, ih,
      integral_mul_xi (t := s + 1 + n) (k := 2 * s + 2) (by omega) (nuG_adapt s) (memLp_nuG s)]
    simp

lemma integral_e_nu' {s t : ℕ} (h : s < t) : ∫ ω, eG t ω * nuG s ω ∂μG = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
  have := integral_e_nu s n
  rwa [show s + n + 1 = s + 1 + n by omega]

/-! #### Gaussianity and independence -/

/-- Finite linear combinations of the coordinates. -/
def Lin (f : ΩG → ℝ) : Prop := ∃ c : ℕ →₀ ℝ, ∀ ω, f ω = c.sum (fun i a => a * ω i)

lemma Lin.coord (i : ℕ) : Lin (Z i) :=
  ⟨Finsupp.single i 1, fun ω => by simp [Z]⟩

lemma Lin.add {f g : ΩG → ℝ} (hf : Lin f) (hg : Lin g) : Lin (fun ω => f ω + g ω) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨c + d, fun ω => ?_⟩
  show f ω + g ω = _
  rw [hc, hd, Finsupp.sum_add_index' (by simp) (by intros; ring)]

lemma Lin.const_mul {f : ΩG → ℝ} (r : ℝ) (hf : Lin f) : Lin (fun ω => r * f ω) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨r • c, fun ω => ?_⟩
  show r * f ω = _
  rw [hc, Finsupp.sum_smul_index' (by simp), Finsupp.mul_sum]
  congr 1; ext i a; simp [mul_assoc]

lemma Lin.sub {f g : ΩG → ℝ} (hf : Lin f) (hg : Lin g) : Lin (fun ω => f ω - g ω) := by
  have := hf.add (hg.const_mul (-1))
  convert this using 2 with ω; ring

lemma lin_xi (t : ℕ) : Lin (xiG t) :=
  ((Lin.coord _).const_mul cη).sub ((Lin.coord _).const_mul _)

lemma lin_eG (t : ℕ) : Lin (eG t) := by
  induction t with
  | zero => rw [eG_zero]; exact (Lin.coord 0).const_mul _
  | succ t ih => rw [eG_succ]; exact (ih.const_mul _).add (lin_xi _)

lemma lin_nuG (t : ℕ) : Lin (nuG t) := (lin_eG t).add (Lin.coord _)

lemma Lin.repr {f : ΩG → ℝ} (hf : Lin f) :
    ∃ (I : Finset ℕ) (L : (I → ℝ) →L[ℝ] ℝ), ∀ ω, f ω = L (I.restrict (fun i => Z i ω)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨c.support, ∑ i : c.support,
    (c i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : c.support => ℝ) i, fun ω => ?_⟩
  rw [hc, Finsupp.sum]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict, smul_eq_mul]
  exact (Finset.sum_coe_sort c.support (fun i => c i * Z i ω)).symm

lemma isGaussianProcess_Z : IsGaussianProcess Z μG where
  hasGaussianLaw I := by
    have h := iIndepFun.hasGaussianLaw (X := fun (i : I) => Z i)
      (fun i => hasGaussianLaw_Z i) (indep_Z.precomp Subtype.val_injective)
    exact h

/-- the joint process `(e_t)_t, (ν_s)_s` is Gaussian. -/
noncomputable def Qp : ℕ ⊕ ℕ → ΩG → ℝ := Sum.elim eG nuG

lemma isGaussianProcess_Qp : IsGaussianProcess Qp μG :=
  isGaussianProcess_Z.of_isGaussianProcess fun s => by
    rcases s with t | t
    · exact (lin_eG t).repr
    · exact (lin_nuG t).repr

lemma integral_nuG (t : ℕ) : ∫ ω, nuG t ω ∂μG = 0 := by
  unfold nuG
  rw [integral_add ((memLp_eG t).integrable (by norm_num)) ((memLp_Z _).integrable (by norm_num)),
    integral_eG, integral_Z]; simp

/-- **Kalman orthogonality ⇒ independence (Gaussian).**  `e_t` is independent of the vector
`(ν_s)_{s<t}` of past observations. -/
lemma indepFun_e_nu (t : ℕ) :
    IndepFun (fun ω (_ : Unit) => eG t ω) (fun ω (s : Fin t) => nuG s ω) μG := by
  let f : Unit ⊕ Fin t → ℕ ⊕ ℕ := Sum.map (fun _ => t) (fun s => s.val)
  have hQ : IsGaussianProcess (Sum.elim (fun _ : Unit => eG t) (fun s : Fin t => nuG s)) μG := by
    have : Sum.elim (fun _ : Unit => eG t) (fun s : Fin t => nuG s) = Qp ∘ f := by
      funext p; rcases p with u | u <;> rfl
    rw [this]; exact isGaussianProcess_Qp.comp_right f
  refine hQ.indepFun_of_covariance_eq_zero (fun _ => (measurable_eG t).aemeasurable)
    (fun s => (measurable_nuG s).aemeasurable) fun _ s => ?_
  rw [covariance_eq_sub (memLp_eG t) (memLp_nuG s)]
  simp only [Pi.mul_apply]
  rw [integral_eG, zero_mul, sub_zero]
  exact integral_e_nu' s.2

/-- market information `G_t = σ(ν_s : s < t)` -/
noncomputable def GG : Filtration ℕ (inferInstance : MeasurableSpace ΩG) where
  seq t := ⨆ (s : ℕ) (_ : s < t), MeasurableSpace.comap (nuG s) inferInstance
  mono' := fun a b hab => iSup₂_le fun s hs =>
    le_iSup₂ (f := fun s (_ : s < b) => MeasurableSpace.comap (nuG s) inferInstance) s
      (lt_of_lt_of_le hs hab)
  le' := fun t => iSup₂_le fun s _ => (measurable_nuG s).comap_le

/-- insider information `F_t = σ(Z_0,…,Z_{2t+1})` -/
noncomputable def FG : Filtration ℕ (inferInstance : MeasurableSpace ΩG) where
  seq t := natG (2 * t + 1)
  mono' := fun a b hab => natG.mono (by omega)
  le' := fun t => natG.le _

lemma GG_le_FG (t : ℕ) : GG t ≤ FG t :=
  iSup₂_le fun s hs =>
    (((nuG_adapt s).mono (natG.mono (by omega : 2 * s + 2 ≤ 2 * t + 1))).measurable).comap_le

/-- **`e_t ⟂ G_t`.** -/
lemma indep_e_G (t : ℕ) :
    Indep (MeasurableSpace.comap (eG t) inferInstance) (GG t) μG := by
  have h := indepFun_e_nu t
  have h1 : MeasurableSpace.comap (eG t) (inferInstance : MeasurableSpace ℝ) ≤
      MeasurableSpace.comap (fun ω (_ : Unit) => eG t ω) inferInstance := by
    have : eG t = (fun v : Unit → ℝ => v ()) ∘ (fun ω (_ : Unit) => eG t ω) := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply ()).comap_le
  have h2 : GG t ≤ MeasurableSpace.comap (fun ω (s : Fin t) => nuG s ω) inferInstance :=
    iSup₂_le fun s hs => by
      have : nuG s = (fun v : Fin t → ℝ => v ⟨s, hs⟩) ∘ (fun ω (s : Fin t) => nuG s ω) := rfl
      show MeasurableSpace.comap (nuG s) _ ≤ _
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h h1) h2

lemma condExp_e (t : ℕ) : μG[eG t | GG t] =ᵐ[μG] fun _ => (0 : ℝ) := by
  have := condExp_indep_eq (measurable_eG t).comap_le (GG.le t)
    (comap_measurable (eG t)).stronglyMeasurable (indep_e_G t)
  rwa [integral_eG] at this

lemma condExp_e2 (t : ℕ) : μG[fun ω => eG t ω * eG t ω | GG t] =ᵐ[μG] fun _ => (1 / 4 : ℝ) := by
  have := condExp_indep_eq (measurable_eG t).comap_le (GG.le t)
    ((comap_measurable (eG t)).mul (comap_measurable (eG t))).stronglyMeasurable (indep_e_G t)
  exact this.trans (Eventually.of_forall fun _ => integral_eG_sq t)


lemma integral_eG_pow (t : ℕ) : ∫ ω, eG t ω ^ 2 ∂μG = 1 / 4 := by
  have : (fun ω => eG t ω ^ 2) = fun ω => eG t ω * eG t ω := by ext ω; ring
  rw [this]; exact integral_eG_sq t

lemma integral_xi_sq (t : ℕ) : ∫ ω, xiG t ω ^ 2 ∂μG = 11 / 80 + 9 / 400 := by
  have hb := bil3 (memLp_Z (2 * t)) (memLp_Z (2 * t + 1)) (memLp_Z (2 * t + 1))
    (-(3 / 20)) cη 0 (-(3 / 20)) cη 0
  have hE : (fun ω => xiG t ω ^ 2) =
      fun ω => (fun ω => (-(3 / 20) : ℝ) * Z (2 * t) ω + cη * Z (2 * t + 1) ω +
        0 * Z (2 * t + 1) ω) ω *
      (fun ω => (-(3 / 20) : ℝ) * Z (2 * t) ω + cη * Z (2 * t + 1) ω +
        0 * Z (2 * t + 1) ω) ω := by
    ext ω; simp only [xiG]; ring
  unfold bil at hb
  rw [hE, hb]
  simp only [integral_ZZ]
  have h1 : (2 * t = 2 * t + 1) = False := by simp
  have h2 : (2 * t + 1 = 2 * t) = False := by simp
  simp only [h1, h2]
  have := cη_sq
  norm_num
  nlinarith [this]

/-- `E ν_t = 0`, `E ν_t² = 5/4`. -/
lemma integral_nuG_sq (t : ℕ) : ∫ ω, nuG t ω ^ 2 ∂μG = 5 / 4 := by
  have hb := bil3 (memLp_eG t) (memLp_Z (2 * t + 2)) (memLp_Z (2 * t + 2)) 1 1 0 1 1 0
  have hE : (fun ω => nuG t ω ^ 2) =
      fun ω => (fun ω => (1 : ℝ) * eG t ω + 1 * Z (2 * t + 2) ω + 0 * Z (2 * t + 2) ω) ω *
      (fun ω => (1 : ℝ) * eG t ω + 1 * Z (2 * t + 2) ω + 0 * Z (2 * t + 2) ω) ω := by
    ext ω; simp only [nuG]; ring
  unfold bil at hb
  rw [hE, hb]
  have hAB : ∫ ω, eG t ω * Z (2 * t + 2) ω ∂μG = 0 :=
    integral_mul_fresh (by omega) (eG_adapt t) (memLp_eG t)
  have hBA : ∫ ω, Z (2 * t + 2) ω * eG t ω ∂μG = 0 := by
    rw [← hAB]; congr 1; ext ω; ring
  rw [integral_eG_sq, hAB, hBA]
  simp only [integral_ZZ]
  norm_num

lemma nuG_adaptG (t : ℕ) : StronglyMeasurable[GG (t + 1)] (nuG t) := by
  have : Measurable[GG (t + 1)] (nuG t) :=
    Measurable.of_comap_le (le_iSup₂ (f := fun s (_ : s < t + 1) =>
      MeasurableSpace.comap (nuG s) (inferInstance : MeasurableSpace ℝ)) t (Nat.lt_succ_self t))
  exact this.stronglyMeasurable

/-- Strong measurability of `ξ_{t+1}` w.r.t. the fresh coordinates. -/
lemma xi_meas_fresh (t : ℕ) :
    StronglyMeasurable[⨆ j ∈ ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ),
      MeasurableSpace.comap (Z j) (inferInstance : MeasurableSpace ℝ)] (xiG (t + 1)) :=
  ((Z_meas_T (T := ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ)) (by simp)).const_mul cη).sub
    ((Z_meas_T (T := ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ)) (by simp)).const_mul _)

lemma fresh_T (t : ℕ) : ∀ j ∈ ({2 * (t + 1) + 1, 2 * (t + 1)} : Set ℕ), 2 * t + 1 < j := by
  intro j hj
  rcases hj with rfl | rfl
  · omega
  · omega

/-- **The genuine Gaussian Kalman instance of `ModelR`.** -/
theorem kalman_gaussian_modelR :
    ModelR μG FG GG eG (fun _ _ => (3 / 20 : ℝ)) eG (fun _ _ => (0 : ℝ)) xiG
      1 (1 / 4) 1 (11 / 80) (5 / 3) where
  hh := one_pos
  hσ := one_pos
  hg := by norm_num
  ha := by norm_num
  hah := by norm_num
  hS := by norm_num
  hGF := GG_le_FG
  e_adapt := fun t => eG_adapt t
  x_adapt := fun t => eG_adapt t
  lam_adapt := fun _ => stronglyMeasurable_const
  xh_adapt := fun _ => stronglyMeasurable_const
  xh_def := fun t => (condExp_e t).symm
  dyn := fun t ω => by
    have := congrFun (eG_succ t) ω
    show eG (t + 1) ω = (1 - 1 / 4 * 1) * eG t ω - 1 * (3 / 20 * (eG t ω - 0)) + xiG (t + 1) ω
    rw [this]; ring
  mart := fun t => by
    have h := condExp_fresh (2 * t + 1) _ (fresh_T t) (xi_meas_fresh t)
    exact h.trans (Eventually.of_forall fun _ => by simp [integral_xi])
  condvar := fun t => by
    have h := condExp_fresh (2 * t + 1) _ (fresh_T t) ((xi_meas_fresh t).pow 2)
    refine h.trans (Eventually.of_forall fun _ => ?_)
    show ∫ ω, xiG (t + 1) ω ^ 2 ∂μG = 1 * (11 / 80 + 1 ^ 2 * (3 / 20) ^ 2)
    rw [integral_xi_sq]; norm_num
  bayes_mean := fun t => condExp_e t
  bayes_gain := fun t => (condExp_e2 t).trans (Eventually.of_forall fun _ => by norm_num)
  L2_e := memLp_eG
  L2_lam := fun _ => memLp_const _
  L2_x := memLp_eG
  L2_lx := fun t => (memLp_eG t).const_mul (3 / 20)
  L2_lxh := fun _ => by
    show MemLp (fun ω : ΩG => (3 / 20 : ℝ) * 0) 2 μG
    simp only [mul_zero]; exact MemLp.zero
  L2_ξ := memLp_xi

lemma hX_pos (t : ℕ) : 0 < ∫ ω, |eG t ω| ∂μG := by
  by_contra hn
  have h0 : ∫ ω, |eG t ω| ∂μG = 0 :=
    le_antisymm (not_lt.1 hn) (integral_nonneg fun _ => abs_nonneg _)
  have hint : Integrable (fun ω => |eG t ω|) μG := ((memLp_eG t).integrable (by norm_num)).abs
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hint).1 h0
  have h2 : ∫ ω, eG t ω * eG t ω ∂μG = 0 := by
    have : (fun ω => eG t ω * eG t ω) =ᵐ[μG] fun _ => (0 : ℝ) := by
      filter_upwards [hz] with ω hω
      have : eG t ω = 0 := abs_eq_zero.1 hω
      simp [this]
    rw [integral_congr_ae this]; simp
  rw [integral_eG_sq] at h2; norm_num at h2

/-- **Main theorem.**  A genuine Gaussian-linear Kalman instance of `ModelR`:
non-trivial market information `G_t = σ(ν_s : s < t)`, Kalman slope `λ = 3/20`, Bayes-gain
constant `g_K = 5/3`, `S0 = 11/80 > 0`, `E|x_t| > 0`, `λ` not a.e. `0`, stationary, and
`e_t ⟂ G_t` PROVED (Gaussian) — not assumed. -/
theorem kalman_gaussian_nondegenerate :
    ModelR μG FG GG eG (fun _ _ => kGain 1 (1 / 4) 1 1 (1 / 4)) eG (fun _ _ => (0 : ℝ)) xiG
      1 (1 / 4) 1 (11 / 80) (kG 1 (1 / 4) 1 1 (1 / 4)) ∧
    kGain 1 (1 / 4) 1 1 (1 / 4) = 3 / 20 ∧ kG 1 (1 / 4) 1 1 (1 / 4) = 5 / 3 ∧
    (0 : ℝ) < 11 / 80 ∧
    (∀ t, 0 < ∫ ω, |eG t ω| ∂μG) ∧
    (∀ t, ∫ ω, eG (t + 1) ω ^ 2 ∂μG = ∫ ω, eG t ω ^ 2 ∂μG) ∧
    (∀ t, ∫ ω, eG t ω ^ 2 ∂μG = 1 / 4) ∧
    ¬ ((fun _ : ΩG => kGain 1 (1 / 4) 1 1 (1 / 4)) =ᵐ[μG] 0) ∧
    (∀ t, Indep (MeasurableSpace.comap (eG t) inferInstance) (GG t) μG) ∧
    (∀ t, StronglyMeasurable[GG (t + 1)] (nuG t) ∧ ∫ ω, nuG t ω ∂μG = 0 ∧
      ∫ ω, nuG t ω ^ 2 ∂μG = 5 / 4) := by
  have hK : kGain 1 (1 / 4) 1 1 (1 / 4) = 3 / 20 := by norm_num [kGain]
  have hG : kG 1 (1 / 4) 1 1 (1 / 4) = 5 / 3 := by norm_num [kG]
  rw [hK, hG]
  refine ⟨kalman_gaussian_modelR, rfl, rfl, by norm_num, hX_pos,
    fun t => by rw [integral_eG_pow, integral_eG_pow], integral_eG_pow, ?_, indep_e_G,
    fun t => ⟨nuG_adaptG t, integral_nuG t, integral_nuG_sq t⟩⟩
  intro h
  obtain ⟨ω, hω⟩ := h.exists
  norm_num at hω

/-- Theorem A for the Gaussian Kalman instance (every `ModelR` conclusion, applied). -/
theorem kalman_gaussian_theoremA (t : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    let Gt := ∫ ω, eG t ω * eG t ω ∂μG
    let c := (5 / 3 : ℝ) * Real.sqrt (∫ ω, (3 / 20 : ℝ) ^ 2 ∂μG)
    let X := ∫ ω, |eG t ω| ∂μG
    Gt = 5 / 3 * ∫ _ω, (3 / 20 : ℝ) ∂μG ∧ Gt ≤ c ∧
    (κ < Gt / X → Gt - κ * X ≤ c * (1 - κ / (Gt / X))) ∧ (Gt / X ≤ κ → Gt - κ * X ≤ 0) := by
  have := kalman_gaussian_modelR.theoremA_stoch t
    (by rw [integral_eG_pow, integral_eG_pow]) (hX_pos t) hκ
  exact this.2

/-- Equality case in the instance: `G = c_g` (the Kalman slope is constant and `≥ 0`), obtained from
the sharp iff `Gain.eq_iff`. -/
theorem kalman_gaussian_equality (t : ℕ) :
    ∫ ω, eG t ω * eG t ω ∂μG = (5 / 3 : ℝ) * Real.sqrt (∫ _ω : ΩG, (3 / 20 : ℝ) ^ 2 ∂μG) := by
  have M := kalman_gaussian_modelR.toGain
  refine (M.eq_iff t).2 ⟨Eventually.of_forall fun _ => by simp, by simp; norm_num⟩

end Gaussian

end Fama.M5.BandAKalman2

#print axioms Fama.M5.BandAKalman2.G_eq_c_iff
#print axioms Fama.M5.BandAKalman2.Gain.eq_iff
#print axioms Fama.M5.BandAKalman2.Gain.slope_const_of_eq
#print axioms Fama.M5.BandAKalman2.slope_const_of_eq_Model
#print axioms Fama.M5.BandAKalman2.indep_e_G
#print axioms Fama.M5.BandAKalman2.kalman_gaussian_modelR
#print axioms Fama.M5.BandAKalman2.kalman_gaussian_nondegenerate
#print axioms Fama.M5.BandAKalman2.kalman_gaussian_theoremA
#print axioms Fama.M5.BandAKalman2.kalman_gaussian_equality
