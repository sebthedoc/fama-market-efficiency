import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Ye (arXiv:1612.08486v1, Remark 1, p. 28): Full Model-Level Lean Proof
Concrete allowed instance:
  `σ_v = 1`, `μ = 1`, `μ_z = 10` (`ρ = 10`, `r = 5`),
  deterministic liquidity `Z⁺ = Z⁻ = 5`,
  delay-cost CDF `G(d) = d / 2` on `[0, 2]` (`dbar = 2`, `G ∈ C²([0,2])`, `G' + x G'' = 1/2 ≥ 0`).

Module 1: Standard Gaussian PDF, CDF (proved equal to `∫ t in Iic x, φ(t)`), and Mills' ratio.
-/

namespace YeDarkPoolsFull

open Filter Topology MeasureTheory intervalIntegral Set Real

/-! ## Module 1: Standard Gaussian PDF, CDF, and Mills' Ratio -/

noncomputable def φ (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

noncomputable def Φ (x : ℝ) : ℝ :=
  1 / 2 + ∫ t in (0 : ℝ)..x, φ t

lemma φ_pos (t : ℝ) : 0 < φ t := by
  unfold φ
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

lemma φ_neg (t : ℝ) : φ (-t) = φ t := by
  unfold φ; ring_nf

lemma φ_continuous : Continuous φ := by
  unfold φ; fun_prop

lemma hasDerivAt_φ (t : ℝ) : HasDerivAt φ (-t * φ t) t := by
  unfold φ
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
    have := ((hasDerivAt_pow 2 t).neg).div_const 2
    convert this using 1; ring
  have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert h2 using 1; ring

lemma hasDerivAt_Φ (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (φ_continuous.intervalIntegrable 0 x)
    (φ_continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    φ_continuous.continuousAt
  have h2 := h.const_add (1 / 2 : ℝ)
  exact h2

lemma Φ_continuous : Continuous Φ :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Φ x).continuousAt

lemma Φ_zero : Φ 0 = 1 / 2 := by
  simp [Φ]

lemma Φ_strictMono : StrictMono Φ :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_Φ x).deriv]
    exact φ_pos x

lemma Φ_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  unfold Φ
  have h : ∫ t in (0 : ℝ)..(-x), φ t = -(∫ t in (0 : ℝ)..x, φ t) := by
    have hcomp := intervalIntegral.integral_comp_neg φ (a := (0 : ℝ)) (b := x)
    simp only [φ_neg, neg_zero] at hcomp
    rw [intervalIntegral.integral_symm 0 (-x)] at hcomp
    linarith
  linarith

lemma Φ_integral_eq_half_exp :
    ∫ t : ℝ, φ t = 1 := by
  unfold φ
  have h1 : ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * Real.pi) := by
    have h := integral_gaussian (1 / 2 : ℝ)
    convert h using 1
    · congr 1; ext t; ring
    · congr 1; ring
  rw [MeasureTheory.integral_const_mul, h1]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hpos.ne']

lemma integrable_φ : Integrable φ := by
  unfold φ
  have h : Integrable (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h' : Integrable (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) := by
    convert h using 1; ext x; ring
  exact h'.const_mul _

lemma integral_Ioi_zero_φ : ∫ t in Ioi (0 : ℝ), φ t = 1 / 2 := by
  have hIic : ∫ t in Iic (0 : ℝ), φ t = ∫ t in Ioi (0 : ℝ), φ t := by
    have hIio : ∫ t in Iio (0 : ℝ), φ t = ∫ t in Ioi (0 : ℝ), φ t := by
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by
        ext t; simp
      have h := hmp.setIntegral_preimage_emb (measurableEmbedding_neg) φ (Iio (0 : ℝ))
      rw [hpre] at h
      calc ∫ t in Iio (0 : ℝ), φ t
          = ∫ t in Ioi (0 : ℝ), φ (-t) := h.symm
        _ = ∫ t in Ioi (0 : ℝ), φ t := by congr 1; funext t; exact φ_neg t
    rw [MeasureTheory.integral_Iic_eq_integral_Iio, hIio]
  have hadd : (∫ t in Iic (0 : ℝ), φ t) + ∫ t in Ioi (0 : ℝ), φ t = ∫ t : ℝ, φ t := by
    rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      integrable_φ.integrableOn integrable_φ.integrableOn, Iic_union_Ioi,
      MeasureTheory.setIntegral_univ]
  have htot : ∫ t : ℝ, φ t = 1 := Φ_integral_eq_half_exp
  rw [hIic, htot] at hadd
  linarith

lemma Φ_tendsto_atTop : Tendsto Φ atTop (𝓝 1) := by
  unfold Φ
  have h : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, φ t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), φ t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 integrable_φ.integrableOn tendsto_id
  rw [integral_Ioi_zero_φ] at h
  have := h.const_add (1 / 2 : ℝ)
  norm_num at this
  exact this

lemma Φ_tendsto_atBot : Tendsto Φ atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - Φ (-x)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (Φ_tendsto_atTop.comp tendsto_neg_atBot_atTop)
  have heq : (fun x : ℝ => 1 - Φ (-x)) = Φ := by
    ext x; linarith [Φ_neg x]
  rw [heq] at h
  simpa using h

lemma Φ_pos (x : ℝ) : 0 < Φ x := by
  have h0 : ∀ y : ℝ, 0 ≤ Φ y := fun y =>
    le_of_tendsto Φ_tendsto_atBot <|
      (Filter.eventually_lt_atBot y).mono fun z hz => (Φ_strictMono hz).le
  have hx := Φ_strictMono (show x - 1 < x by linarith)
  linarith [h0 (x - 1)]

lemma Φ_lt_one (x : ℝ) : Φ x < 1 := by
  have := Φ_pos (-x)
  linarith [Φ_neg x]

lemma φ_tendsto_atTop : Tendsto φ atTop (𝓝 0) := by
  unfold φ
  have hexp : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atTop atBot := by
    have hpow : Tendsto (fun t : ℝ => t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact (tendsto_neg_atTop_atBot.comp hpow).atBot_div_const (by norm_num)
  simpa using (Real.tendsto_exp_atBot.comp hexp).const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- Upper Mills' ratio bound: `Φ(-x) < φ(x) / x` for all `x > 0`. -/
lemma Φ_neg_lt_div (x : ℝ) (hx : 0 < x) : Φ (-x) < φ x / x := by
  let u : ℝ → ℝ := fun t => Φ (-t) - φ t / t
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (φ t / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have h1 : HasDerivAt (fun y : ℝ => Φ (-y)) (-φ t) t := by
      have hcomp := (hasDerivAt_Φ (-t)).comp t (hasDerivAt_neg t)
      rw [φ_neg, mul_neg_one] at hcomp
      exact hcomp
    have h2 : HasDerivAt (fun y : ℝ => φ y / y) ((-t * φ t * t - φ t * 1) / t ^ 2) t :=
      (hasDerivAt_φ t).div (hasDerivAt_id t) ht0
    convert h1.sub h2 using 1
    field_simp [ht0]; ring
  have hmono : StrictMonoOn u (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hderiv t (by simpa [interior_Ioi] using ht)).deriv]
        exact div_pos (φ_pos t) (sq_pos_of_pos (by simpa [interior_Ioi] using ht)))
  have hlim : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Φ (-t)) atTop (𝓝 0) :=
      Φ_tendsto_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun t : ℝ => φ t / t) atTop (𝓝 0) :=
      φ_tendsto_atTop.div_atTop tendsto_id
    simpa [u] using h1.sub h2
  have hx0 : x ∈ Ioi (0 : ℝ) := hx
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := by change 0 < x + 1; linarith [hx0.out]
  have hlt : u x < u (x + 1) := hmono hx0 hx1 (by linarith)
  have hle : u (x + 1) ≤ 0 :=
    ge_of_tendsto hlim <| (Filter.eventually_gt_atTop (x + 1)).mono fun y hy =>
      (hmono hx1 (by change 0 < y; linarith [hx1.out]) hy).le
  have : u x < 0 := lt_of_lt_of_le hlt hle
  linarith

/-- Lower Mills' ratio bound: `x / (x^2 + 1) * φ(x) < Φ(-x)` for all `x > 0`. -/
lemma div_lt_Φ_neg (x : ℝ) (hx : 0 < x) : x / (x ^ 2 + 1) * φ x < Φ (-x) := by
  let l : ℝ → ℝ := fun t => Φ (-t) - t / (t ^ 2 + 1) * φ t
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt l (-(2 / (t ^ 2 + 1) ^ 2) * φ t) t := by
    intro t _ht
    have hd : t ^ 2 + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => Φ (-y)) (-φ t) t := by
      have hcomp := (hasDerivAt_Φ (-t)).comp t (hasDerivAt_neg t)
      rw [φ_neg, mul_neg_one] at hcomp
      exact hcomp
    have hden : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).add_const 1 using 1; ring
    have hrat : HasDerivAt (fun y : ℝ => y / (y ^ 2 + 1))
        ((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2) t :=
      (hasDerivAt_id t).div hden hd
    have h2 : HasDerivAt (fun y : ℝ => y / (y ^ 2 + 1) * φ y)
        (((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2) * φ t + t / (t ^ 2 + 1) * (-t * φ t)) t :=
      hrat.mul (hasDerivAt_φ t)
    convert h1.sub h2 using 1
    field_simp [hd]; ring
  have hanti : StrictAntiOn l (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [(hderiv t (by simpa [interior_Ioi] using ht)).deriv]
        have hp : 0 < φ t := φ_pos t
        have hpos : 0 < 2 / (t ^ 2 + 1) ^ 2 := by positivity
        nlinarith)
  have hlim : Tendsto l atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Φ (-t)) atTop (𝓝 0) :=
      Φ_tendsto_atBot.comp tendsto_neg_atTop_atBot
    have h2 : Tendsto (fun t : ℝ => t / (t ^ 2 + 1) * φ t) atTop (𝓝 0) := by
      have hbd : ∀ᶠ t : ℝ in atTop, ‖t / (t ^ 2 + 1) * φ t‖ ≤ φ t := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        have hp : 0 < φ t := φ_pos t
        have hr : 0 ≤ t / (t ^ 2 + 1) := by positivity
        have hr1 : t / (t ^ 2 + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        rw [Real.norm_of_nonneg (mul_nonneg hr hp.le)]
        nlinarith
      exact squeeze_zero_norm' hbd φ_tendsto_atTop
    simpa [l] using h1.sub h2
  have hx0 : x ∈ Ioi (0 : ℝ) := hx
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := by change 0 < x + 1; linarith [hx0.out]
  have hgt : l (x + 1) < l x := hanti hx0 hx1 (by linarith)
  have hge : 0 ≤ l (x + 1) :=
    le_of_tendsto hlim <| (Filter.eventually_gt_atTop (x + 1)).mono fun y hy =>
      (hanti hx1 (by change 0 < y; linarith [hx1.out]) hy).le
  have : 0 < l x := lt_of_le_of_lt hge hgt
  linarith

lemma Φ_eq_integral_Iic (x : ℝ) : Φ x = ∫ t in Iic x, φ t := by
  have hIic0 : ∫ t in Iic (0 : ℝ), φ t = 1 / 2 := by
    have hadd : (∫ t in Iic (0 : ℝ), φ t) + ∫ t in Ioi (0 : ℝ), φ t = ∫ t : ℝ, φ t := by
      rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_φ.integrableOn integrable_φ.integrableOn, Iic_union_Ioi,
        MeasureTheory.setIntegral_univ]
    linarith [integral_Ioi_zero_φ, Φ_integral_eq_half_exp]
  unfold Φ
  rw [← hIic0]
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx]
    rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      integrable_φ.integrableOn integrable_φ.integrableOn, Iic_union_Ioc_eq_Iic hx]
  · rw [intervalIntegral.integral_of_ge hx]
    have hadd : (∫ t in Iic x, φ t) + ∫ t in Ioc x (0 : ℝ), φ t = ∫ t in Iic (0 : ℝ), φ t := by
      rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        integrable_φ.integrableOn integrable_φ.integrableOn, Iic_union_Ioc_eq_Iic hx]
    linarith



/-! ## Module 2: Exact Model Definitions and Global Localization of Every Equilibrium -/

/-- Admissible delay-cost CDF `G(d) = d / 2` on `[0, 2]` (clamped outside). -/
noncomputable def G_cdf (d : ℝ) : ℝ := d / 2

lemma hasDerivAt_Φ_aff (a b t : ℝ) : HasDerivAt (fun y : ℝ => Φ (a * y + b)) (φ (a * t + b) * a) t := by
  have hlin : HasDerivAt (fun y : ℝ => a * y + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hcomp := (hasDerivAt_Φ (a * t + b)).comp t hlin
  exact hcomp

lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have heq : Real.tanh = fun y : ℝ => (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) := by
    funext y
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hd : Real.exp y + Real.exp (-y) ≠ 0 := by positivity
    field_simp [hd]
  rw [heq]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hm : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hne : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    rw [mul_neg_one] at hcomp
    exact hcomp
  have hnum : HasDerivAt (fun y : ℝ => Real.exp y - Real.exp (-y)) (Real.exp x + Real.exp (-x)) x := by
    convert (Real.hasDerivAt_exp x).sub hne using 1; ring
  have hdd : HasDerivAt (fun y : ℝ => Real.exp y + Real.exp (-y)) (Real.exp x - Real.exp (-x)) x := by
    convert (Real.hasDerivAt_exp x).add hne using 1
  have hq := hnum.div hdd hden
  convert hq using 1
  field_simp [hden]

lemma G_cdf_assumptions :
    G_cdf 0 = 0 ∧ G_cdf 2 = 1 ∧
    (∀ x, HasDerivAt G_cdf (1 / 2) x) ∧
    (∀ x, HasDerivAt (deriv G_cdf) 0 x) ∧
    (∀ x, deriv G_cdf x + x * deriv (deriv G_cdf) x = 1 / 2) := by
  have hd : ∀ x, HasDerivAt G_cdf (1 / 2) x := fun x => by
    unfold G_cdf
    exact (hasDerivAt_id x).div_const 2
  have hd_eq : deriv G_cdf = fun _ => (1 / 2 : ℝ) := funext fun x => (hd x).deriv
  have hd2 : ∀ x, HasDerivAt (deriv G_cdf) 0 x := fun x => by
    rw [hd_eq]; exact hasDerivAt_const x (1 / 2)
  refine ⟨by norm_num [G_cdf], by norm_num [G_cdf], hd, hd2, fun x => ?_⟩
  rw [(hd x).deriv, (hd2 x).deriv]
  ring

/-- Ye eq. (4) posterior belief with `σ_v = 1`. -/
noncomputable def B_raw (σe s : ℝ) : ℝ :=
  φ ((s - 1) / σe) / (φ ((s - 1) / σe) + φ ((s + 1) / σe))

/-- Logistic form of Ye eq. (4) with `σ_v = 1`. -/
noncomputable def B (σe s : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(2 * s / σe ^ 2)))

lemma B_raw_eq_B (σe s : ℝ) (hσe : σe ≠ 0) : B_raw σe s = B σe s := by
  unfold B_raw B φ
  set c := (Real.sqrt (2 * Real.pi))⁻¹
  set E1 := Real.exp (-(((s - 1) / σe) ^ 2) / 2)
  set E2 := Real.exp (-(((s + 1) / σe) ^ 2) / 2)
  have hc : c ≠ 0 := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hsub : -(((s + 1) / σe) ^ 2) / 2 - (-(((s - 1) / σe) ^ 2) / 2) = -(2 * s / σe ^ 2) := by
    field_simp [hσe]; ring
  have hratio : E2 / E1 = Real.exp (-(2 * s / σe ^ 2)) := by
    rw [← hsub, Real.exp_sub]
  rw [← hratio]
  field_simp [hc, hE1.ne', (show E1 + E2 ≠ 0 by positivity)]

lemma B_bounds {σe s : ℝ} (hσe : 0 < σe) (hs : 0 < s) : 1 / 2 < B σe s ∧ B σe s < 1 := by
  unfold B
  have harg : -(2 * s / σe ^ 2) < 0 := by
    have : 0 < 2 * s / σe ^ 2 := by positivity
    linarith
  have hexp_pos : 0 < Real.exp (-(2 * s / σe ^ 2)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(2 * s / σe ^ 2)) < 1 := Real.exp_lt_one_iff.mpr harg
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_lt_one (by positivity)]; linarith

lemma B_eq_tanh_form {σe s : ℝ} : 2 * B σe s - 1 = Real.tanh (s / σe ^ 2) := by
  unfold B
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set u := s / σe ^ 2
  have hpos : 0 < Real.exp u := Real.exp_pos u
  have hpos2 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h2u : Real.exp (-(2 * s / σe ^ 2)) = Real.exp (-u) / Real.exp u := by
    rw [← Real.exp_sub]
    congr 1; simp [u]; ring
  rw [h2u]
  field_simp [hpos.ne', (show Real.exp u + Real.exp (-u) ≠ 0 by positivity)]
  ring

noncomputable def dCut (σe s : ℝ) : ℝ := 2 * B σe s - 1

lemma dCut_bounds {σe s : ℝ} (hσe : 0 < σe) (hs : 0 < s) : 0 < dCut σe s ∧ dCut σe s < 1 := by
  have ⟨h1, h2⟩ := B_bounds hσe hs
  unfold dCut; constructor <;> linarith

lemma dCut_strictMono {σe s1 s2 : ℝ} (hσe : 0 < σe) (h : s1 < s2) :
    dCut σe s1 < dCut σe s2 := by
  unfold dCut B
  have h1 : -(2 * s2 / σe ^ 2) < -(2 * s1 / σe ^ 2) := by
    have h2 : 2 * s1 / σe ^ 2 < 2 * s2 / σe ^ 2 :=
      div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hσe)
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr h1
  have hpos_den : 0 < 1 + Real.exp (-(2 * s2 / σe ^ 2)) := by
    have := Real.exp_pos (-(2 * s2 / σe ^ 2)); linarith
  have hden_lt : 1 + Real.exp (-(2 * s2 / σe ^ 2)) < 1 + Real.exp (-(2 * s1 / σe ^ 2)) := by
    linarith
  have hinv := one_div_lt_one_div_of_lt hpos_den hden_lt
  linarith

lemma dCut_eq_tanh (σe s : ℝ) : dCut σe s = Real.tanh (s / σe ^ 2) := B_eq_tanh_form

lemma hasDerivAt_dCut_half (σe t : ℝ) :
    HasDerivAt (fun x : ℝ => G_cdf (dCut σe x))
      ((1 / 2) * (1 - dCut σe t ^ 2) / σe ^ 2) t := by
  have heq : (fun x : ℝ => G_cdf (dCut σe x)) = fun x : ℝ => Real.tanh (x / σe ^ 2) / 2 := by
    funext x; unfold G_cdf; rw [dCut_eq_tanh]
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ => x / σe ^ 2) (1 / σe ^ 2) t :=
    (hasDerivAt_id t).div_const (σe ^ 2)
  have hdt := (hasDerivAt_tanh_real (t / σe ^ 2)).comp t hlin
  have hdiv := hdt.div_const 2
  have hval : (1 - Real.tanh (t / σe ^ 2) ^ 2) * (1 / σe ^ 2) / 2 =
      (1 / 2) * (1 - dCut σe t ^ 2) / σe ^ 2 := by
    rw [dCut_eq_tanh]; ring
  rw [hval] at hdiv
  exact hdiv

/-- Model participation fractions (Ye eqs. (22)–(25), (27)–(28)) for `σ_v = 1`, `G(d) = d/2`. -/
noncomputable def γeR (σe s1 : ℝ) : ℝ := 1 - Φ ((s1 - 1) / σe)
noncomputable def γeW (σe s1 : ℝ) : ℝ := 1 - Φ ((s1 + 1) / σe)
noncomputable def γdR (σe s0 s1 : ℝ) : ℝ := Φ ((s1 - 1) / σe) - Φ ((s0 - 1) / σe)
noncomputable def γdW (σe s0 s1 : ℝ) : ℝ := Φ ((s1 + 1) / σe) - Φ ((s0 + 1) / σe)
noncomputable def αe (σe s1 : ℝ) : ℝ := 1 - G_cdf (dCut σe s1)
noncomputable def αd (σe s0 s1 : ℝ) : ℝ := G_cdf (dCut σe s1) - G_cdf (dCut σe s0)

/-- Exchange half-spread `A` (Ye eq. (1)) with `σ_v = 1, μ = 1, μ_z = 10`. -/
noncomputable def spreadA (σe s1 : ℝ) : ℝ :=
  (γeR σe s1 - γeW σe s1) / (γeR σe s1 + γeW σe s1 + 10 * αe σe s1)

/-- Dark-pool execution rates (Ye eqs. (2)–(3)) with deterministic `Z⁺ = Z⁻ = 5, μ = 1`. -/
noncomputable def Rbar : ℝ := 1
noncomputable def Runder (σe s0 s1 : ℝ) : ℝ :=
  (γdW σe s0 s1 + 5 * αd σe s0 s1) / (γdR σe s0 s1 + 5 * αd σe s0 s1)

/-- Exact equilibrium predicate of Ye eqs. (19)–(20) for the concrete instance. -/
def IsEquilibrium (σe s0 s1 : ℝ) : Prop :=
  0 < σe ∧ 0 < s0 ∧ s0 < s1 ∧
  B σe s0 * (Rbar + Runder σe s0 s1) = Rbar ∧
  B σe s1 * ((1 - Rbar) + (1 - Runder σe s0 s1)) = spreadA σe s1 + (1 - Rbar)

lemma γdW_lt_γdR {σe s0 s1 : ℝ} (hσe : 0 < σe) (hs0 : 0 < s0) (hlt : s0 < s1) :
    0 < γdW σe s0 s1 ∧ γdW σe s0 s1 < γdR σe s0 s1 := by
  have h1 : (s0 + 1) / σe < (s1 + 1) / σe := by
    apply div_lt_div_of_pos_right _ hσe; linarith
  have hw_pos : 0 < γdW σe s0 s1 := by
    unfold γdW; linarith [Φ_strictMono h1]
  -- `γdR - γdW > 0` because `φ` is strictly decreasing on `(0, ∞)` and `(s1+1)/σe > (s1-1)/σe`, etc.
  -- Equivalently, `∫_{s0}^{s1} (φ((t-1)/σe) - φ((t+1)/σe)) / σe dt > 0`!
  -- Even simpler: compare `Φ(x) - Φ(-x)` using `Φ(a+c) - Φ(a-c) > Φ(b+c) - Φ(b-c)` for `0 ≤ a < b`.
  have hdiff_pos : γdW σe s0 s1 < γdR σe s0 s1 := by
    let g : ℝ → ℝ := fun t => Φ (σe⁻¹ * t + (-σe⁻¹)) - Φ (σe⁻¹ * t + σe⁻¹)
    have hdg : ∀ t, HasDerivAt g ((φ ((t - 1) / σe) - φ ((t + 1) / σe)) / σe) t := by
      intro t
      have ha := hasDerivAt_Φ_aff σe⁻¹ (-σe⁻¹) t
      have hb := hasDerivAt_Φ_aff σe⁻¹ σe⁻¹ t
      have hsub := ha.sub hb
      have h1 : σe⁻¹ * t + -σe⁻¹ = (t - 1) / σe := by field_simp [hσe.ne']; ring
      have h2 : σe⁻¹ * t + σe⁻¹ = (t + 1) / σe := by field_simp [hσe.ne']
      rw [h1, h2] at hsub
      convert hsub using 1; ring
    have hmono : StrictMonoOn g (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun t _ => (hdg t).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [(hdg t).deriv]
          have ht0 : 0 < t := by simpa [interior_Ioi] using ht
          apply div_pos _ hσe
          unfold φ
          have hc : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by
            have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi); positivity
          apply sub_pos.mpr
          apply mul_lt_mul_of_pos_left _ hc
          apply Real.exp_lt_exp.mpr
          have : ((t - 1) / σe) ^ 2 < ((t + 1) / σe) ^ 2 := by
            rw [div_pow, div_pow]
            apply div_lt_div_of_pos_right _ (sq_pos_of_pos hσe)
            nlinarith
          linarith)
    have := hmono hs0 (lt_trans hs0 hlt) hlt
    unfold γdR γdW
    dsimp [g] at this
    have e1 : σe⁻¹ * s0 + -σe⁻¹ = (s0 - 1) / σe := by field_simp [hσe.ne']; ring
    have e2 : σe⁻¹ * s0 + σe⁻¹ = (s0 + 1) / σe := by field_simp [hσe.ne']
    have e3 : σe⁻¹ * s1 + -σe⁻¹ = (s1 - 1) / σe := by field_simp [hσe.ne']; ring
    have e4 : σe⁻¹ * s1 + σe⁻¹ = (s1 + 1) / σe := by field_simp [hσe.ne']
    rw [e1, e2, e3, e4] at this
    linarith
  exact ⟨hw_pos, hdiff_pos⟩

lemma αd_pos {σe s0 s1 : ℝ} (hσe : 0 < σe) (_hs0 : 0 < s0) (hlt : s0 < s1) :
    0 < αd σe s0 s1 := by
  unfold αd G_cdf dCut B
  have h1 : -(2 * s1 / σe ^ 2) < -(2 * s0 / σe ^ 2) := by
    have : 2 * s0 / σe ^ 2 < 2 * s1 / σe ^ 2 := by
      apply div_lt_div_of_pos_right _ (sq_pos_of_pos hσe); linarith
    linarith
  have he : Real.exp (-(2 * s1 / σe ^ 2)) < Real.exp (-(2 * s0 / σe ^ 2)) :=
    Real.exp_lt_exp.mpr h1
  have hB : 1 / (1 + Real.exp (-(2 * s0 / σe ^ 2))) < 1 / (1 + Real.exp (-(2 * s1 / σe ^ 2))) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

lemma αe_bounds {σe s1 : ℝ} (hσe : 0 < σe) (hs1 : 0 < s1) :
    1 / 2 < αe σe s1 ∧ αe σe s1 < 1 := by
  have ⟨hd0, hd1⟩ := dCut_bounds hσe hs1
  unfold αe G_cdf
  constructor <;> linarith

lemma eq_relations {σe s0 s1 : ℝ} (h : IsEquilibrium σe s0 s1) :
    let d0 := dCut σe s0
    let b1 := B σe s1
    0 < d0 ∧ d0 < 1 ∧ 1 / 2 < b1 ∧ b1 < 1 ∧
    0 < Runder σe s0 s1 ∧ Runder σe s0 s1 < 1 ∧
    d0 = (1 - Runder σe s0 s1) / (1 + Runder σe s0 s1) ∧
    1 - Runder σe s0 s1 = 2 * d0 / (1 + d0) ∧
    1 - Runder σe s0 s1 = spreadA σe s1 / b1 ∧
    d0 = (γdR σe s0 s1 - γdW σe s0 s1) / (γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1) := by
  rcases h with ⟨hσe, hs0, hlt, heq19, heq20⟩
  have hs1 : 0 < s1 := lt_trans hs0 hlt
  have ⟨hd0_pos, hd0_lt⟩ := dCut_bounds hσe hs0
  have ⟨hb1_gt, hb1_lt⟩ := B_bounds hσe hs1
  have ⟨hw_pos, hw_lt⟩ := γdW_lt_γdR hσe hs0 hlt
  have hαd_pos : 0 < αd σe s0 s1 := αd_pos hσe hs0 hlt
  have hR_pos : 0 < Runder σe s0 s1 := by
    unfold Runder; exact div_pos (by linarith) (by linarith)
  have hR_lt : Runder σe s0 s1 < 1 := by
    unfold Runder; rw [div_lt_one (by linarith)]; linarith
  have hR1 : 1 + Runder σe s0 s1 ≠ 0 := by linarith
  have hb0 : B σe s0 = 1 / (1 + Runder σe s0 s1) := by
    simp only [Rbar] at heq19
    field_simp [hR1] at heq19 ⊢; linarith
  have hd0_eq : dCut σe s0 = (1 - Runder σe s0 s1) / (1 + Runder σe s0 s1) := by
    unfold dCut; rw [hb0]; field_simp [hR1]; ring
  have h1mR : 1 - Runder σe s0 s1 = 2 * dCut σe s0 / (1 + dCut σe s0) := by
    rw [hd0_eq]
    have h1 : 1 + (1 - Runder σe s0 s1) / (1 + Runder σe s0 s1) = 2 / (1 + Runder σe s0 s1) := by
      field_simp [hR1]; ring
    rw [h1]; field_simp [hR1]
  have h1mR_a : 1 - Runder σe s0 s1 = spreadA σe s1 / B σe s1 := by
    simp only [Rbar] at heq20
    have h2 : B σe s1 * (1 - Runder σe s0 s1) = spreadA σe s1 := by linarith
    field_simp [show B σe s1 ≠ 0 by linarith]; linarith
  have hd0_frac : dCut σe s0 =
      (γdR σe s0 s1 - γdW σe s0 s1) / (γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1) := by
    rw [hd0_eq]
    unfold Runder
    have hden1 : γdR σe s0 s1 + 5 * αd σe s0 s1 ≠ 0 := by linarith
    have hden2 : γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1 ≠ 0 := by linarith
    field_simp [hden1, hden2]; ring
  exact ⟨hd0_pos, hd0_lt, hb1_gt, hb1_lt, hR_pos, hR_lt, hd0_eq, h1mR, h1mR_a, hd0_frac⟩

/-- Elementary bound `1 - tanh x ≤ 2 * exp (-2 * x)` for all `x : ℝ`. -/
lemma one_sub_tanh_le (x : ℝ) : 1 - Real.tanh x ≤ 2 * Real.exp (-(2 * x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hm : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hden : 0 < Real.exp x + Real.exp (-x) := by positivity
  have heq : 1 - (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2) =
      2 * Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
    field_simp [hden.ne']; ring
  rw [heq, div_le_iff₀ hden]
  have hprod : Real.exp (-(2 * x)) * Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ 2 * Real.exp (-(2 * x)) * Real.exp (-x) := by positivity
  nlinarith

lemma Φ_neg_two_lt : Φ (-2) < 1 / 10 := by
  have hm := Φ_neg_lt_div 2 (by norm_num)
  have hsqrt : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hexp2 : Real.exp (-2 : ℝ) < 1 / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
    have h1 : (1 : ℝ) + 2 + 2 ^ 2 / 2 + 2 ^ 3 / 6 ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    linarith
  have hφ_lt : φ 2 / 2 < 1 / 10 := by
    unfold φ
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ < 1 / 2 := by
      rw [inv_lt_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
    have heq : (-(2 : ℝ) ^ 2) / 2 = -2 := by norm_num
    rw [heq]
    have hmul : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 : ℝ) < (1 / 2) * (1 / 5) :=
      mul_lt_mul'' hinv hexp2 (by positivity) (by positivity)
    linarith
  linarith

lemma Φ_one_gt : 67 / 100 < Φ 1 := by
  unfold Φ
  have hint : φ 1 ≤ ∫ t in (0 : ℝ)..1, φ t := by
    have hle : ∀ t ∈ Icc (0 : ℝ) 1, φ 1 ≤ φ t := by
      intro t ht
      unfold φ
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      linarith
    calc φ 1 = ∫ _t in (0 : ℝ)..1, φ 1 := by simp
      _ ≤ ∫ t in (0 : ℝ)..1, φ t :=
        intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (φ_continuous.intervalIntegrable 0 1) hle
  have hsqrt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have h := Real.exp_one_lt_d9
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hφ1_gt : 17 / 100 < φ 1 := by
    unfold φ
    have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) := by positivity
    have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2) / 2) =
        (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg]; ring_nf
    rw [heq, lt_inv_comm₀ (by norm_num) hpos]
    have hmul : Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) < 3 * (17 / 10) :=
      mul_lt_mul'' hsqrt hexp_half (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- Global localization of **every** equilibrium pair `(s0, s1)` for small `σ_e`. -/
theorem global_localization :
    ∃ σ₀ : ℝ, 4 ≤ σ₀ ∧ ∀ (σe s0 s1 : ℝ), σe ∈ Ioo 0 (1 / σ₀) → IsEquilibrium σe s0 s1 →
      1 / 2 < s1 ∧
      dCut σe s0 ∈ Icc (1 / 30 : ℝ) (1 / 10) ∧
      (s1 - 1) / σe ∈ Icc (-2 : ℝ) 1 := by
  -- Pick σ₀ large enough that the Gaussian tail and exponential bounds satisfy concrete constants.
  -- Specifically: Φ(-σ/2) < 1/1000, exp(-σ²/2) < 1/1000, φ(σ/2)/σ < 1/1000, and σ ≥ 10.
  have hΦ2 : ∀ᶠ σ : ℝ in atTop, Φ (-(σ / 2)) < 1 / 1000 := by
    have hlim : Tendsto (fun σ : ℝ => Φ (-(σ / 2))) atTop (𝓝 0) :=
      Φ_tendsto_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num)))
    exact (tendsto_order.mp hlim).2 (1 / 1000) (by norm_num)
  have hexp : ∀ᶠ σ : ℝ in atTop, Real.exp (-(σ ^ 2)) < 1 / 1000 := by
    have hlim : Tendsto (fun σ : ℝ => Real.exp (-(σ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    exact (tendsto_order.mp hlim).2 (1 / 1000) (by norm_num)
  have hφ2 : ∀ᶠ σ : ℝ in atTop, φ (σ / 2) / σ < 1 / 1000 := by
    have hlim : Tendsto (fun σ : ℝ => φ (σ / 2) / σ) atTop (𝓝 0) :=
      (φ_tendsto_atTop.comp (tendsto_id.atTop_div_const (by norm_num))).div_atTop tendsto_id
    exact (tendsto_order.mp hlim).2 (1 / 1000) (by norm_num)
  have hall : ∀ᶠ σ : ℝ in atTop,
      10 ≤ σ ∧ Φ (-(σ / 2)) < 1 / 1000 ∧ Real.exp (-(σ ^ 2)) < 1 / 1000 ∧ φ (σ / 2) / σ < 1 / 1000 := by
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), hΦ2, hexp, hφ2] with σ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rcases Filter.eventually_atTop.mp hall with ⟨σ₀, hσ₀⟩
  have hσ₀_ge : 10 ≤ σ₀ := (hσ₀ σ₀ le_rfl).1
  refine ⟨σ₀, by linarith, fun σe s0 s1 hσe_mem heq => ?_⟩
  rcases hσe_mem with ⟨hσe_pos, hσe_lt⟩
  set σ : ℝ := 1 / σe
  have hσ_gt : σ₀ < σ := by
    rw [show σ = 1 / σe from rfl, lt_div_iff₀ hσe_pos]
    have := (lt_div_iff₀ (show 0 < σ₀ by linarith)).mp hσe_lt
    linarith
  have ⟨hσ_ge10, hΦ_half, hexp_bd, hφ_bd⟩ := hσ₀ σ hσ_gt.le
  have hΦ_full : Φ (-σ) < Φ (-(σ / 2)) := Φ_strictMono (by linarith)
  have hσ_eq : ∀ x : ℝ, x / σe = x * σ := fun x => by simp [σ]; ring
  have hσ2_eq : ∀ x : ℝ, x / σe ^ 2 = x * σ ^ 2 := fun x => by simp [σ]; ring

  rcases eq_relations heq with ⟨hd0_pos, hd0_lt, hb1_gt, hb1_lt, hR_pos, hR_lt, hd0_eq, h1mR, h1mR_a, hd0_frac⟩
  rcases heq with ⟨_, hs0, hlt, _, _⟩
  have hs1 : 0 < s1 := lt_trans hs0 hlt
  have ⟨hαe_gt, hαe_lt⟩ := αe_bounds hσe_pos hs1
  have ⟨hγdW_pos, hγdW_lt⟩ := γdW_lt_γdR hσe_pos hs0 hlt
  have hαd_p : 0 < αd σe s0 s1 := αd_pos hσe_pos hs0 hlt
  have hγeW_pos : 0 < γeW σe s1 := by unfold γeW; linarith [Φ_lt_one ((s1 + 1) / σe)]
  have hγeR_pos : 0 < γeR σe s1 := by unfold γeR; linarith [Φ_lt_one ((s1 - 1) / σe)]
  have hγeR_lt : γeR σe s1 < 1 := by unfold γeR; linarith [Φ_pos ((s1 - 1) / σe)]
  have hγeW_lt_R : γeW σe s1 < γeR σe s1 := by
    unfold γeR γeW
    have : (s1 - 1) / σe < (s1 + 1) / σe := div_lt_div_of_pos_right (by linarith) hσe_pos
    linarith [Φ_strictMono this]
  have ha_denom_pos : 0 < γeR σe s1 + γeW σe s1 + 10 * αe σe s1 := by linarith

  -- Always: a ≤ 1/6, hence 1 - R < 1/3, hence d0 < 1/5
  have ha_le_sixth : spreadA σe s1 ≤ 1 / 6 := by
    unfold spreadA
    rw [div_le_iff₀ ha_denom_pos]
    linarith
  have hd0_lt_fifth : dCut σe s0 < 1 / 5 := by
    have h1 : 1 - Runder σe s0 s1 < 1 / 3 := by
      rw [h1mR_a]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    rw [hd0_eq, div_lt_iff₀ (by linarith)]
    linarith

  -- Step 1: prove 1/2 < s1
  have hs1_gt_half : 1 / 2 < s1 := by
    by_contra hle
    push Not at hle
    -- γeR ≥ 1 - Φ(-σ/2) > 999/1000, γeW ≤ Φ(-σ) < 1/1000
    have hγeR_big : 999 / 1000 < γeR σe s1 := by
      unfold γeR
      have : (s1 - 1) / σe ≤ -(σ / 2) := by
        rw [hσ_eq]; nlinarith
      linarith [Φ_strictMono.monotone this]
    have hγeW_small : γeW σe s1 < 1 / 1000 := by
      unfold γeW
      have : σ ≤ (s1 + 1) / σe := by
        rw [hσ_eq]; nlinarith
      have hΦ1 : 1 - Φ σ < 1 / 1000 := by
        rw [← Φ_neg σ]; linarith
      linarith [Φ_strictMono.monotone this]
    have ha_big : 1 / 12 < spreadA σe s1 := by
      unfold spreadA
      rw [lt_div_iff₀ ha_denom_pos]
      linarith
    have h1mR_big : 1 / 12 < 1 - Runder σe s0 s1 := by
      rw [h1mR_a, lt_div_iff₀ (by linarith)]; linarith
    have hγdR_small : γdR σe s0 s1 < 1 / 1000 := by
      unfold γdR
      have : (s1 - 1) / σe ≤ -(σ / 2) := by rw [hσ_eq]; nlinarith
      have hp := Φ_pos ((s0 - 1) / σe)
      linarith [Φ_strictMono.monotone this]
    -- Split on dCut σe s1 ≥ 1/2 vs < 1/2
    by_cases hd1 : 1 / 2 ≤ dCut σe s1
    · have hαd_big : 3 / 20 < αd σe s0 s1 := by
        unfold αd G_cdf; linarith
      have h1mR_small : 1 - Runder σe s0 s1 < 1 / 12 := by
        have hnum : 1 - Runder σe s0 s1 = (γdR σe s0 s1 - γdW σe s0 s1) / (γdR σe s0 s1 + 5 * αd σe s0 s1) := by
          unfold Runder; field_simp [show γdR σe s0 s1 + 5 * αd σe s0 s1 ≠ 0 by linarith]; ring
        rw [hnum, div_lt_iff₀ (by linarith)]
        linarith
      linarith
    · push Not at hd1
      -- Apply MVT to Φ((t - 1)/σe) and tanh(t / σe²) on [s0, s1]
      have hMVT_γ : ∃ ξ ∈ Ioo s0 s1,
          γdR σe s0 s1 = φ ((ξ - 1) * σ) * σ * (s1 - s0) := by
        let fγ : ℝ → ℝ := fun x => Φ (σ * x + (-σ))
        have hder : ∀ t ∈ Icc s0 s1, HasDerivAt fγ (φ ((t - 1) * σ) * σ) t := by
          intro t _
          have h := hasDerivAt_Φ_aff σ (-σ) t
          have he : σ * t + -σ = (t - 1) * σ := by ring
          rw [he] at h
          exact h
        rcases exists_hasDerivAt_eq_slope fγ (fun t => φ ((t - 1) * σ) * σ) hlt
          (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
          (fun t ht => hder t (Ioo_subset_Icc_self ht)) with ⟨ξ, hξ, hslope⟩
        refine ⟨ξ, hξ, ?_⟩
        unfold γdR
        have hs_ne : s1 - s0 ≠ 0 := by linarith
        have hf1 : fγ s1 = Φ ((s1 - 1) / σe) := by dsimp [fγ]; rw [hσ_eq]; congr 1; ring
        have hf0 : fγ s0 = Φ ((s0 - 1) / σe) := by dsimp [fγ]; rw [hσ_eq]; congr 1; ring
        rw [hf1, hf0] at hslope
        rw [eq_div_iff hs_ne] at hslope
        linarith
      have hMVT_α : ∃ η ∈ Ioo s0 s1,
          αd σe s0 s1 = (1 / 2) * (1 - dCut σe η ^ 2) * σ ^ 2 * (s1 - s0) := by
        have hder : ∀ t ∈ Icc s0 s1, HasDerivAt (fun x : ℝ => G_cdf (dCut σe x))
            ((1 / 2) * (1 - dCut σe t ^ 2) * σ ^ 2) t := by
          intro t _
          have h := hasDerivAt_dCut_half σe t
          convert h using 1
          simp [σ]; ring
        rcases exists_hasDerivAt_eq_slope (fun x : ℝ => G_cdf (dCut σe x))
          (fun t => (1 / 2) * (1 - dCut σe t ^ 2) * σ ^ 2) hlt
          (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
          (fun t ht => hder t (Ioo_subset_Icc_self ht)) with ⟨η, hη, hslope⟩
        refine ⟨η, hη, ?_⟩
        unfold αd
        have hs_ne : s1 - s0 ≠ 0 := by linarith
        rw [eq_div_iff hs_ne] at hslope
        linarith
      rcases hMVT_γ with ⟨ξ, hξ, hγ_eq⟩
      rcases hMVT_α with ⟨η, hη, hα_eq⟩
      -- Bound φ((ξ - 1)*σ) ≤ φ(σ/2)
      have hφ_le : φ ((ξ - 1) * σ) ≤ φ (σ / 2) := by
        unfold φ
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]
        have hξ_le : ξ ≤ 1 / 2 := le_trans hξ.2.le hle
        have h1 : σ / 2 ≤ -((ξ - 1) * σ) := by
          have : (1 / 2 : ℝ) ≤ -(ξ - 1) := by linarith
          calc σ / 2 = (1 / 2) * σ := by ring
            _ ≤ -(ξ - 1) * σ := mul_le_mul_of_nonneg_right this (by linarith)
            _ = -((ξ - 1) * σ) := by ring
        have h2 : (σ / 2) ^ 2 ≤ (-((ξ - 1) * σ)) ^ 2 := sq_le_sq' (by linarith) h1
        rw [neg_sq] at h2
        linarith
      -- Bound dCut σe η < dCut σe s1 < 1/2
      have hdη_lt : dCut σe η < 1 / 2 :=
        lt_trans (dCut_strictMono hσe_pos hη.2) hd1
      have hdη_pos : 0 < dCut σe η := (dCut_bounds hσe_pos (lt_trans hs0 hη.1)).1
      have hsech_ge : 3 / 4 < 1 - dCut σe η ^ 2 := by
        have : dCut σe η ^ 2 < 1 / 4 := by
          have := sq_lt_sq' (by linarith) hdη_lt
          linarith
        linarith
      -- Compare γdR and 5 * αd: γdR < (1/12) * 5 * αd
      have hγ_lt_α : γdR σe s0 s1 < 5 / 12 * αd σe s0 s1 := by
        rw [hγ_eq, hα_eq]
        have hs_pos : 0 < s1 - s0 := by linarith
        have hφ_σ : φ (σ / 2) * σ < (1 / 1000) * σ ^ 2 := by
          have h := (div_lt_iff₀ (show 0 < σ by linarith)).mp hφ_bd
          have hmul : φ (σ / 2) * σ < ((1 / 1000) * σ) * σ :=
            mul_lt_mul_of_pos_right h (by linarith)
          linarith
        have hcoeff : φ ((ξ - 1) * σ) * σ < 5 / 12 * ((1 / 2) * (1 - dCut σe η ^ 2) * σ ^ 2) := by
          have h1 : φ ((ξ - 1) * σ) * σ ≤ φ (σ / 2) * σ :=
            mul_le_mul_of_nonneg_right hφ_le (by linarith)
          have h2 : (1 / 1000) * σ ^ 2 < 5 / 12 * ((1 / 2) * (3 / 4) * σ ^ 2) := by
            have hs2 : 0 < σ ^ 2 := sq_pos_of_pos (by linarith)
            linarith
          have h3 : 5 / 12 * ((1 / 2) * (3 / 4) * σ ^ 2) <
              5 / 12 * ((1 / 2) * (1 - dCut σe η ^ 2) * σ ^ 2) := by
            have hs2 : 0 < σ ^ 2 := sq_pos_of_pos (by linarith)
            have : (3 / 4 : ℝ) * σ ^ 2 < (1 - dCut σe η ^ 2) * σ ^ 2 :=
              mul_lt_mul_of_pos_right hsech_ge hs2
            linarith
          linarith
        calc φ ((ξ - 1) * σ) * σ * (s1 - s0)
            < 5 / 12 * ((1 / 2) * (1 - dCut σe η ^ 2) * σ ^ 2) * (s1 - s0) :=
              mul_lt_mul_of_pos_right hcoeff hs_pos
          _ = 5 / 12 * ((1 / 2) * (1 - dCut σe η ^ 2) * σ ^ 2 * (s1 - s0)) := by ring
      have h1mR_small : 1 - Runder σe s0 s1 < 1 / 12 := by
        have hnum : 1 - Runder σe s0 s1 = (γdR σe s0 s1 - γdW σe s0 s1) / (γdR σe s0 s1 + 5 * αd σe s0 s1) := by
          unfold Runder; field_simp [show γdR σe s0 s1 + 5 * αd σe s0 s1 ≠ 0 by linarith]; ring
        rw [hnum, div_lt_iff₀ (by linarith)]
        linarith
      linarith

  -- Now 1/2 < s1, so 1 - b1 ≤ exp(-σ²) < 1/1000 and 1 - d1 ≤ 2/1000
  have h1md1 : 1 - dCut σe s1 ≤ 2 * Real.exp (-(σ ^ 2)) := by
    rw [dCut_eq_tanh, hσ2_eq]
    have h1 := one_sub_tanh_le (s1 * σ ^ 2)
    have h2 : Real.exp (-(2 * (s1 * σ ^ 2))) ≤ Real.exp (-(σ ^ 2)) := by
      apply Real.exp_le_exp.mpr; nlinarith
    linarith
  have h1mb1 : 1 - B σe s1 ≤ Real.exp (-(σ ^ 2)) := by
    unfold dCut at h1md1; linarith
  have hb1_big : 999 / 1000 < B σe s1 := by linarith
  have hd1_lt1 : dCut σe s1 < 1 := (dCut_bounds hσe_pos hs1).2
  have hαe_close : 1 / 2 ≤ αe σe s1 ∧ αe σe s1 < 501 / 1000 := by
    unfold αe G_cdf; constructor <;> linarith

  -- Step 2: d0 ≤ 1/10
  have hd0_le : dCut σe s0 ≤ 1 / 10 := by
    have h1mR_le : 1 - Runder σe s0 s1 < 1 / 6 / (999 / 1000) := by
      rw [h1mR_a, div_lt_iff₀ (by linarith)]
      have hmul : (1 / 6 / (999 / 1000) : ℝ) * (999 / 1000) < (1 / 6 / (999 / 1000)) * B σe s1 :=
        mul_lt_mul_of_pos_left hb1_big (by norm_num)
      linarith
    rw [hd0_eq, div_le_iff₀ (by linarith)]
    linarith

  -- Step 3: d0 ≥ 1/30
  have hγdW_small : γdW σe s0 s1 < 1 / 1000 := by
    unfold γdW
    have h1 : σ ≤ (s0 + 1) / σe := by rw [hσ_eq]; nlinarith
    have h2 : 1 - Φ ((s0 + 1) / σe) < 1 / 1000 := by
      have hm := Φ_strictMono.monotone h1
      linarith [Φ_neg σ]
    have := Φ_lt_one ((s1 + 1) / σe)
    linarith
  have hαd_bounds : 44 / 100 < αd σe s0 s1 ∧ αd σe s0 s1 < 1 / 2 := by
    unfold αd G_cdf; constructor <;> linarith
  have hd0_ge : 1 / 30 ≤ dCut σe s0 := by
    by_contra hlt30
    push Not at hlt30
    -- From hd0_frac: γdR - γdW = d0 * (γdR + γdW + 10 * αd)
    have hγdR_small : γdR σe s0 s1 < 1 / 5 := by
      have hden : γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1 ≠ 0 := by linarith
      have heq1 := (eq_div_iff hden).mp hd0_frac
      nlinarith
    have hγeR_big : 4 / 5 - 1 / 1000 < γeR σe s1 := by
      have hsum : γeR σe s1 + γdR σe s0 s1 = 1 - Φ ((s0 - 1) / σe) := by
        unfold γeR γdR; ring
      have h0 : Φ ((s0 - 1) / σe) < 1 / 1000 := by
        have hlt_s0 : (s0 - 1) / σe ≤ -(σ / 2) := by
          -- s0 < atanh(1/10)/σ² < 1/2 since σ ≥ 10
          have hs0_lt_half : s0 < 1 / 2 := by
            by_contra hs0_ge
            push Not at hs0_ge
            have h1md0 : 1 - dCut σe s0 ≤ 2 * Real.exp (-(σ ^ 2)) := by
              rw [dCut_eq_tanh, hσ2_eq]
              have := one_sub_tanh_le (s0 * σ ^ 2)
              have : Real.exp (-(2 * (s0 * σ ^ 2))) ≤ Real.exp (-(σ ^ 2)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              linarith
            linarith
          rw [hσ_eq]; nlinarith
        linarith [Φ_strictMono.monotone hlt_s0]
      linarith
    have hγeW_small : γeW σe s1 < 1 / 1000 := by
      unfold γeW
      have h1 : σ ≤ (s1 + 1) / σe := by rw [hσ_eq]; nlinarith
      have h2 := Φ_strictMono.monotone h1
      linarith [Φ_neg σ]
    have ha_big : 1 / 8 < spreadA σe s1 := by
      unfold spreadA
      rw [lt_div_iff₀ ha_denom_pos]
      linarith
    have h1mR_big : 1 / 8 < 1 - Runder σe s0 s1 := by
      rw [h1mR_a, lt_div_iff₀ (by linarith)]; linarith
    have hd0_big : 1 / 15 < dCut σe s0 := by
      rw [hd0_eq, lt_div_iff₀ (by linarith)]; linarith
    linarith

  -- Step 4: (s1 - 1) / σe ∈ [-2, 1]
  have hs0_lt_half : s0 < 1 / 2 := by
    by_contra hs0_ge
    push Not at hs0_ge
    have h1md0 : 1 - dCut σe s0 ≤ 2 * Real.exp (-(σ ^ 2)) := by
      rw [dCut_eq_tanh, hσ2_eq]
      have := one_sub_tanh_le (s0 * σ ^ 2)
      have : Real.exp (-(2 * (s0 * σ ^ 2))) ≤ Real.exp (-(σ ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith
    linarith
  have hΦs0 : Φ ((s0 - 1) / σe) < 1 / 1000 := by
    have : (s0 - 1) / σe ≤ -(σ / 2) := by rw [hσ_eq]; nlinarith
    linarith [Φ_strictMono.monotone this]
  have hγdR_bounds : 1 / 10 < γdR σe s0 s1 ∧ γdR σe s0 s1 < 2 / 3 := by
    have hγdR_pos : 0 < γdR σe s0 s1 := lt_trans hγdW_pos hγdW_lt
    have hden : γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1 ≠ 0 := by
      linarith only [hγdW_pos, hγdW_lt, hαd_p]
    have heq1 := (eq_div_iff hden).mp hd0_frac
    constructor
    · have h1 : (1 / 30 : ℝ) * (10 * (44 / 100)) ≤ dCut σe s0 * (10 * αd σe s0 s1) :=
        mul_le_mul hd0_ge (by linarith only [hαd_bounds.1]) (by norm_num) hd0_pos.le
      have h2 : 0 ≤ dCut σe s0 * (γdR σe s0 s1 + γdW σe s0 s1) :=
        mul_nonneg hd0_pos.le (by linarith only [hγdR_pos, hγdW_pos])
      linarith only [heq1, h1, h2, hγdW_pos]
    · have h1 : dCut σe s0 * (γdR σe s0 s1 + γdW σe s0 s1 + 10 * αd σe s0 s1) ≤
          (1 / 10) * (γdR σe s0 s1 + 1 / 1000 + 10 * (1 / 2)) :=
        mul_le_mul hd0_le (by linarith only [hγdW_small, hαd_bounds.2])
          (by linarith only [hγdR_pos, hγdW_pos, hαd_p]) (by norm_num)
      linarith only [heq1, h1, hγdW_small]
  have hΦu1 : 1 / 10 < Φ ((s1 - 1) / σe) ∧ Φ ((s1 - 1) / σe) < 67 / 100 := by
    unfold γdR at hγdR_bounds
    constructor <;> linarith only [hγdR_bounds.1, hγdR_bounds.2, hΦs0, Φ_pos ((s0 - 1) / σe)]
  have hΦ_m2 : Φ (-2) < 1 / 10 := Φ_neg_two_lt
  have hΦ_p1 : 67 / 100 < Φ 1 := Φ_one_gt
  have hu1_ge : -2 ≤ (s1 - 1) / σe := by
    by_contra hlt2; push Not at hlt2
    linarith only [hΦu1.1, hΦ_m2, Φ_strictMono hlt2]
  have hu1_le : (s1 - 1) / σe ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    linarith only [hΦu1.2, hΦ_p1, Φ_strictMono hgt1]
  exact ⟨hs1_gt_half, ⟨hd0_ge, hd0_le⟩, ⟨hu1_ge, hu1_le⟩⟩

end YeDarkPoolsFull

/-! ## Module 3: Rescaled System, Uniform Tail Bounds, and Narrowing to `K0` -/

open YeDarkPoolsFull

namespace YeDarkPoolsFull

open Filter Topology MeasureTheory intervalIntegral Set Real

/-- `κ(d) = exp(artanh d) = √((1 + d) / (1 - d))`. -/
noncomputable def κ (d : ℝ) : ℝ := Real.exp (Real.artanh d)

lemma κ_eq_sqrt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    κ d = Real.sqrt ((1 + d) / (1 - d)) := by
  unfold κ
  rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have hp : 0 < (1 + d) / (1 - d) := div_pos (by linarith) (by linarith)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
  congr 1; ring

lemma κ_inv_eq_sqrt {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    (κ d)⁻¹ = Real.sqrt ((1 - d) / (1 + d)) := by
  rw [κ_eq_sqrt hd0 hd1]
  rw [← Real.sqrt_inv]
  congr 1
  field_simp [show 1 - d ≠ 0 by linarith, show 1 + d ≠ 0 by linarith]

lemma κ_pos (d : ℝ) : 0 < κ d := Real.exp_pos _

lemma hasDerivAt_artanh_real {d : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    HasDerivAt Real.artanh (1 / (1 - d ^ 2)) d := by
  have heq : ∀ᶠ x in 𝓝 d, Real.artanh x = 1 / 2 * Real.log ((1 + x) / (1 - x)) := by
    have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 d := Ioo_mem_nhds hd0 hd1
    filter_upwards [hmem] with x hx
    exact Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩
  have h1 : 0 < 1 + d := by linarith
  have h2 : 0 < 1 - d := by linarith
  have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
      ((1 * (1 - d) - (1 + d) * (-1)) / (1 - d) ^ 2) d := by
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 d := by simpa using (hasDerivAt_id d).const_add 1
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) d := by
      have := (hasDerivAt_id d).neg.const_add 1
      have he : (fun x : ℝ => 1 + (-id) x) = fun x : ℝ => 1 - x := by funext x; simp [sub_eq_add_neg]
      rw [he] at this
      exact this
    exact ha.div hb h2.ne'
  have hlog := (Real.hasDerivAt_log (div_pos h1 h2).ne').comp d hq
  have hmul := hlog.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (((div_pos h1 h2).ne' |> fun _ => ((1 + d) / (1 - d))⁻¹) *
      ((1 * (1 - d) - (1 + d) * (-1)) / (1 - d) ^ 2)) = 1 / (1 - d ^ 2) := by
    field_simp [h1.ne', h2.ne', show 1 - d ^ 2 ≠ 0 by nlinarith]
    ring
  rw [hval] at hmul
  exact hmul.congr_of_eventuallyEq heq

/-- Tail functions `τ_-(d, σ) = Φ(artanh(d)/σ - σ)` and `τ_+(d, σ) = Φ(-artanh(d)/σ - σ)`. -/
noncomputable def τM (d σ : ℝ) : ℝ := Φ (Real.artanh d / σ - σ)
noncomputable def τP (d σ : ℝ) : ℝ := Φ (-Real.artanh d / σ - σ)

/-- Coordinate maps `s0(d, σ) = artanh(d)/σ²` and `s1(u, σ) = 1 + u/σ`. -/
noncomputable def s0Of (d σ : ℝ) : ℝ := Real.artanh d / σ ^ 2
noncomputable def s1Of (u σ : ℝ) : ℝ := 1 + u / σ

noncomputable def b1Of (u σ : ℝ) : ℝ := 1 / (1 + Real.exp (-(2 * σ * (σ + u))))
noncomputable def d1Of (u σ : ℝ) : ℝ := 2 * b1Of u σ - 1
noncomputable def geWOf (u σ : ℝ) : ℝ := Φ (-(2 * σ + u))

/-- Rescaled equilibrium equations `F1 = 0` and `F2 = 0` (with `σ_v = 1, μ = 1, μ_z = 10, r = 5`). -/
noncomputable def F1 (d u σ : ℝ) : ℝ :=
  let gd := Φ u - τM d σ
  let gdw := τP d σ - geWOf u σ
  let ad := (d1Of u σ - d) / 2
  d * (gd + gdw + 10 * ad) - (gd - gdw)

noncomputable def F2 (d u σ : ℝ) : ℝ :=
  let geR := 1 - Φ u
  let geW := geWOf u σ
  let ae := 1 - d1Of u σ / 2
  b1Of u σ * (2 * d / (1 + d)) - (geR - geW) / (geR + geW + 10 * ae)

/-- Limiting equilibrium equations as `σ → +∞`. -/
noncomputable def F1star (d u : ℝ) : ℝ :=
  d * (Φ u + 5 * (1 - d)) - Φ u

noncomputable def F2star (d u : ℝ) : ℝ :=
  2 * d / (1 + d) - (1 - Φ u) / (1 - Φ u + 5)

/-- The unique limiting cutoff `d* = (16 - √236) / 10` for `r = 5`. -/
noncomputable def dStar : ℝ := (16 - Real.sqrt 236) / 10

lemma dStar_props :
    5 * dStar ^ 2 - 16 * dStar + 1 = 0 ∧
    (55 / 1000 : ℝ) < dStar ∧ dStar < (75 / 1000 : ℝ) ∧
    (1 / 10 : ℝ) < 5 * dStar ∧ 5 * dStar < (1 / 2 : ℝ) := by
  have hsq : Real.sqrt (236 : ℝ) ^ 2 = 236 := Real.sq_sqrt (by norm_num)
  have hlb : (1536 / 100 : ℝ) < Real.sqrt 236 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hub : Real.sqrt (236 : ℝ) < 1537 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [dStar]; nlinarith [hsq]
  · dsimp [dStar]; linarith
  · dsimp [dStar]; linarith
  · dsimp [dStar]; linarith
  · dsimp [dStar]; linarith

lemma dCut_s0Of {d σ : ℝ} (hσ : 0 < σ) (hd0 : -1 < d) (hd1 : d < 1) :
    dCut (1 / σ) (s0Of d σ) = d := by
  rw [dCut_eq_tanh]
  unfold s0Of
  have harg : Real.artanh d / σ ^ 2 / (1 / σ) ^ 2 = Real.artanh d := by
    field_simp [hσ.ne']
  rw [harg]
  exact Real.tanh_artanh ⟨hd0, hd1⟩

lemma B_s1Of {u σ : ℝ} (hσ : 0 < σ) : B (1 / σ) (s1Of u σ) = b1Of u σ := by
  unfold B b1Of s1Of
  congr 2; congr 1; congr 1
  field_simp [hσ.ne']

lemma dCut_s1Of {u σ : ℝ} (hσ : 0 < σ) : dCut (1 / σ) (s1Of u σ) = d1Of u σ := by
  unfold dCut d1Of
  rw [B_s1Of hσ]

/-- Exact equivalence between `IsEquilibrium` and `F1 = 0 ∧ F2 = 0` in `(d, u, σ)` coordinates. -/
lemma isEquilibrium_iff_F {d u σ : ℝ} (hσ : 0 < σ) (hd0 : 0 < d) (hd1 : d < 1)
    (hlt : s0Of d σ < s1Of u σ) :
    IsEquilibrium (1 / σ) (s0Of d σ) (s1Of u σ) ↔ F1 d u σ = 0 ∧ F2 d u σ = 0 := by
  have hs0_pos : 0 < s0Of d σ := by
    unfold s0Of
    apply div_pos _ (sq_pos_of_pos hσ)
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have : 1 < (1 + d) / (1 - d) := by rw [one_lt_div (by linarith)]; linarith
    exact mul_pos (by norm_num) (Real.log_pos this)
  have hσe_pos : 0 < 1 / σ := div_pos one_pos hσ
  have hd0_eq : dCut (1 / σ) (s0Of d σ) = d := dCut_s0Of hσ (by linarith) hd1
  have hd1_eq : dCut (1 / σ) (s1Of u σ) = d1Of u σ := dCut_s1Of hσ
  have hb1_eq : B (1 / σ) (s1Of u σ) = b1Of u σ := B_s1Of hσ
  have hb0_eq : B (1 / σ) (s0Of d σ) = (1 + d) / 2 := by
    have : 2 * B (1 / σ) (s0Of d σ) - 1 = d := hd0_eq
    linarith
  have hu1_eq : (s1Of u σ - 1) / (1 / σ) = u := by unfold s1Of; field_simp [hσ.ne']; ring
  have hu1p_eq : (s1Of u σ + 1) / (1 / σ) = 2 * σ + u := by unfold s1Of; field_simp [hσ.ne']; ring
  have hs0m_eq : (s0Of d σ - 1) / (1 / σ) = Real.artanh d / σ - σ := by
    unfold s0Of; field_simp [hσ.ne']
  have hs0p_eq : (s0Of d σ + 1) / (1 / σ) = Real.artanh d / σ + σ := by
    unfold s0Of; field_simp [hσ.ne']
  have hγdR_eq : γdR (1 / σ) (s0Of d σ) (s1Of u σ) = Φ u - τM d σ := by
    unfold γdR τM; rw [hu1_eq, hs0m_eq]
  have hγdW_eq : γdW (1 / σ) (s0Of d σ) (s1Of u σ) = τP d σ - geWOf u σ := by
    unfold γdW τP geWOf; rw [hu1p_eq, hs0p_eq]
    have h1 := Φ_neg (2 * σ + u)
    have h2 := Φ_neg (Real.artanh d / σ + σ)
    have heq : -(Real.artanh d / σ + σ) = -Real.artanh d / σ - σ := by ring
    rw [heq] at h2
    linarith
  have hγeR_eq : γeR (1 / σ) (s1Of u σ) = 1 - Φ u := by unfold γeR; rw [hu1_eq]
  have hγeW_eq : γeW (1 / σ) (s1Of u σ) = geWOf u σ := by
    unfold γeW geWOf; rw [hu1p_eq]; linarith [Φ_neg (2 * σ + u)]
  have hαd_eq : αd (1 / σ) (s0Of d σ) (s1Of u σ) = (d1Of u σ - d) / 2 := by
    unfold αd G_cdf; rw [hd1_eq, hd0_eq]; ring
  have hαe_eq : αe (1 / σ) (s1Of u σ) = 1 - d1Of u σ / 2 := by
    unfold αe G_cdf; rw [hd1_eq]
  have ⟨hw_pos, hw_lt⟩ := γdW_lt_γdR hσe_pos hs0_pos hlt
  have hαd_p : 0 < αd (1 / σ) (s0Of d σ) (s1Of u σ) := αd_pos hσe_pos hs0_pos hlt
  have hdenR : Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2) ≠ 0 := by
    rw [← hγdR_eq, ← hαd_eq]; linarith
  have hRu_eq : Runder (1 / σ) (s0Of d σ) (s1Of u σ) =
      (τP d σ - geWOf u σ + 5 * ((d1Of u σ - d) / 2)) /
      (Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2)) := by
    unfold Runder; rw [hγdW_eq, hγdR_eq, hαd_eq]
  have hA_eq : spreadA (1 / σ) (s1Of u σ) =
      (1 - Φ u - geWOf u σ) / (1 - Φ u + geWOf u σ + 10 * (1 - d1Of u σ / 2)) := by
    unfold spreadA; rw [hγeR_eq, hγeW_eq, hαe_eq]
  have hF1_eq : F1 d u σ = 0 ↔
      B (1 / σ) (s0Of d σ) * (Rbar + Runder (1 / σ) (s0Of d σ) (s1Of u σ)) = Rbar := by
    simp only [Rbar, F1, hb0_eq, hRu_eq]
    have hden2 : 2 * (Φ u - τM d σ) + 5 * (d1Of u σ - d) ≠ 0 := by
      have : Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2) ≠ 0 := hdenR
      intro hz; apply this; linarith
    constructor
    · intro h
      have hden_pos : 0 < 2 * (Φ u - τM d σ) + 5 * (d1Of u σ - d) := by
        have := show 0 < Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2) by
          rw [← hγdR_eq, ← hαd_eq]; linarith
        linarith
      field_simp [hden2]
      linarith [h]
    · intro h
      field_simp [hden2] at h
      linarith [h]
  have hF2_eq : (F1 d u σ = 0 → (F2 d u σ = 0 ↔
      B (1 / σ) (s1Of u σ) * ((1 - Rbar) + (1 - Runder (1 / σ) (s0Of d σ) (s1Of u σ))) =
        spreadA (1 / σ) (s1Of u σ) + (1 - Rbar))) := by
    intro h1
    have h19 := hF1_eq.mp h1
    simp only [Rbar] at h19 ⊢
    rw [hb0_eq] at h19
    have h1mR : 1 - Runder (1 / σ) (s0Of d σ) (s1Of u σ) = 2 * d / (1 + d) := by
      have hden_pos : 0 < Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2) := by
        rw [← hγdR_eq, ← hαd_eq]; linarith
      have hR1 : 1 + Runder (1 / σ) (s0Of d σ) (s1Of u σ) ≠ 0 := by
        rw [hRu_eq]
        have : 0 ≤ (τP d σ - geWOf u σ + 5 * ((d1Of u σ - d) / 2)) /
            (Φ u - τM d σ + 5 * ((d1Of u σ - d) / 2)) := by
          rw [← hγdW_eq, ← hαd_eq, ← hγdR_eq]; exact div_nonneg (by linarith) (by linarith)
        linarith
      have h1d : 1 + d ≠ 0 := by linarith
      field_simp [hR1, h1d] at h19 ⊢
      linarith
    rw [h1mR, hb1_eq, hA_eq]
    unfold F2
    constructor <;> intro h <;> linarith
  constructor
  · intro heq
    have h1 := hF1_eq.mpr heq.2.2.2.1
    exact ⟨h1, (hF2_eq h1).mpr heq.2.2.2.2⟩
  · intro ⟨h1, h2⟩
    exact ⟨hσe_pos, hs0_pos, hlt, hF1_eq.mp h1, (hF2_eq h1).mp h2⟩

/-- Uniform bound on `|φ(σ ± a/σ) - κ(d)^∓1 * φ(σ)|` via `exp(-a²/(2σ²))`. -/
lemma φ_shift_ratio {d σ : ℝ} (hσ : 0 < σ) :
    φ (σ - Real.artanh d / σ) = κ d * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) ∧
    φ (σ + Real.artanh d / σ) = (κ d)⁻¹ * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) := by
  unfold φ κ
  have h1 : -((σ - Real.artanh d / σ) ^ 2) / 2 =
      Real.artanh d + -(σ ^ 2) / 2 + -(Real.artanh d ^ 2 / (2 * σ ^ 2)) := by
    field_simp [hσ.ne']; ring
  have h2 : -((σ + Real.artanh d / σ) ^ 2) / 2 =
      -Real.artanh d + -(σ ^ 2) / 2 + -(Real.artanh d ^ 2 / (2 * σ ^ 2)) := by
    field_simp [hσ.ne']; ring
  constructor
  · rw [h1, Real.exp_add, Real.exp_add]; ring
  · rw [h2, Real.exp_add, Real.exp_add, Real.exp_neg]; ring

/-- Uniform bound: `τM d σ` and `τP d σ` are `O(φ(σ) / σ)` on `d ∈ [0, 1/10]`, `σ ≥ 4`. -/
lemma τ_upper_bounds {d σ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10) (hσ : 4 ≤ σ) :
    τM d σ ≤ 4 * φ σ / σ ∧ τP d σ ≤ 2 * φ σ / σ := by
  have hσ_pos : 0 < σ := by linarith
  have ha_nn : 0 ≤ Real.artanh d := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have : 1 ≤ (1 + d) / (1 - d) := by rw [one_le_div (by linarith)]; linarith
    exact mul_nonneg (by norm_num) (Real.log_nonneg this)
  have ha_le : Real.artanh d ≤ 1 / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have hq : (1 + d) / (1 - d) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hlog : Real.log ((1 + d) / (1 - d)) ≤ 1 := by
      calc Real.log ((1 + d) / (1 - d)) ≤ Real.log 2 :=
            Real.log_le_log (div_pos (by linarith) (by linarith)) hq
        _ ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
    linarith
  have hκ_le : κ d ≤ 2 := by
    unfold κ
    calc Real.exp (Real.artanh d) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ha_le
      _ ≤ 2 := by
          have h := Real.exp_one_lt_d9
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hκinv_le : (κ d)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; unfold κ; exact Real.one_le_exp ha_nn
  have hexp_le1 : Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.artanh d ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  have ⟨hsM, hsP⟩ := φ_shift_ratio (d := d) hσ_pos
  constructor
  · have hx : σ / 2 ≤ σ - Real.artanh d / σ := by
      have : Real.artanh d / σ ≤ 1 / 2 := by rw [div_le_iff₀ hσ_pos]; linarith
      linarith
    have hx_pos : 0 < σ - Real.artanh d / σ := by linarith
    have hm := Φ_neg_lt_div (σ - Real.artanh d / σ) hx_pos
    have harg : Real.artanh d / σ - σ = -(σ - Real.artanh d / σ) := by ring
    unfold τM; rw [harg]
    calc Φ (-(σ - Real.artanh d / σ))
        ≤ φ (σ - Real.artanh d / σ) / (σ - Real.artanh d / σ) := hm.le
      _ ≤ φ (σ - Real.artanh d / σ) / (σ / 2) :=
          div_le_div_of_nonneg_left (φ_pos _).le (by linarith) hx
      _ = 2 * φ (σ - Real.artanh d / σ) / σ := by ring
      _ = 2 * (κ d * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) / σ := by rw [hsM]
      _ ≤ 2 * (2 * φ σ * 1) / σ := by
          apply div_le_div_of_nonneg_right _ hσ_pos.le
          have h1 : κ d * φ σ ≤ 2 * φ σ := mul_le_mul_of_nonneg_right hκ_le (φ_pos σ).le
          have h2 : κ d * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) ≤ 2 * φ σ * 1 :=
            mul_le_mul h1 hexp_le1 (Real.exp_pos _).le (mul_nonneg (by norm_num) (φ_pos σ).le)
          linarith
      _ = 4 * φ σ / σ := by ring
  · have hx : σ ≤ σ + Real.artanh d / σ := by
      have : 0 ≤ Real.artanh d / σ := div_nonneg ha_nn hσ_pos.le
      linarith
    have hx_pos : 0 < σ + Real.artanh d / σ := by linarith
    have hm := Φ_neg_lt_div (σ + Real.artanh d / σ) hx_pos
    have harg : -Real.artanh d / σ - σ = -(σ + Real.artanh d / σ) := by ring
    unfold τP; rw [harg]
    calc Φ (-(σ + Real.artanh d / σ))
        ≤ φ (σ + Real.artanh d / σ) / (σ + Real.artanh d / σ) := hm.le
      _ ≤ φ (σ + Real.artanh d / σ) / σ :=
          div_le_div_of_nonneg_left (φ_pos _).le hσ_pos hx
      _ = ((κ d)⁻¹ * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) / σ := by rw [hsP]
      _ ≤ (1 * φ σ * 1) / σ := by
          apply div_le_div_of_nonneg_right _ hσ_pos.le
          have h1 : (κ d)⁻¹ * φ σ ≤ 1 * φ σ := mul_le_mul_of_nonneg_right hκinv_le (φ_pos σ).le
          exact mul_le_mul h1 hexp_le1 (Real.exp_pos _).le (mul_nonneg (by norm_num) (φ_pos σ).le)
      _ ≤ 2 * φ σ / σ := by
          apply div_le_div_of_nonneg_right _ hσ_pos.le
          linarith [φ_pos σ]

/-- Uniform super-exponential tail bounds on `u ∈ [-2, 1]`, `σ ≥ 4`. -/
lemma superexp_bounds {u σ : ℝ} (hu : -2 ≤ u) (hσ : 4 ≤ σ) :
    0 < 1 - b1Of u σ ∧ 1 - b1Of u σ ≤ Real.exp (-(σ ^ 2)) ∧
    0 < 1 - d1Of u σ ∧ 1 - d1Of u σ ≤ 2 * Real.exp (-(σ ^ 2)) ∧
    0 < geWOf u σ ∧ geWOf u σ ≤ Real.exp (-(σ ^ 2)) := by
  have hσ_pos : 0 < σ := by linarith
  have hsu : σ / 2 ≤ σ + u := by linarith
  have h2s : σ ^ 2 ≤ 2 * σ * (σ + u) := by
    have := mul_le_mul_of_nonneg_left hsu (show 0 ≤ 2 * σ by linarith)
    linarith
  have h1mb : 1 - b1Of u σ ≤ Real.exp (-(σ ^ 2)) := by
    unfold b1Of
    have he : 0 < Real.exp (-(2 * σ * (σ + u))) := Real.exp_pos _
    have hden : 1 < 1 + Real.exp (-(2 * σ * (σ + u))) := by linarith
    have heq : 1 - 1 / (1 + Real.exp (-(2 * σ * (σ + u)))) =
        Real.exp (-(2 * σ * (σ + u))) / (1 + Real.exp (-(2 * σ * (σ + u)))) := by
      field_simp [(show 1 + Real.exp (-(2 * σ * (σ + u))) ≠ 0 by linarith)]; ring
    rw [heq]
    calc Real.exp (-(2 * σ * (σ + u))) / (1 + Real.exp (-(2 * σ * (σ + u))))
        ≤ Real.exp (-(2 * σ * (σ + u))) := div_le_self he.le hden.le
      _ ≤ Real.exp (-(σ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
  have h1mb_pos : 0 < 1 - b1Of u σ := by
    unfold b1Of
    have he : 0 < Real.exp (-(2 * σ * (σ + u))) := Real.exp_pos _
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h1md_pos : 0 < 1 - d1Of u σ := by unfold d1Of; linarith
  have h1md_le : 1 - d1Of u σ ≤ 2 * Real.exp (-(σ ^ 2)) := by unfold d1Of; linarith
  have hgeW_pos : 0 < geWOf u σ := Φ_pos _
  have hgeW_le : geWOf u σ ≤ Real.exp (-(σ ^ 2)) := by
    unfold geWOf
    have hx : (3 / 2 : ℝ) * σ ≤ 2 * σ + u := by linarith
    have hx_pos : 0 < 2 * σ + u := by linarith
    have hm := Φ_neg_lt_div (2 * σ + u) hx_pos
    have hφ_le : φ (2 * σ + u) / (2 * σ + u) ≤ Real.exp (-(σ ^ 2)) := by
      unfold φ
      have hc_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      have hx_ge1 : (1 : ℝ) ≤ 2 * σ + u := by linarith
      have hexp_le : Real.exp (-((2 * σ + u) ^ 2) / 2) ≤ Real.exp (-(σ ^ 2)) := by
        rw [Real.exp_le_exp]
        have hsq : ((3 / 2 : ℝ) * σ) ^ 2 ≤ (2 * σ + u) ^ 2 := by nlinarith
        nlinarith
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 * σ + u) ^ 2) / 2) / (2 * σ + u)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 * σ + u) ^ 2) / 2) :=
            div_le_self (by positivity) hx_ge1
        _ ≤ 1 * Real.exp (-(σ ^ 2)) :=
            mul_le_mul hc_le hexp_le (Real.exp_pos _).le (by norm_num)
        _ = Real.exp (-(σ ^ 2)) := one_mul _
    exact le_trans hm.le hφ_le
  exact ⟨h1mb_pos, h1mb, h1md_pos, h1md_le, hgeW_pos, hgeW_le⟩

lemma Φ_neg_one_lt : Φ (-1) < 1 / 4 := by
  have hΦ1_gt : 3 / 4 < Φ 1 := by
    unfold Φ
    have hsplit : (∫ t in (0 : ℝ)..1, φ t) =
        (∫ t in (0 : ℝ)..(1 / 2), φ t) + ∫ t in (1 / 2 : ℝ)..1, φ t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (φ_continuous.intervalIntegrable 0 (1 / 2))
        (φ_continuous.intervalIntegrable (1 / 2) 1)).symm
    have hi1 : (1 / 2 : ℝ) * φ (1 / 2) ≤ ∫ t in (0 : ℝ)..(1 / 2), φ t := by
      have hle : ∀ t ∈ Icc (0 : ℝ) (1 / 2), φ (1 / 2) ≤ φ t := fun t ht => by
        unfold φ; apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]; have : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
        linarith
      calc (1 / 2 : ℝ) * φ (1 / 2) = ∫ _t in (0 : ℝ)..(1 / 2), φ (1 / 2) := by simp
        _ ≤ ∫ t in (0 : ℝ)..(1 / 2), φ t :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (φ_continuous.intervalIntegrable 0 (1 / 2)) hle
    have hi2 : (1 / 2 : ℝ) * φ 1 ≤ ∫ t in (1 / 2 : ℝ)..1, φ t := by
      have hle : ∀ t ∈ Icc (1 / 2 : ℝ) 1, φ 1 ≤ φ t := fun t ht => by
        unfold φ; apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_le_exp]; have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        linarith
      calc (1 / 2 : ℝ) * φ 1 = ∫ _t in (1 / 2 : ℝ)..1, φ 1 := by norm_num
        _ ≤ ∫ t in (1 / 2 : ℝ)..1, φ t :=
          intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (φ_continuous.intervalIntegrable (1 / 2) 1) hle
    have hsqrt : Real.sqrt (2 * Real.pi) < 26 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hexp1 : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
      have h := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp8 : Real.exp (1 / 8 : ℝ) < 12 / 10 := by
      have h := Real.exp_one_lt_d9
      have hpow : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : (12 / 10 : ℝ) ^ 8 > 3 := by norm_num
      by_contra hge; push Not at hge
      have : (12 / 10 : ℝ) ^ 8 ≤ Real.exp (1 / 8 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hge 8
      linarith
    have hφ1_gt : 22 / 100 < φ 1 := by
      unfold φ
      have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) := by positivity
      have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2) / 2) =
          (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [mul_inv, ← Real.exp_neg]; ring_nf
      rw [heq, lt_inv_comm₀ (by norm_num) hpos]
      have := mul_lt_mul'' hsqrt hexp1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      linarith
    have hφh_gt : 32 / 100 < φ (1 / 2) := by
      unfold φ
      have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 8 : ℝ) := by positivity
      have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 / 2 : ℝ) ^ 2) / 2) =
          (Real.sqrt (2 * Real.pi) * Real.exp (1 / 8 : ℝ))⁻¹ := by
        rw [mul_inv, ← Real.exp_neg]; ring_nf
      rw [heq, lt_inv_comm₀ (by norm_num) hpos]
      have := mul_lt_mul'' hsqrt hexp8 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      linarith
    linarith
  linarith [Φ_neg 1]

set_option maxHeartbeats 400000 in
/-- Narrowing lemma: on `K = [1/30, 1/10] × [-2, 1]`, every zero of `(F1, F2)` lies in
`K0 = [55/1000, 75/1000] × [-1, 0]` for all sufficiently large `σ`. -/
lemma narrow_to_K0 :
    ∃ σ₁ : ℝ, 10 ≤ σ₁ ∧ ∀ (σ d u : ℝ), σ₁ ≤ σ →
      d ∈ Icc (1 / 30 : ℝ) (1 / 10) → u ∈ Icc (-2 : ℝ) 1 →
      F1 d u σ = 0 → F2 d u σ = 0 →
      d ∈ Icc (55 / 1000 : ℝ) (75 / 1000) ∧ u ∈ Icc (-1 : ℝ) 0 := by
  have herr1 : ∀ᶠ σ : ℝ in atTop, 4 * φ σ / σ < 1 / 10000 := by
    have hlim : Tendsto (fun σ : ℝ => 4 * φ σ / σ) atTop (𝓝 0) := by
      have h := (φ_tendsto_atTop.const_mul 4).div_atTop tendsto_id
      simpa using h
    exact (tendsto_order.mp hlim).2 (1 / 10000) (by norm_num)
  have herr2 : ∀ᶠ σ : ℝ in atTop, Real.exp (-(σ ^ 2)) < 1 / 10000 := by
    have hlim : Tendsto (fun σ : ℝ => Real.exp (-(σ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    exact (tendsto_order.mp hlim).2 (1 / 10000) (by norm_num)
  have hall : ∀ᶠ σ : ℝ in atTop, 10 ≤ σ ∧ 4 * φ σ / σ < 1 / 10000 ∧ Real.exp (-(σ ^ 2)) < 1 / 10000 := by
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), herr1, herr2] with σ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Filter.eventually_atTop.mp hall with ⟨σ₁, hσ₁⟩
  refine ⟨σ₁, (hσ₁ σ₁ le_rfl).1, fun σ d u hσ ⟨hd_lo, hd_hi⟩ ⟨hu_lo, hu_hi⟩ hF1 hF2 => ?_⟩
  have ⟨hσ10, hτ_bd, hexp_bd⟩ := hσ₁ σ hσ
  have ⟨hτM_le, hτP_le⟩ := τ_upper_bounds (d := d) (σ := σ) (by linarith) hd_hi (by linarith)
  have ⟨h1mb_p, h1mb_le, h1md_p, h1md_le, hgeW_p, hgeW_le⟩ := superexp_bounds (u := u) (σ := σ) hu_lo (by linarith)
  have hτM_p : 0 < τM d σ := Φ_pos _
  have hτP_p : 0 < τP d σ := Φ_pos _
  -- Bound |Φ u - 5 * d| < 1/100 from F1 = 0
  have hΦu_close : |Φ u - 5 * d| < 1 / 100 := by
    unfold F1 at hF1
    have hlin : (1 - d) * (Φ u - 5 * d) =
        (1 - d) * τM d σ + (1 + d) * (τP d σ - geWOf u σ) - 5 * d * (1 - d1Of u σ) := by
      linarith
    have h1md : (9 / 10 : ℝ) ≤ 1 - d := by linarith
    have habs : (1 - d) * |Φ u - 5 * d| < 9 / 1000 := by
      rw [← abs_of_nonneg (show 0 ≤ 1 - d by linarith), ← abs_mul, hlin]
      rw [abs_lt]
      have h1 : (1 - d) * τM d σ ≤ 1 / 10000 :=
        calc (1 - d) * τM d σ ≤ 1 * (1 / 10000) :=
              mul_le_mul (by linarith) (by linarith) hτM_p.le (by norm_num)
          _ = 1 / 10000 := one_mul _
      have h2_le : 2 * φ σ / σ ≤ 4 * φ σ / σ :=
        div_le_div_of_nonneg_right (by linarith [φ_pos σ]) (by linarith)
      have h2 : (1 + d) * τP d σ ≤ 2 / 10000 :=
        calc (1 + d) * τP d σ ≤ 2 * (1 / 10000) :=
              mul_le_mul (by linarith) (le_trans hτP_le (le_trans h2_le hτ_bd.le)) hτP_p.le (by norm_num)
          _ = 2 / 10000 := by norm_num
      have h3 : (1 + d) * geWOf u σ ≤ 2 / 10000 :=
        calc (1 + d) * geWOf u σ ≤ 2 * (1 / 10000) :=
              mul_le_mul (by linarith) (by linarith) hgeW_p.le (by norm_num)
          _ = 2 / 10000 := by norm_num
      have h4 : 5 * d * (1 - d1Of u σ) ≤ 2 / 10000 :=
        calc 5 * d * (1 - d1Of u σ) ≤ 1 * (2 / 10000) :=
              mul_le_mul (by linarith) (by linarith) h1md_p.le (by norm_num)
          _ = 2 / 10000 := one_mul _
      constructor <;> linarith [mul_nonneg (show 0 ≤ 1 - d by linarith) hτM_p.le,
        mul_nonneg (show 0 ≤ 1 + d by linarith) hτP_p.le,
        mul_nonneg (show 0 ≤ 1 + d by linarith) hgeW_p.le,
        mul_nonneg (show 0 ≤ 5 * d by linarith) h1md_p.le]
    have : |Φ u - 5 * d| < 1 / 100 := by
      have : (9 / 10 : ℝ) * |Φ u - 5 * d| ≤ (1 - d) * |Φ u - 5 * d| :=
        mul_le_mul_of_nonneg_right h1md (abs_nonneg _)
      linarith
    exact this
  -- Bound |2d/(1+d) - (1-5d)/(6-5d)| < 1/100 from F2 = 0
  have hF2_close : |2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d)| < 1 / 100 := by
    unfold F2 at hF2
    set geR := 1 - Φ u
    set geW := geWOf u σ
    set ae := 1 - d1Of u σ / 2
    have hgeR_p : 0 < geR := by dsimp [geR]; linarith [Φ_lt_one u]
    have hgeR_lt : geR < 1 := by dsimp [geR]; linarith [Φ_pos u]
    have hden1_ge : 5 ≤ geR + geW + 10 * ae := by dsimp [ae]; linarith
    have hden2_ge : 5 ≤ 1 - 5 * d + 5 := by linarith
    have hden1_p : 0 < geR + geW + 10 * ae := by linarith
    have hden2_p : 0 < 6 - 5 * d := by linarith
    have hdiff_frac : |(geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)| < 8 / 1000 := by
      have heq : (geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d) =
          ((geR - (1 - 5 * d)) * 5 - geW * (7 - 10 * d) - (1 - 5 * d) * (10 * ae - 5)) /
          ((geR + geW + 10 * ae) * (6 - 5 * d)) := by
        field_simp [hden1_p.ne', hden2_p.ne']; ring
      rw [heq, abs_div, abs_of_pos (mul_pos hden1_p hden2_p), div_lt_iff₀ (mul_pos hden1_p hden2_p)]
      have hgeR_diff : |geR - (1 - 5 * d)| < 1 / 100 := by
        have : geR - (1 - 5 * d) = -(Φ u - 5 * d) := by dsimp [geR]; ring
        rw [this, abs_neg]; exact hΦu_close
      have hnum_bd : |(geR - (1 - 5 * d)) * 5 - geW * (7 - 10 * d) - (1 - 5 * d) * (10 * ae - 5)| < 2 / 10 := by
        rw [abs_lt] at hgeR_diff ⊢
        have hae_diff : 0 ≤ 10 * ae - 5 ∧ 10 * ae - 5 ≤ 10 * (1 / 10000) := by
          dsimp [ae]; constructor <;> linarith
        constructor <;> nlinarith
      have hden_ge : (25 : ℝ) ≤ (geR + geW + 10 * ae) * (6 - 5 * d) := by nlinarith
      linarith
    have hb1_diff : |(1 - b1Of u σ) * (2 * d / (1 + d))| < 1 / 1000 := by
      rw [abs_of_nonneg (mul_nonneg h1mb_p.le (div_nonneg (by linarith) (by linarith)))]
      have : 2 * d / (1 + d) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    have hsplit : 2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d) =
        (1 - b1Of u σ) * (2 * d / (1 + d)) +
        ((geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)) := by
      linarith
    rw [hsplit]
    calc |(1 - b1Of u σ) * (2 * d / (1 + d)) +
          ((geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d))|
        ≤ |(1 - b1Of u σ) * (2 * d / (1 + d))| +
          |(geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)| := abs_add_le _ _
      _ < 1 / 1000 + 8 / 1000 := by linarith
      _ < 1 / 100 := by norm_num
  -- Deduce d ∈ [55/1000, 75/1000] from quadratic sign!
  have hd_mem : d ∈ Icc (55 / 1000 : ℝ) (75 / 1000) := by
    have heq_q : 2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d) =
        -(5 * d ^ 2 - 16 * d + 1) / ((1 + d) * (6 - 5 * d)) := by
      have h1d : 1 + d ≠ 0 := by linarith
      have h6d : 6 - 5 * d ≠ 0 := by linarith
      rw [div_sub_div _ _ h1d h6d]
      congr 1; ring
    have hden_le : (1 + d) * (6 - 5 * d) ≤ 7 := by nlinarith
    have hden_pos : 0 < (1 + d) * (6 - 5 * d) := by nlinarith
    rw [heq_q, abs_div, abs_neg, abs_of_pos hden_pos, div_lt_iff₀ hden_pos] at hF2_close
    have hq_abs : |5 * d ^ 2 - 16 * d + 1| < 7 / 100 := by linarith
    rw [abs_lt] at hq_abs
    constructor
    · by_contra hlt; push Not at hlt
      have hd_diff : 0 < 55 / 1000 - d := by linarith
      have hfac : 0 < 16 - 5 * (d + 55 / 1000) := by linarith
      have hpoly : 5 * (55 / 1000 : ℝ) ^ 2 - 16 * (55 / 1000) + 1 < 5 * d ^ 2 - 16 * d + 1 := by
        have := mul_pos hd_diff hfac; linarith
      have hval : (7 / 100 : ℝ) < 5 * (55 / 1000) ^ 2 - 16 * (55 / 1000) + 1 := by norm_num
      linarith
    · by_contra hgt; push Not at hgt
      have hd_diff : 0 < d - 75 / 1000 := by linarith
      have hfac : 0 < 16 - 5 * (d + 75 / 1000) := by linarith
      have hpoly : 5 * d ^ 2 - 16 * d + 1 < 5 * (75 / 1000 : ℝ) ^ 2 - 16 * (75 / 1000) + 1 := by
        have := mul_pos hd_diff hfac; linarith
      have hval : 5 * (75 / 1000 : ℝ) ^ 2 - 16 * (75 / 1000) + 1 < -(7 / 100) := by norm_num
      linarith
  -- Deduce u ∈ [-1, 0] from Φ u ∈ [1/4, 2/5] (since 5*d ∈ [0.275, 0.375] and |Φu - 5d| < 0.01)
  have hΦu_lo : (1 / 4 : ℝ) < Φ u := by
    rw [abs_lt] at hΦu_close; linarith [hd_mem.1]
  have hΦu_hi : Φ u < (1 / 2 : ℝ) := by
    rw [abs_lt] at hΦu_close; linarith [hd_mem.2]
  have hΦ_m1 : Φ (-1) < 1 / 4 := Φ_neg_one_lt
  have hu_ge : -1 ≤ u := by
    by_contra hlt; push Not at hlt
    linarith [Φ_strictMono hlt]
  have hu_le : u ≤ 0 := by
    by_contra hgt; push Not at hgt
    linarith [Φ_strictMono hgt, Φ_zero]
  exact ⟨hd_mem, ⟨hu_ge, hu_le⟩⟩

end YeDarkPoolsFull

/-! ## Module 4: Existence, Uniqueness, and Strict Monotonicity in `σ_e` -/

namespace YeDarkPoolsFull

open Filter Topology MeasureTheory intervalIntegral Set Real

/-- Helper: exact derivative of `b1Of u σ` and `d1Of u σ` and `geWOf u σ` in `u` and `σ`. -/
lemma hasDerivAt_b1Of_u (u σ : ℝ) :
    HasDerivAt (fun v => b1Of v σ) (2 * σ * b1Of u σ * (1 - b1Of u σ)) u := by
  have heq : (fun v : ℝ => b1Of v σ) = fun v : ℝ => (1 + Real.exp (-(2 * σ * (σ + v))))⁻¹ := by
    funext v; unfold b1Of; exact one_div _
  rw [heq]
  set E := Real.exp (-(2 * σ * (σ + u)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hden : 1 + E ≠ 0 := by linarith
  have hlin : HasDerivAt (fun v : ℝ => -(2 * σ * (σ + v))) (-(2 * σ)) u := by
    have h1 : HasDerivAt (fun v : ℝ => σ + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add σ
    have h2 := h1.const_mul (2 * σ)
    convert h2.neg using 1; ring
  have hexp := (Real.hasDerivAt_exp _).comp u hlin
  have hd := hexp.const_add 1
  have hinv := hd.inv hden
  have hval : -(E * -(2 * σ)) / (1 + E) ^ 2 = 2 * σ * b1Of u σ * (1 - b1Of u σ) := by
    unfold b1Of
    field_simp [hden]; ring
  rw [← hval]
  exact hinv

lemma hasDerivAt_b1Of_σ (u σ : ℝ) :
    HasDerivAt (fun t => b1Of u t) ((4 * σ + 2 * u) * b1Of u σ * (1 - b1Of u σ)) σ := by
  have heq : (fun t : ℝ => b1Of u t) = fun t : ℝ => (1 + Real.exp (-(2 * t * (t + u))))⁻¹ := by
    funext t; unfold b1Of; exact one_div _
  rw [heq]
  set E := Real.exp (-(2 * σ * (σ + u)))
  have hE_pos : 0 < E := Real.exp_pos _
  have hden : 1 + E ≠ 0 := by linarith
  have harg : HasDerivAt (fun t : ℝ => -(2 * t * (t + u))) (-(4 * σ + 2 * u)) σ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 σ := by
      simpa using (hasDerivAt_id σ).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ => t + u) 1 σ := by
      simpa using (hasDerivAt_id σ).add_const u
    convert (h1.mul h2).neg using 1; ring
  have hexp := (Real.hasDerivAt_exp _).comp σ harg
  have hd := hexp.const_add 1
  have hinv := hd.inv hden
  have hval : -(E * -(4 * σ + 2 * u)) / (1 + E) ^ 2 =
      (4 * σ + 2 * u) * b1Of u σ * (1 - b1Of u σ) := by
    unfold b1Of
    have : Real.exp (-(2 * σ * (σ + u))) = E := rfl
    rw [this]
    field_simp [hden]; ring
  rw [← hval]
  exact hinv

lemma hasDerivAt_geWOf_u (u σ : ℝ) :
    HasDerivAt (fun v => geWOf v σ) (-φ (2 * σ + u)) u := by
  unfold geWOf
  have h := hasDerivAt_Φ_aff (-1) (-(2 * σ)) u
  have heq : (fun v : ℝ => Φ (-(2 * σ + v))) = fun v : ℝ => Φ (-1 * v + -(2 * σ)) := by
    funext v; congr 1; ring
  rw [heq]
  convert h using 1
  rw [show -1 * u + -(2 * σ) = -(2 * σ + u) by ring, φ_neg]
  ring

lemma hasDerivAt_geWOf_σ (u σ : ℝ) :
    HasDerivAt (fun t => geWOf u t) (-2 * φ (2 * σ + u)) σ := by
  unfold geWOf
  have h := hasDerivAt_Φ_aff (-2) (-u) σ
  have heq : (fun t : ℝ => Φ (-(2 * t + u))) = fun t : ℝ => Φ (-2 * t + -u) := by
    funext t; congr 1; ring
  rw [heq]
  convert h using 1
  rw [show -2 * σ + -u = -(2 * σ + u) by ring, φ_neg]
  ring

lemma hasDerivAt_τM_σ {d σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => τM d t) (-(1 + Real.artanh d / σ ^ 2) * φ (σ - Real.artanh d / σ)) σ := by
  unfold τM
  have harg : HasDerivAt (fun t : ℝ => Real.artanh d / t - t) (-(1 + Real.artanh d / σ ^ 2)) σ := by
    have h1 := (hasDerivAt_const σ (Real.artanh d)).div (hasDerivAt_id σ) hσ.ne'
    have h2 := h1.sub (hasDerivAt_id σ)
    have hfun : (fun t : ℝ => Real.artanh d / t - t) = (fun x => Real.artanh d) / id - id := by
      funext t; rfl
    rw [hfun]
    have hv : (0 * id σ - Real.artanh d * 1) / id σ ^ 2 - 1 = -(1 + Real.artanh d / σ ^ 2) := by
      simp only [id]; field_simp [hσ.ne']; ring
    rw [← hv]
    exact h2
  have hcomp := (hasDerivAt_Φ _).comp σ harg
  have hval : φ (Real.artanh d / σ - σ) * -(1 + Real.artanh d / σ ^ 2) =
      -(1 + Real.artanh d / σ ^ 2) * φ (σ - Real.artanh d / σ) := by
    rw [show Real.artanh d / σ - σ = -(σ - Real.artanh d / σ) by ring, φ_neg]; ring
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_τP_σ {d σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun t => τP d t) (-(1 - Real.artanh d / σ ^ 2) * φ (σ + Real.artanh d / σ)) σ := by
  unfold τP
  have harg : HasDerivAt (fun t : ℝ => -Real.artanh d / t - t) (-(1 - Real.artanh d / σ ^ 2)) σ := by
    have h1 := (hasDerivAt_const σ (-Real.artanh d)).div (hasDerivAt_id σ) hσ.ne'
    have h2 := h1.sub (hasDerivAt_id σ)
    have hfun : (fun t : ℝ => -Real.artanh d / t - t) = (fun x => -Real.artanh d) / id - id := by
      funext t; rfl
    rw [hfun]
    have hv : (0 * id σ - -Real.artanh d * 1) / id σ ^ 2 - 1 = -(1 - Real.artanh d / σ ^ 2) := by
      simp only [id]; field_simp [hσ.ne']; ring
    rw [← hv]
    exact h2
  have hcomp := (hasDerivAt_Φ _).comp σ harg
  have hval : φ (-Real.artanh d / σ - σ) * -(1 - Real.artanh d / σ ^ 2) =
      -(1 - Real.artanh d / σ ^ 2) * φ (σ + Real.artanh d / σ) := by
    rw [show -Real.artanh d / σ - σ = -(σ + Real.artanh d / σ) by ring, φ_neg]; ring
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_τM_d {d σ : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    HasDerivAt (fun x => τM x σ) ((1 / (σ * (1 - d ^ 2))) * φ (σ - Real.artanh d / σ)) d := by
  unfold τM
  have harg : HasDerivAt (fun x : ℝ => Real.artanh x / σ - σ) (1 / (σ * (1 - d ^ 2))) d := by
    have h1 := ((hasDerivAt_artanh_real hd0 hd1).div_const σ).sub_const σ
    have hv : 1 / (1 - d ^ 2) / σ = 1 / (σ * (1 - d ^ 2)) := by
      rw [div_div]; congr 1; ring
    rw [hv] at h1
    exact h1
  have hcomp := (hasDerivAt_Φ _).comp d harg
  have hval : φ (Real.artanh d / σ - σ) * (1 / (σ * (1 - d ^ 2))) =
      1 / (σ * (1 - d ^ 2)) * φ (σ - Real.artanh d / σ) := by
    rw [show Real.artanh d / σ - σ = -(σ - Real.artanh d / σ) by ring, φ_neg]; ring
  rw [hval] at hcomp
  exact hcomp

lemma hasDerivAt_τP_d {d σ : ℝ} (hd0 : -1 < d) (hd1 : d < 1) :
    HasDerivAt (fun x => τP x σ) (-(1 / (σ * (1 - d ^ 2))) * φ (σ + Real.artanh d / σ)) d := by
  unfold τP
  have harg : HasDerivAt (fun x : ℝ => -Real.artanh x / σ - σ) (-(1 / (σ * (1 - d ^ 2)))) d := by
    have h1 := (((hasDerivAt_artanh_real hd0 hd1).neg).div_const σ).sub_const σ
    have hv : -(1 / (1 - d ^ 2)) / σ = -(1 / (σ * (1 - d ^ 2))) := by
      rw [neg_div, div_div]; congr 2; ring
    rw [hv] at h1
    exact h1
  have hcomp := (hasDerivAt_Φ _).comp d harg
  have hval : φ (-Real.artanh d / σ - σ) * -(1 / (σ * (1 - d ^ 2))) =
      -(1 / (σ * (1 - d ^ 2))) * φ (σ + Real.artanh d / σ) := by
    rw [show -Real.artanh d / σ - σ = -(σ + Real.artanh d / σ) by ring, φ_neg]; ring
  rw [hval] at hcomp
  exact hcomp

/-- Simple bound `σ * exp(-σ²) ≤ 1000⁻¹ * φ σ` for large `σ`. -/
lemma eventually_superexp_lt_φ :
    ∀ᶠ σ : ℝ in atTop,
      10 ≤ σ ∧
      4 * φ σ / σ < 1 / 10000 ∧
      Real.exp (-(σ ^ 2)) < 1 / 10000 ∧
      σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * φ σ ∧
      φ (2 * σ - 2) < 1 / 10000 * φ σ ∧
      1 / σ ^ 2 < 1 / 100 ∧
      Real.exp (-(1 / (2 * σ ^ 2))) > 99 / 100 := by
  have h1 : ∀ᶠ σ : ℝ in atTop, 4 * φ σ / σ < 1 / 10000 :=
    (tendsto_order.mp (by simpa using (φ_tendsto_atTop.const_mul 4).div_atTop tendsto_id)).2 _ (by norm_num)
  have h2 : ∀ᶠ σ : ℝ in atTop, Real.exp (-(σ ^ 2)) < 1 / 10000 :=
    (tendsto_order.mp (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))).2 _ (by norm_num)
  have h3 : ∀ᶠ σ : ℝ in atTop, σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * φ σ := by
    have hlim : Tendsto (fun σ : ℝ => Real.sqrt (2 * Real.pi) * (σ * Real.exp (-(σ ^ 2 / 2)))) atTop (𝓝 0) := by
      have hmul : Tendsto (fun σ : ℝ => σ * Real.exp (-(σ ^ 2 / 2))) atTop (𝓝 0) := by
        have hbd : ∀ᶠ σ : ℝ in atTop, ‖σ * Real.exp (-(σ ^ 2 / 2))‖ ≤ Real.exp (-σ) := by
          filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with σ hσ
          have hσp : 0 < σ := by linarith
          rw [Real.norm_of_nonneg (by positivity)]
          have h1e : σ ≤ Real.exp σ := by linarith [Real.add_one_le_exp σ]
          calc σ * Real.exp (-(σ ^ 2 / 2))
              ≤ Real.exp σ * Real.exp (-(σ ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_right h1e (Real.exp_pos _).le
            _ = Real.exp (σ - σ ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (-σ) := by rw [Real.exp_le_exp]; nlinarith
        exact squeeze_zero_norm' hbd (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      simpa using hmul.const_mul (Real.sqrt (2 * Real.pi))
    filter_upwards [(tendsto_order.mp hlim).2 (1 / 10000) (by norm_num)] with σ hσ
    unfold φ
    have hsqrt_p : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsplit : Real.exp (-(σ ^ 2)) = Real.exp (-(σ ^ 2 / 2)) * Real.exp (-(σ ^ 2) / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hmul : Real.sqrt (2 * Real.pi) * (σ * Real.exp (-(σ ^ 2 / 2))) * Real.exp (-(σ ^ 2) / 2) <
        (1 / 10000) * Real.exp (-(σ ^ 2) / 2) :=
      mul_lt_mul_of_pos_right hσ (Real.exp_pos _)
    have hdiv := div_lt_div_of_pos_right hmul hsqrt_p
    field_simp [hsqrt_p.ne'] at hdiv ⊢
    exact hdiv
  have h4 : ∀ᶠ σ : ℝ in atTop, φ (2 * σ - 2) < 1 / 10000 * φ σ := by
    have hlim : Tendsto (fun σ : ℝ => Real.exp (-(σ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), (tendsto_order.mp hlim).2 (1 / 10000) (by norm_num)]
      with σ hσ hexp
    unfold φ
    have hc_p : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi); positivity
    have he : Real.exp (-((2 * σ - 2) ^ 2) / 2) ≤ Real.exp (-(σ ^ 2)) * Real.exp (-(σ ^ 2) / 2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((2 * σ - 2) ^ 2) / 2)
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(σ ^ 2)) * Real.exp (-(σ ^ 2) / 2)) :=
          mul_le_mul_of_nonneg_left he hc_p.le
      _ < (Real.sqrt (2 * Real.pi))⁻¹ * ((1 / 10000) * Real.exp (-(σ ^ 2) / 2)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hexp (Real.exp_pos _)) hc_p
      _ = 1 / 10000 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(σ ^ 2) / 2)) := by ring
  have h5 : ∀ᶠ σ : ℝ in atTop, 1 / σ ^ 2 < 1 / 100 := by
    filter_upwards [Filter.eventually_ge_atTop (11 : ℝ)] with σ hσ
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h6 : ∀ᶠ σ : ℝ in atTop, Real.exp (-(1 / (2 * σ ^ 2))) > 99 / 100 := by
    filter_upwards [Filter.eventually_ge_atTop (11 : ℝ)] with σ hσ
    have h1x : 1 - 1 / (2 * σ ^ 2) ≤ Real.exp (-(1 / (2 * σ ^ 2))) := by
      linarith [Real.add_one_le_exp (-(1 / (2 * σ ^ 2)))]
    have hsmall : 1 / (2 * σ ^ 2) < 1 / 100 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  filter_upwards [Filter.eventually_ge_atTop (10 : ℝ), h1, h2, h3, h4, h5, h6]
    with σ a b c d e f g
  exact ⟨a, b, c, d, e, f, g⟩

set_option maxHeartbeats 400000 in
/-- Derivative of `F2` with respect to `u` is strictly positive on `K0 := [55/1000, 75/1000] × [-1, 0]`
for large `σ`. -/
lemma F2_deriv_u_lower {d u σ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10)
    (hu0 : -1 ≤ u) (hu1 : u ≤ 0)
    (hσ10 : 10 ≤ σ)
    (hsuper : σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * φ σ)
    (hgeW_bd : geWOf u σ ≤ Real.exp (-(σ ^ 2)))
    (h1md_bd : 1 - d1Of u σ ≤ 2 * Real.exp (-(σ ^ 2)))
    (h1mb_bd : 1 - b1Of u σ ≤ Real.exp (-(σ ^ 2)))
    (hφ_geW : φ (2 * σ + u) < 1 / 10000 * φ σ) :
    ∃ deriv_u : ℝ, HasDerivAt (fun v => F2 d v σ) deriv_u u ∧
      (2 / 100 : ℝ) < deriv_u ∧ deriv_u < (1 / 10 : ℝ) := by
  have hφ_lo : 22 / 100 < φ u := by
    have h1 : φ 1 ≤ φ u := by
      unfold φ; apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp]; have : u ^ 2 ≤ 1 := by nlinarith
      linarith
    have hφ1 : 22 / 100 < φ 1 := by
      unfold φ
      have hsqrt : Real.sqrt (2 * Real.pi) < 26 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
      have hexp1 : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) := by positivity
      have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2) / 2) =
          (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [mul_inv, ← Real.exp_neg]; ring_nf
      rw [heq, lt_inv_comm₀ (by norm_num) hpos]
      have := mul_lt_mul'' hsqrt hexp1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
      linarith
    linarith
  have hφ_hi : φ u ≤ 4 / 10 := by
    unfold φ
    have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_d2]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
    have he : Real.exp (-(u ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)
        ≤ (2 / 5) * 1 := mul_le_mul hinv he (Real.exp_pos _).le (by norm_num)
      _ = 4 / 10 := by norm_num
  have hφσ_le : φ σ ≤ 4 / 10 := by
    unfold φ
    have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [Real.pi_gt_d2]
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
      rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
    have he : Real.exp (-(σ ^ 2) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(σ ^ 2) / 2)
        ≤ (2 / 5) * 1 := mul_le_mul hinv he (Real.exp_pos _).le (by norm_num)
      _ = 4 / 10 := by norm_num
  -- Compute exact HasDerivAt of F2 in u
  set geR := 1 - Φ u
  set geW := geWOf u σ
  set b1 := b1Of u σ
  set d1 := d1Of u σ
  set N := geR - geW
  set De := geR + geW + 10 * (1 - d1 / 2)
  set db1 := 2 * σ * b1 * (1 - b1)
  set dgeW := -φ (2 * σ + u)
  set dN := -φ u - dgeW
  set dDe := -φ u + dgeW - 10 * db1
  have hgeR_p : 0 < geR := by dsimp [geR]; linarith [Φ_lt_one u]
  have hgeR_lt : geR < 1 := by dsimp [geR]; linarith [Φ_pos u]
  have hgeW_p : 0 < geW := Φ_pos _
  have hb1_p : 0 < b1 := by unfold b1 b1Of; positivity
  have hb1_lt : b1 < 1 := by
    unfold b1 b1Of; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + u)))]
  have h1md1_p : 0 < 1 - d1 := by unfold d1 d1Of; linarith
  have hDe_ge : 5 < De := by dsimp [De, d1, d1Of]; linarith
  have hDe_le : De < 7 := by
    dsimp [De]
    have : 1 - d1 / 2 ≤ 1 / 2 + Real.exp (-(σ ^ 2)) := by linarith
    have he1 : Real.exp (-(σ ^ 2)) < 1 / 100 := by
      have : σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * (4 / 10) := by linarith
      nlinarith
    linarith
  have hd_eq : HasDerivAt (fun v => F2 d v σ)
      (db1 * (2 * d / (1 + d)) - (dN * De - N * dDe) / De ^ 2) u := by
    have hdb1 : HasDerivAt (fun v => b1Of v σ) db1 u := hasDerivAt_b1Of_u u σ
    have hdd1 : HasDerivAt (fun v => d1Of v σ) (2 * db1) u := by
      unfold d1Of; convert (hdb1.const_mul 2).sub_const 1 using 1
    have hdgeR : HasDerivAt (fun v => 1 - Φ v) (-φ u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_Φ u) using 1; ring
    have hdgeW : HasDerivAt (fun v => geWOf v σ) dgeW u := hasDerivAt_geWOf_u u σ
    have hdN : HasDerivAt (fun v => 1 - Φ v - geWOf v σ) dN u := hdgeR.sub hdgeW
    have hdDe : HasDerivAt (fun v => 1 - Φ v + geWOf v σ + 10 * (1 - d1Of v σ / 2)) dDe u := by
      have hterm : HasDerivAt (fun v => 10 * (1 - d1Of v σ / 2)) (-(10 * db1)) u := by
        have := ((hasDerivAt_const u (1 : ℝ)).sub (hdd1.div_const 2)).const_mul 10
        have hv : 10 * (0 - 2 * db1 / 2) = -(10 * db1) := by ring
        rw [hv] at this
        exact this
      exact (hdgeR.add hdgeW).add hterm
    exact (hdb1.mul_const (2 * d / (1 + d))).sub (hdN.div hdDe (by linarith))
  -- Bounds on error derivatives
  have hdb1_pos : 0 < db1 := mul_pos (mul_pos (by linarith) hb1_p) (by linarith)
  have hdb1_bd : db1 < 2 / 10000 * φ σ := by
    dsimp [db1]; nlinarith [mul_le_mul_of_nonneg_left h1mb_bd (show 0 ≤ 2 * σ * b1 by nlinarith)]
  have hφW_bd : |dgeW| < 1 / 10000 * φ σ := by
    dsimp [dgeW]; rw [abs_neg, abs_of_pos (φ_pos _)]; exact hφ_geW
  -- Main term: -(dN * De - N * dDe) / De² = (φ u * (De - N) + ...) / De²
  have hDe_sub_N : 5 ≤ De - N ∧ De - N < 6 := by
    dsimp [De, N]
    have : 0 ≤ 1 - d1 := by linarith
    have he1 : Real.exp (-(σ ^ 2)) < 1 / 100 := by
      have : σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * (4 / 10) := by linarith
      nlinarith
    constructor <;> linarith
  have hnum_eq : -(dN * De - N * dDe) =
      φ u * (De - N) + dgeW * (De + N) - 10 * N * db1 := by
    dsimp [dN, dDe]; ring
  have h2d_bd : 0 ≤ 2 * d / (1 + d) ∧ 2 * d / (1 + d) ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
  have hmain_lo : (2 / 100 : ℝ) < (φ u * (De - N) + dgeW * (De + N) - 10 * N * db1) / De ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have hdgeW_abs : -1 / 10000 < dgeW ∧ dgeW < 1 / 10000 := by
      rw [abs_lt] at hφW_bd; constructor <;> linarith
    have hdb1_sm : db1 < 1 / 10000 := by linarith
    have hDe_N_hi : De + N < 8 := by dsimp [N]; linarith
    have hN_hi : N < 1 := by dsimp [N]; linarith
    have hN_lo : 0 < N := by
      dsimp [N, geR]
      have : Φ u ≤ 1 / 2 := by linarith [Φ_strictMono.monotone hu1, Φ_zero]
      have : geW < 1 / 2 := by
        have he1 : Real.exp (-(σ ^ 2)) < 1 / 100 := by
          have : σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * (4 / 10) := by linarith
          nlinarith
        linarith
      linarith
    have hDe2 : De ^ 2 < 49 := by nlinarith
    have h1 : (22 / 100 : ℝ) * 5 < φ u * (De - N) := by nlinarith
    have h2 : -(1 / 1000 : ℝ) < dgeW * (De + N) := by nlinarith
    have h3 : 10 * N * db1 < 1 / 1000 := by nlinarith
    linarith
  have hmain_hi : (φ u * (De - N) + dgeW * (De + N) - 10 * N * db1) / De ^ 2 < 1 / 10 - 1 / 1000 := by
    rw [div_lt_iff₀ (by positivity)]
    have hdgeW_abs : -1 / 10000 < dgeW ∧ dgeW < 1 / 10000 := by
      rw [abs_lt] at hφW_bd; constructor <;> linarith
    have hN_lo : 0 < N := by
      dsimp [N, geR]
      have : Φ u ≤ 1 / 2 := by linarith [Φ_strictMono.monotone hu1, Φ_zero]
      have : geW < 1 / 2 := by
        have he1 : Real.exp (-(σ ^ 2)) < 1 / 100 := by
          have : σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * (4 / 10) := by linarith
          nlinarith
        linarith
      linarith
    have hDe_N_hi : De + N < 8 := by dsimp [N]; linarith
    have hDe2 : (25 : ℝ) < De ^ 2 := by
      have := mul_lt_mul'' hDe_ge hDe_ge (by norm_num) (by norm_num); linarith
    have h1 : φ u * (De - N) < (4 / 10 : ℝ) * 6 :=
      calc φ u * (De - N) ≤ (4 / 10) * (De - N) := mul_le_mul_of_nonneg_right hφ_hi (by linarith [hDe_sub_N.1])
        _ < (4 / 10) * 6 := mul_lt_mul_of_pos_left hDe_sub_N.2 (by norm_num)
    have h2 : dgeW * (De + N) < (1 / 10000 : ℝ) * 8 := by
      have ha : dgeW < 1 / 10000 := hdgeW_abs.2
      have hb : 0 < De + N := by linarith
      calc dgeW * (De + N) ≤ (1 / 10000) * (De + N) := mul_le_mul_of_nonneg_right ha.le hb.le
        _ < (1 / 10000) * 8 := mul_lt_mul_of_pos_left hDe_N_hi (by norm_num)
    have h3 : 0 ≤ 10 * N * db1 := mul_nonneg (mul_nonneg (by norm_num) hN_lo.le) hdb1_pos.le
    linarith only [hDe2, h1, h2, h3]
  refine ⟨db1 * (2 * d / (1 + d)) - (dN * De - N * dDe) / De ^ 2, hd_eq, ?_, ?_⟩
  · have : 0 ≤ db1 * (2 * d / (1 + d)) := mul_nonneg hdb1_pos.le h2d_bd.1
    rw [sub_eq_add_neg, ← neg_div, hnum_eq]; linarith
  · have hterm1 : db1 * (2 * d / (1 + d)) < 1 / 1000 := by
      have hdb1_sm : db1 < 1 / 10000 := by linarith only [hdb1_bd, hφσ_le]
      calc db1 * (2 * d / (1 + d)) ≤ db1 * 1 := mul_le_mul_of_nonneg_left h2d_bd.2 hdb1_pos.le
        _ = db1 := mul_one _
        _ < 1 / 1000 := by linarith only [hdb1_sm]
    rw [sub_eq_add_neg, ← neg_div, hnum_eq]; linarith only [hmain_hi, hterm1]

set_option maxHeartbeats 400000 in
/-- Narrowing to the tighter box `d ∈ [60/1000, 68/1000], u ∈ [-1, 0]` (so `F2(-1) < 0 < F2(0)`
follows directly from `Φ(-1) < 1/4` and `Φ(0) = 1/2`). -/
lemma narrow_to_box :
    ∃ σ₁ : ℝ, 10 ≤ σ₁ ∧ ∀ (σ d u : ℝ), σ₁ ≤ σ →
      d ∈ Icc (1 / 30 : ℝ) (1 / 10) → u ∈ Icc (-2 : ℝ) 1 →
      F1 d u σ = 0 → F2 d u σ = 0 →
      d ∈ Icc (60 / 1000 : ℝ) (68 / 1000) ∧ u ∈ Icc (-1 : ℝ) 0 := by
  rcases narrow_to_K0 with ⟨σ₀, hσ₀_ge, hnarrow⟩
  have herr1 : ∀ᶠ σ : ℝ in atTop, 4 * φ σ / σ < 1 / 10000 :=
    (tendsto_order.mp (by simpa using (φ_tendsto_atTop.const_mul 4).div_atTop tendsto_id)).2 _ (by norm_num)
  have herr2 : ∀ᶠ σ : ℝ in atTop, Real.exp (-(σ ^ 2)) < 1 / 10000 :=
    (tendsto_order.mp (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))))).2 _ (by norm_num)
  have hall : ∀ᶠ σ : ℝ in atTop, σ₀ ≤ σ ∧ 4 * φ σ / σ < 1 / 10000 ∧ Real.exp (-(σ ^ 2)) < 1 / 10000 := by
    filter_upwards [Filter.eventually_ge_atTop σ₀, herr1, herr2] with σ a b c
    exact ⟨a, b, c⟩
  rcases Filter.eventually_atTop.mp hall with ⟨σ₁, hσ₁⟩
  refine ⟨max σ₀ σ₁, le_trans hσ₀_ge (le_max_left _ _), fun σ d u hσ hdK huK hF1 hF2 => ?_⟩
  have hσ_ge0 : σ₀ ≤ σ := le_trans (le_max_left _ _) hσ
  have hσ_ge1 : σ₁ ≤ σ := le_trans (le_max_right _ _) hσ
  have ⟨hd0_mem, hu0_mem⟩ := hnarrow σ d u hσ_ge0 hdK huK hF1 hF2
  have ⟨_, hτ_bd, hexp_bd⟩ := hσ₁ σ hσ_ge1
  have ⟨hτM_le, hτP_le⟩ := τ_upper_bounds (d := d) (σ := σ) (by linarith [hdK.1]) hdK.2 (by linarith)
  have ⟨h1mb_p, h1mb_le, h1md_p, h1md_le, hgeW_p, hgeW_le⟩ := superexp_bounds (u := u) (σ := σ) huK.1 (by linarith)
  have hτM_p : 0 < τM d σ := Φ_pos _
  have hτP_p : 0 < τP d σ := Φ_pos _
  -- Tighter |Φ u - 5 * d| < 1/1000
  have hΦu_close : |Φ u - 5 * d| < 1 / 1000 := by
    unfold F1 at hF1
    have hlin : (1 - d) * (Φ u - 5 * d) =
        (1 - d) * τM d σ + (1 + d) * (τP d σ - geWOf u σ) - 5 * d * (1 - d1Of u σ) := by
      linarith
    have h1md : (9 / 10 : ℝ) ≤ 1 - d := by linarith [hdK.2]
    have h2_le : 2 * φ σ / σ ≤ 4 * φ σ / σ :=
      div_le_div_of_nonneg_right (by linarith [φ_pos σ]) (by linarith)
    have h1 : (1 - d) * τM d σ ≤ 1 / 10000 :=
      calc (1 - d) * τM d σ ≤ 1 * (1 / 10000) :=
            mul_le_mul (by linarith [hdK.1]) (le_trans hτM_le hτ_bd.le) hτM_p.le (by norm_num)
        _ = 1 / 10000 := one_mul _
    have h2 : (1 + d) * τP d σ ≤ 2 / 10000 :=
      calc (1 + d) * τP d σ ≤ 2 * (1 / 10000) :=
            mul_le_mul (by linarith [hdK.2]) (le_trans hτP_le (le_trans h2_le hτ_bd.le)) hτP_p.le (by norm_num)
        _ = 2 / 10000 := by norm_num
    have h3 : (1 + d) * geWOf u σ ≤ 2 / 10000 :=
      calc (1 + d) * geWOf u σ ≤ 2 * (1 / 10000) :=
            mul_le_mul (by linarith [hdK.2]) (le_trans hgeW_le hexp_bd.le) hgeW_p.le (by norm_num)
        _ = 2 / 10000 := by norm_num
    have h4 : 5 * d * (1 - d1Of u σ) ≤ 2 / 10000 :=
      calc 5 * d * (1 - d1Of u σ) ≤ 1 * (2 / 10000) :=
            mul_le_mul (by linarith [hdK.2]) (by linarith) h1md_p.le (by norm_num)
        _ = 2 / 10000 := one_mul _
    have habs : (1 - d) * |Φ u - 5 * d| < 9 / 10000 := by
      rw [← abs_of_nonneg (show 0 ≤ 1 - d by linarith), ← abs_mul, hlin, abs_lt]
      constructor <;> linarith [mul_nonneg (show 0 ≤ 1 - d by linarith) hτM_p.le,
        mul_nonneg (show 0 ≤ 1 + d by linarith [hdK.1]) hτP_p.le,
        mul_nonneg (show 0 ≤ 1 + d by linarith [hdK.1]) hgeW_p.le,
        mul_nonneg (show 0 ≤ 5 * d by linarith [hdK.1]) h1md_p.le]
    have : (9 / 10 : ℝ) * |Φ u - 5 * d| ≤ (1 - d) * |Φ u - 5 * d| :=
      mul_le_mul_of_nonneg_right h1md (abs_nonneg _)
    linarith
  -- Tighter |2d/(1+d) - (1-5d)/(6-5d)| < 4/1000
  have hF2_close : |2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d)| < 4 / 1000 := by
    unfold F2 at hF2
    set geR := 1 - Φ u
    set geW := geWOf u σ
    set ae := 1 - d1Of u σ / 2
    have hgeR_p : 0 < geR := by dsimp [geR]; linarith [Φ_lt_one u]
    have hgeR_lt : geR < 1 := by dsimp [geR]; linarith [Φ_pos u]
    have hden1_ge : 5 ≤ geR + geW + 10 * ae := by dsimp [ae]; linarith
    have hden2_ge : 5 ≤ 6 - 5 * d := by linarith [hdK.2]
    have hden1_p : 0 < geR + geW + 10 * ae := by linarith
    have hden2_p : 0 < 6 - 5 * d := by linarith
    have heq : (geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d) =
        ((geR - (1 - 5 * d)) * 5 - geW * (7 - 10 * d) - (1 - 5 * d) * (10 * ae - 5)) /
        ((geR + geW + 10 * ae) * (6 - 5 * d)) := by
      field_simp [hden1_p.ne', hden2_p.ne']; ring
    have hdiff_frac : |(geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)| < 3 / 1000 := by
      rw [heq, abs_div, abs_of_pos (mul_pos hden1_p hden2_p), div_lt_iff₀ (mul_pos hden1_p hden2_p)]
      have hgeR_diff : |geR - (1 - 5 * d)| < 1 / 1000 := by
        have : geR - (1 - 5 * d) = -(Φ u - 5 * d) := by dsimp [geR]; ring
        rw [this, abs_neg]; exact hΦu_close
      rw [abs_lt] at hgeR_diff
      have hae_diff : 0 ≤ 10 * ae - 5 ∧ 10 * ae - 5 ≤ 10 / 10000 := by
        dsimp [ae]; constructor <;> linarith
      have hden_ge : (25 : ℝ) ≤ (geR + geW + 10 * ae) * (6 - 5 * d) := by nlinarith
      rw [abs_lt]
      constructor <;> nlinarith [hdK.1, hdK.2]
    have hb1_diff : |(1 - b1Of u σ) * (2 * d / (1 + d))| < 1 / 1000 := by
      rw [abs_of_nonneg (mul_nonneg h1mb_p.le (div_nonneg (by linarith [hdK.1]) (by linarith [hdK.1])))]
      have : 2 * d / (1 + d) ≤ 1 := by rw [div_le_one (by linarith [hdK.1])]; linarith [hdK.2]
      nlinarith
    have hsplit : 2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d) =
        (1 - b1Of u σ) * (2 * d / (1 + d)) +
        ((geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)) := by linarith
    rw [hsplit]
    calc |(1 - b1Of u σ) * (2 * d / (1 + d)) +
          ((geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d))|
        ≤ |(1 - b1Of u σ) * (2 * d / (1 + d))| +
          |(geR - geW) / (geR + geW + 10 * ae) - (1 - 5 * d) / (6 - 5 * d)| := abs_add_le _ _
      _ < 1 / 1000 + 3 / 1000 := by linarith
      _ = 4 / 1000 := by norm_num
  have hd_mem : d ∈ Icc (60 / 1000 : ℝ) (68 / 1000) := by
    have h1d : 1 + d ≠ 0 := by linarith [hdK.1]
    have h6d : 6 - 5 * d ≠ 0 := by linarith [hdK.2]
    have heq_q : 2 * d / (1 + d) - (1 - 5 * d) / (6 - 5 * d) =
        -(5 * d ^ 2 - 16 * d + 1) / ((1 + d) * (6 - 5 * d)) := by
      rw [div_sub_div _ _ h1d h6d]; congr 1; ring
    have hden_le : (1 + d) * (6 - 5 * d) ≤ 7 := by nlinarith [hdK.1, hdK.2]
    have hden_pos : 0 < (1 + d) * (6 - 5 * d) := by nlinarith [hdK.1, hdK.2]
    rw [heq_q, abs_div, abs_neg, abs_of_pos hden_pos, div_lt_iff₀ hden_pos] at hF2_close
    have hq_abs : |5 * d ^ 2 - 16 * d + 1| < 28 / 1000 := by linarith
    rw [abs_lt] at hq_abs
    constructor
    · by_contra hlt; push Not at hlt
      have hd_diff : 0 < 60 / 1000 - d := by linarith
      have hfac : 0 < 16 - 5 * (d + 60 / 1000) := by linarith [hdK.2]
      have hpoly : 5 * (60 / 1000 : ℝ) ^ 2 - 16 * (60 / 1000) + 1 < 5 * d ^ 2 - 16 * d + 1 := by
        have := mul_pos hd_diff hfac; linarith
      have hval : (28 / 1000 : ℝ) < 5 * (60 / 1000) ^ 2 - 16 * (60 / 1000) + 1 := by norm_num
      linarith
    · by_contra hgt; push Not at hgt
      have hd_diff : 0 < d - 68 / 1000 := by linarith
      have hfac : 0 < 16 - 5 * (d + 68 / 1000) := by linarith [hdK.2]
      have hpoly : 5 * d ^ 2 - 16 * d + 1 < 5 * (68 / 1000 : ℝ) ^ 2 - 16 * (68 / 1000) + 1 := by
        have := mul_pos hd_diff hfac; linarith
      have hval : 5 * (68 / 1000 : ℝ) ^ 2 - 16 * (68 / 1000) + 1 < -(28 / 1000) := by norm_num
      linarith
  exact ⟨hd_mem, hu0_mem⟩

end YeDarkPoolsFull

/-! ## Module 4b: Existence, Uniqueness, and Strict Monotonicity in `σ_e` -/

namespace YeDarkPoolsFull

open Filter Topology MeasureTheory intervalIntegral Set Real

/-- Uniform upper bound `φ x ≤ 4 / 10` for all `x : ℝ`. -/
lemma φ_le_four_tenths (x : ℝ) : φ x ≤ 4 / 10 := by
  unfold φ
  have hsqrt : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_d2]
  have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]; linarith
  have he : Real.exp (-(x ^ 2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)
      ≤ (2 / 5) * 1 := mul_le_mul hinv he (Real.exp_pos _).le (by norm_num)
    _ = 4 / 10 := by norm_num

/-- Uniform lower bound `22 / 100 < φ x` for all `x ∈ [-1, 0]`. -/
lemma φ_gt_on_unit {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) : 22 / 100 < φ x := by
  have h1 : φ 1 ≤ φ x := by
    unfold φ; apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]; have : x ^ 2 ≤ 1 := by nlinarith
    linarith
  have hφ1 : 22 / 100 < φ 1 := by
    unfold φ
    have hsqrt : Real.sqrt (2 * Real.pi) < 26 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
    have hexp1 : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
      have h := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hpos : 0 < Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ) := by positivity
    have heq : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2) / 2) =
        (Real.sqrt (2 * Real.pi) * Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [mul_inv, ← Real.exp_neg]; ring_nf
    rw [heq, lt_inv_comm₀ (by norm_num) hpos]
    have := mul_lt_mul'' hsqrt hexp1 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    linarith
  linarith

/-- Uniform `σ`-derivative bounds for `τP` and `τM` on `d ∈ (0, 1/10]`, `σ ≥ 10`. -/
lemma τ_deriv_σ_bounds {d σ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 10)
    (hσ10 : 10 ≤ σ) (hinvσ : 1 / σ ^ 2 < 1 / 100) (hexp_a : Real.exp (-(1 / (2 * σ ^ 2))) > 99 / 100) :
    (4 / 5 : ℝ) * φ σ ≤ (1 - Real.artanh d / σ ^ 2) * φ (σ + Real.artanh d / σ) ∧
    (1 - Real.artanh d / σ ^ 2) * φ (σ + Real.artanh d / σ) ≤ (11 / 10 : ℝ) * φ σ ∧
    (1 - Real.artanh d / σ ^ 2) * φ (σ + Real.artanh d / σ) ≤
      (1 + Real.artanh d / σ ^ 2) * φ (σ - Real.artanh d / σ) := by
  have hσp : 0 < σ := by linarith
  have ha_pos : 0 < Real.artanh d := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    exact mul_pos (by norm_num) (Real.log_pos (by rw [one_lt_div (by linarith)]; linarith))
  have ha_le : Real.artanh d ≤ 1 / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
    have hq : (1 + d) / (1 - d) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hlog : Real.log ((1 + d) / (1 - d)) ≤ 1 := by
      have h1 := Real.log_le_log (div_pos (by linarith) (by linarith)) hq
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hκ_inv_lo : (9 / 10 : ℝ) ≤ (κ d)⁻¹ := by
    rw [κ_inv_eq_sqrt hd0 (by linarith), Real.le_sqrt (by norm_num) (div_nonneg (by linarith) (by linarith))]
    rw [le_div_iff₀ (by linarith)]; linarith
  have hκ_inv_hi : (κ d)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; unfold κ; exact Real.one_le_exp ha_pos.le
  have hκ_ge1 : (1 : ℝ) ≤ κ d := by unfold κ; exact Real.one_le_exp ha_pos.le
  have ⟨hshM, hshP⟩ := φ_shift_ratio (d := d) hσp
  have hexp_lo : 99 / 100 < Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) := by
    have ha2 : Real.artanh d ^ 2 ≤ 1 := by nlinarith
    have : -(1 / (2 * σ ^ 2)) ≤ -(Real.artanh d ^ 2 / (2 * σ ^ 2)) := by
      have : Real.artanh d ^ 2 / (2 * σ ^ 2) ≤ 1 / (2 * σ ^ 2) :=
        div_le_div_of_nonneg_right ha2 (by positivity)
      linarith
    exact lt_of_lt_of_le hexp_a (Real.exp_le_exp.mpr this)
  have hexp_hi : Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ Real.artanh d ^ 2 / (2 * σ ^ 2) := by positivity
    linarith
  have hfac_lo : 99 / 100 ≤ 1 - Real.artanh d / σ ^ 2 := by
    have : Real.artanh d / σ ^ 2 ≤ 1 / σ ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hfac_hi : 1 - Real.artanh d / σ ^ 2 ≤ 1 := by
    have : 0 ≤ Real.artanh d / σ ^ 2 := by positivity
    linarith
  have hfac_cmp : 1 - Real.artanh d / σ ^ 2 ≤ 1 + Real.artanh d / σ ^ 2 := by
    have : 0 ≤ Real.artanh d / σ ^ 2 := by positivity
    linarith
  have hφ_cmp : φ (σ + Real.artanh d / σ) ≤ φ (σ - Real.artanh d / σ) := by
    rw [hshP, hshM]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans hκ_inv_hi hκ_ge1) (φ_pos σ).le) (Real.exp_pos _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [hshP]
    have h1 : (9 / 10 : ℝ) * (99 / 100) ≤ (κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) :=
      mul_le_mul hκ_inv_lo hexp_lo.le (by norm_num) (inv_pos.mpr (κ_pos d)).le
    have h2 : (4 / 5 : ℝ) ≤ (99 / 100) * ((9 / 10) * (99 / 100)) := by norm_num
    have h3 : (4 / 5 : ℝ) ≤ (1 - Real.artanh d / σ ^ 2) *
        ((κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) :=
      le_trans h2 (mul_le_mul hfac_lo h1 (by norm_num) (by linarith))
    calc (4 / 5 : ℝ) * φ σ
        ≤ (1 - Real.artanh d / σ ^ 2) *
          ((κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) * φ σ :=
          mul_le_mul_of_nonneg_right h3 (φ_pos σ).le
      _ = (1 - Real.artanh d / σ ^ 2) *
          ((κ d)⁻¹ * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) := by ring
  · rw [hshP]
    have h1 : (κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
      calc (κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))
          ≤ 1 * 1 := mul_le_mul hκ_inv_hi hexp_hi (Real.exp_pos _).le (by norm_num)
        _ = 1 := one_mul 1
    calc (1 - Real.artanh d / σ ^ 2) *
          ((κ d)⁻¹ * φ σ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2))))
        = (1 - Real.artanh d / σ ^ 2) *
          ((κ d)⁻¹ * Real.exp (-(Real.artanh d ^ 2 / (2 * σ ^ 2)))) * φ σ := by ring
      _ ≤ (1 * 1) * φ σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfac_hi h1 (by positivity) (by norm_num)) (φ_pos σ).le
      _ ≤ (11 / 10 : ℝ) * φ σ := by linarith [φ_pos σ]
  · exact mul_le_mul hfac_cmp hφ_cmp (φ_pos _).le (by linarith)

/-- `τP` is strictly decreasing in `σ`, and `τM d σ₁ - τM d σ₂ ≥ τP d σ₁ - τP d σ₂`. -/
lemma τ_diff_σ_cmp {d σ₁ σ₂ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 10)
    (hσ1 : 10 ≤ σ₁) (hσlt : σ₁ < σ₂)
    (hinv : ∀ t ∈ Icc σ₁ σ₂, 1 / t ^ 2 < 1 / 100)
    (hexp : ∀ t ∈ Icc σ₁ σ₂, Real.exp (-(1 / (2 * t ^ 2))) > 99 / 100) :
    0 < τP d σ₁ - τP d σ₂ ∧
    τP d σ₁ - τP d σ₂ ≤ τM d σ₁ - τM d σ₂ := by
  have hanti : StrictAntiOn (fun t => τP d t) (Icc σ₁ σ₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc σ₁ σ₂)
      (fun t ht => (hasDerivAt_τP_σ (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht => by
        have ht' : t ∈ Icc σ₁ σ₂ := interior_subset ht
        rw [(hasDerivAt_τP_σ (by linarith [ht'.1])).deriv]
        have hb := (τ_deriv_σ_bounds hd0 hd1 (by linarith [ht'.1]) (hinv t ht') (hexp t ht')).1
        linarith [φ_pos t])
  have hpos : 0 < τP d σ₁ - τP d σ₂ :=
    sub_pos.mpr (hanti ⟨le_rfl, hσlt.le⟩ ⟨hσlt.le, le_rfl⟩ hσlt)
  have hdiff_anti : AntitoneOn ((fun t => τM d t) - fun t => τP d t) (Icc σ₁ σ₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc σ₁ σ₂)
      (fun t ht => ((hasDerivAt_τM_σ (by linarith [ht.1])).sub
        (hasDerivAt_τP_σ (by linarith [ht.1]))).continuousAt.continuousWithinAt)
      (fun t ht => ((hasDerivAt_τM_σ (by linarith [(interior_subset ht).1])).sub
        (hasDerivAt_τP_σ (by linarith [(interior_subset ht).1]))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Icc σ₁ σ₂ := interior_subset ht
        rw [((hasDerivAt_τM_σ (by linarith [ht'.1])).sub (hasDerivAt_τP_σ (by linarith [ht'.1]))).deriv]
        have hb := (τ_deriv_σ_bounds hd0 hd1 (by linarith [ht'.1]) (hinv t ht') (hexp t ht')).2.2
        linarith)
  have hcmp := hdiff_anti ⟨le_rfl, hσlt.le⟩ ⟨hσlt.le, le_rfl⟩ hσlt.le
  dsimp only [Pi.sub_apply] at hcmp
  exact ⟨hpos, by linarith⟩

/-- Uniform `σ`-comparison of any function with `|f'(t)| ≤ c * φ(t)` against `τP d σ₁ - τP d σ₂`. -/
lemma abs_diff_le_τP_diff {f f' : ℝ → ℝ} {d σ₁ σ₂ c : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 10) (hσ1 : 10 ≤ σ₁) (hσlt : σ₁ < σ₂) (_hc : 0 ≤ c)
    (hinv : ∀ t ∈ Icc σ₁ σ₂, 1 / t ^ 2 < 1 / 100)
    (hexp : ∀ t ∈ Icc σ₁ σ₂, Real.exp (-(1 / (2 * t ^ 2))) > 99 / 100)
    (hf : ∀ t ∈ Icc σ₁ σ₂, HasDerivAt f (f' t) t)
    (hbd : ∀ t ∈ Icc σ₁ σ₂, |f' t| ≤ c * φ t) :
    |f σ₂ - f σ₁| ≤ (5 / 4 * c) * (τP d σ₁ - τP d σ₂) := by
  have ⟨hτ_pos, _⟩ := τ_diff_σ_cmp hd0 hd1 hσ1 hσlt hinv hexp
  have hg : ∀ t ∈ Icc σ₁ σ₂,
      HasDerivAt (fun x => τP d x) (-(1 - Real.artanh d / t ^ 2) * φ (t + Real.artanh d / t)) t :=
    fun t ht => hasDerivAt_τP_σ (by linarith [ht.1])
  rcases exists_ratio_hasDerivAt_eq_ratio_slope f f' hσlt
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
    (fun t => τP d t) (fun t => -(1 - Real.artanh d / t ^ 2) * φ (t + Real.artanh d / t))
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht)) with ⟨ξ, hξ, hrat⟩
  have hξ_cc : ξ ∈ Icc σ₁ σ₂ := Ioo_subset_Icc_self hξ
  have hg_lo : (4 / 5 : ℝ) * φ ξ ≤ (1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ) :=
    (τ_deriv_σ_bounds hd0 hd1 (by linarith [hξ_cc.1]) (hinv ξ hξ_cc) (hexp ξ hξ_cc)).1
  have hg_pos : 0 < (1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ) :=
    lt_of_lt_of_le (by linarith [φ_pos ξ]) hg_lo
  have habs_eq : |f σ₂ - f σ₁| * ((1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ)) =
      (τP d σ₁ - τP d σ₂) * |f' ξ| := by
    have h1 := congr_arg abs hrat
    rw [abs_mul, abs_mul] at h1
    have ha1 : |-(1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ)| =
        (1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ) := by
      rw [show -(1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ) =
            -((1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ)) by ring,
          abs_neg, abs_of_pos hg_pos]
    have ha2 : |τP d σ₂ - τP d σ₁| = τP d σ₁ - τP d σ₂ := by
      rw [show τP d σ₂ - τP d σ₁ = -(τP d σ₁ - τP d σ₂) by ring, abs_neg, abs_of_pos hτ_pos]
    rw [ha1, ha2] at h1
    exact h1.symm
  have h1 : |f σ₂ - f σ₁| * ((4 / 5 : ℝ) * φ ξ) ≤ (τP d σ₁ - τP d σ₂) * (c * φ ξ) :=
    calc |f σ₂ - f σ₁| * ((4 / 5 : ℝ) * φ ξ)
        ≤ |f σ₂ - f σ₁| * ((1 - Real.artanh d / ξ ^ 2) * φ (ξ + Real.artanh d / ξ)) :=
          mul_le_mul_of_nonneg_left hg_lo (abs_nonneg _)
      _ = (τP d σ₁ - τP d σ₂) * |f' ξ| := habs_eq
      _ ≤ (τP d σ₁ - τP d σ₂) * (c * φ ξ) := mul_le_mul_of_nonneg_left (hbd ξ hξ_cc) hτ_pos.le
  have hcancel : |f σ₂ - f σ₁| * (4 / 5 : ℝ) ≤ (τP d σ₁ - τP d σ₂) * c :=
    le_of_mul_le_mul_right (by linarith [h1]) (φ_pos ξ)
  linarith

/-- Package of all asymptotic thresholds needed for Module 4b. -/
def GoodSigma (σ : ℝ) : Prop :=
  10 ≤ σ ∧
  4 * φ σ / σ < 1 / 10000 ∧
  Real.exp (-(σ ^ 2)) < 1 / 10000 ∧
  σ * Real.exp (-(σ ^ 2)) < 1 / 10000 * φ σ ∧
  φ (2 * σ - 2) < 1 / 10000 * φ σ ∧
  1 / σ ^ 2 < 1 / 100 ∧
  Real.exp (-(1 / (2 * σ ^ 2))) > 99 / 100

lemma φ_geW_le_of_good {u σ : ℝ} (hu : -1 ≤ u) (hσ10 : 10 ≤ σ)
    (hφ : φ (2 * σ - 2) < 1 / 10000 * φ σ) :
    φ (2 * σ + u) < 1 / 10000 * φ σ := by
  have hle : φ (2 * σ + u) ≤ φ (2 * σ - 2) := by
    unfold φ
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have h1 : 2 * σ - 2 ≤ 2 * σ + u := by linarith
    have h2 : (2 * σ - 2) ^ 2 ≤ (2 * σ + u) ^ 2 := by nlinarith
    linarith
  exact lt_of_le_of_lt hle hφ

lemma F2_strictMono_u {d σ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10) (hσ : GoodSigma σ) :
    StrictMonoOn (fun v => F2 d v σ) (Icc (-1) 0) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1) 0)
    (fun v hv => by
      have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := v) (σ := σ) (by linarith [hv.1]) (by linarith [hσ.1])
      have hφW := φ_geW_le_of_good hv.1 hσ.1 hσ.2.2.2.2.1
      rcases F2_deriv_u_lower (d := d) (u := v) (σ := σ) hd0 hd1 hv.1 hv.2 hσ.1 hσ.2.2.2.1 hgeW h1md h1mb hφW with ⟨_, hdv, _, _⟩
      exact hdv.continuousAt.continuousWithinAt)
    (fun v hv => by
      have hv' : v ∈ Icc (-1) 0 := interior_subset hv
      have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := v) (σ := σ) (by linarith [hv'.1]) (by linarith [hσ.1])
      have hφW := φ_geW_le_of_good hv'.1 hσ.1 hσ.2.2.2.2.1
      rcases F2_deriv_u_lower (d := d) (u := v) (σ := σ) hd0 hd1 hv'.1 hv'.2 hσ.1 hσ.2.2.2.1 hgeW h1md h1mb hφW with ⟨_, hdv, hlo, _⟩
      rw [hdv.deriv]; linarith)

lemma exists_unique_u {d σ : ℝ} (hd : d ∈ Icc (60 / 1000 : ℝ) (68 / 1000)) (hσ : GoodSigma σ) :
    ∃! u : ℝ, u ∈ Icc (-1 : ℝ) 0 ∧ F2 d u σ = 0 := by
  have hmono := F2_strictMono_u (by linarith [hd.1]) (by linarith [hd.2]) hσ
  have hcont : ContinuousOn (fun v => F2 d v σ) (Icc (-1) 0) := fun v hv => by
    have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := v) (σ := σ) (by linarith [hv.1]) (by linarith [hσ.1])
    have hφW := φ_geW_le_of_good hv.1 hσ.1 hσ.2.2.2.2.1
    rcases F2_deriv_u_lower (d := d) (u := v) (σ := σ) (by linarith [hd.1]) (by linarith [hd.2]) hv.1 hv.2 hσ.1 hσ.2.2.2.1 hgeW h1md h1mb hφW with ⟨_, hdv, _, _⟩
    exact hdv.continuousAt.continuousWithinAt
  have hexp_bd := hσ.2.2.1
  have hneg : F2 d (-1) σ < 0 := by
    unfold F2
    have ⟨_, _, _, h1md, hgeW_p, hgeW_le⟩ := superexp_bounds (u := -1) (σ := σ) (by norm_num) (by linarith [hσ.1])
    have h2d : 2 * d / (1 + d) ≤ 136 / 1068 := by
      rw [div_le_div_iff₀ (by linarith [hd.1]) (by norm_num)]; linarith [hd.2]
    have hb1_le1 : b1Of (-1) σ ≤ 1 := by
      unfold b1Of; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + -1)))]
    have hlhs : b1Of (-1) σ * (2 * d / (1 + d)) ≤ 136 / 1068 :=
      calc b1Of (-1) σ * (2 * d / (1 + d)) ≤ 1 * (136 / 1068) :=
            mul_le_mul hb1_le1 h2d (div_nonneg (by linarith [hd.1]) (by linarith [hd.1])) (by norm_num)
        _ = 136 / 1068 := one_mul _
    have hΦm1 : Φ (-1) < 1 / 4 := Φ_neg_one_lt
    have hden_p : 0 < 1 - Φ (-1) + geWOf (-1) σ + 10 * (1 - d1Of (-1) σ / 2) := by
      have := Φ_lt_one (-1); linarith
    have hrhs : (136 / 1068 : ℝ) <
        (1 - Φ (-1) - geWOf (-1) σ) / (1 - Φ (-1) + geWOf (-1) σ + 10 * (1 - d1Of (-1) σ / 2)) := by
      rw [lt_div_iff₀ hden_p]; nlinarith
    linarith
  have hpos : 0 < F2 d 0 σ := by
    unfold F2
    have ⟨_, h1mb, _, h1md, hgeW_p, hgeW_le⟩ := superexp_bounds (u := 0) (σ := σ) (by norm_num) (by linarith [hσ.1])
    have h2d : (120 / 1060 : ℝ) ≤ 2 * d / (1 + d) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith [hd.1])]; linarith [hd.1]
    have hb1_lo : 999 / 1000 < b1Of 0 σ := by linarith
    have hlhs : (11 / 100 : ℝ) < b1Of 0 σ * (2 * d / (1 + d)) :=
      calc (11 / 100 : ℝ) < (999 / 1000) * (120 / 1060) := by norm_num
        _ ≤ b1Of 0 σ * (2 * d / (1 + d)) := mul_le_mul hb1_lo.le h2d (by norm_num) (by linarith)
    have hΦ0 : Φ 0 = 1 / 2 := Φ_zero
    have hden_p : 0 < 1 - Φ 0 + geWOf 0 σ + 10 * (1 - d1Of 0 σ / 2) := by linarith
    have hrhs : (1 - Φ 0 - geWOf 0 σ) / (1 - Φ 0 + geWOf 0 σ + 10 * (1 - d1Of 0 σ / 2)) < 11 / 100 := by
      rw [div_lt_iff₀ hden_p]; nlinarith
    linarith
  rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hcont ⟨hneg.le, hpos.le⟩ with ⟨u, hu_mem, hu_eq⟩
  refine ⟨u, ⟨hu_mem, hu_eq⟩, fun v ⟨hv_mem, hv_eq⟩ => hmono.injOn hv_mem hu_mem (hv_eq.trans hu_eq.symm)⟩

lemma u_diff_bound {d u₁ u₂ σ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 10)
    (hu1 : u₁ ∈ Icc (-1 : ℝ) 0) (hu2 : u₂ ∈ Icc (-1 : ℝ) 0) (hσ : GoodSigma σ) :
    (2 / 100 : ℝ) * |u₂ - u₁| ≤ |F2 d u₂ σ - F2 d u₁ σ| ∧
    |F2 d u₂ σ - F2 d u₁ σ| ≤ (1 / 10 : ℝ) * |u₂ - u₁| := by
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · simp
  have hstep : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a < b →
      (2 / 100 : ℝ) * (b - a) ≤ F2 d b σ - F2 d a σ ∧ F2 d b σ - F2 d a σ ≤ (1 / 10 : ℝ) * (b - a) := by
    intro a b ha hb hab
    have hder : ∀ v ∈ Icc a b, HasDerivAt (fun x => F2 d x σ) (deriv (fun x => F2 d x σ) v) v ∧
        (2 / 100 : ℝ) < deriv (fun x => F2 d x σ) v ∧ deriv (fun x => F2 d x σ) v < (1 / 10 : ℝ) := by
      intro v hv
      have hvK : v ∈ Icc (-1 : ℝ) 0 := ⟨le_trans ha.1 hv.1, le_trans hv.2 hb.2⟩
      have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := v) (σ := σ) (by linarith [hvK.1]) (by linarith [hσ.1])
      have hφW := φ_geW_le_of_good hvK.1 hσ.1 hσ.2.2.2.2.1
      rcases F2_deriv_u_lower hd0 hd1 hvK.1 hvK.2 hσ.1 hσ.2.2.2.1 hgeW h1md h1mb hφW with ⟨dv, hdv, hlo, hhi⟩
      rw [← hdv.deriv] at hlo hhi
      exact ⟨by rwa [hdv.deriv], hlo, hhi⟩
    rcases exists_hasDerivAt_eq_slope (fun x => F2 d x σ) (fun v => deriv (fun x => F2 d x σ) v) hab
      (fun v hv => (hder v hv).1.continuousAt.continuousWithinAt)
      (fun v hv => (hder v (Ioo_subset_Icc_self hv)).1) with ⟨ξ, hξ, hslope⟩
    have hξ_cc : ξ ∈ Icc a b := Ioo_subset_Icc_self hξ
    have hba : 0 < b - a := by linarith
    have heq : F2 d b σ - F2 d a σ = deriv (fun x => F2 d x σ) ξ * (b - a) := by
      rw [eq_div_iff hba.ne'] at hslope; exact hslope.symm
    rw [heq]
    exact ⟨mul_le_mul_of_nonneg_right (hder ξ hξ_cc).2.1.le hba.le,
           mul_le_mul_of_nonneg_right (hder ξ hξ_cc).2.2.le hba.le⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ⟨h1, h2⟩ := hstep u₁ u₂ hu1 hu2 hlt
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
  · have ⟨h1, h2⟩ := hstep u₂ u₁ hu2 hu1 hgt
    rw [abs_sub_comm u₂ u₁, abs_sub_comm (F2 d u₂ σ) (F2 d u₁ σ),
        abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact ⟨h1, h2⟩

/-- Helper: Lipschitz bounds on `τM, τP` in `d` for `d₁ < d₂` in `[0, 1/10]`. -/
lemma τ_d_diff_bound {d₁ d₂ σ : ℝ} (hd1 : 0 ≤ d₁) (hd2 : d₂ ≤ 1 / 10) (hlt : d₁ < d₂)
    (hσ : GoodSigma σ) :
    |τM d₂ σ - τM d₁ σ| ≤ (1 / 100) * (d₂ - d₁) ∧
    |τP d₂ σ - τP d₁ σ| ≤ (1 / 100) * (d₂ - d₁) := by
  have hσp : 0 < σ := by linarith [hσ.1]
  have hdd_pos : 0 < d₂ - d₁ := by linarith
  have hκ_le : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 / 10 → κ ξ ≤ 2 := fun ξ h0 h1 => by
    unfold κ
    have ha_le : Real.artanh ξ ≤ 1 / 2 := by
      rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
      have hq : (1 + ξ) / (1 - ξ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith [Real.log_le_log (div_pos (by linarith) (by linarith)) hq,
                Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.artanh ξ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr ha_le
      _ ≤ 2 := by
          have := Real.exp_one_lt_d9
          have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  constructor
  · rcases exists_hasDerivAt_eq_slope (fun x => τM x σ)
      (fun x => (1 / (σ * (1 - x ^ 2))) * φ (σ - Real.artanh x / σ)) hlt
      (fun x hx => (hasDerivAt_τM_d (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_τM_d (by linarith [hx.1]) (by linarith [hx.2]))
      with ⟨ξ, hξ, hslope⟩
    have heq : τM d₂ σ - τM d₁ σ =
        ((1 / (σ * (1 - ξ ^ 2))) * φ (σ - Real.artanh ξ / σ)) * (d₂ - d₁) := by
      rw [eq_div_iff hdd_pos.ne'] at hslope; exact hslope.symm
    have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
    have hξ1 : ξ ≤ 1 / 10 := by linarith [hξ.2]
    have hsh := (φ_shift_ratio (d := ξ) hσp).1
    have hexp1 : Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.artanh ξ ^ 2 / (2 * σ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h1 : 1 - ξ ^ 2 ≥ 1 / 2 := by nlinarith
    have h2 : 1 / (σ * (1 - ξ ^ 2)) ≤ 2 / σ := by rw [div_le_div_iff₀ (by nlinarith) hσp]; nlinarith
    have h3 : κ ξ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))) ≤ 2 * φ σ :=
      calc κ ξ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2)))
          ≤ (2 * φ σ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hκ_le ξ hξ0 hξ1) (φ_pos σ).le)
              hexp1 (Real.exp_pos _).le (mul_nonneg (by norm_num) (φ_pos σ).le)
        _ = 2 * φ σ := mul_one _
    have hfac : (1 / (σ * (1 - ξ ^ 2))) * φ (σ - Real.artanh ξ / σ) ≤ 4 * φ σ / σ := by
      rw [hsh]
      calc (1 / (σ * (1 - ξ ^ 2))) * (κ ξ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))))
          ≤ (2 / σ) * (2 * φ σ) := mul_le_mul h2 h3
              (mul_nonneg (mul_nonneg (κ_pos ξ).le (φ_pos σ).le) (Real.exp_pos _).le)
              (div_nonneg (by norm_num) hσp.le)
        _ = 4 * φ σ / σ := by ring
    rw [heq, abs_mul, abs_of_pos (mul_pos (div_pos one_pos (mul_pos hσp (by nlinarith))) (φ_pos _)),
        abs_of_pos hdd_pos]
    exact mul_le_mul_of_nonneg_right (by linarith [hσ.2.1]) hdd_pos.le
  · rcases exists_hasDerivAt_eq_slope (fun x => τP x σ)
      (fun x => -(1 / (σ * (1 - x ^ 2))) * φ (σ + Real.artanh x / σ)) hlt
      (fun x hx => (hasDerivAt_τP_d (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_τP_d (by linarith [hx.1]) (by linarith [hx.2]))
      with ⟨ξ, hξ, hslope⟩
    have heq : τP d₂ σ - τP d₁ σ =
        (-(1 / (σ * (1 - ξ ^ 2))) * φ (σ + Real.artanh ξ / σ)) * (d₂ - d₁) := by
      rw [eq_div_iff hdd_pos.ne'] at hslope; exact hslope.symm
    have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
    have hξ1 : ξ ≤ 1 / 10 := by linarith [hξ.2]
    have hsh := (φ_shift_ratio (d := ξ) hσp).2
    have hκinv : (κ ξ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right; unfold κ; apply Real.one_le_exp
      rw [Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
    have hexp1 : Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.artanh ξ ^ 2 / (2 * σ ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h1 : 1 - ξ ^ 2 ≥ 1 / 2 := by nlinarith
    have h2 : 1 / (σ * (1 - ξ ^ 2)) ≤ 2 / σ := by rw [div_le_div_iff₀ (by nlinarith) hσp]; nlinarith
    have h3 : (κ ξ)⁻¹ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))) ≤ 2 * φ σ :=
      calc (κ ξ)⁻¹ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2)))
          ≤ (1 * φ σ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hκinv (φ_pos σ).le)
              hexp1 (Real.exp_pos _).le (mul_nonneg (by norm_num) (φ_pos σ).le)
        _ ≤ 2 * φ σ := by linarith [φ_pos σ]
    have hfac : (1 / (σ * (1 - ξ ^ 2))) * φ (σ + Real.artanh ξ / σ) ≤ 4 * φ σ / σ := by
      rw [hsh]
      calc (1 / (σ * (1 - ξ ^ 2))) * ((κ ξ)⁻¹ * φ σ * Real.exp (-(Real.artanh ξ ^ 2 / (2 * σ ^ 2))))
          ≤ (2 / σ) * (2 * φ σ) := mul_le_mul h2 h3
              (mul_nonneg (mul_nonneg (inv_pos.mpr (κ_pos ξ)).le (φ_pos σ).le) (Real.exp_pos _).le)
              (div_nonneg (by norm_num) hσp.le)
        _ = 4 * φ σ / σ := by ring
    rw [heq, abs_mul, abs_of_pos hdd_pos,
        show -(1 / (σ * (1 - ξ ^ 2))) * φ (σ + Real.artanh ξ / σ) =
          -((1 / (σ * (1 - ξ ^ 2))) * φ (σ + Real.artanh ξ / σ)) by ring,
        abs_neg, abs_of_pos (mul_pos (div_pos one_pos (mul_pos hσp (by nlinarith))) (φ_pos _))]
    exact mul_le_mul_of_nonneg_right (by linarith [hσ.2.1]) hdd_pos.le

/-- Helper: Lipschitz bounds on `geWOf` and `d1Of` in `u` for `u₁, u₂ ∈ [-1, 0]`. -/
lemma superexp_u_diff_bound {u₁ u₂ σ : ℝ} (hu1 : u₁ ∈ Icc (-1 : ℝ) 0) (hu2 : u₂ ∈ Icc (-1 : ℝ) 0)
    (hσ : GoodSigma σ) :
    |geWOf u₂ σ - geWOf u₁ σ| ≤ (1 / 10000) * |u₂ - u₁| ∧
    |d1Of u₂ σ - d1Of u₁ σ| ≤ (2 / 10000) * |u₂ - u₁| := by
  have hφσ := φ_le_four_tenths σ
  have hstep : ∀ a b : ℝ, -1 ≤ a → a < b →
      |geWOf b σ - geWOf a σ| ≤ (1 / 10000) * (b - a) ∧
      |d1Of b σ - d1Of a σ| ≤ (2 / 10000) * (b - a) := by
    intro a b ha hab
    constructor
    · rcases exists_hasDerivAt_eq_slope (fun v => geWOf v σ) (fun v => -φ (2 * σ + v)) hab
        (fun v _ => (hasDerivAt_geWOf_u v σ).continuousAt.continuousWithinAt)
        (fun v _ => hasDerivAt_geWOf_u v σ) with ⟨ξ, hξ, hslope⟩
      have heq : geWOf b σ - geWOf a σ = -φ (2 * σ + ξ) * (b - a) := by
        rw [eq_div_iff (by linarith)] at hslope; exact hslope.symm
      have hφ := φ_geW_le_of_good (u := ξ) (σ := σ) (by linarith [hξ.1, ha]) hσ.1 hσ.2.2.2.2.1
      rw [heq, abs_mul, abs_neg, abs_of_pos (φ_pos _), abs_of_pos (by linarith)]
      have hbd : φ (2 * σ + ξ) ≤ 1 / 10000 := by
        calc φ (2 * σ + ξ) ≤ 1 / 10000 * φ σ := hφ.le
          _ ≤ 1 / 10000 * (4 / 10) := by linarith [hφσ]
          _ ≤ 1 / 10000 := by norm_num
      exact mul_le_mul_of_nonneg_right hbd (by linarith)
    · rcases exists_hasDerivAt_eq_slope (fun v => b1Of v σ)
        (fun v => 2 * σ * b1Of v σ * (1 - b1Of v σ)) hab
        (fun v _ => (hasDerivAt_b1Of_u v σ).continuousAt.continuousWithinAt)
        (fun v _ => hasDerivAt_b1Of_u v σ) with ⟨ξ, hξ, hslope⟩
      have heq : b1Of b σ - b1Of a σ = 2 * σ * b1Of ξ σ * (1 - b1Of ξ σ) * (b - a) := by
        rw [eq_div_iff (by linarith)] at hslope; exact hslope.symm
      have ⟨h1mb_p, h1mb_le, _, _, _, _⟩ := superexp_bounds (u := ξ) (σ := σ) (by linarith [hξ.1]) (by linarith [hσ.1])
      have hb1_p : 0 < b1Of ξ σ := by unfold b1Of; positivity
      have hb1_lt : b1Of ξ σ < 1 := by
        unfold b1Of; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + ξ)))]
      have hder : 2 * σ * b1Of ξ σ * (1 - b1Of ξ σ) ≤ 1 / 10000 := by
        have h1 : 2 * σ * b1Of ξ σ ≤ 2 * σ := by nlinarith [hσ.1, hb1_lt]
        have h2 : 2 * σ * b1Of ξ σ * (1 - b1Of ξ σ) ≤ 2 * (σ * Real.exp (-(σ ^ 2))) := by
          calc 2 * σ * b1Of ξ σ * (1 - b1Of ξ σ)
              ≤ (2 * σ) * Real.exp (-(σ ^ 2)) := mul_le_mul h1 h1mb_le h1mb_p.le (by linarith [hσ.1])
            _ = 2 * (σ * Real.exp (-(σ ^ 2))) := by ring
        linarith [hσ.2.2.2.1, hφσ]
      unfold d1Of
      rw [show (2 * b1Of b σ - 1) - (2 * b1Of a σ - 1) = 2 * (b1Of b σ - b1Of a σ) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), heq, abs_mul,
          abs_of_pos (mul_pos (mul_pos (by linarith [hσ.1]) hb1_p) h1mb_p),
          abs_of_pos (by linarith)]
      nlinarith
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ⟨h1, h2⟩ := hstep u₁ u₂ hu1.1 hlt
    rw [abs_of_pos (by linarith : 0 < u₂ - u₁)]; exact ⟨h1, h2⟩
  · have ⟨h1, h2⟩ := hstep u₂ u₁ hu2.1 hgt
    rw [abs_sub_comm (geWOf u₂ σ) (geWOf u₁ σ), abs_sub_comm (d1Of u₂ σ) (d1Of u₁ σ),
        abs_sub_comm u₂ u₁, abs_of_pos (by linarith : 0 < u₁ - u₂)]; exact ⟨h1, h2⟩

set_option maxHeartbeats 800000 in
/-- Strict monotonicity AND upper Lipschitz bound on `F1` along solutions of `F2 = 0` at fixed `σ`. -/
lemma F1_along_F2_bounds {d₁ d₂ u₁ u₂ σ : ℝ}
    (hd1 : d₁ ∈ Icc (60 / 1000 : ℝ) (68 / 1000)) (hd2 : d₂ ∈ Icc (60 / 1000 : ℝ) (68 / 1000))
    (hu1 : u₁ ∈ Icc (-1 : ℝ) 0) (hu2 : u₂ ∈ Icc (-1 : ℝ) 0)
    (hlt : d₁ < d₂) (hσ : GoodSigma σ)
    (hF2_1 : F2 d₁ u₁ σ = 0) (hF2_2 : F2 d₂ u₂ σ = 0) :
    u₂ < u₁ ∧
    (3 : ℝ) * (d₂ - d₁) ≤ F1 d₂ u₂ σ - F1 d₁ u₁ σ ∧
    F1 d₂ u₂ σ - F1 d₁ u₁ σ ≤ (20 : ℝ) * (d₂ - d₁) := by
  have hσp : 0 < σ := by linarith [hσ.1]
  have hdd_pos : 0 < d₂ - d₁ := by linarith
  have hb1_p : 0 < b1Of u₁ σ := by unfold b1Of; positivity
  have hb1_le1 : b1Of u₁ σ ≤ 1 := by
    unfold b1Of; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + u₁)))]
  have hF2_shift : F2 d₂ u₁ σ - F2 d₁ u₁ σ =
      b1Of u₁ σ * (2 * (d₂ - d₁) / ((1 + d₁) * (1 + d₂))) := by
    unfold F2
    have h1 : 1 + d₁ ≠ 0 := by linarith [hd1.1]
    have h2 : 1 + d₂ ≠ 0 := by linarith [hd2.1]
    have hsub : 2 * d₂ / (1 + d₂) - 2 * d₁ / (1 + d₁) = 2 * (d₂ - d₁) / ((1 + d₁) * (1 + d₂)) := by
      rw [div_sub_div _ _ h2 h1]; congr 1 <;> ring
    rw [← hsub]; ring
  have hF2_shift_pos : 0 < F2 d₂ u₁ σ := by
    rw [show F2 d₂ u₁ σ = F2 d₂ u₁ σ - F2 d₁ u₁ σ by linarith, hF2_shift]
    exact mul_pos hb1_p (div_pos (by linarith) (mul_pos (by linarith [hd1.1]) (by linarith [hd2.1])))
  have hF2_shift_hi : F2 d₂ u₁ σ - F2 d₁ u₁ σ ≤ 2 * (d₂ - d₁) := by
    rw [hF2_shift]
    calc b1Of u₁ σ * (2 * (d₂ - d₁) / ((1 + d₁) * (1 + d₂)))
        ≤ 1 * (2 * (d₂ - d₁) / ((1 + d₁) * (1 + d₂))) :=
          mul_le_mul_of_nonneg_right hb1_le1 (div_nonneg (by linarith) (by nlinarith [hd1.1, hd2.1]))
      _ = 2 * (d₂ - d₁) / ((1 + d₁) * (1 + d₂)) := one_mul _
      _ ≤ 2 * (d₂ - d₁) := div_le_self (by linarith) (by nlinarith [hd1.1, hd2.1])
  have hu_lt : u₂ < u₁ := by
    have hmono := F2_strictMono_u (d := d₂) (σ := σ) (by linarith [hd2.1]) (by linarith [hd2.2]) hσ
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt'
    · linarith
    · linarith [hmono hu1 hu2 hlt']
  have hu_diff_bd : u₁ - u₂ ≤ 100 * (d₂ - d₁) := by
    have ⟨hlo, _⟩ := u_diff_bound (d := d₂) (u₁ := u₂) (u₂ := u₁) (σ := σ)
      (by linarith [hd2.1]) (by linarith [hd2.2]) hu2 hu1 hσ
    rw [abs_of_pos (by linarith), show F2 d₂ u₁ σ - F2 d₂ u₂ σ = F2 d₂ u₁ σ - F2 d₁ u₁ σ by linarith,
        abs_of_pos (by linarith)] at hlo
    linarith
  have hΦ_diff_pos : 0 < Φ u₁ - Φ u₂ := sub_pos.mpr (Φ_strictMono hu_lt)
  have hΦ_diff_hi : Φ u₁ - Φ u₂ ≤ 15 * (d₂ - d₁) := by
    have hF2_der : ∀ v ∈ Icc u₂ u₁, HasDerivAt (fun x => F2 d₂ x σ) (deriv (fun x => F2 d₂ x σ) v) v := by
      intro v hv
      have hvK : v ∈ Icc (-1 : ℝ) 0 := ⟨le_trans hu2.1 hv.1, le_trans hv.2 hu1.2⟩
      have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := v) (σ := σ) (by linarith [hvK.1]) (by linarith [hσ.1])
      have hφW := φ_geW_le_of_good hvK.1 hσ.1 hσ.2.2.2.2.1
      rcases F2_deriv_u_lower (d := d₂) (u := v) (σ := σ) (by linarith [hd2.1]) (by linarith [hd2.2]) hvK.1 hvK.2 hσ.1 hσ.2.2.2.1 hgeW h1md h1mb hφW
        with ⟨_, hdv, _, _⟩
      rwa [hdv.deriv]
    rcases exists_ratio_hasDerivAt_eq_ratio_slope
      (fun x => F2 d₂ x σ) (fun v => deriv (fun x => F2 d₂ x σ) v) hu_lt
      (fun v hv => (hF2_der v hv).continuousAt.continuousWithinAt)
      (fun v hv => hF2_der v (Ioo_subset_Icc_self hv))
      Φ φ
      (fun v _ => (hasDerivAt_Φ v).continuousAt.continuousWithinAt)
      (fun v _ => hasDerivAt_Φ v) with ⟨ξ, hξ, hrat⟩
    have hξK : ξ ∈ Icc (-1 : ℝ) 0 := ⟨le_trans hu2.1 hξ.1.le, le_trans hξ.2.le hu1.2⟩
    have ⟨_, h1mb, _, h1md, _, hgeW⟩ := superexp_bounds (u := ξ) (σ := σ) (by linarith [hξK.1]) (by linarith [hσ.1])
    have hφW := φ_geW_le_of_good hξK.1 hσ.1 hσ.2.2.2.2.1
    have hφξ_lo := φ_gt_on_unit hξK.1 hξK.2
    have hφσ_le := φ_le_four_tenths σ
    have hderiv_ratio : (2 / 15 : ℝ) * φ ξ ≤ deriv (fun v => F2 d₂ v σ) ξ := by
      set geR := 1 - Φ ξ; set geW := geWOf ξ σ; set b1 := b1Of ξ σ; set d1 := d1Of ξ σ
      set N := geR - geW; set De := geR + geW + 10 * (1 - d1 / 2)
      set db1 := 2 * σ * b1 * (1 - b1); set dgeW := -φ (2 * σ + ξ)
      have hDe_ge : 5 < De := by dsimp [De, d1, d1Of]; linarith [Φ_lt_one ξ, Φ_pos (-(2 * σ + ξ))]
      have hDe_le : De < 61 / 10 := by
        dsimp [De, geR, geW, d1]
        have h1 : geWOf ξ σ < 1 / 10000 := lt_of_le_of_lt hgeW hσ.2.2.1
        have h2 : 1 - d1Of ξ σ < 2 / 10000 := by linarith [hσ.2.2.1]
        linarith [Φ_pos ξ]
      have hDe_sub_N : 5 ≤ De - N := by dsimp [De, N, d1, d1Of]; linarith
      have hb1_p' : 0 < b1 := by unfold b1 b1Of; positivity
      have hb1_lt' : b1 < 1 := by
        unfold b1 b1Of; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + ξ)))]
      have hdb1_p : 0 < db1 := mul_pos (mul_pos (by linarith) hb1_p') (by linarith)
      have hdb1_bd : db1 < 2 / 10000 * φ σ := by
        dsimp [db1]
        have h1 : 2 * σ * b1 ≤ 2 * σ := by nlinarith [hσ.1, hb1_lt']
        have h2 : 2 * σ * b1 * (1 - b1) ≤ (2 * σ) * Real.exp (-(σ ^ 2)) :=
          mul_le_mul h1 h1mb (by linarith) (by linarith [hσ.1])
        linarith [hσ.2.2.2.1]
      have hd_eq : HasDerivAt (fun v => F2 d₂ v σ)
          (db1 * (2 * d₂ / (1 + d₂)) + (φ ξ * (De - N) + dgeW * (De + N) - 10 * N * db1) / De ^ 2) ξ := by
        have hdb1 : HasDerivAt (fun v => b1Of v σ) db1 ξ := hasDerivAt_b1Of_u ξ σ
        have hdd1 : HasDerivAt (fun v => d1Of v σ) (2 * db1) ξ := by
          unfold d1Of; convert (hdb1.const_mul 2).sub_const 1 using 1
        have hdgeR : HasDerivAt (fun v => 1 - Φ v) (-φ ξ) ξ := by
          convert (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_Φ ξ) using 1; ring
        have hdgeW : HasDerivAt (fun v => geWOf v σ) dgeW ξ := hasDerivAt_geWOf_u ξ σ
        have hdN : HasDerivAt (fun v => 1 - Φ v - geWOf v σ) (-φ ξ - dgeW) ξ := hdgeR.sub hdgeW
        have hdDe : HasDerivAt (fun v => 1 - Φ v + geWOf v σ + 10 * (1 - d1Of v σ / 2))
            (-φ ξ + dgeW - 10 * db1) ξ := by
          have hterm : HasDerivAt (fun v => 10 * (1 - d1Of v σ / 2)) (-(10 * db1)) ξ := by
            have := ((hasDerivAt_const ξ (1 : ℝ)).sub (hdd1.div_const 2)).const_mul 10
            rw [show 10 * (0 - 2 * db1 / 2) = -(10 * db1) by ring] at this; exact this
          exact (hdgeR.add hdgeW).add hterm
        have htot := (hdb1.mul_const (2 * d₂ / (1 + d₂))).sub (hdN.div hdDe (by dsimp [De, geR, geW, d1] at hDe_ge; linarith))
        have hfn : (fun v => F2 d₂ v σ) =
            (fun y => b1Of y σ * (2 * d₂ / (1 + d₂))) -
              (fun v => 1 - Φ v - geWOf v σ) / fun v => 1 - Φ v + geWOf v σ + 10 * (1 - d1Of v σ / 2) := by
          ext v; unfold F2; dsimp [Pi.sub_apply, Pi.div_apply]
        have hval : db1 * (2 * d₂ / (1 + d₂)) + (φ ξ * (De - N) + dgeW * (De + N) - 10 * N * db1) / De ^ 2 =
            db1 * (2 * d₂ / (1 + d₂)) -
              ((-φ ξ - dgeW) * (1 - Φ ξ + geWOf ξ σ + 10 * (1 - d1Of ξ σ / 2)) -
                  (1 - Φ ξ - geWOf ξ σ) * (-φ ξ + dgeW - 10 * db1)) /
                (1 - Φ ξ + geWOf ξ σ + 10 * (1 - d1Of ξ σ / 2)) ^ 2 := by
          dsimp [De, N, geR, geW, d1]; ring
        rw [hfn, hval]; exact htot
      rw [hd_eq.deriv]
      have hterm1 : 0 ≤ db1 * (2 * d₂ / (1 + d₂)) :=
        mul_nonneg hdb1_p.le (div_nonneg (by linarith [hd2.1]) (by linarith [hd2.1]))
      have hN_hi : N < 1 := by dsimp [N, geR]; linarith [Φ_pos ξ, Φ_pos (-(2 * σ + ξ))]
      have hN_lo : 0 < N := by
        dsimp [N, geR]
        linarith [Φ_strictMono.monotone hξK.2, Φ_zero, lt_of_le_of_lt hgeW hσ.2.2.1]
      have hDe_N : De + N < 71 / 10 := by linarith
      have hdgeW_lo : -(1 / 10000) * φ σ < dgeW := by dsimp [dgeW]; linarith
      have hDe2 : De ^ 2 < 3721 / 100 := by nlinarith
      have hnum_lo : (2 / 15 : ℝ) * φ ξ * De ^ 2 ≤ φ ξ * (De - N) + dgeW * (De + N) - 10 * N * db1 := by
        have h1 : dgeW * (De + N) > -(1 / 10000) * (4 / 10) * (71 / 10) := by nlinarith
        have h2 : 10 * N * db1 < 10 * 1 * (2 / 10000 * (4 / 10)) := by nlinarith
        have h3 : φ ξ * (De - N) ≥ φ ξ * 5 := mul_le_mul_of_nonneg_left hDe_sub_N (φ_pos ξ).le
        have h4 : (2 / 15 : ℝ) * φ ξ * De ^ 2 ≤ (2 / 15) * φ ξ * (3721 / 100) :=
          mul_le_mul_of_nonneg_left hDe2.le (by linarith [φ_pos ξ])
        linarith
      linarith [(le_div_iff₀ (show 0 < De ^ 2 by positivity)).mpr hnum_lo]
    have hmul : (Φ u₁ - Φ u₂) * ((2 / 15 : ℝ) * φ ξ) ≤ (F2 d₂ u₁ σ - F2 d₂ u₂ σ) * φ ξ :=
      le_trans (mul_le_mul_of_nonneg_left hderiv_ratio hΦ_diff_pos.le) (le_of_eq hrat)
    have hcancel : (Φ u₁ - Φ u₂) * (2 / 15 : ℝ) ≤ F2 d₂ u₁ σ - F2 d₂ u₂ σ :=
      le_of_mul_le_mul_right (by linarith [hmul]) (φ_pos ξ)
    linarith
  have ⟨hτM_diff, hτP_diff⟩ := τ_d_diff_bound (by linarith [hd1.1]) (by linarith [hd2.2]) hlt hσ
  have ⟨hgeW_diff, hd1_diff⟩ := superexp_u_diff_bound hu1 hu2 hσ
  have hgeW_diff' : |geWOf u₂ σ - geWOf u₁ σ| ≤ (1 / 100) * (d₂ - d₁) := by
    rw [abs_sub_comm u₂ u₁, abs_of_pos (show 0 < u₁ - u₂ by linarith)] at hgeW_diff; linarith
  have hd1_diff' : |d1Of u₂ σ - d1Of u₁ σ| ≤ (2 / 100) * (d₂ - d₁) := by
    rw [abs_sub_comm u₂ u₁, abs_of_pos (show 0 < u₁ - u₂ by linarith)] at hd1_diff; linarith
  have hdecomp : F1 d₂ u₂ σ - F1 d₁ u₁ σ =
      (1 - d₂) * (Φ u₁ - Φ u₂) + (d₂ - d₁) * (Φ u₁ + 5 - 5 * (d₁ + d₂)) +
      (1 - d₂) * (τM d₂ σ - τM d₁ σ) - (d₂ - d₁) * τM d₁ σ +
      (1 + d₂) * (τP d₂ σ - τP d₁ σ) + (d₂ - d₁) * τP d₁ σ -
      (1 + d₂) * (geWOf u₂ σ - geWOf u₁ σ) - (d₂ - d₁) * geWOf u₁ σ -
      5 * d₂ * (1 - d1Of u₂ σ - (1 - d1Of u₁ σ)) - 5 * (d₂ - d₁) * (1 - d1Of u₁ σ) := by
    unfold F1; ring
  have ⟨_, _, h1md1_p, h1md1_bd, hgeW1_p, hgeW1_bd⟩ := superexp_bounds (u := u₁) (σ := σ) (by linarith [hu1.1]) (by linarith [hσ.1])
  have ⟨hτM1_le, hτP1_le⟩ := τ_upper_bounds (d := d₁) (σ := σ) (by linarith [hd1.1]) (by linarith [hd1.2]) (by linarith [hσ.1])
  rw [abs_le] at hτM_diff hτP_diff hgeW_diff' hd1_diff'
  have hΦu1_lo : 0 < Φ u₁ := Φ_pos u₁
  have hΦu1_hi : Φ u₁ ≤ 1 / 2 := by linarith [Φ_strictMono.monotone hu1.2, Φ_zero]
  have hτM1_sm : 0 ≤ τM d₁ σ ∧ τM d₁ σ ≤ 1 / 10000 := ⟨(Φ_pos _).le, le_trans hτM1_le hσ.2.1.le⟩
  have hτP1_sm : 0 ≤ τP d₁ σ ∧ τP d₁ σ ≤ 1 / 10000 := by
    refine ⟨(Φ_pos _).le, le_trans hτP1_le ?_⟩
    have : 2 * φ σ / σ ≤ 4 * φ σ / σ := div_le_div_of_nonneg_right (by linarith [φ_pos σ]) hσp.le
    linarith [hσ.2.1]
  have hgeW1_sm : 0 ≤ geWOf u₁ σ ∧ geWOf u₁ σ ≤ 1 / 10000 := ⟨hgeW1_p.le, le_trans hgeW1_bd hσ.2.2.1.le⟩
  have h1md1_sm : 0 ≤ 1 - d1Of u₁ σ ∧ 1 - d1Of u₁ σ ≤ 2 / 10000 := ⟨h1md1_p.le, by linarith [hσ.2.2.1]⟩
  refine ⟨hu_lt, ?_, ?_⟩
  · rw [hdecomp]; nlinarith [hd1.1, hd1.2, hd2.1, hd2.2]
  · rw [hdecomp]; nlinarith [hd1.1, hd1.2, hd2.1, hd2.2]

/-- Existence and uniqueness of the equilibrium `(d, u)` in `[60/1000, 68/1000] × [-1, 0]`. -/
lemma exists_unique_in_box {σ : ℝ} (hσ : GoodSigma σ) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc (60 / 1000 : ℝ) (68 / 1000) ∧ p.2 ∈ Icc (-1 : ℝ) 0 ∧
      F1 p.1 p.2 σ = 0 ∧ F2 p.1 p.2 σ = 0 := by
  let uOf : ℝ → ℝ := fun d =>
    if h : d ∈ Icc (60 / 1000 : ℝ) (68 / 1000) then (exists_unique_u h hσ).choose else 0
  have hu_mem : ∀ d ∈ Icc (60 / 1000 : ℝ) (68 / 1000), uOf d ∈ Icc (-1 : ℝ) 0 := fun d hd => by
    simp only [uOf, hd, ↓reduceDIte]; exact (exists_unique_u hd hσ).choose_spec.1.1
  have hu_eq : ∀ d ∈ Icc (60 / 1000 : ℝ) (68 / 1000), F2 d (uOf d) σ = 0 := fun d hd => by
    simp only [uOf, hd, ↓reduceDIte]; exact (exists_unique_u hd hσ).choose_spec.1.2
  have hu_uniq : ∀ d ∈ Icc (60 / 1000 : ℝ) (68 / 1000), ∀ u ∈ Icc (-1 : ℝ) 0,
      F2 d u σ = 0 → u = uOf d := fun d hd u hu hF2 => by
    simp only [uOf, hd, ↓reduceDIte]; exact (exists_unique_u hd hσ).choose_spec.2 u ⟨hu, hF2⟩
  have hu_lip : ∀ d₁ ∈ Icc (60 / 1000 : ℝ) (68 / 1000), ∀ d₂ ∈ Icc (60 / 1000 : ℝ) (68 / 1000),
      |uOf d₂ - uOf d₁| ≤ 100 * |d₂ - d₁| := by
    intro d₁ hd1 d₂ hd2
    rcases eq_or_ne d₁ d₂ with rfl | hne
    · simp
    have hsh : ∀ a b : ℝ, a ∈ Icc (60 / 1000 : ℝ) (68 / 1000) → b ∈ Icc (60 / 1000 : ℝ) (68 / 1000) →
        a < b → |uOf b - uOf a| ≤ 100 * (b - a) := by
      intro a b ha hb hab
      have ⟨hlo, _⟩ := u_diff_bound (d := b) (u₁ := uOf b) (u₂ := uOf a) (σ := σ)
        (by linarith [hb.1]) (by linarith [hb.2]) (hu_mem b hb) (hu_mem a ha) hσ
      have hshift : F2 b (uOf a) σ - F2 a (uOf a) σ =
          b1Of (uOf a) σ * (2 * (b - a) / ((1 + a) * (1 + b))) := by
        unfold F2
        have hsub : 2 * b / (1 + b) - 2 * a / (1 + a) = 2 * (b - a) / ((1 + a) * (1 + b)) := by
          rw [div_sub_div _ _ (by linarith [hb.1]) (by linarith [ha.1])]; congr 1 <;> ring
        rw [← hsub]; ring
      have hle : |F2 b (uOf a) σ - F2 b (uOf b) σ| ≤ 2 * (b - a) := by
        rw [show F2 b (uOf a) σ - F2 b (uOf b) σ = F2 b (uOf a) σ - F2 a (uOf a) σ by
              linarith [hu_eq a ha, hu_eq b hb], hshift]
        have hb1_p : 0 < b1Of (uOf a) σ := by unfold b1Of; positivity
        have hb1_le1 : b1Of (uOf a) σ ≤ 1 := by
          unfold b1Of; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-(2 * σ * (σ + uOf a)))]
        rw [abs_of_nonneg (mul_nonneg hb1_p.le (div_nonneg (by linarith) (by nlinarith [ha.1, hb.1])))]
        calc b1Of (uOf a) σ * (2 * (b - a) / ((1 + a) * (1 + b)))
            ≤ 1 * (2 * (b - a) / ((1 + a) * (1 + b))) :=
              mul_le_mul_of_nonneg_right hb1_le1 (div_nonneg (by linarith) (by nlinarith [ha.1, hb.1]))
          _ = 2 * (b - a) / ((1 + a) * (1 + b)) := one_mul _
          _ ≤ 2 * (b - a) := div_le_self (by linarith) (by nlinarith [ha.1, hb.1])
      rw [abs_sub_comm (uOf b) (uOf a)]; linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_pos (by linarith : 0 < d₂ - d₁)]; exact hsh d₁ d₂ hd1 hd2 hlt
    · rw [abs_sub_comm d₂ d₁, abs_sub_comm (uOf d₂) (uOf d₁), abs_of_pos (by linarith : 0 < d₁ - d₂)]
      exact hsh d₂ d₁ hd2 hd1 hgt
  have hu_cont : ContinuousOn uOf (Icc (60 / 1000 : ℝ) (68 / 1000)) := by
    rw [Metric.continuousOn_iff]
    intro d hd ε hε
    refine ⟨ε / 100, by linarith, fun d' hd' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |uOf d' - uOf d| ≤ 100 * |d' - d| := hu_lip d hd d' hd'
      _ < 100 * (ε / 100) := by linarith
      _ = ε := by ring
  let g : ℝ → ℝ := fun d => F1 d (uOf d) σ
  have hg_cont : ContinuousOn g (Icc (60 / 1000 : ℝ) (68 / 1000)) := by
    have hτM_c : ContinuousOn (fun d => τM d σ) (Icc (60 / 1000 : ℝ) (68 / 1000)) := fun d hd =>
      (hasDerivAt_τM_d (by linarith [hd.1]) (by linarith [hd.2])).continuousAt.continuousWithinAt
    have hτP_c : ContinuousOn (fun d => τP d σ) (Icc (60 / 1000 : ℝ) (68 / 1000)) := fun d hd =>
      (hasDerivAt_τP_d (by linarith [hd.1]) (by linarith [hd.2])).continuousAt.continuousWithinAt
    have hΦu_c := Φ_continuous.comp_continuousOn hu_cont
    have hgeW_c := (continuous_iff_continuousAt.mpr fun v => (hasDerivAt_geWOf_u v σ).continuousAt).comp_continuousOn hu_cont
    have hd1_c := (continuous_iff_continuousAt.mpr fun v => ((hasDerivAt_b1Of_u v σ).const_mul 2 |>.sub_const 1).continuousAt).comp_continuousOn hu_cont
    have hgd := hΦu_c.sub hτM_c
    have hgdw := hτP_c.sub hgeW_c
    have had := (hd1_c.sub continuousOn_id).div_const 2
    exact (continuousOn_id.mul ((hgd.add hgdw).add (had.const_mul 10))).sub (hgd.sub hgdw)
  have hendpoint : ∀ d ∈ Icc (60 / 1000 : ℝ) (68 / 1000),
      |g d - (d * (Φ (uOf d) + 5 * (1 - d)) - Φ (uOf d))| < 1 / 1000 := by
    intro d hd
    have ⟨hτM_le, hτP_le⟩ := τ_upper_bounds (d := d) (σ := σ) (by linarith [hd.1]) (by linarith [hd.2]) (by linarith [hσ.1])
    have ⟨_, _, h1md_p, h1md_le, hgeW_p, hgeW_le⟩ := superexp_bounds (u := uOf d) (σ := σ) (by linarith [(hu_mem d hd).1]) (by linarith [hσ.1])
    have hdiff : g d - (d * (Φ (uOf d) + 5 * (1 - d)) - Φ (uOf d)) =
        (1 - d) * τM d σ + (1 + d) * (τP d σ - geWOf (uOf d) σ) - 5 * d * (1 - d1Of (uOf d) σ) := by
      dsimp [g, F1]; ring
    rw [hdiff, abs_lt]
    have hτM_p : 0 < τM d σ := Φ_pos _
    have hτP_p : 0 < τP d σ := Φ_pos _
    have hτP_sm : τP d σ ≤ 1 / 10000 := by
      have : 2 * φ σ / σ ≤ 4 * φ σ / σ := div_le_div_of_nonneg_right (by linarith [φ_pos σ]) (by linarith [hσ.1])
      linarith [hσ.2.1]
    have hτM_sm : τM d σ ≤ 1 / 10000 := le_trans hτM_le hσ.2.1.le
    have hgeW_sm : geWOf (uOf d) σ ≤ 1 / 10000 := le_trans hgeW_le hσ.2.2.1.le
    have h1md_sm : 1 - d1Of (uOf d) σ ≤ 2 / 10000 := by linarith [hσ.2.2.1]
    constructor <;> nlinarith [hd.1, hd.2]
  have hF2_rel : ∀ d ∈ Icc (60 / 1000 : ℝ) (68 / 1000),
      |2 * d / (1 + d) - (1 - Φ (uOf d)) / (6 - Φ (uOf d))| < 1 / 1000 := by
    intro d hd
    have h2 := hu_eq d hd; unfold F2 at h2
    have ⟨h1mb_p, h1mb_le, h1md_p, h1md_le, hgeW_p, hgeW_le⟩ := superexp_bounds (u := uOf d) (σ := σ) (by linarith [(hu_mem d hd).1]) (by linarith [hσ.1])
    set geR := 1 - Φ (uOf d); set geW := geWOf (uOf d) σ; set ae := 1 - d1Of (uOf d) σ / 2
    have hgeR_p : 0 < geR := by dsimp [geR]; linarith [Φ_lt_one (uOf d)]
    have hgeR_lt : geR < 1 := by dsimp [geR]; linarith [Φ_pos (uOf d)]
    have hden1_ge : 5 ≤ geR + geW + 10 * ae := by dsimp [ae]; linarith
    have hden1_p : 0 < geR + geW + 10 * ae := by linarith
    have h5_p : 0 < geR + 5 := by linarith
    have heq : (geR - geW) / (geR + geW + 10 * ae) - geR / (geR + 5) =
        (-geW * (2 * geR + 5) - geR * (10 * ae - 5)) / ((geR + geW + 10 * ae) * (geR + 5)) := by
      field_simp [hden1_p.ne', h5_p.ne']; ring
    have hfrac : |(geR - geW) / (geR + geW + 10 * ae) - geR / (geR + 5)| < 8 / 10000 := by
      rw [heq, abs_div, abs_of_pos (mul_pos hden1_p h5_p), div_lt_iff₀ (mul_pos hden1_p h5_p)]
      have hae_diff : 0 ≤ 10 * ae - 5 ∧ 10 * ae - 5 ≤ 10 / 10000 := by
        dsimp [ae]; constructor <;> linarith [hσ.2.2.1]
      rw [abs_lt]; constructor <;> nlinarith [hσ.2.2.1]
    have hb1_diff : |(1 - b1Of (uOf d) σ) * (2 * d / (1 + d))| < 1 / 10000 := by
      rw [abs_of_nonneg (mul_nonneg h1mb_p.le (div_nonneg (by linarith [hd.1]) (by linarith [hd.1])))]
      have : 2 * d / (1 + d) ≤ 1 := by rw [div_le_one (by linarith [hd.1])]; linarith [hd.2]
      nlinarith [hσ.2.2.1]
    rw [show 6 - Φ (uOf d) = geR + 5 by dsimp [geR]; ring]
    have hsp : 2 * d / (1 + d) - geR / (geR + 5) =
        (1 - b1Of (uOf d) σ) * (2 * d / (1 + d)) +
        ((geR - geW) / (geR + geW + 10 * ae) - geR / (geR + 5)) := by linarith
    rw [hsp]
    calc |(1 - b1Of (uOf d) σ) * (2 * d / (1 + d)) +
          ((geR - geW) / (geR + geW + 10 * ae) - geR / (geR + 5))|
        ≤ |(1 - b1Of (uOf d) σ) * (2 * d / (1 + d))| +
          |(geR - geW) / (geR + geW + 10 * ae) - geR / (geR + 5)| := abs_add_le _ _
      _ < 1 / 10000 + 8 / 10000 := by linarith
      _ < 1 / 1000 := by norm_num
  have hg_lo : g (60 / 1000) < 0 := by
    have hd : (60 / 1000 : ℝ) ∈ Icc (60 / 1000) (68 / 1000) := ⟨le_rfl, by norm_num⟩
    have hf2 := hF2_rel _ hd; rw [abs_lt] at hf2
    have hden_p : 0 < 6 - Φ (uOf (60 / 1000)) := by linarith [Φ_lt_one (uOf (60 / 1000))]
    have h1 := (div_lt_iff₀ hden_p).mp (show (1 - Φ (uOf (60 / 1000))) / (6 - Φ (uOf (60 / 1000))) <
      2 * (60 / 1000 : ℝ) / (1 + 60 / 1000) + 1 / 1000 by linarith)
    norm_num at h1
    rw [show (3 / 50 : ℝ) = 60 / 1000 by norm_num] at h1
    have he := hendpoint _ hd; rw [abs_lt] at he
    have hΦ_lo : (32 / 100 : ℝ) < Φ (uOf (60 / 1000)) := by linarith
    linarith
  have hg_hi : 0 < g (68 / 1000) := by
    have hd : (68 / 1000 : ℝ) ∈ Icc (60 / 1000) (68 / 1000) := ⟨by norm_num, le_rfl⟩
    have hf2 := hF2_rel _ hd; rw [abs_lt] at hf2
    have hden_p : 0 < 6 - Φ (uOf (68 / 1000)) := by linarith [Φ_lt_one (uOf (68 / 1000))]
    have h1 := (lt_div_iff₀ hden_p).mp (show 2 * (68 / 1000 : ℝ) / (1 + 68 / 1000) - 1 / 1000 <
      (1 - Φ (uOf (68 / 1000))) / (6 - Φ (uOf (68 / 1000))) by linarith)
    norm_num at h1
    rw [show (17 / 250 : ℝ) = 68 / 1000 by norm_num] at h1
    have he := hendpoint _ hd; rw [abs_lt] at he
    have hΦ_hi : Φ (uOf (68 / 1000)) < 28 / 100 := by linarith
    linarith
  rcases intermediate_value_Icc (by norm_num : (60 / 1000 : ℝ) ≤ 68 / 1000) hg_cont ⟨hg_lo.le, hg_hi.le⟩
    with ⟨d, hd_mem, hd_eq⟩
  refine ⟨(d, uOf d), ⟨hd_mem, hu_mem d hd_mem, hd_eq, hu_eq d hd_mem⟩, ?_⟩
  rintro ⟨d', u'⟩ ⟨hd', hu', hF1', hF2'⟩
  have hu_eq' : u' = uOf d' := hu_uniq d' hd' u' hu' hF2'
  have hd_eq' : d' = d := by
    rcases lt_trichotomy d' d with hlt | rfl | hgt
    · linarith [(F1_along_F2_bounds hd' hd_mem hu' (hu_mem d hd_mem) hlt hσ hF2' (hu_eq d hd_mem)).2.1]
    · rfl
    · linarith [(F1_along_F2_bounds hd_mem hd' (hu_mem d hd_mem) hu' hgt hσ (hu_eq d hd_mem) hF2').2.1]
  ext <;> simp [hd_eq', hu_eq']

set_option maxHeartbeats 1600000 in
/-- Main theorem: for Ye's model (arXiv:1612.08486v1) with `σ_v = 1, μ = 1, μ_z = 10`,
deterministic liquidity `Z⁺ = Z⁻ = 5`, and admissible delay-cost CDF `G(d) = d / 2` on `[0, 2]`:
there exists `s > 0` such that:
1. For every `σe ∈ (0, s)`, there is a **unique** equilibrium pair `(s0, s1)`.
2. For all `σe₁ < σe₂` in `(0, s)` and every equilibrium pair at each, **both** dark-pool adverse
   selection `Rbar - Runder` and net informed dark-pool participation `γdR - γdW` are strictly
   decreasing in `σe` (strictly increasing with information precision). -/
theorem ye_dark_pools_high_precision_monotone :
    ∃ s : ℝ, 0 < s ∧
      (∀ σe ∈ Ioo 0 s, ∃! p : ℝ × ℝ, IsEquilibrium σe p.1 p.2) ∧
      (∀ σe₁ ∈ Ioo 0 s, ∀ σe₂ ∈ Ioo 0 s, σe₁ < σe₂ →
        ∀ s0₁ s1₁ s0₂ s1₂ : ℝ,
          IsEquilibrium σe₁ s0₁ s1₁ → IsEquilibrium σe₂ s0₂ s1₂ →
          Rbar - Runder σe₂ s0₂ s1₂ < Rbar - Runder σe₁ s0₁ s1₁ ∧
          γdR σe₂ s0₂ s1₂ - γdW σe₂ s0₂ s1₂ < γdR σe₁ s0₁ s1₁ - γdW σe₁ s0₁ s1₁) := by
  rcases global_localization with ⟨σ_loc, _, hloc⟩
  rcases narrow_to_box with ⟨σ_box, _, hbox⟩
  rcases Filter.eventually_atTop.mp eventually_superexp_lt_φ with ⟨σ_good, hgood⟩
  set σStar : ℝ := max σ_loc (max σ_box σ_good)
  have hσStar_ge : 10 ≤ σStar :=
    le_trans (hgood σ_good le_rfl).1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hbridge : ∀ σe ∈ Ioo 0 (1 / σStar), ∀ s0 s1 : ℝ,
      IsEquilibrium σe s0 s1 →
      let σ := 1 / σe
      let d := dCut σe s0
      let u := (s1 - 1) / σe
      σStar < σ ∧ GoodSigma σ ∧
      d ∈ Icc (60 / 1000 : ℝ) (68 / 1000) ∧ u ∈ Icc (-1 : ℝ) 0 ∧
      s0 = s0Of d σ ∧ s1 = s1Of u σ ∧
      F1 d u σ = 0 ∧ F2 d u σ = 0 := by
    intro σe hσe s0 s1 heq
    set σ := 1 / σe
    have hσ_gt : σStar < σ := by
      rw [show σ = 1 / σe from rfl, lt_div_iff₀ hσe.1]
      linarith [(lt_div_iff₀ (show 0 < σStar by linarith)).mp hσe.2]
    have hσ_g : GoodSigma σ := hgood σ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hσ_gt.le)
    have hσe_loc : σe ∈ Ioo 0 (1 / σ_loc) :=
      ⟨hσe.1, lt_of_lt_of_le hσe.2 (one_div_le_one_div_of_le (by linarith) (le_max_left _ _))⟩
    have ⟨_, hdK, huK⟩ := hloc σe s0 s1 hσe_loc heq
    set d := dCut σe s0; set u := (s1 - 1) / σe
    have hs0_eq : s0 = s0Of d σ := by
      have hth : d = Real.tanh (s0 * σ ^ 2) := by
        dsimp [d]; rw [dCut_eq_tanh]; congr 1; simp [σ]; ring
      have hat : Real.artanh d = s0 * σ ^ 2 := by rw [hth]; exact Real.artanh_tanh (s0 * σ ^ 2)
      unfold s0Of; rw [hat]; field_simp [(show σ ≠ 0 by linarith)]
    have hs1_eq : s1 = s1Of u σ := by unfold s1Of; dsimp [u, σ]; field_simp [hσe.1.ne']; ring
    have heq' : IsEquilibrium (1 / σ) (s0Of d σ) (s1Of u σ) := by
      rw [show 1 / σ = σe by simp [σ], ← hs0_eq, ← hs1_eq]; exact heq
    have hlt' : s0Of d σ < s1Of u σ := by rw [← hs0_eq, ← hs1_eq]; exact heq.2.2.1
    have ⟨hF1, hF2⟩ := (isEquilibrium_iff_F (by linarith) (by linarith [hdK.1]) (by linarith [hdK.2]) hlt').mp heq'
    have ⟨hd_box, hu_box⟩ := hbox σ d u (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hσ_gt.le) hdK huK hF1 hF2
    exact ⟨hσ_gt, hσ_g, hd_box, hu_box, hs0_eq, hs1_eq, hF1, hF2⟩
  refine ⟨1 / σStar, div_pos one_pos (show 0 < σStar by linarith), ?_, ?_⟩
  · intro σe hσe
    set σ := 1 / σe
    have hσ_gt : σStar < σ := by
      rw [show σ = 1 / σe from rfl, lt_div_iff₀ hσe.1]
      linarith [(lt_div_iff₀ (show 0 < σStar by linarith)).mp hσe.2]
    have hσ_g : GoodSigma σ := hgood σ (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hσ_gt.le)
    rcases exists_unique_in_box hσ_g with ⟨⟨d, u⟩, ⟨hd, hu, hF1, hF2⟩, huniq⟩
    have hlt_s : s0Of d σ < s1Of u σ := by
      unfold s0Of s1Of
      have ha_le : Real.artanh d ≤ 1 / 2 := by
        rw [Real.artanh_eq_half_log ⟨by linarith [hd.1], by linarith [hd.2]⟩]
        have hq : (1 + d) / (1 - d) ≤ 2 := by rw [div_le_iff₀ (by linarith [hd.2])]; linarith [hd.2]
        linarith [Real.log_le_log (div_pos (by linarith [hd.1]) (by linarith [hd.2])) hq,
                  Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : Real.artanh d / σ ^ 2 ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (show 0 < σ ^ 2 by nlinarith [hσ_g.1]) (by norm_num)]; nlinarith [hσ_g.1]
      have h2 : 1 / 2 ≤ 1 + u / σ := by
        have : -1 / σ ≤ u / σ := div_le_div_of_nonneg_right hu.1 (by linarith [hσ_g.1])
        have : -1 / 10 ≤ -1 / σ := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hσ_g.1])]; linarith [hσ_g.1]
        linarith
      linarith
    have heq : IsEquilibrium σe (s0Of d σ) (s1Of u σ) := by
      have h := (isEquilibrium_iff_F (by linarith) (by linarith [hd.1]) (by linarith [hd.2]) hlt_s).mpr ⟨hF1, hF2⟩
      rwa [show 1 / σ = σe by simp [σ]] at h
    refine ⟨(s0Of d σ, s1Of u σ), heq, ?_⟩
    rintro ⟨s0', s1'⟩ heq'
    have ⟨_, _, hd', hu', hs0', hs1', hF1', hF2'⟩ := hbridge σe hσe s0' s1' heq'
    have hp := huniq (dCut σe s0', (s1' - 1) / σe) ⟨hd', hu', hF1', hF2'⟩
    have hd_eq : dCut σe s0' = d := congr_arg Prod.fst hp
    have hu_eq : (s1' - 1) / σe = u := congr_arg Prod.snd hp
    ext
    · dsimp; rw [hs0', hd_eq]
    · dsimp; rw [hs1', hu_eq]
  · intro σe₁ hσe₁ σe₂ hσe₂ hσe_lt s0₁ s1₁ s0₂ s1₂ heq₁ heq₂
    set σA := 1 / σe₂; set σB := 1 / σe₁
    have hσAB : σA < σB := one_div_lt_one_div_of_lt hσe₁.1 hσe_lt
    have ⟨hσA_gt, hσA_g, hdA, huA, hs0A, hs1A, hF1A, hF2A⟩ := hbridge σe₂ hσe₂ s0₂ s1₂ heq₂
    have ⟨_, hσB_g, hdB, huB, hs0B, hs1B, hF1B, hF2B⟩ := hbridge σe₁ hσe₁ s0₁ s1₁ heq₁
    set dA := dCut σe₂ s0₂; set uA := (s1₂ - 1) / σe₂
    set dB := dCut σe₁ s0₁; set uB := (s1₁ - 1) / σe₁
    rcases exists_unique_u hdA hσB_g with ⟨u', ⟨hu'_mem, hF2'⟩, _⟩
    have hgood_Icc : ∀ t ∈ Icc σA σB, GoodSigma t := fun t ht =>
      hgood t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hσA_gt.le ht.1))
    have hinv_Icc : ∀ t ∈ Icc σA σB, 1 / t ^ 2 < 1 / 100 := fun t ht => (hgood_Icc t ht).2.2.2.2.2.1
    have hexp_Icc : ∀ t ∈ Icc σA σB, Real.exp (-(1 / (2 * t ^ 2))) > 99 / 100 := fun t ht => (hgood_Icc t ht).2.2.2.2.2.2
    have ⟨hΔτP_pos, hΔτM_ge⟩ := τ_diff_σ_cmp (d := dA) (by linarith [hdA.1]) (by linarith [hdA.2])
      hσA_g.1 hσAB hinv_Icc hexp_Icc
    set ΔτP := τP dA σA - τP dA σB
    have hΔgeW : |geWOf uA σB - geWOf uA σA| ≤ (1 / 1000) * ΔτP := by
      have h := abs_diff_le_τP_diff (d := dA) (f := fun t => geWOf uA t) (f' := fun t => -2 * φ (2 * t + uA))
        (by linarith [hdA.1]) (by linarith [hdA.2]) hσA_g.1 hσAB (c := 2 / 10000) (by norm_num)
        hinv_Icc hexp_Icc (fun t _ => hasDerivAt_geWOf_σ uA t)
        (fun t ht => by
          have hg := hgood_Icc t ht
          have hφ := φ_geW_le_of_good huA.1 hg.1 hg.2.2.2.2.1
          rw [show -2 * φ (2 * t + uA) = -(2 * φ (2 * t + uA)) by ring, abs_neg,
              abs_of_pos (mul_pos (by norm_num) (φ_pos _))]; linarith)
      linarith
    have hΔb1 : |b1Of uA σB - b1Of uA σA| ≤ (1 / 1000) * ΔτP := by
      have h := abs_diff_le_τP_diff (d := dA) (f := fun t => b1Of uA t)
        (f' := fun t => (4 * t + 2 * uA) * b1Of uA t * (1 - b1Of uA t))
        (by linarith [hdA.1]) (by linarith [hdA.2]) hσA_g.1 hσAB (c := 4 / 10000) (by norm_num)
        hinv_Icc hexp_Icc (fun t _ => hasDerivAt_b1Of_σ uA t)
        (fun t ht => by
          have hg := hgood_Icc t ht
          have ⟨h1mb_p, h1mb_le, _, _, _, _⟩ := superexp_bounds (u := uA) (σ := t) (by linarith [huA.1]) (by linarith [hg.1])
          have hb1_p : 0 < b1Of uA t := by unfold b1Of; positivity
          have hb1_lt : b1Of uA t < 1 := by
            unfold b1Of; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(2 * t * (t + uA)))]
          rw [abs_of_pos (mul_pos (mul_pos (by linarith [hg.1, huA.1]) hb1_p) h1mb_p)]
          have h1 : (4 * t + 2 * uA) * b1Of uA t ≤ 4 * t := by nlinarith [hg.1, huA.2]
          calc (4 * t + 2 * uA) * b1Of uA t * (1 - b1Of uA t)
              ≤ (4 * t) * Real.exp (-(t ^ 2)) := mul_le_mul h1 h1mb_le h1mb_p.le (by linarith [hg.1])
            _ = 4 * (t * Real.exp (-(t ^ 2))) := by ring
            _ ≤ 4 / 10000 * φ t := by linarith [hg.2.2.2.1])
      linarith
    have hΔd1 : |d1Of uA σB - d1Of uA σA| ≤ (2 / 1000) * ΔτP := by
      unfold d1Of
      rw [show (2 * b1Of uA σB - 1) - (2 * b1Of uA σA - 1) = 2 * (b1Of uA σB - b1Of uA σA) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hF2_σ : |F2 dA uA σB| ≤ (1 / 100) * ΔτP := by
      rw [show F2 dA uA σB = F2 dA uA σB - F2 dA uA σA by linarith]; unfold F2
      set geR := 1 - Φ uA
      have hgeR_p : 0 < geR := by dsimp [geR]; linarith [Φ_lt_one uA]
      have hgeR_lt : geR < 1 := by dsimp [geR]; linarith [Φ_pos uA]
      set DeB := geR + geWOf uA σB + 10 * (1 - d1Of uA σB / 2)
      set DeA := geR + geWOf uA σA + 10 * (1 - d1Of uA σA / 2)
      have hDeB_ge : 5 ≤ DeB := by
        have h1 := (superexp_bounds (u := uA) (σ := σB) (by linarith [huA.1]) (by linarith [hσB_g.1])).2.2.1
        have h2 := (superexp_bounds (u := uA) (σ := σB) (by linarith [huA.1]) (by linarith [hσB_g.1])).2.2.2.2.1
        dsimp [DeB]; linarith
      have hDeA_ge : 5 ≤ DeA := by
        have h1 := (superexp_bounds (u := uA) (σ := σA) (by linarith [huA.1]) (by linarith [hσA_g.1])).2.2.1
        have h2 := (superexp_bounds (u := uA) (σ := σA) (by linarith [huA.1]) (by linarith [hσA_g.1])).2.2.2.2.1
        dsimp [DeA]; linarith
      have hfrac : |(geR - geWOf uA σB) / DeB - (geR - geWOf uA σA) / DeA| ≤ (9 / 1000) * ΔτP := by
        have hDe_diff : |DeB - DeA| ≤ (11 / 1000) * ΔτP := by
          rw [show DeB - DeA = (geWOf uA σB - geWOf uA σA) - 5 * (d1Of uA σB - d1Of uA σA) by dsimp [DeB, DeA]; ring]
          calc |(geWOf uA σB - geWOf uA σA) - 5 * (d1Of uA σB - d1Of uA σA)|
              ≤ |geWOf uA σB - geWOf uA σA| + |5 * (d1Of uA σB - d1Of uA σA)| := abs_sub _ _
            _ = |geWOf uA σB - geWOf uA σA| + 5 * |d1Of uA σB - d1Of uA σA| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
            _ ≤ (11 / 1000) * ΔτP := by linarith
        have heq : (geR - geWOf uA σB) / DeB - (geR - geWOf uA σA) / DeA =
            (-(geWOf uA σB - geWOf uA σA) * DeA - (geR - geWOf uA σA) * (DeB - DeA)) / (DeB * DeA) := by
          field_simp [(show DeB ≠ 0 by linarith), (show DeA ≠ 0 by linarith)]; ring
        have hDe_pos : 0 < DeB * DeA := mul_pos (by linarith) (by linarith)
        rw [heq, abs_div, abs_of_pos hDe_pos, div_le_iff₀ hDe_pos]
        have hNA : |geR - geWOf uA σA| ≤ 1 := by
          have ⟨_, _, _, _, hgp, hgl⟩ := superexp_bounds (u := uA) (σ := σA) (by linarith [huA.1]) (by linarith [hσA_g.1])
          rw [abs_le]; constructor <;> linarith [hσA_g.2.2.1]
        have hnum : |-(geWOf uA σB - geWOf uA σA) * DeA - (geR - geWOf uA σA) * (DeB - DeA)| ≤
            |geWOf uA σB - geWOf uA σA| * DeA + |DeB - DeA| :=
          calc |-(geWOf uA σB - geWOf uA σA) * DeA - (geR - geWOf uA σA) * (DeB - DeA)|
              ≤ |-(geWOf uA σB - geWOf uA σA) * DeA| + |(geR - geWOf uA σA) * (DeB - DeA)| := abs_sub _ _
            _ = |geWOf uA σB - geWOf uA σA| * DeA + |geR - geWOf uA σA| * |DeB - DeA| := by
                rw [abs_mul, abs_neg, abs_of_pos (show 0 < DeA by linarith), abs_mul]
            _ ≤ |geWOf uA σB - geWOf uA σA| * DeA + 1 * |DeB - DeA| := by
                have := mul_le_mul_of_nonneg_right hNA (abs_nonneg (DeB - DeA)); linarith
            _ = |geWOf uA σB - geWOf uA σA| * DeA + |DeB - DeA| := by ring
        have h1 : |geWOf uA σB - geWOf uA σA| * DeA ≤ (1 / 1000) * ΔτP * DeA :=
          mul_le_mul_of_nonneg_right hΔgeW (by linarith)
        have h2 : |DeB - DeA| ≤ (11 / 1000) * ΔτP := hDe_diff
        have h3 : (1 / 1000) * ΔτP * DeA + (11 / 1000) * ΔτP ≤ (9 / 1000) * ΔτP * (DeB * DeA) := by
          have hDeA_pos : 0 < DeA := by linarith
          have h4 : (11 / 1000) * ΔτP ≤ (11 / 5000) * ΔτP * DeA := by nlinarith
          have h5 : (1 / 1000 + 11 / 5000) * ΔτP * DeA ≤ (9 / 1000 * 5) * ΔτP * DeA := by
            have : (1 / 1000 + 11 / 5000 : ℝ) ≤ 9 / 1000 * 5 := by norm_num
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hΔτP_pos.le) hDeA_pos.le
          have h6 : (9 / 1000 * 5) * ΔτP * DeA ≤ (9 / 1000) * ΔτP * (DeB * DeA) := by
            have : 5 * DeA ≤ DeB * DeA := mul_le_mul_of_nonneg_right hDeB_ge hDeA_pos.le
            nlinarith
          linarith
        linarith
      have hterm1 : |(b1Of uA σB - b1Of uA σA) * (2 * dA / (1 + dA))| ≤ (1 / 1000) * ΔτP := by
        have hc_nn : 0 ≤ 2 * dA / (1 + dA) := div_nonneg (by linarith [hdA.1]) (by linarith [hdA.1])
        rw [abs_mul, abs_of_nonneg hc_nn]
        have : 2 * dA / (1 + dA) ≤ 1 := by rw [div_le_one (by linarith [hdA.1])]; linarith [hdA.2]
        calc |b1Of uA σB - b1Of uA σA| * (2 * dA / (1 + dA))
            ≤ |b1Of uA σB - b1Of uA σA| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ ≤ (1 / 1000) * ΔτP := by linarith
      have hrearr : b1Of uA σB * (2 * dA / (1 + dA)) - (geR - geWOf uA σB) / DeB -
          (b1Of uA σA * (2 * dA / (1 + dA)) - (geR - geWOf uA σA) / DeA) =
          (b1Of uA σB - b1Of uA σA) * (2 * dA / (1 + dA)) -
          ((geR - geWOf uA σB) / DeB - (geR - geWOf uA σA) / DeA) := by ring
      rw [hrearr]
      calc |(b1Of uA σB - b1Of uA σA) * (2 * dA / (1 + dA)) -
            ((geR - geWOf uA σB) / DeB - (geR - geWOf uA σA) / DeA)|
          ≤ |(b1Of uA σB - b1Of uA σA) * (2 * dA / (1 + dA))| +
            |(geR - geWOf uA σB) / DeB - (geR - geWOf uA σA) / DeA| := abs_sub _ _
        _ ≤ (1 / 100) * ΔτP := by linarith only [hterm1, hfrac]
    have hu'_diff : |u' - uA| ≤ (1 / 2) * ΔτP := by
      have ⟨hlo, _⟩ := u_diff_bound (d := dA) (u₁ := uA) (u₂ := u') (σ := σB)
        (by linarith [hdA.1]) (by linarith [hdA.2]) huA hu'_mem hσB_g
      rw [show F2 dA u' σB - F2 dA uA σB = -F2 dA uA σB by linarith, abs_neg] at hlo
      linarith
    have hΦ_u'_diff : |Φ u' - Φ uA| ≤ (2 / 10) * ΔτP := by
      rcases eq_or_ne u' uA with rfl | hne
      · simp; linarith
      have hbd : ∀ a b : ℝ, a < b → |Φ b - Φ a| ≤ (4 / 10) * (b - a) := fun a b hab => by
        rcases exists_hasDerivAt_eq_slope Φ φ hab
          (fun v _ => (hasDerivAt_Φ v).continuousAt.continuousWithinAt)
          (fun v _ => hasDerivAt_Φ v) with ⟨ξ, _, hslope⟩
        have heq : Φ b - Φ a = φ ξ * (b - a) := by rw [eq_div_iff (by linarith)] at hslope; exact hslope.symm
        rw [heq, abs_mul, abs_of_pos (φ_pos _), abs_of_pos (by linarith)]
        exact mul_le_mul_of_nonneg_right (φ_le_four_tenths ξ) (by linarith)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_sub_comm u' uA, abs_of_pos (by linarith)] at hu'_diff
        rw [abs_sub_comm (Φ u') (Φ uA)]; exact le_trans (hbd u' uA hlt) (by linarith)
      · rw [abs_of_pos (by linarith)] at hu'_diff; exact le_trans (hbd uA u' hgt) (by linarith)
    have ⟨hΔgeW_u, hΔd1_u⟩ := superexp_u_diff_bound huA hu'_mem hσB_g
    have hΔgeW_u' : |geWOf u' σB - geWOf uA σB| ≤ (1 / 1000) * ΔτP := by linarith
    have hΔd1_u' : |d1Of u' σB - d1Of uA σB| ≤ (1 / 1000) * ΔτP := by linarith
    have hF1_neg : (17 / 10 : ℝ) * ΔτP ≤ -F1 dA u' σB := by
      rw [show -F1 dA u' σB = F1 dA uA σA - F1 dA u' σB by linarith]
      have hdecomp : F1 dA uA σA - F1 dA u' σB =
          (1 - dA) * (Φ u' - Φ uA) +
          (1 - dA) * (τM dA σA - τM dA σB) +
          (1 + dA) * (τP dA σA - τP dA σB) +
          (1 + dA) * (geWOf u' σB - geWOf uA σA) +
          5 * dA * (d1Of uA σA - d1Of u' σB) := by unfold F1; ring
      rw [hdecomp]; rw [abs_le] at hΦ_u'_diff hΔgeW hΔgeW_u' hΔd1 hΔd1_u'
      have hgw_tot : -((2 / 1000) * ΔτP) ≤ geWOf u' σB - geWOf uA σA := by linarith
      have hd1_tot : -((3 / 1000) * ΔτP) ≤ d1Of uA σA - d1Of u' σB := by linarith
      nlinarith [hdA.1, hdA.2]
    have hd_lt : dA < dB := by
      rcases lt_trichotomy dA dB with hlt | heq | hgt
      · exact hlt
      · have hF2B' : F2 dA uB σB = 0 := by rw [heq]; exact hF2B
        have hu_eq' : u' = uB := (exists_unique_u hdA hσB_g).unique ⟨hu'_mem, hF2'⟩ ⟨huB, hF2B'⟩
        have hF1B' : F1 dA uB σB = 0 := by rw [heq]; exact hF1B
        rw [hu_eq', hF1B'] at hF1_neg; linarith
      · linarith [(F1_along_F2_bounds hdB hdA huB hu'_mem hgt hσB_g hF2B hF2').2.1]
    have hgap : (17 / 10 : ℝ) * ΔτP ≤ 20 * (dB - dA) := by
      linarith [(F1_along_F2_bounds hdA hdB hu'_mem huB hd_lt hσB_g hF2' hF2B).2.2]
    have hR_ok : Rbar - Runder σe₂ s0₂ s1₂ < Rbar - Runder σe₁ s0₁ s1₁ := by
      have ⟨_, _, _, _, _, _, _, h1mR1, _, _⟩ := eq_relations heq₁
      have ⟨_, _, _, _, _, _, _, h1mR2, _, _⟩ := eq_relations heq₂
      simp only [Rbar]; rw [h1mR1, h1mR2]
      rw [div_lt_div_iff₀ (by linarith [hdA.1]) (by linarith [hdB.1])]; nlinarith
    have hngd_id : ∀ (d u σ : ℝ), d < 1 → F1 d u σ = 0 →
        (Φ u - τM d σ) - (τP d σ - geWOf u σ) =
          5 * d + 2 * d / (1 - d) * τP d σ - (5 * d * (1 - d1Of u σ) + 2 * d * geWOf u σ) / (1 - d) := by
      intro d u σ hd1 hF1; unfold F1 at hF1
      field_simp [(show 1 - d ≠ 0 by linarith)]; linarith
    have hngd_eq_fn : ∀ (σe s0 s1 d u σ : ℝ), σ = 1 / σe → d = dCut σe s0 → u = (s1 - 1) / σe →
        s0 = s0Of d σ → s1 = s1Of u σ → 0 < σ → d < 1 → F1 d u σ = 0 →
        γdR σe s0 s1 - γdW σe s0 s1 =
          5 * d + 2 * d / (1 - d) * τP d σ - (5 * d * (1 - d1Of u σ) + 2 * d * geWOf u σ) / (1 - d) := by
      intro σe s0 s1 d u σ hσe_def _ _ hs0 hs1 hσp hd1 hF1
      have hσe' : σe = 1 / σ := by rw [hσe_def]; simp
      have hγR : γdR σe s0 s1 = Φ u - τM d σ := by
        unfold γdR τM; rw [hs0, hs1, hσe']; unfold s0Of s1Of
        congr 2 <;> field_simp [hσp.ne'] <;> ring
      have hγW : γdW σe s0 s1 = τP d σ - geWOf u σ := by
        unfold γdW τP geWOf; rw [hs0, hs1, hσe']; unfold s0Of s1Of
        have e1 : (1 + u / σ + 1) / (1 / σ) = 2 * σ + u := by field_simp [hσp.ne']; ring
        have e2 : (Real.artanh d / σ ^ 2 + 1) / (1 / σ) = Real.artanh d / σ + σ := by field_simp [hσp.ne']
        rw [e1, e2]
        have h1 := Φ_neg (2 * σ + u)
        have h2 := Φ_neg (Real.artanh d / σ + σ)
        rw [show -(Real.artanh d / σ + σ) = -Real.artanh d / σ - σ by ring] at h2
        linarith
      rw [hγR, hγW]; exact hngd_id d u σ hd1 hF1
    have hngd_ok : γdR σe₂ s0₂ s1₂ - γdW σe₂ s0₂ s1₂ < γdR σe₁ s0₁ s1₁ - γdW σe₁ s0₁ s1₁ := by
      rw [hngd_eq_fn σe₂ s0₂ s1₂ dA uA σA rfl rfl rfl hs0A hs1A (by linarith [hσA_g.1]) (by linarith [hdA.2]) hF1A,
          hngd_eq_fn σe₁ s0₁ s1₁ dB uB σB rfl rfl rfl hs0B hs1B (by linarith [hσB_g.1]) (by linarith [hdB.2]) hF1B]
      have hτP_d_bd := (τ_d_diff_bound (by linarith [hdA.1]) (by linarith [hdB.2]) hd_lt hσB_g).2
      rw [abs_le] at hτP_d_bd
      have hcoef_mono : 2 * dA / (1 - dA) ≤ 2 * dB / (1 - dB) := by
        rw [div_le_div_iff₀ (by linarith [hdA.2]) (by linarith [hdB.2])]; nlinarith
      have hcoef_hi : 2 * dA / (1 - dA) ≤ 15 / 100 := by
        rw [div_le_iff₀ (by linarith [hdA.2])]; linarith [hdA.2]
      have hcoef_pos : 0 < 2 * dA / (1 - dA) := div_pos (by linarith [hdA.1]) (by linarith [hdA.2])
      have hτP_term : 2 * dB / (1 - dB) * τP dB σB - 2 * dA / (1 - dA) * τP dA σA ≥
          -(15 / 100) * ΔτP - (1 / 100) * (dB - dA) := by
        have h1 : 2 * dA / (1 - dA) * τP dB σB ≤ 2 * dB / (1 - dB) * τP dB σB :=
          mul_le_mul_of_nonneg_right hcoef_mono (Φ_pos _).le
        have h2 : τP dB σB - τP dA σA = -ΔτP - (τP dA σB - τP dB σB) := by dsimp [ΔτP]; ring
        have h3 : 2 * dA / (1 - dA) * (τP dB σB - τP dA σA) ≥
            -(15 / 100) * ΔτP - (15 / 100) * ((1 / 100) * (dB - dA)) := by
          rw [h2]; nlinarith
        linarith
      have huB_lt : uB < u' := (F1_along_F2_bounds hdA hdB hu'_mem huB hd_lt hσB_g hF2' hF2B).1
      have huB_bd : u' - uB ≤ 100 * (dB - dA) := by
        have ⟨hlo, _⟩ := u_diff_bound (d := dB) (u₁ := uB) (u₂ := u') (σ := σB)
          (by linarith [hdB.1]) (by linarith [hdB.2]) huB hu'_mem hσB_g
        have hshift : F2 dB u' σB - F2 dA u' σB =
            b1Of u' σB * (2 * (dB - dA) / ((1 + dA) * (1 + dB))) := by
          unfold F2
          have hsub : 2 * dB / (1 + dB) - 2 * dA / (1 + dA) = 2 * (dB - dA) / ((1 + dA) * (1 + dB)) := by
            field_simp [(show 1 + dB ≠ 0 by linarith [hdB.1]), (show 1 + dA ≠ 0 by linarith [hdA.1])]; ring
          rw [← hsub]; ring
        have hshift_le : F2 dB u' σB - F2 dA u' σB ≤ 2 * (dB - dA) := by
          rw [hshift]
          have hb1_le1 : b1Of u' σB ≤ 1 := by
            unfold b1Of; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (-(2 * σB * (σB + u')))]
          calc b1Of u' σB * (2 * (dB - dA) / ((1 + dA) * (1 + dB)))
              ≤ 1 * (2 * (dB - dA) / ((1 + dA) * (1 + dB))) :=
                mul_le_mul_of_nonneg_right hb1_le1 (div_nonneg (by linarith) (by nlinarith [hdA.1, hdB.1]))
            _ = 2 * (dB - dA) / ((1 + dA) * (1 + dB)) := one_mul _
            _ ≤ 2 * (dB - dA) := div_le_self (by linarith) (by nlinarith [hdA.1, hdB.1])
        have hshift_pos : 0 < F2 dB u' σB - F2 dA u' σB := by
          rw [hshift]; exact mul_pos (by unfold b1Of; positivity) (div_pos (by linarith) (by nlinarith [hdA.1, hdB.1]))
        rw [abs_of_pos (by linarith), show F2 dB u' σB - F2 dB uB σB = F2 dB u' σB - F2 dA u' σB by linarith,
            abs_of_pos hshift_pos] at hlo
        linarith
      have ⟨hgeW_uB, hd1_uB⟩ := superexp_u_diff_bound huB hu'_mem hσB_g
      rw [abs_of_pos (show 0 < u' - uB by linarith only [huB_lt])] at hgeW_uB hd1_uB
      rw [abs_le] at hΔgeW hΔgeW_u' hΔd1 hΔd1_u' hgeW_uB hd1_uB
      have h1mdB_le : 1 - d1Of uB σB ≤ (1 - d1Of uA σA) + (3 / 1000) * ΔτP + (2 / 100) * (dB - dA) := by
        linarith only [hΔd1.1, hΔd1_u'.1, hd1_uB.2, huB_bd]
      have hgeW_B_le : geWOf uB σB ≤ geWOf uA σA + (2 / 1000) * ΔτP + (1 / 100) * (dB - dA) := by
        linarith only [hΔgeW.2, hΔgeW_u'.2, hgeW_uB.1, huB_bd]
      have hE_diff : (5 * dB * (1 - d1Of uB σB) + 2 * dB * geWOf uB σB) / (1 - dB) -
          (5 * dA * (1 - d1Of uA σA) + 2 * dA * geWOf uA σA) / (1 - dA) ≤
          (1 / 100) * ΔτP + (1 / 10) * (dB - dA) := by
        have hfac_d : 0 ≤ dB / (1 - dB) - dA / (1 - dA) ∧ dB / (1 - dB) - dA / (1 - dA) ≤ 2 * (dB - dA) := by
          have h1dB : 0 < 1 - dB := by linarith only [hdB.2]
          have h1dA : 0 < 1 - dA := by linarith only [hdA.2]
          have heq : dB / (1 - dB) - dA / (1 - dA) = (dB - dA) / ((1 - dB) * (1 - dA)) := by
            field_simp [h1dB.ne', h1dA.ne']; ring
          rw [heq]; constructor
          · exact div_nonneg (by linarith only [hd_lt]) (mul_nonneg h1dB.le h1dA.le)
          · rw [div_le_iff₀ (mul_pos h1dB h1dA)]
            have hprod : 1 / 2 ≤ (1 - dB) * (1 - dA) := by nlinarith only [hdA.2, hdB.2]
            nlinarith only [hd_lt, hprod]
        have h1md_A : 0 < 1 - d1Of uA σA ∧ 1 - d1Of uA σA ≤ 2 / 10000 := by
          have hb := superexp_bounds (u := uA) (σ := σA) (by linarith only [huA.1]) (by linarith only [hσA_g.1])
          exact ⟨hb.2.2.1, by linarith only [hb.2.2.2.1, hσA_g.2.2.1]⟩
        have hgw_A : 0 < geWOf uA σA ∧ geWOf uA σA ≤ 1 / 10000 := by
          have hb := superexp_bounds (u := uA) (σ := σA) (by linarith only [huA.1]) (by linarith only [hσA_g.1])
          exact ⟨hb.2.2.2.2.1, le_trans hb.2.2.2.2.2 hσA_g.2.2.1.le⟩
        have hd_rat : dB / (1 - dB) ≤ 1 / 10 := by
          rw [div_le_iff₀ (by linarith only [hdB.2])]; linarith only [hdB.2]
        have hsplit : (5 * dB * (1 - d1Of uB σB) + 2 * dB * geWOf uB σB) / (1 - dB) -
            (5 * dA * (1 - d1Of uA σA) + 2 * dA * geWOf uA σA) / (1 - dA) =
            (dB / (1 - dB) - dA / (1 - dA)) * (5 * (1 - d1Of uA σA) + 2 * geWOf uA σA) +
            (dB / (1 - dB)) * (5 * (1 - d1Of uB σB - (1 - d1Of uA σA)) + 2 * (geWOf uB σB - geWOf uA σA)) := by
          field_simp [(show 1 - dB ≠ 0 by linarith only [hdB.2]), (show 1 - dA ≠ 0 by linarith only [hdA.2])]; ring
        rw [hsplit]
        have htermA : (dB / (1 - dB) - dA / (1 - dA)) * (5 * (1 - d1Of uA σA) + 2 * geWOf uA σA) ≤
            (2 * (dB - dA)) * (12 / 10000) :=
          mul_le_mul hfac_d.2 (by linarith only [h1md_A.2, hgw_A.2])
            (by linarith only [h1md_A.1, hgw_A.1]) (by linarith only [hd_lt])
        have htermB : (dB / (1 - dB)) * (5 * (1 - d1Of uB σB - (1 - d1Of uA σA)) + 2 * (geWOf uB σB - geWOf uA σA)) ≤
            (1 / 10) * ((19 / 1000) * ΔτP + (12 / 100) * (dB - dA)) := by
          have hdB_nn : 0 ≤ dB / (1 - dB) := div_nonneg (by linarith only [hdB.1]) (by linarith only [hdB.2])
          have hbr_le : 5 * (1 - d1Of uB σB - (1 - d1Of uA σA)) + 2 * (geWOf uB σB - geWOf uA σA) ≤
              (19 / 1000) * ΔτP + (12 / 100) * (dB - dA) := by linarith only [h1mdB_le, hgeW_B_le]
          calc (dB / (1 - dB)) * (5 * (1 - d1Of uB σB - (1 - d1Of uA σA)) + 2 * (geWOf uB σB - geWOf uA σA))
              ≤ (dB / (1 - dB)) * ((19 / 1000) * ΔτP + (12 / 100) * (dB - dA)) :=
                mul_le_mul_of_nonneg_left hbr_le hdB_nn
            _ ≤ (1 / 10) * ((19 / 1000) * ΔτP + (12 / 100) * (dB - dA)) :=
                mul_le_mul_of_nonneg_right hd_rat (by linarith only [hΔτP_pos, hd_lt])
        linarith only [htermA, htermB, hΔτP_pos, hd_lt]
      linarith only [hgap, hτP_term, hE_diff, hΔτP_pos, hd_lt]
    exact ⟨hR_ok, hngd_ok⟩

end YeDarkPoolsFull

#print axioms YeDarkPoolsFull.ye_dark_pools_high_precision_monotone
