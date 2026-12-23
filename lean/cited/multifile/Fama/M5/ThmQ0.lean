import Fama.M5.ThmQ

/-!
# Lemma Q0 and the unconditional Theorem Q for Gaussian-smoothed convolutions

`ν = N(0,v) * ρ` is the law of `G + R` (`G ~ N(0,v)`, `R ~ ρ` independent), `v ≠ 0`,
`ρ` a probability measure with `Integrable id`.  For `f` measurable with `|f y| ≤ L|y| + C`:

`conv f ν x = exp(-x²/(2v)) · ∫ f(g+r) exp(x g / v) d(N ⊗ ρ)`   (Cameron–Martin shift)

and the integral is `mgf⁺ - mgf⁻` of two finite measures (densities `f⁺, f⁻`) whose exponential
moments are finite everywhere, hence real-analytic on all of ℝ (Mathlib `analyticAt_mgf`).

**Lean-checked vs not.**  Checked (no extra hypotheses beyond those in the signatures):
Lemma Q0 for `ν = N(0,v) * ρ` (`lemmaQ0`, `v ≠ 0`, `ρ` probability with first moment), the
Cameron–Martin representation (`conv_eq`), Lemma Q1 for a maximiser set over all of ℝ
(`conv_eq_of_argmax`), and Theorem Q for two such Gaussian-smoothed laws (`thmQ_gauss`,
`thmQ_argmax_gauss`).  NOT checked here: that equilibrium laws have the Gaussian-smoothed form
(modelling hypothesis); a capped feasible set `[−B,B]`, `|V1| ≤ 1` as a set statement and the
finite-support conclusion (see `ThmQFull.lean`); Theorem Q″ (spectral gap, `V1 = ∅`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Fama.M5.ThmQ0

open Fama.M5.ThmQ

section gauss
variable {v : ℝ≥0}

lemma integrable_exp_gauss (a : ℝ) :
    Integrable (fun t : ℝ => Real.exp (a * t)) (gaussianReal 0 v) :=
  integrable_exp_mul_gaussianReal (μ := 0) (v := v) a

lemma integrable_abs_mul_exp (a : ℝ) :
    Integrable (fun t : ℝ => |t| * Real.exp (a * t)) (gaussianReal 0 v) := by
  have h1 := integrable_exp_gauss (v := v) (a + 1)
  have h2 := integrable_exp_gauss (v := v) (a - 1)
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Measurable fun t : ℝ => |t| * Real.exp (a * t)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    calc |t| * Real.exp (a * t) ≤ Real.exp |t| * Real.exp (a * t) := by gcongr
      _ = Real.exp (|t| + a * t) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((a + 1) * t) + Real.exp ((a - 1) * t) := by
        rcases le_total 0 t with h | h
        · rw [abs_of_nonneg h]
          have : t + a * t = (a + 1) * t := by ring
          rw [this]; linarith [Real.exp_pos ((a - 1) * t)]
        · rw [abs_of_nonpos h]
          have : -t + a * t = (a - 1) * t := by ring
          rw [this]; linarith [Real.exp_pos ((a + 1) * t)]

/-- Integrability of `F(g+r) exp(a g)` on `N ⊗ ρ` for `F` of linear growth. -/
lemma integrable_weighted (F : ℝ → ℝ) (hF : Measurable F) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hb : ∀ y, |F y| ≤ K * |y| + D) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => F (p.1 + p.2) * Real.exp (a * p.1))
      ((gaussianReal 0 v).prod ρ) := by
  have h1 : Integrable (fun p : ℝ × ℝ => (K * |p.1| + D) * Real.exp (a * p.1))
      ((gaussianReal 0 v).prod ρ) := by
    have : Integrable (fun t : ℝ => (K * |t| + D) * Real.exp (a * t)) (gaussianReal 0 v) := by
      have := ((integrable_abs_mul_exp (v := v) a).const_mul K).add
        ((integrable_exp_gauss (v := v) a).const_mul D)
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]; ring
    exact this.comp_fst ρ
  have h2 : Integrable (fun p : ℝ × ℝ => K * (Real.exp (a * p.1) * |p.2|))
      ((gaussianReal 0 v).prod ρ) := by
    have := ((integrable_exp_gauss (v := v) a).mul_prod (g := fun r : ℝ => |r|)
      (by simpa using hρ.norm)).const_mul K
    exact this
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((hF.comp (measurable_fst.add measurable_snd)).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (a * p.1))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le _ _
    have h4 := hb (p.1 + p.2)
    have h5 : |F (p.1 + p.2)| ≤ K * |p.1| + D + K * |p.2| := by nlinarith
    simp only [Pi.add_apply]
    have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos (a * p.1)).le
    nlinarith

/-- Cameron–Martin shift for the centred Gaussian. -/
lemma cameron_martin (hv : v ≠ 0) (h : ℝ → ℝ) (x : ℝ) :
    ∫ g, h (x + g) ∂gaussianReal 0 v
      = Real.exp (-(x ^ 2) / (2 * v)) * ∫ g, h g * Real.exp (x / v * g) ∂gaussianReal 0 v := by
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv,
    ← integral_const_mul]
  have hv' : (0 : ℝ) < v := by positivity
  have e1 : ∫ g, gaussianPDFReal 0 v g • h (x + g)
      = ∫ y, gaussianPDFReal 0 v (y - x) * h y := by
    rw [← integral_add_left_eq_self (μ := volume)
      (fun y => gaussianPDFReal 0 v (y - x) * h y) x]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp [smul_eq_mul]
  rw [e1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, gaussianPDFReal_def]
  have : Real.exp (-(y - x - 0) ^ 2 / (2 * v))
      = Real.exp (-(x ^ 2) / (2 * v)) * Real.exp (-(y - 0) ^ 2 / (2 * v))
        * Real.exp (x / v * y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [this]
  ring

end gauss

section main
variable {v : ℝ≥0}

/-- Weight function: positive and negative parts. -/
noncomputable def fpos (f : ℝ → ℝ) (y : ℝ) : ℝ := max (f y) 0
noncomputable def fneg (f : ℝ → ℝ) (y : ℝ) : ℝ := max (-f y) 0

/-- The (finite) measure with density `f⁺(g+r)` w.r.t. `N ⊗ ρ`. -/
noncomputable def mu (F : ℝ → ℝ) (v : ℝ≥0) (ρ : Measure ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 v).prod ρ).withDensity (fun p => ENNReal.ofReal (F (p.1 + p.2)))

lemma integral_mu (F : ℝ → ℝ) (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (t : ℝ) :
    ∫ p, Real.exp (t * p.1) ∂(mu F v ρ)
      = ∫ p, F (p.1 + p.2) * Real.exp (t * p.1) ∂((gaussianReal 0 v).prod ρ) := by
  unfold mu
  rw [integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [ENNReal.toReal_ofReal (hF0 _)]
  · exact ENNReal.measurable_ofReal.comp (hF.comp (measurable_fst.add measurable_snd))
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma integrableExpSet_mu (F : ℝ → ℝ) (hF : Measurable F) (hF0 : ∀ y, 0 ≤ F y) (K D : ℝ)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hb : ∀ y, |F y| ≤ K * |y| + D) (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) :
    integrableExpSet (fun p : ℝ × ℝ => p.1) (mu F v ρ) = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true]
  show Integrable (fun p : ℝ × ℝ => Real.exp (t * p.1)) (mu F v ρ)
  unfold mu
  rw [integrable_withDensity_iff_integrable_smul']
  · refine (integrable_weighted (v := v) F hF K D hK hD hb ρ hρ t).congr
      (Eventually.of_forall fun p => ?_)
    simp [ENNReal.toReal_ofReal (hF0 _)]
  · exact ENNReal.measurable_ofReal.comp (hF.comp (measurable_fst.add measurable_snd))
  · exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

lemma growth_abs (f : ℝ → ℝ) (L C : ℝ) (hb : ∀ y, |f y| ≤ L * |y| + C) (y : ℝ) :
    |f y| ≤ |L| * |y| + |C| :=
  (hb y).trans (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
    (le_abs_self C))

/-- Analyticity of `x ↦ ∫ f(g+r) exp((x/v) g) d(N⊗ρ)`. -/
theorem analytic_W (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (hv : v ≠ 0) :
    AnalyticOnNhd ℝ (fun x : ℝ =>
      ∫ p, f (p.1 + p.2) * Real.exp (x / v * p.1) ∂((gaussianReal 0 v).prod ρ)) Set.univ := by
  have hK : (0 : ℝ) ≤ |L| := abs_nonneg _
  have hD : (0 : ℝ) ≤ |C| := abs_nonneg _
  have hbp : ∀ y, |fpos f y| ≤ |L| * |y| + |C| := fun y => by
    refine le_trans ?_ (growth_abs f L C hb y)
    unfold fpos
    rcases le_total (f y) 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  have hbm : ∀ y, |fneg f y| ≤ |L| * |y| + |C| := fun y => by
    refine le_trans ?_ (growth_abs f L C hb y)
    unfold fneg
    rcases le_total (f y) 0 with h | h
    · simp [max_eq_left (by linarith : 0 ≤ -f y)]
    · simp [h]
  have hmp : Measurable (fpos f) := hf.max measurable_const
  have hmm : Measurable (fneg f) := hf.neg.max measurable_const
  have hp0 : ∀ y, 0 ≤ fpos f y := fun y => le_max_right _ _
  have hm0 : ∀ y, 0 ≤ fneg f y := fun y => le_max_right _ _
  have heq : (fun x : ℝ =>
      ∫ p, f (p.1 + p.2) * Real.exp (x / v * p.1) ∂((gaussianReal 0 v).prod ρ))
      = fun x => mgf (fun p : ℝ × ℝ => p.1) (mu (fpos f) v ρ) (x / v)
          - mgf (fun p : ℝ × ℝ => p.1) (mu (fneg f) v ρ) (x / v) := by
    funext x
    unfold mgf
    rw [integral_mu (v := v) _ hmp hp0 ρ, integral_mu (v := v) _ hmm hm0 ρ,
      ← integral_sub (integrable_weighted (v := v) _ hmp _ _ hK hD hbp ρ hρ _)
        (integrable_weighted (v := v) _ hmm _ _ hK hD hbm ρ hρ _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [fpos, fneg]
    rw [← sub_mul]
    congr 1
    rcases le_total (f (p.1 + p.2)) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [heq]
  intro x _
  have hlin : AnalyticAt ℝ (fun x : ℝ => x / (v : ℝ)) x := by fun_prop
  have a1 := (analyticAt_mgf (X := fun p : ℝ × ℝ => p.1) (μ := mu (fpos f) v ρ)
    (t := x / v) (by rw [integrableExpSet_mu (v := v) _ hmp hp0 _ _ hK hD hbp ρ hρ]; simp)).comp_of_eq
    hlin rfl
  have a2 := (analyticAt_mgf (X := fun p : ℝ × ℝ => p.1) (μ := mu (fneg f) v ρ)
    (t := x / v) (by rw [integrableExpSet_mu (v := v) _ hmm hm0 _ _ hK hD hbm ρ hρ]; simp)).comp_of_eq
    hlin rfl
  exact a1.sub a2

/-- `ν = N(0,v) * ρ`, the law of `G + R`. -/
noncomputable def nu (v : ℝ≥0) (ρ : Measure ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((gaussianReal 0 v).prod ρ)

/-- Cameron–Martin representation of the convolution. -/
theorem conv_eq (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (hv : v ≠ 0) (x : ℝ) :
    conv f (nu v ρ) x = Real.exp (-(x ^ 2) / (2 * v)) *
      ∫ p, f (p.1 + p.2) * Real.exp (x / v * p.1) ∂((gaussianReal 0 v).prod ρ) := by
  have hK : (0 : ℝ) ≤ |L| := abs_nonneg _
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  have hint : Integrable (fun p : ℝ × ℝ => f (x + (p.1 + p.2))) ((gaussianReal 0 v).prod ρ) := by
    have := integrable_weighted (v := v) (fun y => f (x + y)) (hf.comp (measurable_const.add
      measurable_id)) |L| (|L| * |x| + |C|) hK (by positivity) (fun y => by
        have h1 := growth_abs f L C hb (x + y)
        have h2 : |x + y| ≤ |x| + |y| := abs_add_le _ _
        nlinarith [abs_nonneg y, abs_nonneg x]) ρ hρ 0
    simpa using this
  unfold conv nu
  rw [integral_map hmeas.aemeasurable (by
    exact (hf.comp (measurable_const.add measurable_id)).aestronglyMeasurable)]
  rw [integral_prod_symm _ hint]
  have hint2 := integrable_weighted (v := v) f hf |L| |C| hK (abs_nonneg _)
    (growth_abs f L C hb) ρ hρ (x / v)
  rw [show (∫ p, f (p.1 + p.2) * Real.exp (x / v * p.1) ∂((gaussianReal 0 v).prod ρ))
    = ∫ r, ∫ g, f (g + r) * Real.exp (x / v * g) ∂(gaussianReal 0 v) ∂ρ from
    integral_prod_symm (fun p : ℝ × ℝ => f (p.1 + p.2) * Real.exp (x / v * p.1)) hint2,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have := cameron_martin hv (fun y => f (y + r)) x
  simp only [] at this ⊢
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [add_assoc]

/-- **Lemma Q0.** For `f` measurable with linear growth and `ν = N(0,v) * ρ` (`v ≠ 0`, `ρ` a
probability measure with a first moment), `x ↦ ∫ f(x+s) dν(s)` is real-analytic on ℝ. -/
theorem lemmaQ0 (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable id ρ) (hv : v ≠ 0) :
    AnalyticOnNhd ℝ (conv f (nu v ρ)) Set.univ := by
  have hW := analytic_W (v := v) f L C hf hb ρ hρ hv
  have : conv f (nu v ρ) = fun x => Real.exp (-(x ^ 2) / (2 * v)) *
      ∫ p, f (p.1 + p.2) * Real.exp (x / v * p.1) ∂((gaussianReal 0 v).prod ρ) :=
    funext fun x => conv_eq f L C hf hb ρ hρ hv x
  rw [this]
  intro x hx
  have he : AnalyticAt ℝ (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) x := by
    fun_prop
  exact he.mul (hW x hx)

instance (v : ℝ≥0) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (nu v ρ) := by
  unfold nu
  infer_instance

lemma integrable_id_nu (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : Integrable id ρ) :
    Integrable id (nu v ρ) := by
  unfold nu
  have hm : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [integrable_map_measure (by exact measurable_id.aestronglyMeasurable) hm.aemeasurable]
  have := integrable_weighted (v := v) id measurable_id 1 0 zero_le_one le_rfl
    (fun y => by simp) ρ hρ 0
  simpa using this

/-- **Theorem Q, unconditional for Gaussian-smoothed laws.** -/
theorem thmQ_gauss (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (v v' : ℝ≥0) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (ρ ρ' : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : Integrable id ρ) (hρ' : Integrable id ρ')
    (a a' : ℝ) (S S' : Set ℝ) (x0 x0' : ℝ) (hx0 : AccPt x0 (𝓟 S)) (hx0' : AccPt x0' (𝓟 S'))
    (hS : ∀ x ∈ S, conv f (nu v ρ) x = a) (hS' : ∀ x ∈ S', conv f (nu v' ρ') x = a') :
    a = a' :=
  thmQ f L C hf hb (nu v ρ) (nu v' ρ') (integrable_id_nu ρ hρ) (integrable_id_nu ρ' hρ')
    (lemmaQ0 f L C hf hb ρ hρ hv) (lemmaQ0 f L C hf hb ρ' hρ' hv') a a' S S' x0 x0' hx0 hx0' hS hS'

/-- **Lemma Q1 for a maximiser set.**  `U(x) = q·x·(v − (f*ν)(x))` (the entrant's payoff in the
doc, `q ≠ 0`).  If `S` is any set of maximisers of `U` (`U x ≥ U y` for all `y`, `x ∈ S`) having an
accumulation point — not necessarily an interval — then `f*ν ≡ v` on ℝ. -/
theorem conv_eq_of_argmax (f : ℝ → ℝ) (ν : Measure ℝ)
    (hA : AnalyticOnNhd ℝ (conv f ν) Set.univ) (q v : ℝ) (hq : q ≠ 0) (S : Set ℝ) (x0 : ℝ)
    (hx0 : AccPt x0 (𝓟 S))
    (hmax : ∀ x ∈ S, ∀ y, q * y * (v - conv f ν y) ≤ q * x * (v - conv f ν x)) :
    ∀ x, conv f ν x = v := by
  have hfreq : ∃ᶠ z in 𝓝[≠] x0, z ∈ S := accPt_iff_frequently.mp hx0 |> fun h => by
    simpa [frequently_nhdsWithin_iff, and_comm] using h
  obtain ⟨x1, hx1⟩ := (hfreq.mono fun z hz => hz).exists
  set M := q * x1 * (v - conv f ν x1) with hM
  have hU : AnalyticOnNhd ℝ (fun x => q * x * (v - conv f ν x)) Set.univ := by
    intro x hx
    exact ((analyticAt_const.mul analyticAt_id).mul (analyticAt_const.sub (hA x hx)))
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => M) Set.univ := analyticOnNhd_const
  have hEq := hU.eqOn_of_preconnected_of_frequently_eq hconst isPreconnected_univ
    (Set.mem_univ x0) (hfreq.mono fun z hz =>
      le_antisymm (hmax x1 hx1 z) (hmax z hz x1))
  have h0 : M = 0 := by
    have := hEq (Set.mem_univ 0)
    simp at this
    linarith
  have hne : ∀ x, x ≠ 0 → conv f ν x = v := by
    intro x hx
    have := hEq (Set.mem_univ x)
    simp only [h0] at this
    have h2 : q * x ≠ 0 := mul_ne_zero hq hx
    have h3 : v - conv f ν x = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · exact h
    linarith
  have hacc : AccPt (1 : ℝ) (𝓟 {x : ℝ | x ≠ 0}) := by
    have h0 : ∀ᶠ z in 𝓝 (1 : ℝ), z ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have h : ∃ᶠ z in 𝓝[≠] (1 : ℝ), z ∈ {x : ℝ | x ≠ 0} :=
      (eventually_nhdsWithin_of_eventually_nhds h0).frequently
    exact accPt_iff_frequently.mpr (by simpa [frequently_nhdsWithin_iff, and_comm] using h)
  exact conv_eq_const_of_accPt f ν v hA {x : ℝ | x ≠ 0} 1 hacc hne

/-- **Theorem Q, argmax-set form, unconditional (Gaussian-smoothed laws).**  Two types `a, a'`
with entrant payoffs `q x (a − f*ν)`, `q' x (a' − f*ν')`; if each has a set of maximisers with an
accumulation point (any such set, e.g. the whole argmax set, no interval needed), then `a = a'`. -/
theorem thmQ_argmax_gauss (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (v v' : ℝ≥0) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (ρ ρ' : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : Integrable id ρ) (hρ' : Integrable id ρ')
    (q q' a a' : ℝ) (hq : q ≠ 0) (hq' : q' ≠ 0) (S S' : Set ℝ) (x0 x0' : ℝ)
    (hx0 : AccPt x0 (𝓟 S)) (hx0' : AccPt x0' (𝓟 S'))
    (hS : ∀ x ∈ S, ∀ y, q * y * (a - conv f (nu v ρ) y) ≤ q * x * (a - conv f (nu v ρ) x))
    (hS' : ∀ x ∈ S', ∀ y, q' * y * (a' - conv f (nu v' ρ') y)
      ≤ q' * x * (a' - conv f (nu v' ρ') x)) :
    a = a' := by
  have c1 := conv_eq_of_argmax f _ (lemmaQ0 f L C hf hb ρ hρ hv) q a hq S x0 hx0 hS
  have c2 := conv_eq_of_argmax f _ (lemmaQ0 f L C hf hb ρ' hρ' hv') q' a' hq' S' x0' hx0' hS'
  exact thmQ_gauss f L C hf hb v v' hv hv' ρ ρ' hρ hρ' a a' S S' x0 x0'
    hx0 hx0' (fun x _ => c1 x) (fun x _ => c2 x)

#print axioms lemmaQ0
#print axioms thmQ_gauss
#print axioms conv_eq_of_argmax
#print axioms thmQ_argmax_gauss

end main

end Fama.M5.ThmQ0
