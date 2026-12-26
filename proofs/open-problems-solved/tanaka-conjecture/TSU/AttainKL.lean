import TSU.Base
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Section 8: the divergence and bounded test functions -/

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal Topology symmDiff

namespace TSU

variable {α : Type*} [mα : MeasurableSpace α] {μ ν : Measure α}

theorem young_klFun {x : ℝ} (hx : 0 ≤ x) (f : ℝ) : x * f ≤ klFun x + (exp f - 1) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [klFun, (exp_pos f).le]
  · have h := mul_le_mul_of_nonneg_left (add_one_le_exp (f - log x)) hx.le
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
    rw [klFun]; nlinarith

theorem integrable_bdd [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {k : ℝ}
    (hk : ∀ x, |f x| ≤ k) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable k (Eventually.of_forall hk)

theorem integrable_exp_bdd [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {k : ℝ}
    (hk : ∀ x, |f x| ≤ k) : Integrable (fun x => exp (f x) - 1) μ := by
  refine (Integrable.of_bound (hf.exp).aestronglyMeasurable (exp k)
    (Eventually.of_forall fun x => ?_)).sub (integrable_const _)
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.2 ((le_abs_self _).trans (hk x))

theorem dv_le [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (h : klDiv μ ν ≤ ENNReal.ofReal c) {f : α → ℝ} (hf : Measurable f) {k : ℝ}
    (hk : ∀ x, |f x| ≤ k) : ∫ x, f x ∂μ ≤ ∫ x, (exp (f x) - 1) ∂ν + c := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 (h.trans_lt ENNReal.ofReal_lt_top).ne
  have h1 : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν ≤ c := by
    rw [← toReal_klDiv_eq_integral_klFun hac]
    exact ENNReal.toReal_le_of_le_ofReal hc h
  have i1 := (integrable_klFun_rnDeriv_iff hac).2 hint
  have i2 := integrable_exp_bdd (μ := ν) hf hk
  rw [← integral_rnDeriv_smul hac]
  have h2 : ∫ x, (μ.rnDeriv ν x).toReal • f x ∂ν
      ≤ ∫ x, (klFun (μ.rnDeriv ν x).toReal + (exp (f x) - 1)) ∂ν :=
    integral_mono ((integrable_rnDeriv_smul_iff hac).2 (integrable_bdd hf hk)) (i1.add i2)
      fun x => young_klFun ENNReal.toReal_nonneg _
  rw [integral_add i1 i2] at h2
  linarith

theorem klDiv_le_of_dv [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (h : ∀ (f : α → ℝ) (k : ℝ), Measurable f → (∀ x, |f x| ≤ k) →
      ∫ x, f x ∂μ ≤ ∫ x, (exp (f x) - 1) ∂ν + c) : klDiv μ ν ≤ ENNReal.ofReal c := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    have h1 : ∀ k : ℕ, (k : ℝ) * μ.real s ≤ c := fun k => by
      have h2 := h (s.indicator fun _ => (k : ℝ)) k (measurable_const.indicator hs) fun x => by
        by_cases hx : x ∈ s <;> simp [hx]
      rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm] at h2
      have h3 : ∫ x, (exp (s.indicator (fun _ => (k : ℝ)) x) - 1) ∂ν = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
        simp [hx]
      rwa [h3, zero_add] at h2
    have h2 : μ.real s = 0 := by
      by_contra hne
      have hp : 0 < μ.real s := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      obtain ⟨k, hk⟩ := exists_nat_gt (c / μ.real s)
      rw [div_lt_iff₀ hp] at hk
      linarith [h1 k]
    exact (measureReal_eq_zero_iff).1 h2
  set r : α → ℝ := fun x => (μ.rnDeriv ν x).toReal with hr
  have mr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  set q : ℕ → α → ℝ := fun m x => max (1 / ((m : ℝ) + 1)) (min (r x) (m + 1)) with hq
  have mq : ∀ m, Measurable (q m) := fun m =>
    measurable_const.max (mr.min measurable_const)
  have hm0 : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  have hm1 : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ (m : ℝ) + 1 := fun m => by
    rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hq0 : ∀ m x, 0 < q m x := fun m x => (hm0 m).trans_le (le_max_left _ _)
  have hq1 : ∀ m x, q m x ≤ m + 1 := fun m x => max_le (hm1 m) (min_le_right _ _)
  have hlog : ∀ m x, |log (q m x)| ≤ log ((m : ℝ) + 1) := fun m x => by
    rw [abs_le]; constructor
    · have := log_le_log (hm0 m) (le_max_left _ _ : _ ≤ q m x)
      rwa [one_div, log_inv, ← one_div] at this
    · exact log_le_log (hq0 m x) (hq1 m x)
  have key : ∀ m, ∫⁻ x, ENNReal.ofReal (klFun (q m x)) ∂ν ≤ ENNReal.ofReal c := fun m => by
    have mL : Measurable fun x => log (q m x) := (mq m).log
    have h1 := h _ _ mL (hlog m)
    have i1 : Integrable (fun x => r x * log (q m x)) ν :=
      (integrable_rnDeriv_smul_iff hac).2 (integrable_bdd mL (hlog m))
    have i2 := integrable_exp_bdd (μ := ν) mL (hlog m)
    rw [← integral_rnDeriv_smul hac] at h1
    have hle : ∀ x, klFun (q m x) ≤ r x * log (q m x) - (exp (log (q m x)) - 1) := fun x => by
      rw [exp_log (hq0 m x), klFun]
      have : q m x * log (q m x) ≤ r x * log (q m x) := by
        rcases le_total (r x) (q m x) with hh | hh
        · rcases hh.eq_or_lt with e | hlt
          · rw [← e]
          · have : q m x ≤ 1 := by
              have e : q m x = 1 / ((m : ℝ) + 1) := by
                rcases max_choice (1 / ((m : ℝ) + 1)) (min (r x) (m + 1)) with e | e
                · exact e
                · exact absurd (e.le.trans (min_le_left _ _)) (not_le.2 hlt)
              rw [e, div_le_one (by positivity)]
              linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            exact mul_le_mul_of_nonpos_right hh (log_nonpos (hq0 m x).le this)
        · rcases hh.eq_or_lt with e | hlt
          · rw [← e]
          · have : 1 ≤ q m x := by
              have : (m : ℝ) + 1 ≤ q m x := by
                by_contra hn
                push Not at hn
                have h5 : min (r x) ((m : ℝ) + 1) ≤ q m x := le_max_right _ _
                rcases min_choice (r x) ((m : ℝ) + 1) with e | e <;> rw [e] at h5 <;> linarith
              linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            exact mul_le_mul_of_nonneg_right hh (log_nonneg this)
      linarith
    calc _ ≤ ∫⁻ x, ENNReal.ofReal (r x * log (q m x) - (exp (log (q m x)) - 1)) ∂ν :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
      _ = ENNReal.ofReal (∫ x, (r x * log (q m x) - (exp (log (q m x)) - 1)) ∂ν) :=
          (ofReal_integral_eq_lintegral_ofReal (i1.sub i2) (Eventually.of_forall fun x =>
            (klFun_nonneg (hq0 m x).le).trans (hle x))).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_sub i1 i2]
          simp only [smul_eq_mul] at h1
          linarith
  have lim : ∀ x, Tendsto (fun m => ENNReal.ofReal (klFun (q m x))) atTop
      (𝓝 (ENNReal.ofReal (klFun (r x)))) := fun x => by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_klFun.tendsto _).comp ?_)
    have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun m : ℕ => min (r x) ((m : ℝ) + 1)) atTop (𝓝 (r x)) := by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (r x)
      filter_upwards [eventually_ge_atTop N] with m hm
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      rw [min_eq_left (by linarith)]
    have h3 := h1.max h2
    rwa [max_eq_right (ENNReal.toReal_nonneg : 0 ≤ r x)] at h3
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  calc _ = ∫⁻ x, liminf (fun m => ENNReal.ofReal (klFun (q m x))) atTop ∂ν :=
        lintegral_congr fun x => (lim x).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ x, ENNReal.ofReal (klFun (q m x)) ∂ν) atTop :=
        lintegral_liminf_le fun m => (measurable_klFun.comp (mq m)).ennreal_ofReal
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal c) atTop :=
        liminf_le_liminf (Eventually.of_forall key)
    _ = _ := by simp

end TSU
