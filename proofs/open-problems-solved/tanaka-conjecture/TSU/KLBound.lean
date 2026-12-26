import TSU.Base

/-!
# Layer (b1): lower bound on a Kullback-Leibler divergence by a test function

If `∫ exp f dν ≤ 1` then `∫ f dμ ≤ KL(μ ‖ ν)`.
-/

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace TSU

theorem ofReal_integral_le_klDiv {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → ℝ} (hfm : Measurable f)
    (hf : Integrable f μ) (hexp : ∫⁻ x, ENNReal.ofReal (exp (f x)) ∂ν ≤ 1) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ klDiv μ ν := by
  by_cases h : μ ≪ ν ∧ Integrable (llr μ ν) μ
  swap
  · rw [klDiv, ite_eq_right h]; exact le_top
  obtain ⟨hac, hint⟩ := h
  have hei : Integrable (fun x => exp (f x)) ν := by
    refine ⟨(by fun_prop : Measurable fun x => exp (f x)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (exp_pos _).le)]
    exact hexp.trans_lt ENNReal.one_lt_top
  have hle : ∫ x, exp (f x) ∂ν ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => (exp_pos _).le)
      hei.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hexp)
  have hpos : 0 < ∫ x, exp (f x) ∂ν := integral_exp_pos hei
  have hlog : log (∫ x, exp (f x) ∂ν) ≤ 0 := log_nonpos hpos.le hle
  have : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted hei
  have hac' : μ ≪ ν.tilted f := hac.trans (absolutelyContinuous_tilted hei)
  have h1 := integral_llr_tilted_right hac hf hei hint
  have h2 := integral_llr_add_sub_measure_univ_nonneg hac'
    (integrable_llr_tilted_right hac hf hint hei)
  simp only [probReal_univ] at h2
  rw [klDiv_of_ac_of_integrable hac hint]
  apply ENNReal.ofReal_le_ofReal
  simp only [probReal_univ]
  linarith

end TSU
