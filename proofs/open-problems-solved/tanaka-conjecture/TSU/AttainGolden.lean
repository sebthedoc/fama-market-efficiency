import TSU.Finite

/-! # Section 8 (v): golden formula, and one Gaussian step of the chain rule -/

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Matrix
open scoped ENNReal Topology

namespace TSU

theorem klDiv_withDensity_exp {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g)
    (hμ : μ = ν.withDensity fun x => ENNReal.ofReal (exp (g x))) (hi : Integrable g μ) :
    klDiv μ ν = ENNReal.ofReal (∫ x, g x ∂μ) := by
  have hac : μ ≪ ν := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have h1 : llr μ ν =ᵐ[μ] g := by
    refine hac.ae_le ?_
    have := Measure.rnDeriv_withDensity ν (hg.exp.ennreal_ofReal)
    rw [← hμ] at this
    filter_upwards [this] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  rw [klDiv_of_ac_of_integrable hac (hi.congr h1.symm), integral_congr_ae h1]
  simp

/-- golden formula: the product of the marginals is the best product law -/
theorem klDiv_golden {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure (α × β)}
    [IsProbabilityMeasure μ] (ν : Measure α) [IsProbabilityMeasure ν] (Q : Measure β)
    [IsProbabilityMeasure Q] : klDiv μ (ν.prod (μ.map Prod.snd)) ≤ klDiv μ (ν.prod Q) := by
  by_cases h : μ ≪ ν.prod Q ∧ Integrable (llr μ (ν.prod Q)) μ
  swap
  · have : klDiv μ (ν.prod Q) = ∞ := by rw [klDiv, ite_eq_right h]
    rw [this]; exact le_top
  obtain ⟨hac, hint⟩ := h
  set ρ : Measure β := μ.map Prod.snd with hρ
  have : IsProbabilityMeasure ρ := isProb_map measurable_snd.aemeasurable
  have hQ : (ν.prod Q).map Prod.snd = Q := by simp
  have hρQ : ρ ≪ Q := by have := hac.map measurable_snd; rwa [hQ] at this
  set g := ρ.rnDeriv Q with hg
  have mg : Measurable g := Measure.measurable_rnDeriv _ _
  have eρ : Q.withDensity g = ρ := Measure.withDensity_rnDeriv_eq _ _ hρQ
  have eR : ν.prod ρ = (ν.prod Q).withDensity fun z => g z.2 := by
    rw [← prod_withDensity_right mg, eρ]
  have gpos : ∀ᵐ z ∂μ, 0 < g z.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (Measure.rnDeriv_pos hρQ)
  have gfin : ∀ᵐ z ∂μ, g z.2 < ∞ :=
    ae_of_ae_map measurable_snd.aemeasurable (hρQ.ae_le (Measure.rnDeriv_lt_top ρ Q))
  have hR : μ ≪ ν.prod ρ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [eR, withDensity_apply_eq_zero (f := fun z : α × β => g z.2)
      (mg.comp measurable_snd)] at h0
    have h1 := hac h0
    rw [measure_eq_zero_iff_ae_notMem] at h1 ⊢
    filter_upwards [h1, gpos] with z h2 h3 h4
    exact h2 ⟨h3.ne', h4⟩
  have e1 := hac.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := ν.prod Q) hR)
  have e2 : (ν.prod ρ).rnDeriv (ν.prod Q) =ᵐ[μ] fun z => g z.2 := by
    refine hac.ae_le ?_
    rw [eR]; exact Measure.rnDeriv_withDensity _ (mg.comp measurable_snd)
  have e3 : ∀ᵐ z ∂μ, llr μ (ν.prod Q) z = llr μ (ν.prod ρ) z + llr ρ Q z.2 := by
    filter_upwards [e1, e2, gpos, gfin, Measure.rnDeriv_pos hR,
      hR.ae_le (Measure.rnDeriv_lt_top μ (ν.prod ρ))] with z h1 h2 h3 h4 h5 h6
    rw [Pi.mul_apply, h2] at h1
    rw [llr, llr, llr, ← h1, ENNReal.toReal_mul, log_mul
      (ENNReal.toReal_pos h5.ne' h6.ne).ne' (ENNReal.toReal_pos h3.ne' h4.ne).ne']
  have i1 : Integrable (llr ρ Q) ρ := by
    have := integrable_llr_map hac measurable_snd hint
    rwa [hQ] at this
  have i2 : Integrable (fun z : α × β => llr ρ Q z.2) μ := i1.comp_measurable measurable_snd
  have i3 : Integrable (llr μ (ν.prod ρ)) μ := by
    refine (hint.sub i2).congr ?_
    filter_upwards [e3] with z hz
    simp [hz]
  have n := integral_llr_add_sub_measure_univ_nonneg hρQ i1
  have e4 : ∫ z, llr ρ Q z.2 ∂μ = ∫ y, llr ρ Q y ∂ρ :=
    (integral_map measurable_snd.aemeasurable i1.aestronglyMeasurable).symm
  rw [klDiv_of_ac_of_integrable hR i3, klDiv_of_ac_of_integrable hac hint, integral_congr_ae e3,
    integral_add i3 i2, e4]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [probReal_univ] at n ⊢
  linarith

variable {n : ℕ}

/-- the law of the sensor noise over a step of length `h` -/
noncomputable abbrev gam (n : ℕ) (h : ℝ) : Measure (Vec n) :=
  multivariateGaussian 0 (h • (1 : Mat n))

theorem gam_map_add (h : ℝ) (c : Vec n) :
    (gam n h).map (fun w => w + c) = multivariateGaussian c (h • (1 : Mat n)) := by
  unfold gam multivariateGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [add_comm]

theorem quad_smul_one_inv {h : ℝ} (hh : 0 < h) (y : Vec n) :
    quad (h • (1 : Mat n))⁻¹ y = ‖y‖ ^ 2 / h := by
  have e : (h • (1 : Mat n))⁻¹ = h⁻¹ • (1 : Mat n) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul, hh.ne']
  rw [e, quad, smul_mulVec, one_mulVec, dotProduct_smul, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, smul_eq_mul]
  rw [div_eq_inv_mul]
  simp [sq]

/-- log density of the shifted noise -/
noncomputable def shiftLog (h : ℝ) (c w : Vec n) : ℝ := (inner ℝ c w - ‖c‖ ^ 2 / 2) / h

theorem lintegral_shift {h : ℝ} (hh : 0 < h) (c : Vec n) {f : Vec n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (w + c) ∂(gam n h) = ∫⁻ w, ENNReal.ofReal (exp (shiftLog h c w)) * f w ∂(gam n h) := by
  have hS : (h • (1 : Mat n)).PosDef := PosDef.one.smul hh
  rw [← lintegral_map hf (measurable_add_const c), gam_map_add, lintegral_gaussian hS c hf,
    lintegral_gaussian hS 0 (by unfold shiftLog; fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, dens, dens, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 3
  rw [logN, logN, quad_smul_one_inv hh, quad_smul_one_inv hh, shiftLog, sub_zero,
    norm_sub_sq_real, real_inner_comm]
  field_simp
  ring

variable {Θ : Type*} [MeasurableSpace Θ]

theorem integral_inner_gam {h : ℝ} (c : Vec n) : ∫ w, inner ℝ c w ∂(gam n h) = 0 := by
  have := (innerSL ℝ c).integral_comp_comm (μ := gam n h) (φ := fun w => w)
    IsGaussian.integrable_fun_id
  simpa using this

theorem klDiv_shift {h : ℝ} (hh : 0 < h) (μ : Measure Θ) [IsProbabilityMeasure μ] {c : Θ → Vec n}
    (hc : Measurable c) (hi : Integrable (fun p => ‖c p‖ ^ 2) μ) :
    klDiv ((μ.prod (gam n h)).map fun q => (q.1, q.2 + c q.1)) (μ.prod (gam n h))
      = ENNReal.ofReal ((∫ p, ‖c p‖ ^ 2 ∂μ) / (2 * h)) := by
  have mΦ : Measurable fun q : Θ × Vec n => (q.1, q.2 + c q.1) := by fun_prop
  have mL : Measurable fun q : Θ × Vec n => shiftLog h (c q.1) q.2 := by
    unfold shiftLog; fun_prop
  have : IsProbabilityMeasure ((μ.prod (gam n h)).map fun q => (q.1, q.2 + c q.1)) :=
    isProb_map mΦ.aemeasurable
  have hμ : (μ.prod (gam n h)).map (fun q => (q.1, q.2 + c q.1)) = (μ.prod (gam n h)).withDensity
      fun q => ENNReal.ofReal (exp (shiftLog h (c q.1) q.2)) := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf mΦ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
      lintegral_prod (fun q : Θ × Vec n => f (q.1, q.2 + c q.1)) (hf.comp mΦ).aemeasurable,
      lintegral_prod _ (((mL.exp.ennreal_ofReal).mul hf).aemeasurable)]
    exact lintegral_congr fun p =>
      lintegral_shift hh (c p) (f := fun w => f (p, w)) (hf.comp measurable_prodMk_left)
  have iw : Integrable (fun w : Vec n => ‖w‖ ^ 2) (gam n h) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).1 IsGaussian.memLp_two_id
  have i1 : Integrable (fun q : Θ × Vec n => ‖c q.1‖ ^ 2) (μ.prod (gam n h)) := hi.comp_fst _
  have i2 : Integrable (fun q : Θ × Vec n => ‖q.2‖ ^ 2) (μ.prod (gam n h)) := iw.comp_snd _
  have i3 : Integrable (fun q : Θ × Vec n => inner ℝ (c q.1) q.2) (μ.prod (gam n h)) := by
    refine (i1.add i2).mono' (by fun_prop) (Eventually.of_forall fun q => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖c q.1‖ - ‖q.2‖), sq_nonneg ‖c q.1‖, sq_nonneg ‖q.2‖]
  have e : ∀ q : Θ × Vec n, shiftLog h (c q.1) (q.2 + c q.1)
      = (1 / h) * inner ℝ (c q.1) q.2 + (1 / (2 * h)) * ‖c q.1‖ ^ 2 := fun q => by
    rw [shiftLog, inner_add_right, real_inner_self_eq_norm_sq]; field_simp; ring
  have i4 : Integrable (fun q : Θ × Vec n => shiftLog h (c q.1) (q.2 + c q.1))
      (μ.prod (gam n h)) := by
    simp_rw [e]; exact (i3.const_mul _).add (i1.const_mul _)
  rw [klDiv_withDensity_exp mL hμ
    ((integrable_map_measure mL.aestronglyMeasurable mΦ.aemeasurable).2 i4),
    integral_map mΦ.aemeasurable mL.aestronglyMeasurable]
  congr 1
  simp only [e]
  rw [integral_add (i3.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul,
    integral_prod _ i3, integral_prod _ i1]
  simp only [integral_inner_gam, integral_const, probReal_univ, mul_zero, smul_eq_mul, one_mul,
    zero_add]
  field_simp

/-- the kernel `p ↦ N(a p, h I)` -/
noncomputable def stepKer (h : ℝ) (a : Θ → Vec n) : Kernel Θ (Vec n) :=
  (Kernel.id ×ₖ Kernel.const Θ (gam n h)).map fun q => a q.1 + q.2

theorem compProd_stepKer {h : ℝ} (μ : Measure Θ) [IsProbabilityMeasure μ] {a : Θ → Vec n}
    (ha : Measurable a) :
    μ ⊗ₘ stepKer h a = (μ.prod (gam n h)).map fun q => (q.1, a q.1 + q.2) := by
  have m1 : Measurable fun q : Θ × Vec n => a q.1 + q.2 := by fun_prop
  have : IsMarkovKernel (stepKer (n := n) h a) := Kernel.IsMarkovKernel.map _ m1
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_map hf (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun p => ?_
  have hf' : Measurable fun y : Vec n => f (p, y) := hf.comp measurable_prodMk_left
  rw [stepKer, Kernel.lintegral_map _ m1 _ hf', Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, lintegral_prod (fun q : Θ × Vec n => f (p, a q.1 + q.2))
      (hf'.comp m1).aemeasurable,
    lintegral_dirac' _ (by fun_prop)]

/-- one step of the chain rule -/
theorem klDiv_step {h : ℝ} (hh : 0 < h) (μ ν : Measure Θ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : Θ → Vec n} (ha : Measurable a) (hb : Measurable b)
    (hi : Integrable (fun p => ‖a p - b p‖ ^ 2) μ) :
    klDiv ((μ.prod (gam n h)).map fun q => (q.1, a q.1 + q.2))
      ((ν.prod (gam n h)).map fun q => (q.1, b q.1 + q.2))
      ≤ klDiv μ ν + ENNReal.ofReal ((∫ p, ‖a p - b p‖ ^ 2 ∂μ) / (2 * h)) := by
  have m1 : Measurable fun q : Θ × Vec n => a q.1 + q.2 := by fun_prop
  have m2 : Measurable fun q : Θ × Vec n => b q.1 + q.2 := by fun_prop
  have : IsMarkovKernel (stepKer (n := n) h a) := Kernel.IsMarkovKernel.map _ m1
  have : IsMarkovKernel (stepKer (n := n) h b) := Kernel.IsMarkovKernel.map _ m2
  rw [← compProd_stepKer μ ha, ← compProd_stepKer ν hb, klDiv_compProd_eq_add,
    compProd_stepKer μ ha, compProd_stepKer μ hb]
  gcongr
  have hs := klDiv_shift hh μ (ha.sub hb) hi
  simp only [Pi.sub_apply] at hs
  rw [← hs]
  have mb : Measurable fun q : Θ × Vec n => (q.1, b q.1 + q.2) := by fun_prop
  have e : (μ.prod (gam n h)).map (fun q => (q.1, a q.1 + q.2))
      = ((μ.prod (gam n h)).map fun q => (q.1, q.2 + (a q.1 - b q.1))).map
        fun q => (q.1, b q.1 + q.2) := by
    rw [Measure.map_map mb (by fun_prop)]
    congr 1
    funext q
    simp only [Function.comp, Prod.mk.injEq, true_and]
    abel
  rw [e]
  have : IsProbabilityMeasure ((μ.prod (gam n h)).map fun q => (q.1, q.2 + (a q.1 - b q.1))) :=
    isProb_map (by fun_prop)
  exact klDiv_map_le _ _ mb

/-- a step that is the same under both laws -/
theorem klDiv_step_same {h : ℝ} (μ ν : Measure Θ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : Θ → Vec n} (ha : Measurable a) :
    klDiv ((μ.prod (gam n h)).map fun q => (q.1, a q.1 + q.2))
      ((ν.prod (gam n h)).map fun q => (q.1, a q.1 + q.2)) = klDiv μ ν := by
  have m1 : Measurable fun q : Θ × Vec n => a q.1 + q.2 := by fun_prop
  have : IsMarkovKernel (stepKer (n := n) h a) := Kernel.IsMarkovKernel.map _ m1
  rw [← compProd_stepKer μ ha, ← compProd_stepKer ν ha, klDiv_compProd_left]

end TSU
