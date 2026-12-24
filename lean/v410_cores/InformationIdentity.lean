import Mathlib

/-!
# The information identity in discrete time, Gaussian noise

`Market` holds private information `θ` (any measurable space), noise `ε n` that is i.i.d.
`N(0, v)` and jointly independent of `θ`, and orders `x n = f n θ (ε 0, …, ε (n-1))`: a
strategy may read all of `θ` and the earlier noise, hence also the past flow. The public record
is the flow `q n = x n + ε n` alone. There is no public signal and no conditioning on public
news.

Main result, `Market.information_identity`: mutual information between `θ` and the flow before
date `N`, plus the expected divergence of each public predictive law of the flow from the noise
law centred at the public forecast, equals the sum of the mean squared surprises divided by
`2 v`. The divergence terms can be positive also when the predictive law is Gaussian.

Consequences: `Market.information_le`, `Market.information_ne_top` and
`Market.secret_information_le` (the same bound for every measurable function of `θ`).
`productMarket` builds a market for every jointly measurable square integrable strategy, and
`coinMarket` is a two date example with feedback.

This is the discrete time form of Duncan's identity. No novelty is claimed.
-/

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

namespace FamaV410.Learning

/-! ## Two Gaussian compositions -/

section Gauss

variable {Z : Type*} [MeasurableSpace Z]

/-- The kernel `z ↦ N(a z, v)`. -/
noncomputable def gk (a : Z → ℝ) (ha : Measurable a) (v : ℝ≥0) : Kernel Z ℝ :=
  ⟨fun z => gaussianReal (a z) v, by
    have h : (fun z => gaussianReal (a z) v)
        = fun z => (gaussianReal 0 v).map (fun e => a z + e) := by
      funext z; rw [gaussianReal_map_const_add, zero_add]
    rw [h]
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hm : Measurable (fun p : Z × ℝ => a p.1 + p.2) := (ha.comp measurable_fst).add measurable_snd
    have h2 : (fun z => (gaussianReal 0 v).map (fun e => a z + e) s)
        = fun z => gaussianReal 0 v (Prod.mk z ⁻¹' ((fun p : Z × ℝ => a p.1 + p.2) ⁻¹' s)) := by
      funext z
      rw [Measure.map_apply (measurable_const_add _) hs]; rfl
    rw [h2]
    exact measurable_measure_prodMk_left (hm hs)⟩

@[simp] lemma gk_apply (a : Z → ℝ) (ha : Measurable a) (v : ℝ≥0) (z : Z) :
    gk a ha v z = gaussianReal (a z) v := rfl

instance (a : Z → ℝ) (ha : Measurable a) (v : ℝ≥0) : IsMarkovKernel (gk a ha v) :=
  ⟨fun z => by rw [gk_apply]; infer_instance⟩

lemma measurable_gpdf (a : Z → ℝ) (ha : Measurable a) (v : ℝ≥0) :
    Measurable (fun p : Z × ℝ => gaussianPDF (a p.1) v p.2) := by
  unfold gaussianPDF gaussianPDFReal
  fun_prop

lemma compProd_gk (ρ : Measure Z) [SFinite ρ] (a : Z → ℝ) (ha : Measurable a) {v : ℝ≥0}
    (hv : v ≠ 0) :
    ρ ⊗ₘ gk a ha v = (ρ.prod volume).withDensity (fun p => gaussianPDF (a p.1) v p.2) := by
  have h : gk a ha v = (Kernel.const Z (volume : Measure ℝ)).withDensity
      (fun z y => gaussianPDF (a z) v y) := by
    refine Kernel.ext fun z => ?_
    rw [Kernel.withDensity_apply _ (by exact measurable_gpdf a ha v), gk_apply,
      Kernel.const_apply, gaussianReal_of_var_ne_zero _ hv]
  have : IsSFiniteKernel ((Kernel.const Z (volume : Measure ℝ)).withDensity
      (fun z y => gaussianPDF (a z) v y)) := by
    rw [← h]; infer_instance
  rw [h, Measure.compProd_withDensity (by exact measurable_gpdf a ha v), Measure.compProd_const]

lemma log_gpdf_sub (a m y : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    log (gaussianPDFReal a v y) - log (gaussianPDFReal m v y)
      = (a - m) ^ 2 / (2 * v) + (a - m) * (y - a) / v := by
  have hv' : (0 : ℝ) < v := by positivity
  have hc : (√(2 * π * v))⁻¹ ≠ 0 := by positivity
  unfold gaussianPDFReal
  rw [log_mul hc (exp_ne_zero _), log_mul hc (exp_ne_zero _), log_exp, log_exp]
  field_simp
  ring

/-- Divergence between two Gaussian compositions that differ in the mean. -/
lemma gk_divergence (ρ : Measure Z) [IsProbabilityMeasure ρ] (a m : Z → ℝ) (ha : Measurable a)
    (hm : Measurable m) {v : ℝ≥0} (hv : v ≠ 0) (hL : MemLp (fun z => a z - m z) 2 ρ) :
    ρ ⊗ₘ gk a ha v ≪ ρ ⊗ₘ gk m hm v ∧
    Integrable (llr (ρ ⊗ₘ gk a ha v) (ρ ⊗ₘ gk m hm v)) (ρ ⊗ₘ gk a ha v) ∧
    ∫ p, llr (ρ ⊗ₘ gk a ha v) (ρ ⊗ₘ gk m hm v) p ∂(ρ ⊗ₘ gk a ha v)
      = ∫ z, (a z - m z) ^ 2 / (2 * v) ∂ρ := by
  set A := ρ ⊗ₘ gk a ha v with hA
  set C := ρ ⊗ₘ gk m hm v with hC
  set lam := ρ.prod (volume : Measure ℝ) with hlam
  set fa := fun p : Z × ℝ => gaussianPDF (a p.1) v p.2 with hfa
  set fm := fun p : Z × ℝ => gaussianPDF (m p.1) v p.2 with hfm
  have hfam : Measurable fa := measurable_gpdf a ha v
  have hfmm : Measurable fm := measurable_gpdf m hm v
  have hAd : A = lam.withDensity fa := compProd_gk ρ a ha hv
  have hCd : C = lam.withDensity fm := compProd_gk ρ m hm hv
  have hfm0 : ∀ p, fm p ≠ 0 := fun p => (gaussianPDF_pos _ hv _).ne'
  have hfmt : ∀ p, fm p ≠ ∞ := fun p => gaussianPDF_lt_top.ne
  have hlamC : lam ≪ C := by
    rw [hCd]; exact withDensity_absolutelyContinuous' hfmm.aemeasurable (ae_of_all _ hfm0)
  have hAlam : A ≪ lam := by rw [hAd]; exact withDensity_absolutelyContinuous _ _
  have hAC : A ≪ C := hAlam.trans hlamC
  have hllr : llr A C =ᵐ[A]
      fun p => (a p.1 - m p.1) ^ 2 / (2 * v) + (a p.1 - m p.1) * (p.2 - a p.1) / v := by
    have h1 : A.rnDeriv C =ᵐ[lam] fun p => (fm p)⁻¹ * A.rnDeriv lam p := by
      rw [hCd]
      exact Measure.rnDeriv_withDensity_right A lam hfmm.aemeasurable (ae_of_all _ hfm0)
        (ae_of_all _ hfmt)
    have h2 : A.rnDeriv lam =ᵐ[lam] fa := by
      rw [hAd]; exact Measure.rnDeriv_withDensity lam hfam
    refine hAlam.ae_le ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [llr, hp1, hp2, ENNReal.toReal_mul, ENNReal.toReal_inv]
    simp only [hfa, hfm, toReal_gaussianPDF]
    rw [log_mul (inv_ne_zero (gaussianPDFReal_pos _ _ _ hv).ne')
      (gaussianPDFReal_pos _ _ _ hv).ne', log_inv, neg_add_eq_sub, log_gpdf_sub _ _ _ hv]
  -- the two terms
  have hsq : Integrable (fun z => (a z - m z) ^ 2) ρ := hL.integrable_sq
  have hfst : Integrable (fun p : Z × ℝ => (a p.1 - m p.1) ^ 2) A := by
    have : A.fst = ρ := Measure.fst_compProd _ _
    rw [← this, Measure.fst] at hsq
    exact hsq.comp_measurable measurable_fst
  have hnoise : ∀ z, ∫ y, (y - a z) ^ 2 ∂gaussianReal (a z) v = v := by
    intro z
    have h := variance_eq_integral (μ := gaussianReal (a z) v) (X := fun x => x) aemeasurable_id'
    rw [variance_fun_id_gaussianReal, integral_id_gaussianReal] at h
    exact h.symm
  have hsnd : Integrable (fun p : Z × ℝ => (p.2 - a p.1) ^ 2) A := by
    have hmeas : AEStronglyMeasurable (fun p : Z × ℝ => (p.2 - a p.1) ^ 2) A :=
      (by fun_prop : Measurable fun p : Z × ℝ => (p.2 - a p.1) ^ 2).aestronglyMeasurable
    rw [hA] at hmeas ⊢
    rw [Measure.integrable_compProd_iff hmeas]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · simp only [gk_apply]
      exact ((memLp_id_gaussianReal 2).sub (memLp_const (a z))).integrable_sq
    · have : (fun z => ∫ y, ‖(y - a z) ^ 2‖ ∂gk a ha v z) = fun _ => (v : ℝ) := by
        funext z
        simp only [gk_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact hnoise z
      rw [this]; exact integrable_const _
  have hcross : Integrable (fun p : Z × ℝ => (a p.1 - m p.1) * (p.2 - a p.1)) A := by
    have h1 : MemLp (fun p : Z × ℝ => a p.1 - m p.1) 2 A :=
      (memLp_two_iff_integrable_sq (by fun_prop : Measurable fun p : Z × ℝ => a p.1 - m p.1
        ).aestronglyMeasurable).2 hfst
    have h2 : MemLp (fun p : Z × ℝ => p.2 - a p.1) 2 A :=
      (memLp_two_iff_integrable_sq (by fun_prop : Measurable fun p : Z × ℝ => p.2 - a p.1
        ).aestronglyMeasurable).2 hsnd
    exact h1.integrable_mul h2
  have hc0 : ∫ p, (a p.1 - m p.1) * (p.2 - a p.1) / v ∂A = 0 := by
    rw [integral_div, hA, Measure.integral_compProd (hA ▸ hcross)]
    have : ∀ z, ∫ y, (a z - m z) * (y - a z) ∂gaussianReal (a z) v = 0 := by
      intro z
      rw [integral_const_mul, integral_sub ?_ (integrable_const _),
        integral_id_gaussianReal]
      · simp
      · exact (memLp_id_gaussianReal 1).integrable le_rfl
    simp only [gk_apply, this, integral_zero, zero_div]
  have h1 : Integrable (fun p : Z × ℝ => (a p.1 - m p.1) ^ 2 / (2 * v)) A := hfst.div_const _
  have h2 : Integrable (fun p : Z × ℝ => (a p.1 - m p.1) * (p.2 - a p.1) / v) A :=
    hcross.div_const _
  refine ⟨hAC, (h1.add h2).congr hllr.symm, ?_⟩
  rw [integral_congr_ae hllr, integral_add h1 h2, hc0, add_zero, hA,
    Measure.integral_compProd (hA ▸ h1)]
  simp

/-- **Compensation identity for one date.** `ρ` is the law of `z` (private information and past),
`pr` the public part of `z`, `M` the public predictive law of the next flow. -/
lemma compensation {H : Type*} [MeasurableSpace H] (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (pr : Z → H) (hpr : Measurable pr) (a : Z → ℝ) (ha : Measurable a) (m : H → ℝ)
    (hm : Measurable m) {v : ℝ≥0} (hv : v ≠ 0) (hL : MemLp (fun z => a z - m (pr z)) 2 ρ)
    (M : Kernel H ℝ) [IsMarkovKernel M]
    (hM : (ρ ⊗ₘ gk a ha v).map (Prod.map pr id) = ρ.map pr ⊗ₘ M) :
    AEMeasurable (fun h => klDiv (M h) (gaussianReal (m h) v)) (ρ.map pr) ∧
    klDiv (ρ ⊗ₘ gk a ha v) (ρ ⊗ₘ M.comap pr hpr)
      + ∫⁻ h, klDiv (M h) (gaussianReal (m h) v) ∂(ρ.map pr)
      = ENNReal.ofReal (∫ z, (a z - m (pr z)) ^ 2 / (2 * v) ∂ρ) := by
  have : IsProbabilityMeasure (ρ.map pr) := (Measure.isProbabilityMeasure_map_iff hpr.aemeasurable).2 inferInstance
  obtain ⟨hAC, hint, hval⟩ := gk_divergence ρ a (fun z => m (pr z)) ha (hm.comp hpr) hv hL
  set A := ρ ⊗ₘ gk a ha v with hA
  set C := ρ ⊗ₘ gk (fun z => m (pr z)) (hm.comp hpr) v with hC
  set B := ρ ⊗ₘ M.comap pr hpr with hB
  set μH := ρ.map pr with hμH
  set J := μH ⊗ₘ M with hJ
  set K := μH ⊗ₘ gk m hm v with hK
  set π' : Z × ℝ → H × ℝ := Prod.map pr id with hπ
  have hπm : Measurable π' := hpr.prodMap measurable_id
  have hAJ : A.map π' = J := hM
  have hCK : C.map π' = K := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply hπm (hs.prod ht), hπ, Set.preimage_prod_map_prod, Set.preimage_id,
      hC, hK, Measure.compProd_apply_prod (hpr hs) ht, Measure.compProd_apply_prod hs ht, hμH,
      setLIntegral_map hs ((gk m hm v).measurable_coe ht) hpr]
    rfl
  have hJK : J ≪ K := by rw [← hAJ, ← hCK]; exact hAC.map hπm
  -- density of the predictive law with respect to the Gaussian law around the forecast
  set r : H × ℝ → ℝ≥0∞ := J.rnDeriv K with hr
  have hrm : Measurable r := Measure.measurable_rnDeriv _ _
  have hJd : K.withDensity r = J := Measure.withDensity_rnDeriv_eq J K hJK
  have hFm : ∀ t : Set ℝ, MeasurableSet t →
      Measurable (fun h => ∫⁻ y in t, r (h, y) ∂gk m hm v h) := fun t ht =>
    Measurable.setLIntegral_kernel_prod_right (κ := gk m hm v) (f := fun h y => r (h, y)) hrm ht
  have hsec : ∀ t : Set ℝ, MeasurableSet t →
      ∀ᵐ h ∂μH, M h t = ∫⁻ y in t, r (h, y) ∂gk m hm v h := by
    intro t ht
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (M.measurable_coe ht) (hFm t ht)
      fun s hs _ => ?_
    rw [← Measure.compProd_apply_prod hs ht, ← hJ, ← hJd, withDensity_apply _ (hs.prod ht), hK,
      Measure.setLIntegral_compProd hrm hs ht]
  have hBd : B = C.withDensity (fun p => r (π' p)) := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    have h1 : ∀ᵐ z ∂ρ, M (pr z) t = ∫⁻ y in t, r (pr z, y) ∂gk m hm v (pr z) :=
      ae_of_ae_map hpr.aemeasurable (hsec t ht)
    have hrc : Measurable (fun p : Z × ℝ => r (π' p)) := hrm.comp hπm
    rw [withDensity_apply _ (hs.prod ht), hC, Measure.setLIntegral_compProd hrc hs ht, hB,
      Measure.compProd_apply_prod hs ht]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h1] with z hz
    exact hz
  have hrc : Measurable (fun p : Z × ℝ => r (π' p)) := hrm.comp hπm
  have hrA : ∀ᵐ p ∂A, r (π' p) ≠ 0 ∧ r (π' p) ≠ ∞ := by
    have h0 : ∀ᵐ q ∂J, r q ≠ 0 ∧ r q ≠ ∞ := by
      filter_upwards [Measure.rnDeriv_pos hJK, hJK.ae_le (Measure.rnDeriv_lt_top J K)] with q h1 h2
      exact ⟨h1.ne', h2.ne⟩
    rw [← hAJ] at h0
    exact ae_of_ae_map hπm.aemeasurable h0
  have hAB : A ≪ B := by
    refine Measure.AbsolutelyContinuous.mk fun t ht h0 => ?_
    rw [hBd, withDensity_apply _ ht, setLIntegral_eq_zero_iff ht hrc] at h0
    have h1 : ∀ᵐ p ∂A, p ∈ t → r (π' p) = 0 := hAC.ae_le h0
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h1, hrA] with p hp hp' hpt
    exact hp'.1 (hp hpt)
  -- data processing gives finiteness of the predictive divergence
  have hfinAC : klDiv A C ≠ ∞ := klDiv_ne_top hAC hint
  have hfinJK : klDiv J K ≠ ∞ := by
    rw [← hAJ, ← hCK]
    exact ne_top_of_le_ne_top hfinAC (klDiv_map_le (μ := A) (ν := C) hπm)
  have hintJK : Integrable (llr J K) J := (klDiv_ne_top_iff.1 hfinJK).2
  have hintJK' : Integrable (fun p => llr J K (π' p)) A := by
    have h := hintJK
    rw [← hAJ] at h
    have h' := (integrable_map_measure h.aestronglyMeasurable hπm.aemeasurable).1 h
    rw [hAJ] at h'
    exact h'
  have hllr : llr A B =ᵐ[A] fun p => llr A C p - llr J K (π' p) := by
    have h1 : A.rnDeriv B * B.rnDeriv C =ᵐ[C] A.rnDeriv C := Measure.rnDeriv_mul_rnDeriv hAB
    have h2 : B.rnDeriv C =ᵐ[C] fun p => r (π' p) := by
      rw [hBd]; exact Measure.rnDeriv_withDensity C hrc
    filter_upwards [hAC.ae_le h1, hAC.ae_le h2, hrA, Measure.rnDeriv_pos hAC,
      hAC.ae_le (Measure.rnDeriv_lt_top A C)] with p hp1 hp2 hp3 hp4 hp5
    rw [Pi.mul_apply, hp2] at hp1
    have hne : A.rnDeriv B p ≠ 0 ∧ A.rnDeriv B p ≠ ∞ := by
      constructor
      · intro h; rw [h, zero_mul] at hp1; exact hp4.ne hp1
      · intro h; rw [h, ENNReal.top_mul hp3.1] at hp1; exact hp5.ne hp1.symm
    have key : log (A.rnDeriv C p).toReal
        = log (A.rnDeriv B p).toReal + log (r (π' p)).toReal := by
      rw [← hp1, ENNReal.toReal_mul, log_mul (ENNReal.toReal_pos hne.1 hne.2).ne'
        (ENNReal.toReal_pos hp3.1 hp3.2).ne']
    simp only [llr]
    change log (A.rnDeriv B p).toReal = log (A.rnDeriv C p).toReal - log (r (π' p)).toReal
    rw [key]; ring
  have hintAB : Integrable (llr A B) A := (hint.sub hintJK').congr hllr.symm
  have hfinAB : klDiv A B ≠ ∞ := klDiv_ne_top hAB hintAB
  have hsum : (klDiv A B).toReal + (klDiv J K).toReal
      = ∫ z, (a z - m (pr z)) ^ 2 / (2 * v) ∂ρ := by
    have : IsProbabilityMeasure A := by rw [hA]; infer_instance
    have : IsProbabilityMeasure B := by rw [hB]; infer_instance
    have : IsProbabilityMeasure J := by rw [hJ]; infer_instance
    have : IsProbabilityMeasure K := by rw [hK]; infer_instance
    have hmap : ∫ q, llr J K q ∂J = ∫ p, llr J K (π' p) ∂A := by
      have h := integral_map (μ := A) hπm.aemeasurable (f := llr J K)
        (measurable_llr J K).aestronglyMeasurable
      rwa [hAJ] at h
    rw [toReal_klDiv_of_measure_eq hAB (by simp), toReal_klDiv_of_measure_eq hJK (by simp),
      integral_congr_ae hllr, integral_sub hint hintJK', hmap, hval]
    ring
  -- the predictive divergence, date by date in the past
  have hMh : ∀ᵐ h ∂μH, M h = (gk m hm v h).withDensity (fun y => r (h, y)) := by
    have hall : ∀ᵐ h ∂μH, ∀ q : ℚ, M h (Set.Iic (q : ℝ))
        = ∫⁻ y in Set.Iic (q : ℝ), r (h, y) ∂gk m hm v h :=
      ae_all_iff.2 fun q => hsec _ measurableSet_Iic
    filter_upwards [hall, hsec Set.univ MeasurableSet.univ] with h h1 h2
    have hgen : (inferInstance : MeasurableSpace ℝ)
        = MeasurableSpace.generateFrom (⋃ a : ℚ, {Set.Iic (a : ℝ)}) := by
      rw [← Real.borel_eq_generateFrom_Iic_rat]
      exact BorelSpace.measurable_eq
    refine ext_of_generate_finite _ hgen Real.isPiSystem_Iic_rat (fun t ht => ?_) ?_
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at ht
      obtain ⟨q, rfl⟩ := ht
      rw [withDensity_apply _ measurableSet_Iic]
      exact h1 q
    · rw [withDensity_apply _ MeasurableSet.univ]
      exact h2
  have hkl : ∀ᵐ h ∂μH, klDiv (M h) (gaussianReal (m h) v)
      = ∫⁻ y, ENNReal.ofReal (klFun (r (h, y)).toReal) ∂gk m hm v h := by
    filter_upwards [hMh] with h hh
    have hrh : Measurable (fun y => r (h, y)) := hrm.comp measurable_prodMk_left
    have hac : M h ≪ gk m hm v h := by
      rw [hh]; exact withDensity_absolutelyContinuous _ _
    have hd : (M h).rnDeriv (gk m hm v h) =ᵐ[gk m hm v h] fun y => r (h, y) := by
      rw [hh]; exact Measure.rnDeriv_withDensity _ hrh
    rw [← gk_apply m hm v h, klDiv_eq_lintegral_klFun_of_ac hac]
    refine lintegral_congr_ae ?_
    filter_upwards [hd] with y hy
    rw [hy]
  have hφ : Measurable (fun p : H × ℝ => ENNReal.ofReal (klFun (r p).toReal)) :=
    (measurable_klFun.comp hrm.ennreal_toReal).ennreal_ofReal
  have hE : ∫⁻ h, klDiv (M h) (gaussianReal (m h) v) ∂μH = klDiv J K := by
    rw [lintegral_congr_ae hkl, klDiv_eq_lintegral_klFun_of_ac hJK, ← hr, hK,
      Measure.lintegral_compProd hφ]
  refine ⟨?_, ?_⟩
  · exact (hφ.lintegral_kernel_prod_right' (κ := gk m hm v)).aemeasurable.congr
      (by filter_upwards [hkl] with h hh using hh.symm)
  · rw [hE, ← hsum, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfinAB, ENNReal.ofReal_toReal hfinJK]

end Gauss

/-! ## The market -/

/-- The actual objects. `θ` is all private information (value, news, randomisation), in any
measurable space. `ε` is the noise. `f n` is an arbitrary measurable strategy of the private
information and of the noise before date `n`; this includes every reaction to past flow. -/
structure Market (Θ Ω : Type*) [MeasurableSpace Θ] [MeasurableSpace Ω] (P : Measure Ω)
    (v : ℝ≥0) where
  θ : Ω → Θ
  ε : ℕ → Ω → ℝ
  f : (n : ℕ) → Θ → (Fin n → ℝ) → ℝ
  var_ne_zero : v ≠ 0
  measurable_θ : Measurable θ
  measurable_ε : ∀ n, Measurable (ε n)
  measurable_f : ∀ n, Measurable (Function.uncurry (f n))
  law_ε : ∀ n, P.map (ε n) = gaussianReal 0 v
  indep_ε : iIndepFun ε P
  indep_private : IndepFun θ (fun ω n => ε n ω) P
  memLp_order : ∀ n, MemLp (fun ω => f n (θ ω) (fun i : Fin n => ε i ω)) 2 P

namespace Market

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ≥0}
  (S : Market Θ Ω P v)

/-- The noise before date `n`. -/
def noise (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i => S.ε i ω

/-- The order at date `n`. -/
def order (n : ℕ) (ω : Ω) : ℝ := S.f n (S.θ ω) (S.noise n ω)

/-- The order flow at date `n`: order plus noise. -/
def flow (n : ℕ) (ω : Ω) : ℝ := S.order n ω + S.ε n ω

/-- The public record before date `n`. -/
def past (n : ℕ) (ω : Ω) : Fin n → ℝ := fun i => S.flow i ω

/-- The public forecast of the order: its conditional expectation given the public record. -/
noncomputable def forecast (n : ℕ) : Ω → ℝ :=
  P[S.order n | MeasurableSpace.comap (S.past n) inferInstance]

lemma measurable_noise (n : ℕ) : Measurable (S.noise n) :=
  measurable_pi_iff.2 fun i => S.measurable_ε i

lemma measurable_order (n : ℕ) : Measurable (S.order n) :=
  (S.measurable_f n).comp (S.measurable_θ.prodMk (S.measurable_noise n))

lemma measurable_flow (n : ℕ) : Measurable (S.flow n) :=
  (S.measurable_order n).add (S.measurable_ε n)

lemma measurable_past (n : ℕ) : Measurable (S.past n) :=
  measurable_pi_iff.2 fun i => S.measurable_flow i

/-- Noise recovered from private information and past flow. -/
def unflow : (n : ℕ) → Θ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n + 1, t, h => Fin.snoc (unflow n t (Fin.init h))
      (h (Fin.last n) - S.f n t (unflow n t (Fin.init h)))

/-- The order as a function of private information and past flow. -/
def act (n : ℕ) (z : Θ × (Fin n → ℝ)) : ℝ := S.f n z.1 (S.unflow n z.1 z.2)

lemma measurable_unflow (n : ℕ) :
    Measurable (fun z : Θ × (Fin n → ℝ) => S.unflow n z.1 z.2) := by
  induction n with
  | zero => exact measurable_pi_iff.2 fun i => i.elim0
  | succ n ih =>
    have hinit : Measurable (fun z : Θ × (Fin (n + 1) → ℝ) => (z.1, Fin.init z.2)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have h1 := ih.comp hinit
    have h2 : Measurable (fun z : Θ × (Fin (n + 1) → ℝ) =>
        z.2 (Fin.last n) - S.f n z.1 (S.unflow n z.1 (Fin.init z.2))) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd).sub
        ((S.measurable_f n).comp (measurable_fst.prodMk h1))
    refine measurable_pi_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa only [unflow, Fin.snoc_last] using h2
    | cast j =>
      simp only [unflow, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp h1

lemma measurable_act (n : ℕ) : Measurable (S.act n) :=
  (S.measurable_f n).comp (measurable_fst.prodMk (S.measurable_unflow n))

lemma past_succ (n : ℕ) (ω : Ω) : S.past (n + 1) ω = Fin.snoc (S.past n ω) (S.flow n ω) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [past]
  | cast j => simp [past]

lemma init_past (n : ℕ) (ω : Ω) : Fin.init (S.past (n + 1) ω) = S.past n ω := by
  funext i; simp [Fin.init, past]

lemma unflow_past (n : ℕ) (ω : Ω) : S.unflow n (S.θ ω) (S.past n ω) = S.noise n ω := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have hn : S.noise (n + 1) ω = Fin.snoc (S.noise n ω) (S.ε n ω) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [noise]
      | cast j => simp [noise]
    simp only [unflow, S.init_past, ih, hn]
    congr 1
    simp [past, flow, order]

lemma act_past (n : ℕ) (ω : Ω) : S.act n (S.θ ω, S.past n ω) = S.order n ω := by
  simp only [act, S.unflow_past]
  rfl

/-- The flow built from private information and noise. -/
def build : (n : ℕ) → Θ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n + 1, t, e => Fin.snoc (build n t (Fin.init e)) (S.f n t (Fin.init e) + e (Fin.last n))

lemma measurable_build (n : ℕ) :
    Measurable (fun z : Θ × (Fin n → ℝ) => S.build n z.1 z.2) := by
  induction n with
  | zero => exact measurable_pi_iff.2 fun i => i.elim0
  | succ n ih =>
    have hinit : Measurable (fun z : Θ × (Fin (n + 1) → ℝ) => (z.1, Fin.init z.2)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)
    have h2 : Measurable (fun z : Θ × (Fin (n + 1) → ℝ) =>
        S.f n z.1 (Fin.init z.2) + z.2 (Fin.last n)) :=
      ((S.measurable_f n).comp hinit).add
        ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    refine measurable_pi_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa only [build, Fin.snoc_last] using h2
    | cast j =>
      simp only [build, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp (ih.comp hinit)

lemma build_noise (n : ℕ) (ω : Ω) : S.build n (S.θ ω) (S.noise n ω) = S.past n ω := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have hn : Fin.init (S.noise (n + 1) ω) = S.noise n ω := by
      funext i; simp [Fin.init, noise]
    rw [S.past_succ]
    simp only [build, hn, ih]
    congr 1

variable [IsProbabilityMeasure P]

/-- The noise of date `n` is independent of private information and earlier noise. -/
lemma indep_new (n : ℕ) : IndepFun (fun ω => (S.θ ω, S.noise n ω)) (S.ε n) P := by
  have hN := S.measurable_noise n
  have hε := S.measurable_ε n
  have h1 : IndepFun (S.noise n) (S.ε n) P := by
    have h := S.indep_ε.indepFun_finset (Finset.range n) {n} (by simp) S.measurable_ε
    have e1 : Measurable (fun (x : Finset.range n → ℝ) (i : Fin n) =>
        x ⟨i, Finset.mem_range.2 i.2⟩) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    have e2 : Measurable (fun x : ({n} : Finset ℕ) → ℝ => x ⟨n, Finset.mem_singleton_self n⟩) :=
      measurable_pi_apply _
    exact h.comp e1 e2
  have h2 : IndepFun S.θ (fun ω => (S.noise n ω, S.ε n ω)) P := by
    have e : Measurable (fun x : ℕ → ℝ => ((fun i : Fin n => x i), x n)) :=
      (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply n)
    exact S.indep_private.comp measurable_id e
  rw [indepFun_iff_map_prod_eq_prod_map_map (S.measurable_θ.prodMk hN).aemeasurable
    hε.aemeasurable]
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map S.measurable_θ.aemeasurable
    (hN.prodMk hε).aemeasurable).1 h2
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hε.aemeasurable).1 h1
  have h5 := (indepFun_iff_map_prod_eq_prod_map_map S.measurable_θ.aemeasurable
    hN.aemeasurable).1 (S.indep_private.comp measurable_id
      (measurable_pi_iff.2 fun i : Fin n => measurable_pi_apply (i : ℕ)) :
        IndepFun S.θ (S.noise n) P)
  have : IsProbabilityMeasure (P.map S.θ) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable_θ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (S.noise n)) :=
    (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (S.ε n)) :=
    (Measure.isProbabilityMeasure_map_iff hε.aemeasurable).2 inferInstance
  have hmap : P.map (fun ω => ((S.θ ω, S.noise n ω), S.ε n ω))
      = (P.map (fun ω => (S.θ ω, (S.noise n ω, S.ε n ω)))).map MeasurableEquiv.prodAssoc.symm := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      (S.measurable_θ.prodMk (hN.prodMk hε))]
    rfl
  rw [hmap, h3, h4, h5]
  exact ((measurePreserving_prodAssoc (P.map S.θ) (P.map (S.noise n))
    (P.map (S.ε n))).symm MeasurableEquiv.prodAssoc).map_eq

lemma indep_past (n : ℕ) : IndepFun (fun ω => (S.θ ω, S.past n ω)) (S.ε n) P := by
  have hφ : Measurable (fun z : Θ × (Fin n → ℝ) => (z.1, S.build n z.1 z.2)) :=
    measurable_fst.prodMk (S.measurable_build n)
  have h := (S.indep_new n).comp hφ measurable_id
  have e : (fun z : Θ × (Fin n → ℝ) => (z.1, S.build n z.1 z.2)) ∘
      (fun ω => (S.θ ω, S.noise n ω)) = fun ω => (S.θ ω, S.past n ω) := by
    funext ω; simp [S.build_noise]
  rwa [e] at h

/-- The law of private information, past and new flow is a Gaussian composition. -/
lemma law_step (n : ℕ) :
    P.map (fun ω => ((S.θ ω, S.past n ω), S.flow n ω))
      = P.map (fun ω => (S.θ ω, S.past n ω)) ⊗ₘ gk (S.act n) (S.measurable_act n) v := by
  have hz : Measurable (fun ω => (S.θ ω, S.past n ω)) :=
    S.measurable_θ.prodMk (S.measurable_past n)
  have hT : Measurable (fun p : (Θ × (Fin n → ℝ)) × ℝ => (p.1, S.act n p.1 + p.2)) :=
    measurable_fst.prodMk (((S.measurable_act n).comp measurable_fst).add measurable_snd)
  have h := (indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable
    (S.measurable_ε n).aemeasurable).1 (S.indep_past n)
  rw [S.law_ε] at h
  have e : (fun ω => ((S.θ ω, S.past n ω), S.flow n ω))
      = (fun p : (Θ × (Fin n → ℝ)) × ℝ => (p.1, S.act n p.1 + p.2)) ∘
        (fun ω => ((S.θ ω, S.past n ω), S.ε n ω)) := by
    funext ω; simp [S.act_past, flow]
  rw [e, ← Measure.map_map hT (hz.prodMk (S.measurable_ε n)), h]
  have : IsProbabilityMeasure (P.map (fun ω => (S.θ ω, S.past n ω))) :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).2 inferInstance
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.compProd_apply hs]
  refine lintegral_congr fun z => ?_
  rw [gk_apply]
  conv_rhs => rw [← zero_add (S.act n z), ← gaussianReal_map_const_add,
    Measure.map_apply (measurable_const_add _) (measurable_prodMk_left hs)]
  rfl

/-- Mutual information between private information and the record before date `n`. -/
noncomputable def information (n : ℕ) : ℝ≥0∞ :=
  klDiv (P.map (fun ω => (S.θ ω, S.past n ω))) ((P.map S.θ).prod (P.map (S.past n)))

/-- Expected divergence of the public predictive law from the noise law `N(forecast, v)`. -/
noncomputable def noiseLawDivergence (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, klDiv (condDistrib (S.flow n) (S.past n) P (S.past n ω))
    (gaussianReal (S.forecast n ω) v) ∂P

/-- Mean squared surprise in the order of date `n`. -/
noncomputable def surprise (n : ℕ) : ℝ := ∫ ω, (S.order n ω - S.forecast n ω) ^ 2 ∂P

omit [IsProbabilityMeasure P] in
lemma comap_past_le (n : ℕ) :
    MeasurableSpace.comap (S.past n) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
  (S.measurable_past n).comap_le

omit [IsProbabilityMeasure P] in
lemma exists_forecast (n : ℕ) :
    ∃ m : (Fin n → ℝ) → ℝ, Measurable m ∧ S.forecast n = m ∘ S.past n := by
  have h : Measurable[MeasurableSpace.comap (S.past n) inferInstance] (S.forecast n) :=
    stronglyMeasurable_condExp.measurable
  exact h.exists_eq_measurable_comp

omit [IsProbabilityMeasure P] in
lemma memLp_forecast (n : ℕ) : MemLp (S.forecast n) 2 P := by
  have h : MemLp (S.order n) 2 P := S.memLp_order n
  exact h.condExp one_le_two

lemma information_zero : S.information 0 = 0 := by
  have : IsProbabilityMeasure (P.map S.θ) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable_θ.aemeasurable).2 inferInstance
  have h0 : S.past 0 = fun _ => Fin.elim0 := funext fun ω => funext fun i => i.elim0
  have h1 : P.map (S.past 0) = Measure.dirac Fin.elim0 := by
    rw [h0, Measure.map_const]; simp
  have h2 : P.map (fun ω => (S.θ ω, S.past 0 ω)) = (P.map S.θ).prod (P.map (S.past 0)) := by
    rw [h1, Measure.prod_dirac, Measure.map_map measurable_prodMk_right S.measurable_θ]
    congr 1
    funext ω; simp [h0]
  rw [information, h2, klDiv_self]

/-- One date: the information gained plus the divergence from the noise law is the surprise over `2v`. -/
lemma information_succ (n : ℕ) :
    ∃ D : ℝ≥0∞, S.information (n + 1) = S.information n + D ∧
      D + S.noiseLawDivergence n = ENNReal.ofReal (S.surprise n / (2 * v)) := by
  have hθ := S.measurable_θ
  have hH := S.measurable_past n
  have hq := S.measurable_flow n
  set z := fun ω => (S.θ ω, S.past n ω) with hz
  have hzm : Measurable z := hθ.prodMk hH
  set ρ := P.map z with hρ
  set μθ := P.map S.θ with hμθ
  set μH := P.map (S.past n) with hμH
  set M := condDistrib (S.flow n) (S.past n) P with hMdef
  set G := gk (S.act n) (S.measurable_act n) v with hG
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hzm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μθ := (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure μH := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  obtain ⟨m, hm, hfm⟩ := S.exists_forecast n
  have hsnd : ρ.map Prod.snd = μH := by
    rw [hρ, Measure.map_map measurable_snd hzm]; rfl
  have hlaw : P.map (fun ω => (z ω, S.flow n ω)) = ρ ⊗ₘ G := S.law_step n
  have hHq : μH ⊗ₘ M = P.map (fun ω => (S.past n ω, S.flow n ω)) :=
    compProd_map_condDistrib hH.aemeasurable hq.aemeasurable
  have hM : (ρ ⊗ₘ G).map (Prod.map Prod.snd id) = ρ.map Prod.snd ⊗ₘ M := by
    rw [hsnd, hHq, ← hlaw,
      Measure.map_map (measurable_snd.prodMap measurable_id) (hzm.prodMk hq)]
    rfl
  have hL : MemLp (fun y => S.act n y - m y.2) 2 ρ := by
    have hmeas : Measurable (fun y : Θ × (Fin n → ℝ) => S.act n y - m y.2) :=
      (S.measurable_act n).sub (hm.comp measurable_snd)
    rw [hρ, memLp_map_measure_iff hmeas.aestronglyMeasurable hzm.aemeasurable]
    have h := (show MemLp (S.order n) 2 P from S.memLp_order n).sub (S.memLp_forecast n)
    refine h.ae_eq (ae_of_all _ fun ω => ?_)
    simp [hz, S.act_past, hfm]
  obtain ⟨hae, hcomp⟩ := compensation ρ Prod.snd measurable_snd (S.act n) (S.measurable_act n)
    m hm S.var_ne_zero hL M hM
  rw [hsnd] at hae hcomp
  refine ⟨klDiv (ρ ⊗ₘ G) (ρ ⊗ₘ M.comap Prod.snd measurable_snd), ?_, ?_⟩
  · -- chain rule
    set e : ((Θ × (Fin n → ℝ)) × ℝ) → Θ × (Fin (n + 1) → ℝ) :=
      fun p => (p.1.1, Fin.snoc p.1.2 p.2) with he
    set e' : Θ × (Fin (n + 1) → ℝ) → ((Θ × (Fin n → ℝ)) × ℝ) :=
      fun p => ((p.1, Fin.init p.2), p.2 (Fin.last n)) with he'
    have hsnoc : Measurable (fun p : (Fin n → ℝ) × ℝ =>
        (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
      refine measurable_pi_iff.2 fun i => ?_
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using measurable_snd
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst
    have hem : Measurable e := (measurable_fst.comp measurable_fst).prodMk
      (hsnoc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have he'm : Measurable e' := (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_snd)).prodMk
      ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have hee : e' ∘ e = id := by
      funext p; simp [he, he', Fin.init_snoc]
    have hinv : ∀ (α β : Measure ((Θ × (Fin n → ℝ)) × ℝ)) [IsFiniteMeasure α]
        [IsFiniteMeasure β], klDiv (α.map e) (β.map e) = klDiv α β := by
      intro α β _ _
      refine le_antisymm (klDiv_map_le (μ := α) (ν := β) hem) ?_
      have h := klDiv_map_le (μ := α.map e) (ν := β.map e) he'm
      rwa [Measure.map_map he'm hem, Measure.map_map he'm hem, hee, Measure.map_id,
        Measure.map_id] at h
    have h1 : P.map (fun ω => (S.θ ω, S.past (n + 1) ω)) = (ρ ⊗ₘ G).map e := by
      rw [← hlaw, Measure.map_map hem (hzm.prodMk hq)]
      congr 1
      funext ω; simp [he, hz, S.past_succ]
    have hH1 : P.map (S.past (n + 1))
        = (μH ⊗ₘ M).map (fun p => (Fin.snoc p.1 p.2 : Fin (n + 1) → ℝ)) := by
      rw [hHq, Measure.map_map hsnoc (hH.prodMk hq)]
      congr 1
      funext ω; simp [S.past_succ]
    have h2 : μθ.prod (P.map (S.past (n + 1)))
        = ((μθ.prod μH) ⊗ₘ M.comap Prod.snd measurable_snd).map e := by
      have hass : (μθ.prod μH) ⊗ₘ M.comap Prod.snd measurable_snd
          = (μθ.prod (μH ⊗ₘ M)).map MeasurableEquiv.prodAssoc.symm := by
        refine Measure.ext fun s hs => ?_
        have hs' := MeasurableEquiv.prodAssoc.symm.measurable hs
        rw [Measure.compProd_apply hs, Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable
          hs, Measure.prod_apply hs', lintegral_prod _
          (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [Measure.compProd_apply (measurable_prodMk_left hs')]
        rfl
      have hid : μθ = μθ.map id := Measure.map_id.symm
      rw [hass, Measure.map_map hem MeasurableEquiv.prodAssoc.symm.measurable, hH1]
      conv_lhs => rw [hid]
      rw [Measure.map_prod_map _ _ measurable_id hsnoc]
      rfl
    have : IsMarkovKernel M := by rw [hMdef]; infer_instance
    rw [information, information, h1, h2, hinv, klDiv_compProd_eq_add]
  · have hE : S.noiseLawDivergence n = ∫⁻ h, klDiv (M h) (gaussianReal (m h) v) ∂μH := by
      rw [hμH, lintegral_map' hae hH.aemeasurable]
      simp only [noiseLawDivergence, hfm, Function.comp, hMdef]
    have hval : ∫ y, (S.act n y - m y.2) ^ 2 / (2 * v) ∂ρ = S.surprise n / (2 * v) := by
      rw [integral_div, hρ, integral_map hzm.aemeasurable (by
        exact (((S.measurable_act n).sub (hm.comp measurable_snd)).pow_const 2
          ).aestronglyMeasurable)]
      simp [surprise, hz, S.act_past, hfm]
    rw [hE, hcomp, hval]

omit [IsProbabilityMeasure P] in
lemma surprise_nonneg (n : ℕ) : 0 ≤ S.surprise n := integral_nonneg fun _ => sq_nonneg _

/-- **The information identity** in discrete time: mutual information between private
information and the flow, plus the expected divergences of the public predictive laws of the
flow from the noise law centred at the public forecast, equals the sum of the mean squared
surprises over `2v`. It holds for every horizon and every square integrable strategy that reads
the private information and earlier noise. -/
theorem information_identity (N : ℕ) :
    klDiv (P.map (fun ω => (S.θ ω, S.past N ω))) ((P.map S.θ).prod (P.map (S.past N)))
      + ∑ n ∈ Finset.range N,
          ∫⁻ ω, klDiv (condDistrib (S.flow n) (S.past n) P (S.past n ω))
            (gaussianReal (S.forecast n ω) v) ∂P
      = ENNReal.ofReal (∑ n ∈ Finset.range N,
          (∫ ω, (S.order n ω - S.forecast n ω) ^ 2 ∂P) / (2 * v)) := by
  change S.information N + ∑ n ∈ Finset.range N, S.noiseLawDivergence n
    = ENNReal.ofReal (∑ n ∈ Finset.range N, S.surprise n / (2 * v))
  induction N with
  | zero => simp [S.information_zero]
  | succ N ih =>
    obtain ⟨D, h1, h2⟩ := S.information_succ N
    have hnn : ∀ n, 0 ≤ S.surprise n / (2 * v) := fun n =>
      div_nonneg (S.surprise_nonneg n) (by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ENNReal.ofReal_add (Finset.sum_nonneg fun n _ => hnn n) (hnn N), ← ih, ← h2, h1]
    ring

/-- The information in the flow record is at most the sum of the mean squared surprises
over `2v`. -/
lemma information_le (N : ℕ) : S.information N ≤
    ENNReal.ofReal (∑ n ∈ Finset.range N, S.surprise n / (2 * v)) :=
  le_trans le_self_add (le_of_eq (S.information_identity N))

lemma information_ne_top (N : ℕ) : S.information N ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (S.information_le N)

/-- The same bound for every secret computed from the private information. -/
lemma secret_information_le {G : Type*} [MeasurableSpace G] (g : Θ → G) (hg : Measurable g) (N : ℕ) :
    klDiv (P.map (fun ω => (g (S.θ ω), S.past N ω))) ((P.map (fun ω => g (S.θ ω))).prod
      (P.map (S.past N))) ≤ ENNReal.ofReal (∑ n ∈ Finset.range N, S.surprise n / (2 * v)) := by
  refine le_trans ?_ (S.information_le N)
  have hz : Measurable (fun ω => (S.θ ω, S.past N ω)) :=
    S.measurable_θ.prodMk (S.measurable_past N)
  have hm : Measurable (Prod.map g (id : (Fin N → ℝ) → (Fin N → ℝ))) := hg.prodMap measurable_id
  have : IsProbabilityMeasure (P.map S.θ) :=
    (Measure.isProbabilityMeasure_map_iff S.measurable_θ.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (S.past N)) :=
    (Measure.isProbabilityMeasure_map_iff (S.measurable_past N).aemeasurable).2 inferInstance
  have h1 : P.map (fun ω => (g (S.θ ω), S.past N ω))
      = (P.map (fun ω => (S.θ ω, S.past N ω))).map (Prod.map g id) := by
    rw [Measure.map_map hm hz]; rfl
  have h2 : (P.map (fun ω => g (S.θ ω))).prod (P.map (S.past N))
      = ((P.map S.θ).prod (P.map (S.past N))).map (Prod.map g id) := by
    rw [← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id,
      Measure.map_map hg S.measurable_θ]; rfl
  rw [h1, h2]
  exact klDiv_map_le (μ := P.map (fun ω => (S.θ ω, S.past N ω)))
    (ν := (P.map S.θ).prod (P.map (S.past N))) hm

/-- The date-0 forecast is the plain expectation (empty record). -/
lemma forecast_zero : S.forecast 0 = fun _ => ∫ ω, S.order 0 ω ∂P := by
  have h0 : S.past 0 = fun _ => Fin.elim0 := funext fun ω => funext fun i => i.elim0
  unfold Market.forecast
  rw [h0, MeasurableSpace.comap_const, condExp_bot]

end Market

/-! ## A market exists for every strategy -/

noncomputable def noiseLaw (v : ℝ≥0) : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 v
instance (v : ℝ≥0) : IsProbabilityMeasure (noiseLaw v) := by unfold noiseLaw; infer_instance

variable {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]

/-- A market on `Θ × (ℕ → ℝ)` for every strategy. -/
noncomputable def productMarket (v : ℝ≥0) (hv : v ≠ 0) (f : (n : ℕ) → Θ → (Fin n → ℝ) → ℝ)
    (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (hL : ∀ n, MemLp (fun ω : Θ × (ℕ → ℝ) => f n ω.1 (fun i : Fin n => ω.2 i)) 2 (μ.prod (noiseLaw v))) :
    Market Θ (Θ × (ℕ → ℝ)) (μ.prod (noiseLaw v)) v where
  θ := Prod.fst
  ε n ω := ω.2 n
  f := f
  var_ne_zero := hv
  measurable_θ := measurable_fst
  measurable_ε n := (measurable_pi_apply n).comp measurable_snd
  measurable_f := hf
  law_ε n := by
    have h1 : (fun ω : Θ × (ℕ → ℝ) => ω.2 n) = (fun x : ℕ → ℝ => x n) ∘ Prod.snd := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply n) measurable_snd,
      (measurePreserving_snd (μ := μ) (ν := noiseLaw v)).map_eq]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 v) n).map_eq
  indep_ε := by
    have h : iIndepFun (fun (i : ℕ) (x : ℕ → ℝ) => x i) (noiseLaw v) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 v) (X := fun _ => id)
        (fun _ => measurable_id)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro S sets hs
    have hp : ∀ t : Set (ℕ → ℝ), MeasurableSet t → (μ.prod (noiseLaw v)) (Prod.snd ⁻¹' t) = noiseLaw v t :=
      fun t ht => (measurePreserving_snd (μ := μ) (ν := noiseLaw v)).measure_preimage ht.nullMeasurableSet
    have e1 : (⋂ i ∈ S, (fun ω : Θ × (ℕ → ℝ) => ω.2 i) ⁻¹' sets i)
        = Prod.snd ⁻¹' (⋂ i ∈ S, (fun x : ℕ → ℝ => x i) ⁻¹' sets i) := by
      simp only [Set.preimage_iInter]; rfl
    rw [e1, hp _ (S.measurableSet_biInter fun i hi => measurable_pi_apply i (hs i hi)), h S hs]
    exact Finset.prod_congr rfl fun i hi => (hp _ (measurable_pi_apply i (hs i hi))).symm
  indep_private := indepFun_prod (μ := μ) (ν := noiseLaw v) (X := id) (Y := id) measurable_id measurable_id
  memLp_order := hL

lemma memLp_noise (v : ℝ≥0) (n : ℕ) :
    MemLp (fun ω : Θ × (ℕ → ℝ) => ω.2 n) 2 (μ.prod (noiseLaw v)) := by
  have h : MeasurePreserving (fun ω : Θ × (ℕ → ℝ) => ω.2 n) (μ.prod (noiseLaw v)) (gaussianReal 0 v) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 v) n).comp
      (measurePreserving_snd (μ := μ) (ν := noiseLaw v))
  exact (memLp_id_gaussianReal 2).comp_measurePreserving h

/-! ## Example: fair coin, two dates, the second order reacts to past flow -/

noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
instance : IsProbabilityMeasure coin := ⟨by
  simp [coin, ENNReal.inv_two_add_inv_two]⟩

def coinSign (b : Bool) : ℝ := if b then 1 else -1

/-- Date 0: `±1`. Date 1: `coinSign - q₀/2`, where `q₀ = coinSign + ε₀`. Later dates: zero. -/
noncomputable def coinStrategy : (n : ℕ) → Bool → (Fin n → ℝ) → ℝ
  | 0, b, _ => coinSign b
  | 1, b, e => coinSign b - (coinSign b + e 0) / 2
  | _ + 2, _, _ => 0

lemma measurable_coinStrategy (n : ℕ) : Measurable (Function.uncurry (coinStrategy n)) := by
  have hsg : Measurable coinSign := measurable_of_finite _
  match n with
  | 0 => exact hsg.comp measurable_fst
  | 1 =>
    exact (hsg.comp measurable_fst).sub (((hsg.comp measurable_fst).add
      ((measurable_pi_apply 0).comp measurable_snd)).div_const 2)
  | _ + 2 => exact measurable_const

lemma memLp_coinSign (v : ℝ≥0) : MemLp (fun ω : Bool × (ℕ → ℝ) => coinSign ω.1) 2 (coin.prod (noiseLaw v)) := by
  have hsg : Measurable coinSign := measurable_of_finite _
  refine MemLp.of_bound (hsg.comp measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  unfold coinSign; split <;> simp

lemma memLp_coinStrategy (v : ℝ≥0) (n : ℕ) :
    MemLp (fun ω : Bool × (ℕ → ℝ) => coinStrategy n ω.1 (fun i : Fin n => ω.2 i)) 2 (coin.prod (noiseLaw v)) := by
  match n with
  | 0 => exact memLp_coinSign v
  | 1 =>
    refine ((memLp_coinSign v).sub (((memLp_coinSign v).add (memLp_noise coin v 0)).const_mul (2⁻¹))).ae_eq
      (ae_of_all _ fun ω => ?_)
    simp [coinStrategy]; ring
  | _ + 2 => exact MemLp.zero

noncomputable def coinMarket (v : ℝ≥0) (hv : v ≠ 0) : Market Bool (Bool × (ℕ → ℝ)) (coin.prod (noiseLaw v)) v :=
  productMarket coin v hv coinStrategy measurable_coinStrategy (memLp_coinStrategy v)

/-- The second order reacts to the first flow. -/
lemma coinMarket_order_one (v : ℝ≥0) (hv : v ≠ 0) (ω : Bool × (ℕ → ℝ)) :
    (coinMarket v hv).order 1 ω = coinSign ω.1 - (coinMarket v hv).flow 0 ω / 2 := rfl

lemma integral_coinSign (v : ℝ≥0) : ∫ ω, coinSign ω.1 ∂(coin.prod (noiseLaw v)) = 0 := by
  rw [integral_fun_fst coinSign]
  simp only [probReal_univ, one_smul, coin, integral_smul_measure]
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [coinSign]

/-- The instance is not degenerate: the date-0 surprise is 1. -/
lemma coinMarket_surprise_zero (v : ℝ≥0) (hv : v ≠ 0) : (coinMarket v hv).surprise 0 = 1 := by
  have h : (coinMarket v hv).order 0 = fun ω => coinSign ω.1 := rfl
  have h1 : ∀ b, coinSign b ^ 2 = 1 := fun b => by cases b <;> simp [coinSign]
  unfold Market.surprise
  rw [Market.forecast_zero, h]
  simp [integral_coinSign, h1]

end FamaV410.Learning
