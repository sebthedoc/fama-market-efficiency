import Mathlib

/-!
Two theorems: `du_open_question` (right derivatives, slopes bounded below) and `du_differentiable`
(rules differentiable on the closed cube, no bound on the slopes).

Du, "Robust mechanisms under common valuation", Econometrica 86(5) (2018), Section 6: is there an allocation
rule on the message space [0,1]^N such that 1/A_N = inf_m Σ_i ∂q_i/∂m_i(m) grows faster than log N?
No: 1/A_N ≤ 2e(log N + 1) for every allocation rule.
-/

open MeasureTheory Set Function intervalIntegral
open scoped ENNReal

namespace DU

noncomputable def g (k : ℕ) (t : ℝ) : ℝ := (k+1) * (1-t)^k
noncomputable def w (k : ℕ) (t : ℝ) : ℝ := (k+1) * k * (1-t)^(k-1)

lemma g_deriv (k : ℕ) (t : ℝ) : HasDerivAt (g k) (-(w k t)) t := by
  have h : HasDerivAt (fun t : ℝ => (1-t)^k) ((k:ℝ) * (1-t)^(k-1) * (-1)) t :=
    ((hasDerivAt_id t).const_sub 1).pow k
  have := h.const_mul ((k:ℝ)+1)
  refine this.congr_deriv ?_
  unfold w; ring

lemma g_cont (k : ℕ) : Continuous (g k) := by unfold g; fun_prop
lemma w_cont (k : ℕ) : Continuous (w k) := by unfold w; fun_prop

lemma g_nonneg (k : ℕ) {t : ℝ} (h : t ≤ 1) : 0 ≤ g k t := by
  unfold g; have : 0 ≤ 1 - t := by linarith
  positivity
lemma w_nonneg (k : ℕ) {t : ℝ} (h : t ≤ 1) : 0 ≤ w k t := by
  unfold w; have : 0 ≤ 1 - t := by linarith
  positivity

/-- The one-dimensional inequality: integration by parts for a rule with slopes bounded below. -/
lemma one_dim (k : ℕ) (hk : 1 ≤ k) (f d : ℝ → ℝ) (K : ℝ) (f0 : f 0 = 0)
    (hmono : MonotoneOn (fun x => f x + K*x) (Icc 0 1))
    (hf : IntervalIntegrable (fun t => w k t * (f t + K*t)) volume 0 1)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (d t) (Ici t) t) :
    ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (g k t * (d t + K))
      ≤ ENNReal.ofReal (∫ t in (0:ℝ)..1, w k t * (f t + K*t)) := by
  set F := fun x => f x + K*x with hF
  have hu : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hmono' : MonotoneOn F (uIcc 0 1) := by rw [hu]; exact hmono
  have hint : IntervalIntegrable (deriv F) volume 0 1 := hmono'.intervalIntegrable_deriv
  set Φ := fun t => ∫ x in (0:ℝ)..t, deriv F x with hΦ
  have hΦac : AbsolutelyContinuousOnInterval Φ 0 1 :=
    hint.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hgac : AbsolutelyContinuousOnInterval (g k) 0 1 := by
    have : ContDiff ℝ 1 (g k) := by unfold g; fun_prop
    exact this.contDiffOn.absolutelyContinuousOnInterval
  have hΦle : ∀ t ∈ Icc (0:ℝ) 1, Φ t ≤ F t := by
    intro t ht
    have hsub : uIcc 0 t ⊆ uIcc (0:ℝ) 1 := by
      rw [hu, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    have h := (hmono'.mono hsub).intervalIntegral_deriv_mem_uIcc
    have h0 : F 0 = 0 := by simp [hF, f0]
    have hle : F 0 ≤ F t := hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
    rw [h0, sub_zero] at h
    rw [h0] at hle
    rw [uIcc_of_le hle] at h
    exact h.2
  have hΦd : ∀ᵐ t, t ∈ uIoc (0:ℝ) 1 → deriv Φ t = deriv F t := by
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht hm
    exact (ht (uIoc_subset_uIcc hm) 0 (by simp)).deriv
  have parts := hgac.integral_mul_deriv_eq_deriv_mul hΦac
  have h1 : g k 1 = 0 := by
    have : k ≠ 0 := by omega
    simp [g, this]
  have h0 : Φ 0 = 0 := by simp [hΦ]
  have hder : deriv (g k) = fun t => -(w k t) := funext fun t => (g_deriv k t).deriv
  have lhs : (∫ t in (0:ℝ)..1, g k t * deriv F t) = ∫ t in (0:ℝ)..1, g k t * deriv Φ t := by
    refine integral_congr_ae ?_
    filter_upwards [hΦd] with t ht hm
    rw [ht hm]
  have main : (∫ t in (0:ℝ)..1, g k t * deriv F t) ≤ ∫ t in (0:ℝ)..1, w k t * F t := by
    rw [lhs, parts, h1, h0, hder]
    simp only [zero_mul, mul_zero, sub_self, zero_sub, neg_mul, intervalIntegral.integral_neg,
      neg_neg]
    refine integral_mono_on zero_le_one ?_ hf ?_
    · exact (hΦac.continuousOn.intervalIntegrable).continuousOn_mul (w_cont k).continuousOn
    · intro t ht
      exact mul_le_mul_of_nonneg_left (hΦle t ht) (w_nonneg k ht.2)
  have hI : IntervalIntegrable (fun t => g k t * deriv F t) volume 0 1 :=
    hint.continuousOn_mul (g_cont k).continuousOn
  have hIoo : IntegrableOn (fun t => g k t * deriv F t) (Ioo 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hI).mono_set Ioo_subset_Ioc_self
  have hnn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ g k t * deriv F t := by
    intro t ht
    refine mul_nonneg (g_nonneg k ht.2.le) ?_
    have hn : Icc (0:ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    rw [← derivWithin_of_mem_nhds hn]
    exact hmono.derivWithin_nonneg
  have heq : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      ENNReal.ofReal (g k t * (d t + K)) = ENNReal.ofReal (g k t * deriv F t) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmono'.ae_differentiableWithinAt_of_mem] with t ht hm
    have hn : uIcc (0:ℝ) 1 ∈ nhds t := by rw [hu]; exact Icc_mem_nhds hm.1 hm.2
    have hdiff : DifferentiableAt ℝ F t :=
      (ht (by rw [hu]; exact Ioo_subset_Icc_self hm)).differentiableAt hn
    have h2 : HasDerivWithinAt F (d t + K) (Ici t) t := by
      have := (hd t hm).add ((hasDerivWithinAt_id t (Ici t)).const_mul K)
      rw [mul_one] at this
      exact this
    have : deriv F t = d t + K := by
      rw [← hdiff.derivWithin (uniqueDiffWithinAt_Ici t)]
      exact h2.derivWithin (uniqueDiffWithinAt_Ici t)
    rw [this]
  rw [lintegral_congr_ae heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hIoo
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one]
  exact main

noncomputable abbrev base : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

lemma base_int (f : ℝ → ℝ) : ∫ t, f t ∂base = ∫ t in (0:ℝ)..1, f t := by
  rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma base_lint (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ f t) :
    ∫⁻ t, ENNReal.ofReal (f t) ∂base = ENNReal.ofReal (∫ t in (0:ℝ)..1, f t) := by
  rw [← base_int, ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h)

lemma int_g (k : ℕ) : ∫ t in (0:ℝ)..1, g k t = 1 := by
  unfold g
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^k) 1]
  simp [integral_pow]
  field_simp

lemma int_pow1 (n : ℕ) : ∫ t in (0:ℝ)..1, (1-t)^n = 1/(n+1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) 1]
  simp [integral_pow]

lemma bern (x c : ℝ) (k : ℕ) (hx : 0 ≤ x) (hc : 0 < c) (hk : 1 ≤ k) :
    x ≤ c*(k-1)/k + x^k/(k*c^(k-1)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h := one_add_mul_le_pow (a := x/c - 1) (by
    have : 0 ≤ x/c := div_nonneg hx hc.le
    linarith) k
  rw [add_sub_cancel] at h
  have hck : c^k = c^(k-1) * c := by
    rw [← pow_succ]; congr 1; omega
  have hp : 0 < c^(k-1) := pow_pos hc _
  have h2 : (1 + k*(x/c - 1)) * c^k ≤ x^k := by
    have := mul_le_mul_of_nonneg_right h (pow_pos hc k).le
    rwa [div_pow, div_mul_cancel₀ _ (pow_pos hc k).ne'] at this
  have e : (1 + k*(x/c - 1)) * c^k = (k*x - (k-1)*c) * c^(k-1) := by
    rw [hck]; field_simp; ring
  rw [e] at h2
  rw [div_add_div _ _ hk0.ne' (mul_pos hk0 hp).ne', le_div_iff₀ (mul_pos hk0 (mul_pos hk0 hp))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk0.le]

/-- The bound for a given exponent `k`. -/
theorem bound_k {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k)
    (q d : (Fin N → ℝ) → Fin N → ℝ) (K L : ℝ) (hK0 : 0 ≤ K) (hqm : Measurable q)
    (h0 : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i, 0 ≤ q m i)
    (hsum : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∑ i, q m i ≤ 1)
    (hz : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i, m i = 0 → q m i = 0)
    (hmono : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i,
      MonotoneOn (fun x => q (update m i x) i + K*x) (Icc 0 1))
    (hd : ∀ m, (∀ j, m j ∈ Ico (0:ℝ) 1) → ∀ i,
      HasDerivWithinAt (fun x => q (update m i x) i) (d m i) (Ici (m i)) (m i))
    (hL : ∀ m, (∀ j, m j ∈ Ico (0:ℝ) 1) → L ≤ ∑ i, d m i) :
    L ≤ k * ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) := by
  classical
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hNk : (0:ℝ) < (N:ℝ)*(k+1) := mul_pos hN0 (by positivity)
  set c : ℝ := ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hNk _
  have hck : c^k = (N:ℝ)*(k+1) := Real.rpow_inv_natCast_pow hNk.le (by omega)
  set μ : Measure (Fin N → ℝ) := Measure.pi (fun _ => base) with hμ
  have hprob : IsProbabilityMeasure base := ⟨by simp [base]⟩
  set Q : Set (Fin N → ℝ) := {m | ∀ j, m j ∈ Ioo (0:ℝ) 1} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = univ.pi (fun _ => Ioo (0:ℝ) 1) := by
      ext m
      simp only [hQ, mem_setOf_eq, mem_univ_pi]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hae : ∀ᵐ m ∂μ, m ∈ Q := by
    have : ∀ j, ∀ᵐ m ∂μ, m j ∈ Ioo (0:ℝ) 1 := fun j =>
      (measurePreserving_eval (fun _ : Fin N => base) j).quasiMeasurePreserving.ae
        (ae_restrict_mem measurableSet_Ioo)
    exact ae_all_iff.mpr this
  have hIcc : ∀ m ∈ Q, ∀ j, m j ∈ Icc (0:ℝ) 1 := fun m hm j => Ioo_subset_Icc_self (hm j)
  have hIco : ∀ m ∈ Q, ∀ j, m j ∈ Ico (0:ℝ) 1 := fun m hm j => Ioo_subset_Ico_self (hm j)
  -- a measurable version of the derivative
  set D : Fin N → (Fin N → ℝ) → ℝ := fun i m => Filter.limsup (fun n : ℕ =>
    (q (update m i (m i + 1/((n:ℝ)+1))) i - q m i) / (1/((n:ℝ)+1))) Filter.atTop with hD
  have hqi : ∀ i, Measurable (fun m => q m i) := fun i => (measurable_pi_apply i).comp hqm
  have hDm : ∀ i, Measurable (D i) := by
    intro i
    refine Measurable.limsup fun n => Measurable.div_const (Measurable.sub ?_ (hqi i)) _
    refine (hqi i).comp ?_
    exact measurable_update'.comp (measurable_id.prodMk ((measurable_pi_apply i).add_const _))
  have hDd : ∀ i, ∀ m ∈ Q, D i m = d m i := by
    intro i m hm
    have h := (hd m (hIco m hm) i)
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
    have hs : Filter.Tendsto (fun n : ℕ => m i + 1/((n:ℝ)+1)) Filter.atTop
        (nhdsWithin (m i) (Ioi (m i))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (m i)
      · have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
        simpa using this
    have := (h.comp hs).limsup_eq
    rw [← this]
    refine congrArg (fun u => Filter.limsup u Filter.atTop) (funext fun n => ?_)
    simp only [comp_apply, slope_def_field, update_eq_self, add_sub_cancel_left]
  have hDK : ∀ i, ∀ m ∈ Q, 0 ≤ D i m + K := by
    intro i m hm
    rw [hDd i m hm]
    have h1 := (hd m (hIco m hm) i).add ((hasDerivWithinAt_id (m i) (Ici (m i))).const_mul K)
    rw [mul_one] at h1
    have h2 := h1.mono (Ioo_subset_Ioi_self.trans Ioi_subset_Ici_self :
      Ioo (m i) 1 ⊆ Ici (m i))
    have hm' : MonotoneOn (fun x => q (update m i x) i + K*x) (Ico (m i) 1) :=
      (hmono m (hIcc m hm) i).mono (fun x hx => ⟨le_trans (hm i).1.le hx.1, hx.2.le⟩)
    have hge : ∀ x ∈ Ioo (m i) 1, q (update m i (m i)) i + K*(m i)
        ≤ q (update m i x) i + K*x := fun x hx =>
      hm' ⟨le_rfl, (hm i).2⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
    have : (nhdsWithin (m i) (Ioo (m i) 1)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT (hm i).2]; infer_instance
    refine ge_of_tendsto h2 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hge x hx)) (sub_nonneg.mpr hx.1.le)
  -- the weight
  set W : (Fin N → ℝ) → ℝ := fun m => ∏ j, g k (m j) with hW
  have hgm : ∀ j : Fin N, Measurable (fun m : Fin N → ℝ => g k (m j)) := fun j =>
    (g_cont k).measurable.comp (measurable_pi_apply j)
  have hWm : Measurable W := Finset.measurable_prod _ fun j _ => hgm j
  have hW0 : ∀ m ∈ Q, 0 ≤ W m := fun m hm =>
    Finset.prod_nonneg fun j _ => g_nonneg k (hm j).2.le
  -- integrals of products
  have prodint : ∀ (φ : Fin N → ℝ → ℝ), (∀ j, Continuous (φ j)) → (∀ j, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ φ j t) →
      ∫⁻ m, ENNReal.ofReal (∏ j, φ j (m j)) ∂μ = ENNReal.ofReal (∏ j, ∫ t in (0:ℝ)..1, φ j t) := by
    intro φ hc' hn
    have hint : ∀ j, Integrable (φ j) base := fun j =>
      ((hc' j).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hint)]
    · rw [integral_fintype_prod_eq_prod]
      simp only [base_int]
    · filter_upwards [hae] with m hm
      exact Finset.prod_nonneg fun j _ => hn j _ (hm j)
  have intW : ∫⁻ m, ENNReal.ofReal (W m) ∂μ = 1 := by
    rw [prodint (fun _ => g k) (fun _ => g_cont k) (fun _ t ht => g_nonneg k ht.2.le)]
    simp [int_g]
  -- the two sides
  set h : Fin N → (Fin N → ℝ) → ℝ≥0∞ := fun i =>
    Q.indicator (fun m => ENNReal.ofReal (W m * (D i m + K))) with hh
  set H : Fin N → (Fin N → ℝ) → ℝ≥0∞ := fun i => Q.indicator (fun m => ENNReal.ofReal
    ((∏ j ∈ Finset.univ.erase i, g k (m j)) * (w k (m i) * (q m i + K * m i)))) with hH
  have hhm : ∀ i, Measurable (h i) := fun i =>
    ((hWm.mul ((hDm i).add_const K)).ennreal_ofReal).indicator hQm
  have hHm : ∀ i, Measurable (H i) := by
    intro i
    refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hQm
    exact (Finset.measurable_prod _ fun j _ => hgm j).mul
      (((w_cont k).measurable.comp (measurable_pi_apply i)).mul
        ((hqi i).add (measurable_const.mul (measurable_pi_apply i))))
  have step : ∀ i, ∫⁻ m, h i m ∂μ ≤ ∫⁻ m, H i m ∂μ := by
    intro i
    have key : ∀ y : Fin N → ℝ, ∫⁻ t, h i (update y i t) ∂base ≤ ∫⁻ t, H i (update y i t) ∂base := by
      intro y
      by_cases hy : ∀ j, j ≠ i → y j ∈ Ioo (0:ℝ) 1
      swap
      · have : ∀ t, h i (update y i t) = 0 := by
          intro t
          refine indicator_of_notMem (fun hm => hy fun j hj => ?_) _
          have := hm j
          rwa [update_of_ne hj] at this
        simp [this]
      set z := update y i (1/2) with hz'
      have hzQ : z ∈ Q := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [hz']; norm_num
        · rw [hz', update_of_ne hj]; exact hy j hj
      have hmem : ∀ t ∈ Ioo (0:ℝ) 1, update y i t ∈ Q := by
        intro t ht j
        by_cases hj : j = i
        · subst hj; simpa using ht
        · rw [update_of_ne hj]; exact hy j hj
      have hupd : ∀ t, update z i t = update y i t := fun t => by rw [hz', update_idem]
      set P := ∏ j ∈ Finset.univ.erase i, g k (y j) with hP
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun j hj =>
        g_nonneg k (hy j (Finset.ne_of_mem_erase hj)).2.le
      have hPr : ∀ t, ∏ j ∈ Finset.univ.erase i, g k (update y i t j) = P := fun t =>
        Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      set f := fun x => q (update z i x) i with hf
      have f0 : f 0 = 0 := by
        refine hz _ (fun j => ?_) i (by simp)
        by_cases hj : j = i
        · subst hj; simp
        · rw [update_of_ne hj]; exact hIcc z hzQ j
      have fm : MonotoneOn (fun x => f x + K*x) (Icc 0 1) := hmono z (hIcc z hzQ) i
      have hfi : IntervalIntegrable (fun t => w k t * (f t + K*t)) volume 0 1 := by
        refine IntervalIntegrable.continuousOn_mul ?_ (w_cont k).continuousOn
        exact MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
      have fd : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (D i (update y i t)) (Ici t) t := by
        intro t ht
        have hm := hmem t ht
        have := hd _ (hIco _ hm) i
        rw [hDd i _ hm]
        simpa only [update_idem, update_self, hf, hz'] using this
      have od := one_dim k hk f (fun t => D i (update y i t)) K f0 fm hfi fd
      have L1 : ∫⁻ t, h i (update y i t) ∂base
          = ENNReal.ofReal P * ∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (g k t * (D i (update y i t) + K)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
        simp only [hh]
        rw [indicator_of_mem (hmem t ht), ← ENNReal.ofReal_mul hP0]
        congr 1
        have : W (update y i t) = g k t * P := by
          simp only [hW]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hPr, update_self]
        rw [this]; ring
      have L2 : ∫⁻ t, H i (update y i t) ∂base
          = ENNReal.ofReal P * ENNReal.ofReal (∫ t in (0:ℝ)..1, w k t * (f t + K*t)) := by
        have hfin : IntegrableOn (fun t => w k t * (f t + K*t)) (Ioo 0 1) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hfi).mono_set
            Ioo_subset_Ioc_self
        have hnn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ w k t * (f t + K*t) := by
          intro t ht
          refine mul_nonneg (w_nonneg k ht.2.le) (add_nonneg ?_ (mul_nonneg hK0 ht.1.le))
          simp only [hf, hupd]
          exact h0 _ (hIcc _ (hmem t ht)) i
        rw [← base_int, ofReal_integral_eq_lintegral_ofReal hfin
          ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hnn)),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
        simp only [hH]
        rw [indicator_of_mem (hmem t ht), ← ENNReal.ofReal_mul hP0]
        congr 1
        rw [hPr, update_self]
        simp only [hf, hupd]
      rw [L1, L2]
      exact mul_le_mul_right od _
    have e : ∀ F : (Fin N → ℝ) → ℝ≥0∞, Measurable F → ∀ x,
        ∫⁻ m, F m ∂μ = (∫⋯∫⁻_Finset.univ.erase i, (fun y => ∫⁻ t, F (update y i t) ∂base)
          ∂(fun _ => base)) x := by
      intro F hF x
      rw [hμ, lintegral_eq_lmarginal_univ x,
        lmarginal_erase' F hF (Finset.mem_univ i)]
    rw [e _ (hhm i) 0, e _ (hHm i) 0]
    exact lmarginal_mono (fun y => key y) 0
  -- assemble
  have lower : ENNReal.ofReal (L + N*K) ≤ ∑ i, ∫⁻ m, h i m ∂μ := by
    rw [← lintegral_finsetSum _ (fun i _ => hhm i), ← mul_one (ENNReal.ofReal (L + N*K)), ← intW,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with m hm
    have e1 : ∑ i, h i m = ENNReal.ofReal (∑ i, W m * (D i m + K)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hW0 m hm) (hDK i m hm))]
      exact Finset.sum_congr rfl fun i _ => by simp only [hh, indicator_of_mem hm]
    rw [e1, mul_comm, ← ENNReal.ofReal_mul (hW0 m hm)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hW0 m hm)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := hL m (hIco m hm)
    rw [Finset.sum_congr rfl (fun i _ => hDd i m hm)]
    linarith
  set α : ℝ := c*(k-1)/k with hα
  set β : ℝ := 1/(k*c^(k-1)) with hβ
  have hα0 : 0 ≤ α := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (mul_nonneg hc0.le (by linarith)) hk0.le
  have hβ0 : 0 ≤ β := by
    have := pow_pos hc0 (k-1)
    positivity
  -- products with one factor replaced
  set φ : Fin N → Fin N → ℝ → ℝ := fun i j t => if j = i then (k+1) else g k t with hφ
  set ψ : Fin N → Fin N → ℝ → ℝ := fun i j t => if j = i then w k t * t else g k t with hψ
  have φc : ∀ i j, Continuous (φ i j) := fun i j => by
    simp only [hφ]; split_ifs
    · exact continuous_const
    · exact g_cont k
  have ψc : ∀ i j, Continuous (ψ i j) := fun i j => by
    simp only [hψ]; split_ifs
    · exact (w_cont k).mul continuous_id
    · exact g_cont k
  have φ0 : ∀ i j, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ φ i j t := fun i j t ht => by
    simp only [hφ]; split_ifs
    · positivity
    · exact g_nonneg k ht.2.le
  have ψ0 : ∀ i j, ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ ψ i j t := fun i j t ht => by
    simp only [hψ]; split_ifs
    · exact mul_nonneg (w_nonneg k ht.2.le) ht.1.le
    · exact g_nonneg k ht.2.le
  have intφ : ∀ i, ∫⁻ m, ENNReal.ofReal (∏ j, φ i j (m j)) ∂μ = ENNReal.ofReal (k+1) := by
    intro i
    rw [prodint (φ i) (φc i) (φ0 i)]
    congr 1
    rw [Finset.prod_eq_single i]
    · simp [hφ]
    · intro j _ hj; simp [hφ, hj, int_g]
    · simp
  have intwt : ∫ t in (0:ℝ)..1, w k t * t = 1 := by
    have e : ∀ t : ℝ, w k t * t = (k+1)*k*(1-t)^(k-1) - (k+1)*k*(1-t)^k := by
      intro t
      have : (1-t)^k = (1-t)^(k-1) * (1-t) := by rw [← pow_succ]; congr 1; omega
      unfold w; rw [this]; ring
    simp only [e]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_pow1, int_pow1]
    · have : ((k-1 : ℕ):ℝ) + 1 = k := by
        rw [Nat.cast_sub hk]; push_cast; ring
      rw [this]
      field_simp
      ring
    · exact (by fun_prop : Continuous fun t : ℝ => (k+1)*(k:ℝ)*(1-t)^(k-1)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ => (k+1)*(k:ℝ)*(1-t)^k).intervalIntegrable _ _
  have intψ : ∀ i, ∫⁻ m, ENNReal.ofReal (∏ j, ψ i j (m j)) ∂μ = 1 := by
    intro i
    rw [prodint (ψ i) (ψc i) (ψ0 i)]
    rw [Finset.prod_eq_single i]
    · simp [hψ, intwt]
    · intro j _ hj; simp [hψ, hj, int_g]
    · simp
  have upper : ∑ i, ∫⁻ m, H i m ∂μ
      ≤ ENNReal.ofReal (k*α + k*β*(N*(k+1))) + ENNReal.ofReal (N*K) := by
    rw [← lintegral_finsetSum _ (fun i _ => hHm i)]
    set A : (Fin N → ℝ) → ℝ≥0∞ := fun m => ENNReal.ofReal (k*α) * ENNReal.ofReal (W m)
      + ∑ i, ENNReal.ofReal (k*β) * ENNReal.ofReal (∏ j, φ i j (m j)) with hA
    set B : (Fin N → ℝ) → ℝ≥0∞ := fun m =>
      ∑ i, ENNReal.ofReal K * ENNReal.ofReal (∏ j, ψ i j (m j)) with hB
    have hφm : ∀ i, Measurable (fun m : Fin N → ℝ => ENNReal.ofReal (∏ j, φ i j (m j))) :=
      fun i => (Finset.measurable_prod _ fun j _ =>
        (φc i j).measurable.comp (measurable_pi_apply j)).ennreal_ofReal
    have hψm : ∀ i, Measurable (fun m : Fin N → ℝ => ENNReal.ofReal (∏ j, ψ i j (m j))) :=
      fun i => (Finset.measurable_prod _ fun j _ =>
        (ψc i j).measurable.comp (measurable_pi_apply j)).ennreal_ofReal
    have hle : ∀ᵐ m ∂μ, ∑ i, H i m ≤ A m + B m := by
      filter_upwards [hae] with m hm
      set a : Fin N → ℝ := fun i => (1 - m i)⁻¹ with ha
      have ha0 : ∀ i, 0 ≤ a i := fun i => inv_nonneg.mpr (by linarith [(hm i).2])
      have hq0 := h0 m (hIcc m hm)
      have hWm0 := hW0 m hm
      -- rewrite the right side
      have pφ : ∀ i, ∏ j, φ i j (m j) = W m * a i ^ k := by
        intro i
        have hne : (1 - m i) ≠ 0 := by have := (hm i).2; linarith
        simp only [hW]
        rw [← Finset.mul_prod_erase _ (fun j => φ i j (m j)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (fun j => g k (m j)) (Finset.mem_univ i)]
        have : ∏ j ∈ Finset.univ.erase i, φ i j (m j) = ∏ j ∈ Finset.univ.erase i, g k (m j) :=
          Finset.prod_congr rfl fun j hj => by simp [hφ, Finset.ne_of_mem_erase hj]
        rw [this]
        have h1 : φ i i (m i) = g k (m i) * a i ^ k := by
          simp only [hφ, if_true, g, ha, inv_pow]
          field_simp
        rw [h1]; ring
      have pψ : ∀ i, ∏ j, ψ i j (m j)
          = (∏ j ∈ Finset.univ.erase i, g k (m j)) * (w k (m i) * m i) := by
        intro i
        rw [← Finset.mul_prod_erase _ (fun j => ψ i j (m j)) (Finset.mem_univ i)]
        have : ∏ j ∈ Finset.univ.erase i, ψ i j (m j) = ∏ j ∈ Finset.univ.erase i, g k (m j) :=
          Finset.prod_congr rfl fun j hj => by simp [hψ, Finset.ne_of_mem_erase hj]
        rw [this]
        simp only [hψ, if_true]
        ring
      have pw : ∀ i, (∏ j ∈ Finset.univ.erase i, g k (m j)) * w k (m i) = W m * (k * a i) := by
        intro i
        have hne : (1 - m i) ≠ 0 := by have := (hm i).2; linarith
        have : w k (m i) = g k (m i) * (k * a i) := by
          have e : (1 - m i)^k = (1 - m i)^(k-1) * (1 - m i) := by rw [← pow_succ]; congr 1; omega
          simp only [w, g, ha]
          rw [e]; field_simp
        rw [this]
        simp only [hW]
        rw [← Finset.mul_prod_erase _ (fun j => g k (m j)) (Finset.mem_univ i)]
        ring
      have hP0 : ∀ i, 0 ≤ ∏ j ∈ Finset.univ.erase i, g k (m j) := fun i =>
        Finset.prod_nonneg fun j _ => g_nonneg k (hm j).2.le
      have t1 : ∀ i, 0 ≤ W m * (k * a i) * q m i := fun i =>
        mul_nonneg (mul_nonneg hWm0 (mul_nonneg hk0.le (ha0 i))) (hq0 i)
      have t2 : ∀ i, 0 ≤ K * ∏ j, ψ i j (m j) := fun i =>
        mul_nonneg hK0 (Finset.prod_nonneg fun j _ => ψ0 i j _ (hm j))
      have eH : ∑ i, H i m
          = ENNReal.ofReal (∑ i, (W m * (k * a i) * q m i + K * ∏ j, ψ i j (m j))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg (t1 i) (t2 i))]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hH, indicator_of_mem hm]
        congr 1
        rw [pψ, ← pw]; ring
      have eA : A m = ENNReal.ofReal (k*α*W m + ∑ i, k*β*(W m * a i ^ k)) := by
        have n1 : ∀ i, 0 ≤ (k:ℝ)*β*(W m * a i ^ k) := fun i =>
          mul_nonneg (mul_nonneg hk0.le hβ0) (mul_nonneg hWm0 (pow_nonneg (ha0 i) _))
        rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg hk0.le hα0) hWm0)
          (Finset.sum_nonneg fun i _ => n1 i), ENNReal.ofReal_sum_of_nonneg (fun i _ => n1 i)]
        simp only [hA]
        congr 1
        · rw [← ENNReal.ofReal_mul (mul_nonneg hk0.le hα0)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg hk0.le hβ0), pφ]
      have eB : B m = ENNReal.ofReal (∑ i, K * ∏ j, ψ i j (m j)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => t2 i)]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul hK0).symm
      have main : ∑ i, a i * q m i ≤ α + β * ∑ i, a i ^ k := by
        set M := α + β * ∑ i, a i ^ k with hM
        have hM0 : 0 ≤ M := add_nonneg hα0 (mul_nonneg hβ0
          (Finset.sum_nonneg fun i _ => pow_nonneg (ha0 i) _))
        have each : ∀ i, a i ≤ M := by
          intro i
          refine le_trans (bern (a i) c k (ha0 i) hc0 hk) ?_
          have h1 : a i ^ k ≤ ∑ j, a j ^ k :=
            Finset.single_le_sum (f := fun j => a j ^ k) (fun j _ => pow_nonneg (ha0 j) _)
              (Finset.mem_univ i)
          have h2 := mul_le_mul_of_nonneg_left h1 hβ0
          have e : a i ^ k / (k * c^(k-1)) = β * a i ^ k := by rw [hβ]; ring
          rw [e, hM, hα]
          linarith
        calc ∑ i, a i * q m i ≤ ∑ i, M * q m i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (each i) (hq0 i)
          _ = M * ∑ i, q m i := by rw [Finset.mul_sum]
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left (hsum m (hIcc m hm)) hM0
          _ = M := mul_one M
      rw [eH, eA, eB, ← ENNReal.ofReal_add]
      · refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ le_rfl
        have l1 : ∑ i, W m * (k * a i) * q m i = (k * W m) * ∑ i, a i * q m i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        have l2 : k*α*W m + ∑ i, k*β*(W m * a i ^ k) = (k * W m) * (α + β * ∑ i, a i ^ k) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun i _ => by ring
        rw [l1, l2]
        exact mul_le_mul_of_nonneg_left main (mul_nonneg hk0.le hWm0)
      · exact add_nonneg (mul_nonneg (mul_nonneg hk0.le hα0) hWm0) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg hk0.le hβ0) (mul_nonneg hWm0 (pow_nonneg (ha0 i) _)))
      · exact Finset.sum_nonneg fun i _ => t2 i
    refine le_trans (lintegral_mono_ae hle) (le_of_eq ?_)
    have m1 : Measurable (fun m => ENNReal.ofReal (k*α) * ENNReal.ofReal (W m)) :=
      (hWm.ennreal_ofReal).const_mul _
    have m2 : ∀ i, Measurable (fun m : Fin N → ℝ =>
        ENNReal.ofReal (k*β) * ENNReal.ofReal (∏ j, φ i j (m j))) := fun i => (hφm i).const_mul _
    have mA : Measurable A := m1.add (Finset.measurable_sum _ fun i _ => m2 i)
    have IA : ∫⁻ m, A m ∂μ = ENNReal.ofReal (k*α + k*β*(N*(k+1))) := by
      simp only [hA]
      rw [lintegral_add_left m1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, intW, mul_one,
        lintegral_finsetSum _ (fun i _ => m2 i)]
      have : ∀ i, ∫⁻ m, ENNReal.ofReal (k*β) * ENNReal.ofReal (∏ j, φ i j (m j)) ∂μ
          = ENNReal.ofReal (k*β*(k+1)) := by
        intro i
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, intφ,
          ← ENNReal.ofReal_mul (mul_nonneg hk0.le hβ0)]
      rw [Finset.sum_congr rfl (fun i _ => this i),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (mul_nonneg hk0.le hβ0)
          (by positivity)),
        ← ENNReal.ofReal_add (mul_nonneg hk0.le hα0) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg hk0.le hβ0) (by positivity))]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have IB : ∫⁻ m, B m ∂μ = ENNReal.ofReal (N*K) := by
      simp only [hB]
      rw [lintegral_finsetSum _ (fun i _ => (hψm i).const_mul _)]
      have : ∀ i, ∫⁻ m, ENNReal.ofReal K * ENNReal.ofReal (∏ j, ψ i j (m j)) ∂μ
          = ENNReal.ofReal K := by
        intro i
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, intψ, mul_one]
      rw [Finset.sum_congr rfl (fun i _ => this i),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hK0)]
      simp
    rw [lintegral_add_left mA, IA, IB]
  have fin := le_trans lower (le_trans (Finset.sum_le_sum fun i _ => step i) upper)
  have val : k*α + k*β*(N*(k+1)) = k * c := by
    have e : c^k = c^(k-1) * c := by rw [← pow_succ]; congr 1; omega
    rw [← hck, e, hα, hβ]
    have := pow_pos hc0 (k-1)
    field_simp
    ring
  rw [val, ← ENNReal.ofReal_add (mul_nonneg hk0.le hc0.le) (mul_nonneg hN0.le hK0),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hk0.le hc0.le)
      (mul_nonneg hN0.le hK0))] at fin
  linarith

/-- **No allocation rule has `1/A_N` growing faster than `log N`.** -/
theorem du_open_question {N : ℕ} (hN : 1 ≤ N) (q d : (Fin N → ℝ) → Fin N → ℝ) (K L : ℝ)
    (hqm : Measurable q)
    (h0 : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i, 0 ≤ q m i)
    (hsum : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∑ i, q m i ≤ 1)
    (hz : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i, m i = 0 → q m i = 0)
    (hslope : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i,
      MonotoneOn (fun x => q (update m i x) i + K*x) (Icc 0 1))
    (hd : ∀ m, (∀ j, m j ∈ Ico (0:ℝ) 1) → ∀ i,
      HasDerivWithinAt (fun x => q (update m i x) i) (d m i) (Ici (m i)) (m i))
    (hL : ∀ m, (∀ j, m j ∈ Ico (0:ℝ) 1) → L ≤ ∑ i, d m i) :
    L ≤ 2 * Real.exp 1 * (Real.log N + 1) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set k : ℕ := max 1 ⌈Real.log N⌉₊ with hkdef
  have hk : 1 ≤ k := le_max_left _ _
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hK' : ∀ m, (∀ j, m j ∈ Icc (0:ℝ) 1) → ∀ i,
      MonotoneOn (fun x => q (update m i x) i + max K 0 * x) (Icc 0 1) := by
    intro m hm i x hx y hy hxy
    have h1 := hslope m hm i hx hy hxy
    have h2 : (max K 0 - K) * x ≤ (max K 0 - K) * y :=
      mul_le_mul_of_nonneg_left hxy (by linarith [le_max_left K 0])
    simp only at h1 ⊢
    nlinarith
  have hb := bound_k hN k hk q d (max K 0) L (le_max_right _ _) hqm h0 hsum hz hK' hd hL
  have hkle : (k:ℝ) ≤ Real.log N + 1 := by
    rw [hkdef]; push_cast
    exact max_le (by linarith) (Nat.ceil_lt_add_one hlog).le
  have hlogk : Real.log N ≤ k :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log N⌉₊)
  have hc : ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) ≤ Real.exp 1 * 2 := by
    rw [Real.mul_rpow hN0.le (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos 1).le
    · rw [Real.rpow_def_of_pos hN0]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_inv_le_iff₀ hk0, one_mul]; exact hlogk
    · have h2 : (k:ℝ)+1 ≤ 2^k := by
        have := Nat.lt_two_pow_self (n := k)
        exact_mod_cast this
      refine le_trans (Real.rpow_le_rpow (by positivity) h2 (by positivity)) ?_
      rw [Real.pow_rpow_inv_natCast zero_le_two (by omega)]
  refine hb.trans ?_
  calc (k:ℝ) * ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) ≤ (Real.log N + 1) * (Real.exp 1 * 2) :=
        mul_le_mul hkle hc (by positivity) (by positivity)
    _ = 2 * Real.exp 1 * (Real.log N + 1) := by ring

/-! ### Differentiable rules, with no bound on the slopes (divergence theorem) -/

/-- The elementary estimate with `k` about `log N`. -/
lemma kc_le (N k : ℕ) (hN : 1 ≤ N) (hk : k = max 1 ⌈Real.log N⌉₊) :
    (k:ℝ) * ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) ≤ 2 * Real.exp 1 * (Real.log N + 1) := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hk1 : 1 ≤ k := hk ▸ le_max_left _ _
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk1
  have hkle : (k:ℝ) ≤ Real.log N + 1 := by
    rw [hk]; push_cast
    exact max_le (by linarith) (Nat.ceil_lt_add_one hlog).le
  have hlogk : Real.log N ≤ k := by
    rw [hk]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈Real.log N⌉₊)
  have hc : ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) ≤ Real.exp 1 * 2 := by
    rw [Real.mul_rpow hN0.le (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos 1).le
    · rw [Real.rpow_def_of_pos hN0]
      refine Real.exp_le_exp.mpr ?_
      rw [mul_inv_le_iff₀ hk0, one_mul]; exact hlogk
    · have h2 : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      refine le_trans (Real.rpow_le_rpow (by positivity) h2 (by positivity)) ?_
      rw [Real.pow_rpow_inv_natCast zero_le_two (by omega)]
  calc (k:ℝ) * ((N:ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) ≤ (Real.log N + 1) * (Real.exp 1 * 2) :=
        mul_le_mul hkle hc (by positivity) (by positivity)
    _ = 2 * Real.exp 1 * (Real.log N + 1) := by ring

/-- Pointwise bound on the open cube. -/
lemma pointwise {N k : ℕ} (hk : 1 ≤ k) (c : ℝ) (hc0 : 0 < c) (m q : Fin N → ℝ)
    (hm : ∀ j, m j ∈ Ioo (0:ℝ) 1) (hq0 : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i ≤ 1) :
    ∑ i, q i * ((∏ j ∈ Finset.univ.erase i, g k (m j)) * w k (m i))
      ≤ k*(c*(k-1)/k) * (∏ j, g k (m j))
        + ∑ i, k*(1/(k*c^(k-1))) * ∏ j, (if j = i then ((k:ℝ)+1) else g k (m j)) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  set α : ℝ := c*(k-1)/k with hα
  set β : ℝ := 1/(k*c^(k-1)) with hβ
  have hα0 : 0 ≤ α := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact div_nonneg (mul_nonneg hc0.le (by linarith)) hk0.le
  have hβ0 : 0 ≤ β := by
    have := pow_pos hc0 (k-1)
    positivity
  set W := ∏ j, g k (m j) with hW
  have hW0 : 0 ≤ W := Finset.prod_nonneg fun j _ => g_nonneg k (hm j).2.le
  set a : Fin N → ℝ := fun i => (1 - m i)⁻¹ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => inv_nonneg.mpr (by linarith [(hm i).2])
  have pφ : ∀ i, ∏ j, (if j = i then ((k:ℝ)+1) else g k (m j)) = W * a i ^ k := by
    intro i
    have hne : (1 - m i) ≠ 0 := by have := (hm i).2; linarith
    simp only [hW]
    rw [← Finset.mul_prod_erase _ (fun j => if j = i then ((k:ℝ)+1) else g k (m j))
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => g k (m j)) (Finset.mem_univ i)]
    have : ∏ j ∈ Finset.univ.erase i, (if j = i then ((k:ℝ)+1) else g k (m j))
        = ∏ j ∈ Finset.univ.erase i, g k (m j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [this]
    have h1 : ((k:ℝ)+1) = g k (m i) * a i ^ k := by
      simp only [g, ha, inv_pow]; field_simp
    rw [if_pos rfl, h1]; ring
  have pw : ∀ i, (∏ j ∈ Finset.univ.erase i, g k (m j)) * w k (m i) = W * (k * a i) := by
    intro i
    have hne : (1 - m i) ≠ 0 := by have := (hm i).2; linarith
    have : w k (m i) = g k (m i) * (k * a i) := by
      have e : (1 - m i)^k = (1 - m i)^(k-1) * (1 - m i) := by rw [← pow_succ]; congr 1; omega
      simp only [w, g, ha]
      rw [e]; field_simp
    rw [this]
    simp only [hW]
    rw [← Finset.mul_prod_erase _ (fun j => g k (m j)) (Finset.mem_univ i)]
    ring
  have main : ∑ i, a i * q i ≤ α + β * ∑ i, a i ^ k := by
    set M := α + β * ∑ i, a i ^ k with hM
    have hM0 : 0 ≤ M := add_nonneg hα0 (mul_nonneg hβ0
      (Finset.sum_nonneg fun i _ => pow_nonneg (ha0 i) _))
    have each : ∀ i, a i ≤ M := by
      intro i
      refine le_trans (bern (a i) c k (ha0 i) hc0 hk) ?_
      have h1 : a i ^ k ≤ ∑ j, a j ^ k :=
        Finset.single_le_sum (f := fun j => a j ^ k) (fun j _ => pow_nonneg (ha0 j) _)
          (Finset.mem_univ i)
      have h2 := mul_le_mul_of_nonneg_left h1 hβ0
      have e : a i ^ k / (k * c^(k-1)) = β * a i ^ k := by rw [hβ]; ring
      rw [e, hM, hα]
      linarith
    calc ∑ i, a i * q i ≤ ∑ i, M * q i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (each i) (hq0 i)
      _ = M * ∑ i, q i := by rw [Finset.mul_sum]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hsum hM0
      _ = M := mul_one M
  have l1 : ∑ i, q i * ((∏ j ∈ Finset.univ.erase i, g k (m j)) * w k (m i))
      = (k * W) * ∑ i, a i * q i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pw]; ring
  have l2 : k*α*W + ∑ i, k*β*∏ j, (if j = i then ((k:ℝ)+1) else g k (m j))
      = (k * W) * (α + β * ∑ i, a i ^ k) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by rw [pφ]; ring
  rw [l1, l2]
  exact mul_le_mul_of_nonneg_left main (mul_nonneg hk0.le hW0)

set_option maxHeartbeats 1000000 in
/-- **Rules differentiable on the closed cube**, with no assumption on the size of the slopes. -/
theorem du_differentiable {n : ℕ} (q : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ)
    (q' : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ)) (L : ℝ)
    (h0 : ∀ m ∈ Icc (0 : Fin (n+1) → ℝ) 1, ∀ i, 0 ≤ q m i)
    (hsum : ∀ m ∈ Icc (0 : Fin (n+1) → ℝ) 1, ∑ i, q m i ≤ 1)
    (hz : ∀ m ∈ Icc (0 : Fin (n+1) → ℝ) 1, ∀ i, m i = 0 → q m i = 0)
    (hd : ∀ m ∈ Icc (0 : Fin (n+1) → ℝ) 1, HasFDerivWithinAt q (q' m) (Icc 0 1) m)
    (hL : ∀ m : Fin (n+1) → ℝ, (∀ j, m j ∈ Ico (0:ℝ) 1) → L ≤ ∑ i, q' m (Pi.single i 1) i) :
    L ≤ 2 * Real.exp 1 * (Real.log (n+1 : ℕ) + 1) := by
  classical
  set k : ℕ := max 1 ⌈Real.log (n+1 : ℕ)⌉₊ with hkdef
  have hk : 1 ≤ k := le_max_left _ _
  refine le_trans ?_ (kc_le (n+1) k (by omega) hkdef)
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hNk : (0:ℝ) < ((n+1 : ℕ):ℝ)*(k+1) := mul_pos (by positivity) (by positivity)
  set c : ℝ := (((n+1 : ℕ):ℝ)*(k+1)) ^ ((k:ℝ)⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hNk _
  have hck : c^k = ((n+1 : ℕ):ℝ)*(k+1) := Real.rpow_inv_natCast_pow hNk.le (by omega)
  -- the box
  let I : BoxIntegral.Box (Fin (n+1)) := ⟨0, 1, fun _ => by simp⟩
  have hIcc : BoxIntegral.Box.Icc I = Icc (0 : Fin (n+1) → ℝ) 1 := BoxIntegral.Box.Icc_def
  set W : (Fin (n+1) → ℝ) → ℝ := fun m => ∏ j, g k (m j) with hW
  set P : Fin (n+1) → (Fin (n+1) → ℝ) → ℝ := fun i m => ∏ j ∈ Finset.univ.erase i, g k (m j) with hP
  have hWc : Continuous W := continuous_finsetProd _ fun j _ => (g_cont k).comp (continuous_apply j)
  have hPc : ∀ i, Continuous (P i) := fun i =>
    continuous_finsetProd _ fun j _ => (g_cont k).comp (continuous_apply j)
  set W' : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →L[ℝ] ℝ := fun m =>
    ∑ j, (∏ i ∈ Finset.univ.erase j, g k (m i)) •
      ((-(w k (m j))) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j)) with hW'
  have dW : ∀ m, HasFDerivAt W (W' m) m := by
    intro m
    have h1 : ∀ j ∈ (Finset.univ : Finset (Fin (n+1))), HasFDerivAt (fun x : Fin (n+1) → ℝ => g k (x j))
        ((-(w k (m j))) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) j)) m :=
      fun j _ => (g_deriv k (m j)).comp_hasFDerivAt (f := fun x : Fin (n+1) → ℝ => x j) m
        (hasFDerivAt_apply j m)
    exact HasFDerivAt.finsetProd h1
  have W'e : ∀ m i, W' m (Pi.single i 1) = -(P i m * w k (m i)) := by
    intro m i
    simp only [hW', hP, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  set F : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ := fun m => W m • q m with hF
  set F' : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) := fun m =>
    W m • q' m + (W' m).smulRight (q m) with hF'
  have dF : ∀ x ∈ BoxIntegral.Box.Icc I \ (∅ : Set (Fin (n+1) → ℝ)),
      HasFDerivWithinAt F (F' x) (BoxIntegral.Box.Icc I) x := by
    intro x hx
    rw [hIcc] at hx ⊢
    exact (dW x).hasFDerivWithinAt.smul (hd x hx.1)
  have gauss := BoxIntegral.hasIntegral_GP_divergence_of_forall_hasDerivWithinAt I F F' ∅
    Set.countable_empty (by simp) dF
  -- the flux is zero
  have flux : (∑ i : Fin (n+1),
      (BoxIntegral.integral (I.face i) BoxIntegral.IntegrationParams.GP
          (fun x => F (i.insertNth (I.upper i) x) i) BoxIntegral.BoxAdditiveMap.volume -
        BoxIntegral.integral (I.face i) BoxIntegral.IntegrationParams.GP
          (fun x => F (i.insertNth (I.lower i) x) i) BoxIntegral.BoxAdditiveMap.volume)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have zero_int : ∀ f : (Fin n → ℝ) → ℝ, (∀ x ∈ BoxIntegral.Box.Icc (I.face i), f x = 0) →
        BoxIntegral.integral (I.face i) BoxIntegral.IntegrationParams.GP f
          BoxIntegral.BoxAdditiveMap.volume = 0 := by
      intro f hf
      have hfc : ContinuousOn f (BoxIntegral.Box.Icc (I.face i)) :=
        (continuousOn_const (c := (0:ℝ))).congr hf
      have h := ContinuousOn.hasBoxIntegral MeasureTheory.volume hfc BoxIntegral.IntegrationParams.GP
      have z : ∫ x in (I.face i : Set (Fin n → ℝ)), f x = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
          hf x (BoxIntegral.Box.coe_subset_Icc hx)
      rw [z] at h
      exact h.integral_eq
    rw [zero_int, zero_int, sub_zero]
    · intro x hx
      have hmem : i.insertNth (I.lower i) x ∈ Icc (0 : Fin (n+1) → ℝ) 1 := by
        rw [← hIcc]
        exact I.mapsTo_insertNth_face_Icc ⟨le_rfl, (I.lower_lt_upper i).le⟩ hx
      have hq : q (i.insertNth (I.lower i) x) i = 0 := hz _ hmem i (by simp [I])
      simp [hF, hq]
    · intro x _
      have : W (i.insertNth (I.upper i) x) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        have : k ≠ 0 := by omega
        simp [g, I, this]
      simp [hF, this]
  rw [flux] at gauss
  -- compare the divergence with a continuous function
  set φ : (Fin (n+1) → ℝ) → ℝ := fun m => L * W m - ∑ i, q m i * (P i m * w k (m i)) with hφ
  have qc : ContinuousOn q (Icc 0 1) := fun m hm => (hd m hm).continuousWithinAt
  have sc : ContinuousOn (fun m => ∑ i, q m i * (P i m * w k (m i))) (Icc (0 : Fin (n+1) → ℝ) 1) :=
    continuousOn_finsetSum _ fun i _ => ((continuous_apply i).comp_continuousOn qc).mul
      (((hPc i).mul ((w_cont k).comp (continuous_apply i))).continuousOn)
  have φc : ContinuousOn φ (BoxIntegral.Box.Icc I) := by
    rw [hIcc]; exact ((continuous_const.mul hWc).continuousOn).sub sc
  have hφI := ContinuousOn.hasBoxIntegral MeasureTheory.volume φc BoxIntegral.IntegrationParams.GP
  have hvol : (BoxIntegral.BoxAdditiveMap.volume :
      BoxIntegral.BoxAdditiveMap (Fin (n+1)) (ℝ →L[ℝ] ℝ) ⊤)
      = (MeasureTheory.volume : Measure (Fin (n+1) → ℝ)).toBoxAdditive.toSMul := by
    refine BoxIntegral.BoxAdditiveMap.coe_injective (funext fun J => ?_)
    refine ContinuousLinearMap.ext fun t => ?_
    simp [BoxIntegral.BoxAdditiveMap.volume_apply, BoxIntegral.Box.volume_apply,
      MeasureTheory.Measure.toBoxAdditive_apply]
    left
    rw [measureReal_def, BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc_toReal J.lower_le_upper]
  rw [hvol] at gauss
  have diff : BoxIntegral.HasIntegral I BoxIntegral.IntegrationParams.GP
      (fun x => (∑ i, F' x (Pi.single i 1) i) - φ x)
      (MeasureTheory.volume : Measure (Fin (n+1) → ℝ)).toBoxAdditive.toSMul
      (0 - ∫ x in (I : Set (Fin (n+1) → ℝ)), φ x) := BoxIntegral.HasIntegral.sub gauss hφI
  have nonneg : (0:ℝ) ≤ 0 - ∫ x in (I : Set (Fin (n+1) → ℝ)), φ x := by
    refine le_of_le_of_eq (BoxIntegral.integral_nonneg (l := BoxIntegral.IntegrationParams.GP)
      (I := I) (g := fun x => (∑ i, F' x (Pi.single i 1) i) - φ x) (fun x hx => ?_)
      MeasureTheory.volume) diff.integral_eq
    rw [hIcc] at hx
    have hx0 : ∀ j, x j ∈ Icc (0:ℝ) 1 := fun j => ⟨hx.1 j, hx.2 j⟩
    have e : (∑ i, F' x (Pi.single i 1) i) - φ x
        = W x * ((∑ i, q' x (Pi.single i 1) i) - L) := by
      have : ∀ i, F' x (Pi.single i 1) i
          = W x * q' x (Pi.single i 1) i - q x i * (P i x * w k (x i)) := by
        intro i
        simp only [hF', ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, W'e]
        ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.mul_sum, hφ]
      ring
    rw [e]
    by_cases h1 : ∃ j, x j = 1
    · obtain ⟨j, hj⟩ := h1
      have : W x = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have : k ≠ 0 := by omega
        simp [g, hj, this]
      rw [this, zero_mul]
    · push Not at h1
      refine mul_nonneg (Finset.prod_nonneg fun j _ => g_nonneg k (hx0 j).2) (sub_nonneg.mpr ?_)
      exact hL x fun j => ⟨(hx0 j).1, lt_of_le_of_ne (hx0 j).2 (h1 j)⟩
  -- pass to the product measure on the open cube
  have hμ : volume.restrict (I : Set (Fin (n+1) → ℝ)) = Measure.pi (fun _ : Fin (n+1) => base) := by
    have : (I : Set (Fin (n+1) → ℝ)) = Set.univ.pi (fun _ => Ioc (0:ℝ) 1) := by
      rw [BoxIntegral.Box.coe_eq_pi]; rfl
    rw [this, volume_pi, Measure.restrict_pi_pi]
    congr 1
    funext _
    exact restrict_Ioo_eq_restrict_Ioc.symm
  rw [zero_sub, neg_nonneg, hμ] at nonneg
  set μ : Measure (Fin (n+1) → ℝ) := Measure.pi (fun _ : Fin (n+1) => base) with hμdef
  have hprob : IsProbabilityMeasure base := ⟨by simp [base]⟩
  have hae : ∀ᵐ m ∂μ, ∀ j, m j ∈ Ioo (0:ℝ) 1 := ae_all_iff.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin (n+1) => base) j).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioo)
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f base := fun f hf =>
    (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have intW : ∫ m, W m ∂μ = 1 := by
    rw [hμdef]
    simp only [hW]
    rw [integral_fintype_prod_eq_prod (fun _ => g k)]
    simp [base_int, int_g]
  have iW : Integrable W μ := Integrable.fintype_prod fun _ => hint _ (g_cont k)
  set ψ : Fin (n+1) → Fin (n+1) → ℝ → ℝ := fun i j t => if j = i then ((k:ℝ)+1) else g k t with hψ
  have ψc : ∀ i j, Continuous (ψ i j) := fun i j => by
    simp only [hψ]; split_ifs
    · exact continuous_const
    · exact g_cont k
  have iψ : ∀ i, Integrable (fun m : Fin (n+1) → ℝ => ∏ j, ψ i j (m j)) μ := fun i =>
    Integrable.fintype_prod fun j => hint _ (ψc i j)
  have intψ : ∀ i, ∫ m, ∏ j, ψ i j (m j) ∂μ = (k:ℝ)+1 := by
    intro i
    rw [hμdef, integral_fintype_prod_eq_prod (ψ i), Finset.prod_eq_single i]
    · simp [hψ, base_int]
    · intro j _ hj; simp [hψ, hj, base_int, int_g]
    · simp
  set S : (Fin (n+1) → ℝ) → ℝ := fun m => ∑ i, q m i * (P i m * w k (m i)) with hS
  set R : (Fin (n+1) → ℝ) → ℝ := fun m => k*(c*(k-1)/k) * W m
    + ∑ i, k*(1/(k*c^(k-1))) * ∏ j, ψ i j (m j) with hR
  have iS : Integrable S μ := by
    rw [← hμ]
    exact (sc.integrableOn_compact isCompact_Icc).mono_set
      (hIcc ▸ BoxIntegral.Box.coe_subset_Icc)
  have iR : Integrable R μ := (iW.const_mul _).add
    (integrable_finsetSum _ fun i _ => (iψ i).const_mul _)
  have SR : ∫ m, S m ∂μ ≤ ∫ m, R m ∂μ := by
    refine integral_mono_ae iS iR ?_
    filter_upwards [hae] with m hm
    have hmI : m ∈ Icc (0 : Fin (n+1) → ℝ) 1 := ⟨fun j => (hm j).1.le, fun j => (hm j).2.le⟩
    exact pointwise hk c hc0 m (q m) hm (h0 m hmI) (hsum m hmI)
  have IR : ∫ m, R m ∂μ = k * c := by
    simp only [hR]
    rw [integral_add (iW.const_mul _) (integrable_finsetSum _ fun i _ => (iψ i).const_mul _),
      MeasureTheory.integral_const_mul, intW,
      MeasureTheory.integral_finsetSum _ (fun i _ => (iψ i).const_mul _)]
    simp only [MeasureTheory.integral_const_mul, intψ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have e : c^k = c^(k-1) * c := by rw [← pow_succ]; congr 1; omega
    have hp := pow_pos hc0 (k-1)
    have : ((n+1 : ℕ):ℝ) * (k*(1/(k*c^(k-1))) * (k+1)) = c := by
      field_simp
      rw [mul_comm, ← e, hck]; ring
    rw [this]
    field_simp
    ring
  have LS : L ≤ ∫ m, S m ∂μ := by
    have e : ∫ m, φ m ∂μ = L - ∫ m, S m ∂μ := by
      have : φ = fun m => L * W m - S m := rfl
      rw [this, integral_sub (iW.const_mul _) iS, MeasureTheory.integral_const_mul, intW, mul_one]
    rw [e] at nonneg
    linarith
  exact le_trans LS (IR ▸ SR)

end DU

#print axioms DU.du_open_question
#print axioms DU.du_differentiable
