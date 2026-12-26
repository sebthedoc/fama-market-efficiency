import TSU.AttainKL

/-! # Section 8 (iv): a divergence is the supremum of the divergences of a directed generating
family of observations -/

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal Topology symmDiff

namespace TSU

variable {α : Type*} [mα : MeasurableSpace α] {μ ν : Measure α}

/-- **(iv)** -/
theorem klDiv_le_of_directed [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ι : Type*} [Nonempty ι]
    {β : ι → Type*} [mβ : ∀ i, MeasurableSpace (β i)] (g : ∀ i, α → β i)
    (hg : ∀ i, Measurable (g i))
    (hdir : ∀ i j, ∃ k, (mβ i).comap (g i) ≤ (mβ k).comap (g k) ∧
      (mβ j).comap (g j) ≤ (mβ k).comap (g k))
    (hgen : mα ≤ ⨆ i, (mβ i).comap (g i)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, klDiv (μ.map (g i)) (ν.map (g i)) ≤ ENNReal.ofReal c) :
    klDiv μ ν ≤ ENNReal.ofReal c := by
  set C : Set (Set α) := {s | ∃ i, MeasurableSet[(mβ i).comap (g i)] s} with hC
  have ring : IsSetRing C := by
    refine ⟨⟨Classical.arbitrary ι, @MeasurableSet.empty _ (_)⟩, ?_, ?_⟩
    · rintro s t ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨k, h1, h2⟩ := hdir i j
      exact ⟨k, @MeasurableSet.union _ (_) _ _ (h1 _ hi) (h2 _ hj)⟩
    · rintro s t ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨k, h1, h2⟩ := hdir i j
      exact ⟨k, @MeasurableSet.diff _ (_) _ _ (h1 _ hi) (h2 _ hj)⟩
  have gen : mα = MeasurableSpace.generateFrom C := by
    refine le_antisymm (hgen.trans (iSup_le fun i s hs =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, hs⟩)) (MeasurableSpace.generateFrom_le ?_)
    rintro s ⟨i, hi⟩
    exact (hg i).comap_le _ hi
  have cover : ∃ D : Set (Set α), D.Countable ∧ D ⊆ C ∧ (μ + ν) (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, by
      rintro _ rfl; exact ⟨Classical.arbitrary ι, @MeasurableSet.univ _ (_)⟩, by simp⟩
  refine klDiv_le_of_dv fun f k hf hk => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [integral_of_isEmpty, integral_of_isEmpty]; linarith
  have hk0 : 0 ≤ k := (abs_nonneg _).trans (hk hα.some)
  set δ : ℝ := ε / (1 + exp k) with hδ
  have hδ0 : 0 < δ := by positivity
  have fL : MemLp f 1 (μ + ν) := memLp_one_iff_integrable.2 (integrable_bdd hf hk)
  obtain ⟨u, hu, i, mu⟩ := MemLp.induction_dense (by simp)
    (fun u : α → ℝ => ∃ i, Measurable[(mβ i).comap (g i)] u)
    (by
      intro a s hs _ η hη
      have hη' : 0 < η / (‖a‖ₑ + 1) := ENNReal.div_pos hη (by simp)
      obtain ⟨t, ⟨i, hi⟩, ht⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing ring cover gen
        hs hη'
      refine ⟨t.indicator fun _ => a, ?_, i, ?_⟩
      · have mt : MeasurableSet t := (hg i).comap_le _ hi
        rw [eLpNorm_one_eq_lintegral_eNorm (((measurable_const.indicator mt).sub
          (measurable_const.indicator hs)).aestronglyMeasurable)]
        have : ∀ x, ‖(t.indicator (fun _ => a) - s.indicator fun _ => a) x‖ₑ
            ≤ (t ∆ s).indicator (fun _ => ‖a‖ₑ) x := fun x => by
          by_cases h1 : x ∈ t <;> by_cases h2 : x ∈ s <;> simp [h1, h2, Set.mem_symmDiff]
        refine (lintegral_mono this).trans ?_
        rw [lintegral_indicator_const (mt.symmDiff hs)]
        calc _ ≤ (‖a‖ₑ + 1) * (η / (‖a‖ₑ + 1)) := by gcongr; exact le_self_add
          _ ≤ η := ENNReal.mul_div_le
      · exact Measurable.indicator (@measurable_const _ _ _ (_) _) hi)
    (by
      rintro a b ⟨i, hi⟩ ⟨j, hj⟩
      obtain ⟨l, h1, h2⟩ := hdir i j
      exact ⟨l, @Measurable.add _ _ _ _ _ (_) _ _ (hi.mono h1 le_rfl) (hj.mono h2 le_rfl)⟩)
    fL (ε := ENNReal.ofReal δ) (by simpa using hδ0)
  obtain ⟨w, mw, rfl⟩ := mu.exists_eq_measurable_comp
  set v : β i → ℝ := fun y => max (-k) (min (w y) k) with hv
  have mv : Measurable v := measurable_const.max (mw.min measurable_const)
  have bv : ∀ y, |v y| ≤ k := fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have mvg : Measurable fun x => v (g i x) := mv.comp (hg i)
  have bvg : ∀ x, |v (g i x)| ≤ k := fun x => bv _
  have hd : ∀ x, |f x - v (g i x)| ≤ |f x - w (g i x)| := fun x => by
    have h1 := abs_le.1 (hk x)
    have : f x = max (-k) (min (f x) k) := by rw [min_eq_left h1.2, max_eq_right h1.1]
    conv_lhs => rw [this]
    have h2 := abs_max_sub_max_le_max (-k) (min (f x) k) (-k) (min (w (g i x)) k)
    have h3 := abs_min_sub_min_le_max (f x) k (w (g i x)) k
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min (f x) k - min (w (g i x)) k))] at h2
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg (f x - w (g i x)))] at h3
    exact h2.trans h3
  have hsum : ∫ x, |f x - v (g i x)| ∂μ + ∫ x, |f x - v (g i x)| ∂ν ≤ δ := by
    have md : Measurable fun x => |f x - v (g i x)| := continuous_abs.measurable.comp (hf.sub mvg)
    have bd : ∀ x, |(|f x - v (g i x)|)| ≤ k + k := fun x => by
      rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hk x) (bvg x))
    rw [← integral_add_measure (integrable_bdd md bd) (integrable_bdd md bd),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg _)
        md.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hδ0.le (le_trans ?_ hu)
    rw [eLpNorm_one_eq_lintegral_eNorm (hf.sub (mw.comp (hg i))).aestronglyMeasurable]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hd x)
  have dv := dv_le hc (h i) mv bv
  rw [integral_map (hg i).aemeasurable mv.aestronglyMeasurable,
    integral_map (hg i).aemeasurable (mv.exp.sub_const 1).aestronglyMeasurable] at dv
  have id1 : ∀ (ρ : Measure α) [IsFiniteMeasure ρ], Integrable (fun x => |f x - v (g i x)|) ρ :=
    fun ρ _ => ((integrable_bdd hf hk).sub (integrable_bdd mvg bvg)).abs
  have e1 : ∫ x, f x ∂μ ≤ ∫ x, v (g i x) ∂μ + ∫ x, |f x - v (g i x)| ∂μ := by
    rw [← integral_add (integrable_bdd mvg bvg) (id1 μ)]
    exact integral_mono (integrable_bdd hf hk) ((integrable_bdd mvg bvg).add (id1 μ))
      fun x => by simp only; linarith [le_abs_self (f x - v (g i x))]
  have e2 : ∫ x, (exp (v (g i x)) - 1) ∂ν
      ≤ ∫ x, (exp (f x) - 1) ∂ν + exp k * ∫ x, |f x - v (g i x)| ∂ν := by
    rw [← integral_const_mul, ← integral_add (integrable_exp_bdd hf hk) ((id1 ν).const_mul _)]
    refine integral_mono (integrable_exp_bdd mvg bvg)
      ((integrable_exp_bdd hf hk).add ((id1 ν).const_mul _)) fun x => ?_
    simp only
    have h1 : exp (v (g i x)) - exp (f x) ≤ exp (v (g i x)) * (v (g i x) - f x) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - v (g i x))) (exp_pos (v (g i x))).le
      rw [← exp_add] at this
      have e : v (g i x) + (f x - v (g i x)) = f x := by ring
      rw [e] at this; linarith
    have h2 : exp (v (g i x)) * (v (g i x) - f x) ≤ exp k * |f x - v (g i x)| := by
      rw [abs_sub_comm]
      calc _ ≤ exp (v (g i x)) * |v (g i x) - f x| := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr; exact (le_abs_self _).trans (bvg x)
    linarith
  have n1 : 0 ≤ ∫ x, |f x - v (g i x)| ∂μ := integral_nonneg fun x => abs_nonneg _
  have n2 : 0 ≤ ∫ x, |f x - v (g i x)| ∂ν := integral_nonneg fun x => abs_nonneg _
  have e3 : ε = δ + exp k * δ := by rw [hδ]; field_simp
  have := exp_pos k
  nlinarith

end TSU
