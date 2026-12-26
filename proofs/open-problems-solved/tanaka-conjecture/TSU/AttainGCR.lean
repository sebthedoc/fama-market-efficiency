import TSU.Law

/-! # Section 8, theorem 1: the linear sensor is a general causal reproduction, `R* ≤ R` -/

open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ mΩ} {W V X Y : ℝ → Ω → Vec n} {A B C : Mat n}

/-- the simple process equal to the identity on `(0, t]` -/
noncomputable def oneSimple (F : Filtration ℝ mΩ) {t : ℝ} (ht : 0 ≤ t) : Simple n F where
  steps := 1
  time i := if i = 0 then 0 else t
  value _ _ := 1
  time_nonneg := by simp
  time_mono := by
    refine monotone_nat_of_le_succ fun i => ?_
    by_cases h : i = 0 <;> simp [h, ht]
  value_measurable _ _ _ := measurable_const
  value_bounded := ⟨1, fun _ _ a b => by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]⟩

theorem ito_one (hV : IsWiener F P V) : IsItoIntegral F P (fun _ _ => (1 : Mat n)) V V := by
  intro t ht
  refine ⟨fun _ => oneSimple F ht, fun ε hε => ?_, ?_⟩
  · have h0 : ∀ ω, ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (∑ a, ∑ b,
        ((oneSimple (n := n) F ht).eval s ω a b - (1 : Mat n) a b) ^ 2) = 0 := by
      intro ω
      rw [setLIntegral_congr (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)).symm,
        setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc, lintegral_zero]
      intro s hs
      simp [Simple.eval, oneSimple, indicator_of_mem hs]
    simp only [h0]
    have : ¬ ENNReal.ofReal ε ≤ 0 := by simpa using hε
    simp [this]
  · intro ε hε
    have h1 : ∀ᵐ ω ∂P, (oneSimple F ht).integral V t ω = V t ω := by
      filter_upwards [hV.zero] with ω h0
      simp [Simple.integral, oneSimple, act_one, h0, ht]
    have h2 : P {ω | ε ≤ edist ((oneSimple F ht).integral V t ω) (V t ω)} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 h1)
      intro ω hω h
      simp only [mem_setOf_eq] at hω
      rw [h, edist_self] at hω
      exact absurd hω (not_le.2 hε)
    simp only [h2]
    exact tendsto_const_nhds

theorem joint_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {t : ℝ} {X : ℝ → Ω → Vec n}
    (hc : ∀ ω, ContinuousOn (fun s => X s ω) (Ici 0)) (hm : ∀ s ∈ Icc 0 t, Measurable (X s)) :
    Measurable fun p : Icc (0 : ℝ) t × Ω => X p.1 p.2 := by
  have := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (s : Icc (0 : ℝ) t) ω => X s ω) (fun ω =>
      continuousOn_iff_continuous_domRestrict.1
        ((hc ω).mono fun s (hs : s ∈ Icc 0 t) => hs.1))
    (fun s => (hm s s.2).stronglyMeasurable)
  exact this.measurable

theorem IsSensor.isGCR (hV : IsWiener F P V) (hX : IsSource P A B W X)
    (hY : IsSensor P C X V Y) :
    IsGCR F P X V Y (fun s ω => act C (X s ω)) (fun _ _ => 1) V where
  measurable := hY.measurable
  start := by
    refine ⟨0, measurable_const, ?_⟩
    filter_upwards [hY.equation, hV.zero] with ω h h0
    simp [h 0 le_rfl, h0]
  drift_causal t ht := by
    refine (measurable_act C).comp ?_
    exact @joint_measurable n Ω (past X t) t X hX.continuous fun s hs =>
      Measurable.mono (comap_measurable (X s)) (le_iSup₂_of_le s hs le_rfl) le_rfl
  noise_causal _ _ _ _ := measurable_const
  drift_integrable := Eventually.of_forall fun ω t ht =>
    ContinuousOn.intervalIntegrable (((continuous_act C).comp_continuousOn (hX.continuous ω)).mono
      fun s hs => (le_min le_rfl ht).trans hs.1)
  noise_integrable := Eventually.of_forall fun ω t _ => by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)
  ito := ito_one hV
  equation t ht := by
    filter_upwards [hY.equation, hV.zero] with ω h h0
    simp [h 0 le_rfl, h0, h t ht]

/-- **Section 8, theorem 1.** -/
theorem Rstar_le_R (hV : IsWiener F P V) (hX : IsSource P A B W X) (D : ℝ) :
    Rstar F P X V D ≤ R P A X V D :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun Y => le_iInf fun hY => le_iInf fun hD =>
    iInf_le_of_le Y (iInf_le_of_le ⟨_, _, _, hY.isGCR hV hX⟩ (iInf_le_of_le hD le_rfl))

end TSU

#print axioms TSU.Rstar_le_R
