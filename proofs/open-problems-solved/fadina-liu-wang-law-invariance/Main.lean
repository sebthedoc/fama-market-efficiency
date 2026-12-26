import Mathlib

/-!
Fadina, Liu and Wang, "A framework for measures of risk under uncertainty" (Finance and Stochastics
28(2), 2024; arXiv 2110.10792v2), Remark 1: "It remains unclear whether the equivalence
(B2+B3) ⇔ (B1) holds if (Ω, F) is not standard Borel."
Answer: it holds on every measurable space.
-/

open MeasureTheory ProbabilityTheory unitInterval

namespace LawInvariance

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `P` is an atomless probability: some random variable is uniform on [0, 1] under `P`. -/
def Atomless (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ ∃ U : Ω → I, Measurable U ∧ P.map U = volume

variable (Ω) in
/-- The atomless probabilities on `Ω`. -/
def Scenario := {P : Measure Ω // Atomless P}

variable (Ω) in
/-- The bounded random variables on `Ω`. -/
def Loss := {X : Ω → ℝ // Measurable X ∧ ∃ B : ℝ, ∀ ω, |X ω| ≤ B}

/-- (B1) Strong law invariance. -/
def StrongLI (Ψ : Loss Ω → Scenario Ω → ℝ) : Prop :=
  ∀ X Y P Q, P.1.map X.1 = Q.1.map Y.1 → Ψ X P = Ψ Y Q

/-- (B2) Loss law invariance. -/
def LossLI (Ψ : Loss Ω → Scenario Ω → ℝ) : Prop :=
  ∀ X Y P, P.1.map X.1 = P.1.map Y.1 → Ψ X P = Ψ Y P

/-- (B3) Scenario law invariance. -/
def ScenarioLI (Ψ : Loss Ω → Scenario Ω → ℝ) : Prop :=
  ∀ X P Q, P.1.map X.1 = Q.1.map X.1 → Ψ X P = Ψ X Q

lemma prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

lemma null_of_setLIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ENNReal}
    (hg : Measurable g) {s : Set α} (hs : MeasurableSet s) (h : ∀ x ∈ s, 0 < g x)
    (h0 : ∫⁻ x in s, g x ∂μ = 0) : μ s = 0 := by
  by_contra hne
  have h1 : 0 < ∫⁻ x in s, g x ∂μ := by
    rw [setLIntegral_pos_iff hg]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono fun x hx => ?_)
    exact ⟨(h x hx).ne', hx⟩
  exact h1.ne' h0

/-- The distribution function as a map to [0, 1]. -/
noncomputable def cdfI (ν : Measure ℝ) (x : ℝ) : I := ⟨cdf ν x, cdf_nonneg ν x, cdf_le_one ν x⟩

lemma measurable_cdfI (ν : Measure ℝ) : Measurable (cdfI ν) :=
  (monotone_cdf ν).measurable.subtype_mk

lemma continuous_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, (cdf ν).rightLim_eq]
  have h : ν {x} = 0 := measure_singleton x
  nth_rw 1 [← measure_cdf ν] at h
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h
  exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (by linarith)

/-- A probability without atoms is made uniform by its distribution function. -/
lemma map_cdfI (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ν.map (cdfI ν) = volume := by
  have hm := measurable_cdfI ν
  have : IsProbabilityMeasure (ν.map (cdfI ν)) := prob_map hm
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, unitInterval.volume_Iic]
  have hc := continuous_cdf ν
  -- values strictly between 0 and 1 are attained
  have hv : ∀ s : ℝ, 0 < s → s < 1 → ∃ x, cdf ν x = s := by
    intro s h0 h1
    obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds h0)).exists
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds h1)).exists
    exact mem_range_of_exists_le_of_exists_ge hc ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hset : cdfI ν ⁻¹' Set.Iic t = {x | cdf ν x ≤ t} := rfl
  rw [hset]
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · rw [show {x | cdf ν x ≤ (t : ℝ)} = Set.univ from
      Set.eq_univ_of_forall fun x => by simpa [h1] using cdf_le_one ν x]
    simp [h1]
  · have up : ν {x | cdf ν x ≤ (t : ℝ)} ≤ ENNReal.ofReal t := by
      refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
      by_cases hs : a < 1
      · have hat : a ≠ ⊤ := (hs.trans ENNReal.one_lt_top).ne
        have h2 : (t : ℝ) < a.toReal := (ENNReal.ofReal_lt_iff_lt_toReal t.2.1 hat).1 ha
        have h3 : a.toReal < 1 := by
          have := (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 hs
          simpa using this
        obtain ⟨x, hx⟩ := hv _ (t.2.1.trans_lt h2) h3
        calc ν {y | cdf ν y ≤ (t : ℝ)} ≤ ν (Set.Iic x) := by
              refine measure_mono fun y hy => ?_
              by_contra hyx
              have := monotone_cdf ν (not_le.1 hyx).le
              have hy' : cdf ν y ≤ (t : ℝ) := hy
              rw [hx] at this; linarith
          _ = a := by rw [← ofReal_cdf, hx, ENNReal.ofReal_toReal hat]
      · exact prob_le_one.trans (not_lt.1 hs)
    refine le_antisymm up ?_
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simp [← h0]
    · obtain ⟨x, hx⟩ := hv t h0 h1
      calc ENNReal.ofReal t = ν (Set.Iic x) := by rw [← ofReal_cdf, hx]
        _ ≤ _ := measure_mono fun y hy => (monotone_cdf ν hy).trans hx.le

/-- A finite measure `m ≪ P` with `P` atomless: some map sends `m` to a multiple of the uniform
law. -/
lemma exists_uniform {P m : Measure Ω} [IsFiniteMeasure m] (hP : Atomless P) (hm : m ≪ P) :
    ∃ U : Ω → I, Measurable U ∧ m.map U = m Set.univ • volume := by
  obtain ⟨_, U, hU, hUP⟩ := hP
  by_cases h0 : m Set.univ = 0
  · refine ⟨U, hU, ?_⟩
    rw [Measure.measure_univ_eq_zero.1 h0]; simp
  · have hUr : Measurable fun ω => (U ω : ℝ) := measurable_subtype_coe.comp hU
    set d := m Set.univ with hd
    have hdt : d ≠ ⊤ := measure_ne_top _ _
    let ν : Measure ℝ := d⁻¹ • m.map fun ω => (U ω : ℝ)
    have hν : IsProbabilityMeasure ν := by
      constructor
      simp only [ν, smul_apply, smul_eq_mul]
      rw [Measure.map_apply hUr MeasurableSet.univ, Set.preimage_univ, ← hd,
        ENNReal.inv_mul_cancel h0 hdt]
    have hνa : NullSingletonClass ν := by
      constructor
      intro x
      simp only [ν, smul_apply, smul_eq_mul]
      rw [Measure.map_apply hUr (measurableSet_singleton x)]
      have : P ((fun ω => (U ω : ℝ)) ⁻¹' {x}) = 0 := by
        have h1 : (fun ω => (U ω : ℝ)) ⁻¹' {x} = U ⁻¹' ((fun u : I => (u : ℝ)) ⁻¹' {x}) := rfl
        rw [h1, ← Measure.map_apply hU (measurable_subtype_coe (measurableSet_singleton x)), hUP]
        refine Set.Subsingleton.measure_zero ?_ _
        intro a ha b hb
        exact Subtype.ext (ha.trans hb.symm)
      rw [hm this, mul_zero]
    refine ⟨fun ω => cdfI ν (U ω), (measurable_cdfI ν).comp hUr, ?_⟩
    have h2 : m.map (fun ω => (U ω : ℝ)) = d • ν := by
      simp only [ν, smul_smul, ENNReal.mul_inv_cancel h0 hdt, one_smul]
    have h3 := map_cdfI ν
    calc m.map (fun ω => cdfI ν (U ω)) = (m.map fun ω => (U ω : ℝ)).map (cdfI ν) :=
          (Measure.map_map (measurable_cdfI ν) hUr).symm
      _ = d • volume := by rw [h2, Measure.map_smul, h3]; exact (measurable_cdfI ν).aemeasurable

/-- One random variable that is uniform under two given atomless probabilities. -/
lemma common_uniform {P Q : Measure Ω} (hP : Atomless P) (hQ : Atomless Q) :
    ∃ V : Ω → I, Measurable V ∧ P.map V = volume ∧ Q.map V = volume := by
  have iP := hP.1
  have iQ := hQ.1
  let R := P + Q
  have hPR : P ≪ R := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hQR : Q ≪ R := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  let p := P.rnDeriv R
  let q := Q.rnDeriv R
  have mp : Measurable p := Measure.measurable_rnDeriv _ _
  have mq : Measurable q := Measure.measurable_rnDeriv _ _
  have eP : ∀ T, MeasurableSet T → P T = ∫⁻ x in T, p x ∂R := fun T hT => by
    rw [← withDensity_apply _ hT, Measure.withDensity_rnDeriv_eq _ _ hPR]
  have eQ : ∀ T, MeasurableSet T → Q T = ∫⁻ x in T, q x ∂R := fun T hT => by
    rw [← withDensity_apply _ hT, Measure.withDensity_rnDeriv_eq _ _ hQR]
  let A := {x | q x < p x}
  let B := {x | p x < q x}
  let C := {x | p x = q x}
  have mA : MeasurableSet A := measurableSet_lt mq mp
  have mB : MeasurableSet B := measurableSet_lt mp mq
  have mC : MeasurableSet C := measurableSet_eq_fun mp mq
  let m1 := (R.restrict A).withDensity fun x => p x - q x
  let m2 := (R.restrict B).withDensity fun x => q x - p x
  have e1 : ∀ T, MeasurableSet T → P (T ∩ A) = Q (T ∩ A) + m1 T := fun T hT => by
    rw [eP _ (hT.inter mA), eQ _ (hT.inter mA), withDensity_apply _ hT, Measure.restrict_restrict hT,
      ← lintegral_add_left mq]
    refine setLIntegral_congr_fun (hT.inter mA) fun x hx => ?_
    exact (add_tsub_cancel_of_le (le_of_lt hx.2)).symm
  have e2 : ∀ T, MeasurableSet T → Q (T ∩ B) = P (T ∩ B) + m2 T := fun T hT => by
    rw [eP _ (hT.inter mB), eQ _ (hT.inter mB), withDensity_apply _ hT, Measure.restrict_restrict hT,
      ← lintegral_add_left mp]
    refine setLIntegral_congr_fun (hT.inter mB) fun x hx => ?_
    exact (add_tsub_cancel_of_le (le_of_lt hx.2)).symm
  have e3 : ∀ T, MeasurableSet T → P (T ∩ C) = Q (T ∩ C) := fun T hT => by
    rw [eP _ (hT.inter mC), eQ _ (hT.inter mC)]
    exact setLIntegral_congr_fun (hT.inter mC) fun x hx => hx.2
  have split : ∀ (S : Measure Ω) (T : Set Ω), MeasurableSet T →
      S T = S (T ∩ A) + S (T ∩ B) + S (T ∩ C) := by
    intro S T hT
    have d1 : Disjoint (T ∩ A) (T ∩ B) := Set.disjoint_left.2 fun x h h' =>
      lt_asymm (show q x < p x from h.2) (show p x < q x from h'.2)
    have d2 : Disjoint (T ∩ A ∪ T ∩ B) (T ∩ C) := by
      refine Set.disjoint_left.2 fun x h h' => ?_
      rcases h with h | h
      · exact (ne_of_lt h.2) h'.2.symm
      · exact (ne_of_lt h.2) h'.2
    rw [← measure_union d1 (hT.inter mB), ← measure_union d2 (hT.inter mC)]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro h
      rcases lt_trichotomy (p x) (q x) with h' | h' | h'
      · exact .inl (.inr ⟨h, h'⟩)
      · exact .inr ⟨h, h'⟩
      · exact .inl (.inl ⟨h, h'⟩)
    · rintro ((h | h) | h) <;> exact h.1
  have l1 : m1 ≤ P := Measure.le_iff.2 fun T hT =>
    (le_add_left le_rfl).trans ((e1 T hT).ge.trans (measure_mono Set.inter_subset_left))
  have l2 : m2 ≤ Q := Measure.le_iff.2 fun T hT =>
    (le_add_left le_rfl).trans ((e2 T hT).ge.trans (measure_mono Set.inter_subset_left))
  have f1 : IsFiniteMeasure m1 := isFiniteMeasure_of_le P l1
  have f2 : IsFiniteMeasure m2 := isFiniteMeasure_of_le Q l2
  -- the two excess measures have the same mass
  have hmass : m1 Set.univ = m2 Set.univ := by
    have h1 := split P _ MeasurableSet.univ
    have h2 := split Q _ MeasurableSet.univ
    rw [measure_univ, e1 _ .univ, e3 _ .univ] at h1
    rw [measure_univ, e2 _ .univ] at h2
    have h3 := h1.symm.trans h2
    have hfin : Q (Set.univ ∩ A) + P (Set.univ ∩ B) + Q (Set.univ ∩ C) ≠ ⊤ := by
      simp [measure_ne_top]
    refine (ENNReal.add_right_inj hfin).1 ?_
    calc _ = Q (Set.univ ∩ A) + m1 Set.univ + P (Set.univ ∩ B) + Q (Set.univ ∩ C) := by ring
      _ = _ := h3
      _ = _ := by ring
  obtain ⟨U1, hU1, k1⟩ := exists_uniform hP (Measure.absolutelyContinuous_of_le l1)
  obtain ⟨U2, hU2, k2⟩ := exists_uniform hQ (Measure.absolutelyContinuous_of_le l2)
  obtain ⟨U, hU, k⟩ := hP.2
  classical
  let Z : Ω → I := A.piecewise U1 (B.piecewise U2 U)
  have hZ : Measurable Z := hU1.piecewise mA (hU2.piecewise mB hU)
  have zA : ∀ S : Set I, Z ⁻¹' S ∩ A = U1 ⁻¹' S ∩ A := fun S => by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_left_iff]
    intro hx; simp [Z, hx]
  have zB : ∀ S : Set I, Z ⁻¹' S ∩ B = U2 ⁻¹' S ∩ B := fun S => by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_left_iff]
    intro hx
    have : x ∉ A := fun h => lt_asymm (show q x < p x from h) (show p x < q x from hx)
    simp [Z, hx, this]
  have zC : ∀ S : Set I, Z ⁻¹' S ∩ C = U ⁻¹' S ∩ C := fun S => by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, and_congr_left_iff]
    intro hx
    have h1 : x ∉ A := fun h => ne_of_lt h (Eq.symm hx)
    have h2 : x ∉ B := fun h => ne_of_lt h hx
    simp [Z, h1, h2]
  -- the same law under both
  have same : P.map Z = Q.map Z := by
    ext S hS
    rw [Measure.map_apply hZ hS, Measure.map_apply hZ hS, split P _ (hZ hS), split Q _ (hZ hS),
      e3 _ (hZ hS), zA, zB, e1 _ (hU1 hS), e2 _ (hU2 hS)]
    have h1 : m1 (U1 ⁻¹' S) = m2 (U2 ⁻¹' S) := by
      rw [← Measure.map_apply hU1 hS, ← Measure.map_apply hU2 hS, k1, k2, hmass]
    rw [h1]; ring
  -- no atoms
  have noat : ∀ z, P (Z ⁻¹' {z}) = 0 := by
    intro z
    have hz : MeasurableSet ({z} : Set I) := measurableSet_singleton z
    rw [split P _ (hZ hz), zA, zB, zC]
    have a1 : m1 (U1 ⁻¹' {z}) = 0 := by
      rw [← Measure.map_apply hU1 hz, k1]; simp
    have a2 : m2 (U2 ⁻¹' {z}) = 0 := by
      rw [← Measure.map_apply hU2 hz, k2]; simp
    have a3 : P (U ⁻¹' {z}) = 0 := by
      rw [← Measure.map_apply hU hz, k]; simp
    have b1 : R (U1 ⁻¹' {z} ∩ A) = 0 := by
      rw [withDensity_apply _ (hU1 hz), Measure.restrict_restrict (hU1 hz)] at a1
      exact null_of_setLIntegral (mp.sub mq) ((hU1 hz).inter mA)
        (fun x hx => tsub_pos_of_lt hx.2) a1
    have b2 : R (U2 ⁻¹' {z} ∩ B) = 0 := by
      rw [withDensity_apply _ (hU2 hz), Measure.restrict_restrict (hU2 hz)] at a2
      exact null_of_setLIntegral (mq.sub mp) ((hU2 hz).inter mB)
        (fun x hx => tsub_pos_of_lt hx.2) a2
    rw [hPR b1, hPR b2, measure_mono_null Set.inter_subset_left a3]; simp
  have hZr : Measurable fun ω => (Z ω : ℝ) := measurable_subtype_coe.comp hZ
  let ν : Measure ℝ := P.map fun ω => (Z ω : ℝ)
  have iν : IsProbabilityMeasure ν := prob_map hZr
  have aν : NullSingletonClass ν := by
    constructor
    intro x
    rw [Measure.map_apply hZr (measurableSet_singleton x)]
    by_cases hx : ∃ z : I, (z : ℝ) = x
    · obtain ⟨z, rfl⟩ := hx
      refine measure_mono_null (fun ω hω => ?_) (noat z)
      exact Subtype.ext hω
    · convert measure_empty (μ := P)
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hx ⟨_, h⟩
  have hνQ : Q.map (fun ω => (Z ω : ℝ)) = ν := by
    have h1 : ∀ S : Measure Ω, S.map (fun ω => (Z ω : ℝ)) = (S.map Z).map Subtype.val :=
      fun S => (Measure.map_map measurable_subtype_coe hZ).symm
    simp only [ν]
    rw [h1, h1, same]
  refine ⟨fun ω => cdfI ν (Z ω), (measurable_cdfI ν).comp hZr, ?_, ?_⟩
  · exact (Measure.map_map (measurable_cdfI ν) hZr).symm.trans (map_cdfI ν)
  · refine (Measure.map_map (measurable_cdfI ν) hZr).symm.trans ?_
    rw [hνQ]; exact map_cdfI ν

/-- For any two atomless probabilities on any measurable space, and any bounded random variable `X`,
some bounded random variable has, under both, the law of `X` under the first. -/
theorem common_loss (P Q : Scenario Ω) (X : Loss Ω) :
    ∃ W : Loss Ω, P.1.map W.1 = P.1.map X.1 ∧ Q.1.map W.1 = P.1.map X.1 := by
  obtain ⟨V, hV, h1, h2⟩ := common_uniform P.2 Q.2
  have iP := P.2.1
  have : IsProbabilityMeasure (P.1.map X.1) := prob_map X.2.1
  obtain ⟨f, hf, hfX⟩ := (P.1.map X.1).exists_measurable_map_eq
  obtain ⟨b, hb⟩ := X.2.2
  -- cut to the range of X
  let c : ℝ → ℝ := fun y => max (-b) (min b y)
  have hc : Measurable c := measurable_const.max (measurable_const.min measurable_id)
  have hcX : ∀ ω, c (X.1 ω) = X.1 ω := fun ω => by
    have := abs_le.1 (hb ω)
    simp [c, this.1, this.2]
  have hcm : (P.1.map X.1).map c = P.1.map X.1 := by
    rw [Measure.map_map hc X.2.1]
    congr 1
    funext ω; exact hcX ω
  have hW : Measurable fun ω => c (f (V ω)) := hc.comp (hf.comp hV)
  refine ⟨⟨fun ω => c (f (V ω)), hW, |b|, fun ω => ?_⟩, ?_, ?_⟩
  · have h3 : -|b| ≤ -b := by linarith [le_abs_self b]
    have h4 : -b ≤ |b| := neg_le_abs b
    refine abs_le.2 ⟨h3.trans (le_max_left _ _), max_le h4 ((min_le_left _ _).trans (le_abs_self b))⟩
  · calc P.1.map (fun ω => c (f (V ω))) = ((P.1.map V).map f).map c := by
          rw [Measure.map_map hf hV, Measure.map_map hc (hf.comp hV)]; rfl
      _ = _ := by rw [h1, hfX, hcm]
  · calc Q.1.map (fun ω => c (f (V ω))) = ((Q.1.map V).map f).map c := by
          rw [Measure.map_map hf hV, Measure.map_map hc (hf.comp hV)]; rfl
      _ = _ := by rw [h2, hfX, hcm]

/-- Answer to Remark 1: on every measurable space, (B2) and (B3) together are equivalent to (B1). -/
theorem strong_iff_loss_and_scenario (Ψ : Loss Ω → Scenario Ω → ℝ) :
    LossLI Ψ ∧ ScenarioLI Ψ ↔ StrongLI Ψ := by
  constructor
  · rintro ⟨h2, h3⟩ X Y P Q hXY
    obtain ⟨W, hP, hQ⟩ := common_loss P Q X
    calc Ψ X P = Ψ W P := h2 _ _ _ hP.symm
      _ = Ψ W Q := h3 _ _ _ (hP.trans hQ.symm)
      _ = Ψ Y Q := h2 _ _ _ (hQ.trans hXY)
  · intro h
    exact ⟨fun X Y P hXY => h X Y P P hXY, fun X P Q hPQ => h X X P Q hPQ⟩

end LawInvariance

#print axioms LawInvariance.common_loss
#print axioms LawInvariance.strong_iff_loss_and_scenario
