import G3
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace LW
lemma lim_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun y => μ.real (Ioi y)) (𝓝[>] x) (𝓝 (μ.real (Ioi x))) := by
  have e : ∀ y, μ.real (Ioi y) = 1 - cdf μ y := fun y => by
    rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  simp only [e]
  exact (((cdf μ).right_continuous x).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).const_sub 1

lemma lim_Ici (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Tendsto (fun y => μ.real (Ici y)) (𝓝[<] x) (𝓝 (μ.real (Ici x))) := by
  haveI : IsProbabilityMeasure (μ.map (MeasurableEquiv.neg ℝ)) :=
    ⟨by rw [MeasurableEquiv.map_apply]; simp⟩
  have h := lim_Ioi (μ.map (MeasurableEquiv.neg ℝ)) (-x)
  have e : ∀ y, (μ.map (MeasurableEquiv.neg ℝ)).real (Ioi y) = 1 - μ.real (Ici (-y)) := fun y => by
    rw [measureReal_def, MeasurableEquiv.map_apply, ← measureReal_def, ← compl_Iio,
      probReal_compl_eq_one_sub measurableSet_Iio, sub_sub_cancel]
    congr 1; ext z; simp [lt_neg]
  simp only [e, neg_neg] at h
  have t : Tendsto (fun y : ℝ => -y) (𝓝[<] x) (𝓝[>] (-x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy => show -x < -y from neg_lt_neg hy⟩
  have := (h.comp t).const_sub 1
  simpa [Function.comp_def] using this


/-- the points with little mass at or above them have little mass -/
lemma small_top (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ} (c0 : 0 ≤ c) : μ.real {b | μ.real (Ici b) ≤ c} ≤ c := by
  set B := {b | μ.real (Ici b) ≤ c}
  have up : ∀ b ∈ B, ∀ b' ≥ b, b' ∈ B := fun b hb b' h => (measureReal_mono (Ici_subset_Ici.2 h)).trans hb
  by_cases hne : B.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simpa using c0
  by_cases hbd : BddBelow B
  · set i := sInf B
    by_cases hi : i ∈ B
    · refine (measureReal_mono fun b hb => ?_).trans hi
      exact csInf_le hbd hb
    · have s : B ⊆ Ioi i := fun b hb => lt_of_le_of_ne (csInf_le hbd hb) fun e => hi (by rw [show i = b from e]; exact hb)
      refine (measureReal_mono s).trans (le_of_tendsto (lim_Ioi μ i) ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨b, hb, hby⟩ := exists_lt_of_csInf_lt hne hy
      exact (measureReal_mono Ioi_subset_Ici_self).trans (up b hb y hby.le)
  · have all : ∀ b, b ∈ B := fun b => by
      obtain ⟨y, hy, h⟩ := not_bddBelow_iff.1 hbd b
      exact up y hy b h.le
    have t : Tendsto (fun y => cdf μ y) atBot (𝓝 0) := tendsto_cdf_atBot μ
    have e : ∀ y, 1 - cdf μ y ≤ c := fun y => by
      have : μ.real (Ioi y) = 1 - cdf μ y := by rw [cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
      rw [← this]; exact (measureReal_mono Ioi_subset_Ici_self).trans (all y)
    have := le_of_tendsto (t.const_sub 1) (.of_forall e)
    exact (measureReal_le_one).trans (by linarith)

variable {E : Prim} (G : Game E)
namespace Game
/-- **used bids at a given height** -/
theorem quantile (θ : State) {a s p : ℝ} (a0 : 0 ≤ a) (s0 : 0 < s) (hp : a < G.Q θ p) (hsa : s ≤ a) :
    ∃ x ∈ Icc E.lo E.hi, p < G.β x ∧ G.Q θ (G.β x) ≤ a ∧ a - s < G.Q θ (G.β x) + G.P θ (G.β x) := by
  have m0 := G.m_pos θ
  set S := {b | a < G.Q θ b}
  have bd : BddAbove S := ⟨E.vh, fun b hb => by
    by_contra hc; push Not at hc
    have : G.Q θ b = 0 := by
      unfold Q
      have : (G.ν θ).real (Ioi b) = 0 := by
        rw [measureReal_def, show G.ν θ (Ioi b) = 0 from ?_]; · rfl
        rw [← nonpos_iff_eq_zero]
        refine (measure_mono_null (t := {b | ¬ (0 ≤ b ∧ b ≤ E.vh)}) (fun y hy h => ?_) (G.bid_ae θ)).le
        exact absurd (hc.trans hy) (not_lt.2 h.2)
      rw [this, mul_zero]
    have hb' : a < G.Q θ b := hb
    linarith⟩
  set q := sSup S
  have q1 : G.Q θ q ≤ a := by
    refine le_of_tendsto ((lim_Ioi (G.ν θ) q).const_mul (G.m θ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    by_contra hc; push Not at hc
    exact absurd (le_csSup bd (show y ∈ S from hc)) (not_le.2 hy)
  have q2 : a ≤ G.m θ * (G.ν θ).real (Ici q) := by
    refine ge_of_tendsto ((lim_Ici (G.ν θ) q).const_mul (G.m θ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨b, hb, h⟩ := exists_lt_of_lt_csSup ⟨p, hp⟩ (show y < q from hy)
    have hb' : a < G.Q θ b := hb
    refine hb'.le.trans ((G.Q_anti θ h.le).trans ?_)
    exact mul_le_mul_of_nonneg_left (measureReal_mono Ioi_subset_Ici_self) m0.le
  have pq : p < q := by
    by_contra hc; push Not at hc
    linarith [G.Q_anti θ hc]
  by_contra hcon
  push Not at hcon
  have sub : ∀ᵐ b ∂(G.ν θ), b ∈ Ici q → b ∈ {b | (G.ν θ).real (Ici b) ≤ (a - s) / G.m θ} := by
    show ∀ᵐ b ∂((E.sig θ).map G.β), _
    have ms : MeasurableSet {b | (G.ν θ).real (Ici b) ≤ (a - s) / G.m θ} := by
      have : Measurable fun b => (G.ν θ).real (Ici b) :=
        Antitone.measurable fun a b h => measureReal_mono (Ici_subset_Ici.2 h)
      exact measurableSet_le this measurable_const
    have e : {b | b ∈ Ici q → b ∈ {b | (G.ν θ).real (Ici b) ≤ (a - s) / G.m θ}}
        = (Ici q)ᶜ ∪ {b | (G.ν θ).real (Ici b) ≤ (a - s) / G.m θ} := by ext; simp [imp_iff_not_or]
    rw [ae_map_iff G.eq.meas.aemeasurable (by rw [e]; exact measurableSet_Ici.compl.union ms)]
    refine (sig_mem E θ).mono fun x hx hb => ?_
    have := hcon x hx (pq.trans_le hb) ((G.Q_anti θ hb).trans q1)
    rw [← G.Qm_eq] at this
    show (G.ν θ).real (Ici (G.β x)) ≤ _
    rw [le_div_iff₀ m0]; linarith
  have h1 : (G.ν θ).real (Ici q) ≤ (a - s) / G.m θ := by
    refine le_trans ?_ (small_top (G.ν θ) (div_nonneg (by linarith) m0.le))
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  rw [le_div_iff₀ m0] at h1
  linarith
end Game
end LW
