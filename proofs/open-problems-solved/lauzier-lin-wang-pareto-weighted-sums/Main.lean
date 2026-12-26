import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic

/-!
Lauzier, Lin and Wang, "Risk sharing, measuring variability, and distortion riskmetrics"
(Mathematical Finance; arXiv 2302.04034v2), question after Proposition 3: when all distortion
functions satisfy `h_i(1) = 0`, is every Pareto optimal allocation optimal for some weighted sum
with weights `λ ≥ 0`, not all zero? Answer: no. The two theorems stand at the end of the file.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RiskSharing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Part A. The set argument -/

/-- Indicator with real values. -/
noncomputable def ind (A : Set Ω) (ω : Ω) : ℝ := by
  classical exact if ω ∈ A then 1 else 0

lemma ind_mem {A : Set Ω} {ω : Ω} (h : ω ∈ A) : ind A ω = 1 := by simp [ind, h]
lemma ind_not {A : Set Ω} {ω : Ω} (h : ω ∉ A) : ind A ω = 0 := by simp [ind, h]
lemma ind_nonneg (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω := by
  by_cases h : ω ∈ A
  · rw [ind_mem h]; exact zero_le_one
  · rw [ind_not h]
lemma ind_le_one (A : Set Ω) (ω : Ω) : ind A ω ≤ 1 := by
  by_cases h : ω ∈ A
  · rw [ind_mem h]
  · rw [ind_not h]; exact zero_le_one

/-- A set that is larger in probability has a point outside the smaller one, with any property
that holds almost surely. -/
lemma exists_pt [IsProbabilityMeasure μ] {A B : Set Ω} {P : Ω → Prop}
    (h : μ.real B < μ.real A) (hP : ∀ᵐ ω ∂μ, P ω) : ∃ ω ∈ A, ω ∉ B ∧ P ω := by
  by_contra hcon
  push Not at hcon
  have : A ≤ᵐ[μ] B := by
    filter_upwards [hP] with ω hω hA
    by_contra hB
    exact hcon ω hA hB hω
  exact absurd (ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae this)) (not_le.mpr h)

lemma set_argument [IsProbabilityMeasure μ] {O F D G F3 D3 : Set Ω}
    (hOF : O ⊆ F) (hDG : ∀ ω ∈ D, ω ∉ G) (hF3 : F3 ⊆ D3)
    (mG : MeasurableSet G) (mD : MeasurableSet D)
    {α γ b e k g η κ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hb : 0 ≤ b) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hg : 0 ≤ g) (hη : 0 ≤ η) (c1 : γ ≤ 2 * α) (c2 : b ≤ 4 * e) (c3 : g ≤ 2 * k)
    (c4 : 10000 * η ≤ α + 2 * e + 2 * k)
    (uO : μ.real O ≤ 1 / 20) (uF : μ.real F ≤ 1 / 10) (uD : μ.real D ≤ 3 / 10)
    (uG : μ.real G ≤ 1 / 20) (uF3 : μ.real F3 ≤ 1 / 10) (uD3 : μ.real D3 ≤ 3 / 10)
    (eF : 0 < α → μ.real F = 1 / 10) (eD : 0 < b → μ.real D = 3 / 10)
    (eG : 0 < e → μ.real G = 1 / 20) (eF3 : 0 < g → μ.real F3 = 1 / 10)
    (eD3 : 0 < k → μ.real D3 = 3 / 10)
    (H : ∀ᵐ ω ∂μ, -η ≤ κ + α * ind F ω + γ * ind O ω + b * ind D ω - e * ind G ω
        - k * ind D3 ω - g * ind F3 ω ∧
      κ + α * ind F ω + γ * ind O ω + b * ind D ω - e * ind G ω
        - k * ind D3 ω - g * ind F3 ω ≤ 0) :
    α = 0 ∧ e = 0 ∧ k = 0 := by
  -- a point outside all sets
  obtain ⟨hκ1, hκ2⟩ : -η ≤ κ ∧ κ ≤ 0 := by
    have h1 := measureReal_union_le (μ := μ) F D
    have h2 := measureReal_union_le (μ := μ) (F ∪ D) G
    have h3 := measureReal_union_le (μ := μ) (F ∪ D ∪ G) D3
    obtain ⟨ω, -, hn, hω⟩ := exists_pt (μ := μ) (A := univ) (B := F ∪ D ∪ G ∪ D3)
      (by rw [probReal_univ]; linarith) H
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hn
    rw [ind_not n1, ind_not n2, ind_not n3, ind_not n4, ind_not (fun h => n1 (hOF h)),
      ind_not (fun h => n4 (hF3 h))] at hω
    constructor <;> linarith [hω.1, hω.2]
  have W : ∀ᵐ ω ∂μ, -η ≤ α * ind F ω + γ * ind O ω + b * ind D ω - e * ind G ω
        - k * ind D3 ω - g * ind F3 ω ∧
      α * ind F ω + γ * ind O ω + b * ind D ω - e * ind G ω
        - k * ind D3 ω - g * ind F3 ω ≤ η := by
    filter_upwards [H] with ω hω
    constructor <;> linarith [hω.1, hω.2]
  -- the sizes of the coefficients are comparable
  have s1 : k ≤ b + η := by
    rcases hk.eq_or_lt with h0 | h0
    · linarith
    obtain ⟨ω, i1, n1, h1, h2⟩ := exists_pt (μ := μ) (A := D3) (B := F)
      (by rw [eD3 h0]; linarith) W
    rw [ind_mem i1, ind_not n1, ind_not (fun h => n1 (hOF h))] at h1
    have t1 := mul_nonneg he (ind_nonneg G ω)
    have t2 := mul_nonneg hg (ind_nonneg F3 ω)
    have t3 := mul_le_mul_of_nonneg_left (ind_le_one D ω) hb
    linarith
  have s2 : e ≤ 3 * α + η := by
    rcases he.eq_or_lt with h0 | h0
    · linarith
    obtain ⟨ω, i1, -, h1, h2⟩ := exists_pt (μ := μ) (A := G) (B := ∅)
      (by rw [eG h0]; simp) W
    rw [ind_mem i1, ind_not (fun h => hDG ω h i1)] at h1
    have t1 := mul_nonneg hk (ind_nonneg D3 ω)
    have t2 := mul_nonneg hg (ind_nonneg F3 ω)
    have t3 := mul_le_mul_of_nonneg_left (ind_le_one F ω) hα
    have t4 := mul_le_mul_of_nonneg_left (ind_le_one O ω) hγ
    linarith
  have s3 : α ≤ 3 * k + η := by
    rcases hα.eq_or_lt with h0 | h0
    · linarith
    obtain ⟨ω, i1, n1, h1, h2⟩ := exists_pt (μ := μ) (A := F) (B := G)
      (by rw [eF h0]; linarith) W
    rw [ind_mem i1, ind_not n1] at h2
    have t1 := mul_nonneg hγ (ind_nonneg O ω)
    have t2 := mul_nonneg hb (ind_nonneg D ω)
    have t3 := mul_le_mul_of_nonneg_left (ind_le_one D3 ω) hk
    have t4 := mul_le_mul_of_nonneg_left (ind_le_one F3 ω) hg
    linarith
  rcases hα.eq_or_lt with h0 | h0
  · have : η = 0 := by linarith
    subst this
    have : e = 0 := by linarith
    refine ⟨h0.symm, this, ?_⟩
    linarith
  exfalso
  have hηα : 300 * η ≤ α := by linarith
  have he' : 10 * η < e := by linarith
  have hb' : 10 * η < b := by linarith
  have hk' : 10 * η < k := by linarith
  have mF := eF h0
  have mD' := eD (by linarith)
  have mG' := eG (by linarith)
  have mD3 := eD3 (by linarith)
  -- `G ⊆ F` almost surely
  have a1 : ∀ᵐ ω ∂μ, ω ∈ G → ω ∈ F := by
    filter_upwards [W] with ω hω hG
    by_contra hF
    have h1 := hω.1
    rw [ind_mem hG, ind_not hF, ind_not (fun h => hF (hOF h)),
      ind_not (fun h => hDG ω h hG)] at h1
    have t1 := mul_nonneg hk (ind_nonneg D3 ω)
    have t2 := mul_nonneg hg (ind_nonneg F3 ω)
    linarith
  -- `D = D3` almost surely
  have a2 : D ≤ᵐ[μ] D3 := by
    filter_upwards [W] with ω hω hD
    by_contra hD3
    have h1 := hω.2
    rw [ind_mem hD, ind_not hD3, ind_not (fun h => hD3 (hF3 h)), ind_not (hDG ω hD)] at h1
    have t1 := mul_nonneg hα (ind_nonneg F ω)
    have t2 := mul_nonneg hγ (ind_nonneg O ω)
    linarith
  have a3 : D =ᵐ[μ] D3 := by
    refine ae_eq_of_ae_subset_of_measure_ge a2 ?_ mD.nullMeasurableSet (measure_ne_top _ _)
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    exact (mD3.trans mD'.symm).le
  have a4 : ∀ᵐ ω ∂μ, ω ∈ D3 → ω ∈ D := by
    filter_upwards [a3] with ω h using h.2
  -- `b` and `k` agree up to `η`
  have s4 : k ≤ b + η ∧ b ≤ k + η := by
    refine ⟨s1, ?_⟩
    have hu := measureReal_union_le (μ := μ) F F3
    obtain ⟨ω, i1, n1, ⟨h1, h2⟩, i2⟩ := exists_pt (μ := μ) (A := D) (B := F ∪ F3)
      (by rw [mD']; linarith) (W.and a2)
    simp only [mem_union, not_or] at n1
    rw [ind_mem i1, ind_mem (i2 i1), ind_not n1.1, ind_not n1.2,
      ind_not (fun h => n1.1 (hOF h)), ind_not (hDG ω i1)] at h2
    linarith
  -- so `g` is small
  have s5 : g ≤ 2 * η := by
    rcases hg.eq_or_lt with h0' | h0'
    · linarith
    have hin : μ.real (F3 ∩ G) = 0 := by
      have : ∀ᵐ ω ∂μ, ω ∉ F3 ∩ G := by
        filter_upwards [a4] with ω h4 h
        exact hDG ω (h4 (hF3 h.1)) h.2
      have h0 : μ (F3 ∩ G) = 0 := measure_eq_zero_iff_ae_notMem.mpr this
      simp [Measure.real, h0]
    have hun := measureReal_union_add_inter (μ := μ) (s := F3) mG
    rw [hin, eF3 h0', mG'] at hun
    obtain ⟨ω, i1, n1, ⟨⟨h1, h2⟩, i2⟩, i4⟩ := exists_pt (μ := μ) (A := F3 ∪ G) (B := F)
      (by rw [mF]; linarith) ((W.and a1).and a4)
    have i3 : ω ∈ F3 := by
      rcases i1 with h | h
      · exact h
      · exact absurd (i2 h) n1
    have i5 := i4 (hF3 i3)
    rw [ind_mem i3, ind_mem (hF3 i3), ind_mem i5, ind_not n1,
      ind_not (fun h => n1 (hOF h)), ind_not (hDG ω i5)] at h1
    linarith
  -- a point of `F` outside `G` gives the contradiction
  obtain ⟨ω, i1, n1, ⟨h1, h2⟩, i4⟩ := exists_pt (μ := μ) (A := F) (B := G)
    (by rw [mF]; linarith) (W.and a4)
  rw [ind_mem i1, ind_not n1] at h2
  have t1 := mul_nonneg hγ (ind_nonneg O ω)
  by_cases hd : ω ∈ D3
  · rw [ind_mem hd, ind_mem (i4 hd)] at h2
    have t2 := mul_le_mul_of_nonneg_left (ind_le_one F3 ω) hg
    linarith [s4.1]
  · rw [ind_not hd, ind_not (fun h => hd (hF3 h))] at h2
    have t2 := mul_nonneg hb (ind_nonneg D ω)
    linarith

/-! ### Part B. The shape of a bounded random variable with few levels -/

/-- Survival function. -/
noncomputable def tail (μ : Measure Ω) (Y : Ω → ℝ) (x : ℝ) : ℝ := μ.real {ω | x < Y ω}

section Levels

variable [IsProbabilityMeasure μ] {Y : Ω → ℝ} {C : ℝ}

lemma tail_antitone (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) : Antitone (tail μ Y) :=
  fun _ _ hxy => measureReal_mono (fun _ h => lt_of_le_of_lt hxy h)

lemma tail_nonneg (x : ℝ) : 0 ≤ tail μ Y x := measureReal_nonneg
lemma tail_le_one (x : ℝ) : tail μ Y x ≤ 1 := measureReal_le_one

lemma tail_low (hY : ∀ ω, |Y ω| ≤ C) {x : ℝ} (hx : x < -C) : tail μ Y x = 1 := by
  have : {ω | x < Y ω} = univ := by
    ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
    linarith [(abs_le.mp (hY ω)).1]
  rw [tail, this, probReal_univ]

lemma tail_high (hY : ∀ ω, |Y ω| ≤ C) {x : ℝ} (hx : C ≤ x) : tail μ Y x = 0 := by
  have : {ω | x < Y ω} = ∅ := by
    ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
    linarith [(abs_le.mp (hY ω)).2]
  rw [tail, this, measureReal_empty]

/-- Length of a set of heights. -/
noncomputable def len (s : Set ℝ) : ℝ := volume.real s

lemma mem_Icc_of_tail (hY : ∀ ω, |Y ω| ≤ C) {x : ℝ} (h0 : 0 < tail μ Y x) (h1 : tail μ Y x < 1) :
    x ∈ Icc (-C) C := by
  constructor
  · by_contra h
    rw [tail_low hY (not_le.mp h)] at h1
    exact lt_irrefl _ h1
  · by_contra h
    rw [tail_high hY (not_le.mp h).le] at h0
    exact lt_irrefl _ h0

lemma sandwich_len {s : Set ℝ} {l r : ℝ} (hlr : l ≤ r) (h1 : Ioo l r ⊆ s) (h2 : s ⊆ Icc l r) :
    len s = r - l := by
  have e1 : volume.real (Ioo l r) = r - l := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  have e2 : volume.real (Icc l r) = r - l := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  have f2 : volume (Icc l r) ≠ ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have f1 : volume s ≠ ∞ := ne_top_of_le_ne_top f2 (measure_mono h2)
  apply le_antisymm
  · rw [← e2]; exact measureReal_mono h2 f2
  · rw [← e1]; exact measureReal_mono h1 f1

/-- Between two heights with the same tail there is no mass. -/
lemma no_mass (mY : Measurable Y) {l r t : ℝ} (h : ∀ x ∈ Ioo l r, tail μ Y x = t) :
    ∀ᵐ ω ∂μ, Y ω ≤ l ∨ r ≤ Y ω := by
  have key : ∀ q q' : ℚ, ∀ᵐ ω ∂μ, (q : ℝ) ∈ Ioo l r → (q' : ℝ) ∈ Ioo l r →
      (q : ℝ) < Y ω → (q' : ℝ) < Y ω := by
    intro q q'
    by_cases hq : (q : ℝ) ∈ Ioo l r
    · by_cases hq' : (q' : ℝ) ∈ Ioo l r
      · rcases le_total (q' : ℝ) q with hle | hle
        · exact Filter.Eventually.of_forall fun ω _ _ h3 => lt_of_le_of_lt hle h3
        · have hs : {ω | (q' : ℝ) < Y ω} ⊆ {ω | (q : ℝ) < Y ω} := fun ω h3 => lt_of_le_of_lt hle h3
          have := ae_eq_of_ae_subset_of_measure_ge (μ := μ) (Filter.Eventually.of_forall hs) (by
            rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
            exact ((h _ hq).trans (h _ hq').symm).le)
            (measurableSet_lt measurable_const mY).nullMeasurableSet (measure_ne_top _ _)
          filter_upwards [this] with ω h3 _ _ h4 using h3.2 h4
      · exact Filter.Eventually.of_forall fun ω _ h2 => absurd h2 hq'
    · exact Filter.Eventually.of_forall fun ω h1 => absurd h1 hq
  have key' := ae_all_iff.mpr fun q => ae_all_iff.mpr (key q)
  filter_upwards [key'] with ω hω
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hcon.1
  obtain ⟨q', hq1', hq2'⟩ := exists_rat_btwn hcon.2
  have := hω q q' ⟨hq1, hq2.trans hcon.2⟩ ⟨hcon.1.trans hq1', hq2'⟩ hq2
  linarith

/-- A level of positive length is an interval of heights. -/
lemma level_interval (hY : ∀ ω, |Y ω| ≤ C) {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (hL : 0 < len {x | tail μ Y x = t}) :
    ∃ l r, r - l = len {x | tail μ Y x = t} ∧ ∀ x ∈ Ioo l r, tail μ Y x = t := by
  set I := {x | tail μ Y x = t} with hI
  have hne : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, len, measureReal_empty] at hL
    exact lt_irrefl _ hL
  have hsub : I ⊆ Icc (-C) C := fun x hx => by
    have hx' : tail μ Y x = t := hx
    exact mem_Icc_of_tail hY (by rw [hx']; exact h0) (by rw [hx']; exact h1)
  have hbb : BddBelow I := ⟨-C, fun x hx => (hsub hx).1⟩
  have hba : BddAbove I := ⟨C, fun x hx => (hsub hx).2⟩
  have hin : Ioo (sInf I) (sSup I) ⊆ I := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hne hx.2
    have ha' : tail μ Y a = t := ha
    have hb' : tail μ Y b = t := hb
    have e1 := tail_antitone μ Y hax.le
    have e2 := tail_antitone μ Y hxb.le
    exact le_antisymm (e1.trans ha'.le) (hb'.symm.le.trans e2)
  refine ⟨sInf I, sSup I, ?_, fun x hx => hin hx⟩
  obtain ⟨a, ha⟩ := hne
  exact (sandwich_len ((csInf_le hbb ha).trans (le_csSup hba ha)) hin
    (fun x hx => ⟨csInf_le hbb hx, le_csSup hba hx⟩)).symm

/-- The heights at which the tail is neither 0 nor 1 form an interval that holds `Y`. -/
lemma range_interval (mY : Measurable Y) (hY : ∀ ω, |Y ω| ≤ C) :
    ∃ c c', c ≤ c' ∧ c' - c = len {x | 0 < tail μ Y x ∧ tail μ Y x < 1} ∧
      (∀ x, 0 < tail μ Y x → x ≤ c') ∧ (∀ x, tail μ Y x < 1 → c ≤ x) ∧
      ∀ᵐ ω ∂μ, c ≤ Y ω ∧ Y ω ≤ c' := by
  let A := {x | tail μ Y x = 1}
  let Z := {x | tail μ Y x = 0}
  have hA : A.Nonempty := ⟨-C - 1, tail_low hY (by linarith)⟩
  have hZ : Z.Nonempty := ⟨C, tail_high hY le_rfl⟩
  have hAu : ∀ x, tail μ Y x < 1 → ∀ a ∈ A, a ≤ x := by
    intro x hx a ha
    by_contra h
    have h2 := tail_antitone μ Y (not_le.mp h).le
    have h3 : tail μ Y a = 1 := ha
    linarith
  have hZl : ∀ x, 0 < tail μ Y x → ∀ a ∈ Z, x ≤ a := by
    intro x hx a ha
    by_contra h
    have h2 := tail_antitone μ Y (not_le.mp h).le
    have h3 : tail μ Y a = 0 := ha
    linarith
  have hAb : BddAbove A := ⟨C, hAu C (by rw [tail_high hY le_rfl]; exact zero_lt_one)⟩
  have hZb : BddBelow Z := ⟨-C - 1, hZl _ (by rw [tail_low hY (by linarith)]; exact zero_lt_one)⟩
  have hcc : sSup A ≤ sInf Z := by
    apply csSup_le hA
    intro a ha
    apply le_csInf hZ
    intro z hz
    have ha' : tail μ Y a = 1 := ha
    exact hZl a (by rw [ha']; exact zero_lt_one) z hz
  have up : ∀ x, 0 < tail μ Y x → x ≤ sInf Z := fun x hx => le_csInf hZ (hZl x hx)
  have lo : ∀ x, tail μ Y x < 1 → sSup A ≤ x := fun x hx => csSup_le hA (hAu x hx)
  refine ⟨sSup A, sInf Z, hcc, ?_, up, lo, ?_⟩
  · symm
    apply sandwich_len hcc
    · intro x hx
      constructor
      · refine lt_of_le_of_ne (tail_nonneg x) fun h => ?_
        exact absurd (csInf_le hZb (show x ∈ Z from h.symm)) (not_le.mpr hx.2)
      · refine lt_of_le_of_ne (tail_le_one x) fun h => ?_
        exact absurd (le_csSup hAb (show x ∈ A from h)) (not_le.mpr hx.1)
    · intro x hx
      exact ⟨lo x hx.2, up x hx.1⟩
  · have k1 : ∀ q : ℚ, ∀ᵐ ω ∂μ, (q : ℝ) < sSup A → (q : ℝ) ≤ Y ω := by
      intro q
      by_cases hq : (q : ℝ) < sSup A
      · obtain ⟨a, ha, hqa⟩ := exists_lt_of_lt_csSup hA hq
        have ha' : tail μ Y a = 1 := ha
        have h1 : tail μ Y q = 1 :=
          le_antisymm (tail_le_one _) (ha'.symm.le.trans (tail_antitone μ Y hqa.le))
        have h2 : ∀ᵐ ω ∂μ, (q : ℝ) < Y ω := by
          have h3 : μ {ω | (q : ℝ) < Y ω} = 1 := by
            have h4 : (μ {ω | (q : ℝ) < Y ω}).toReal = 1 := h1
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | (q : ℝ) < Y ω}), h4,
              ENNReal.ofReal_one]
          exact (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const mY)).mpr h3
        filter_upwards [h2] with ω h3 _ using h3.le
      · exact Filter.Eventually.of_forall fun ω h => absurd h hq
    have k2 : ∀ q : ℚ, ∀ᵐ ω ∂μ, sInf Z < (q : ℝ) → Y ω ≤ q := by
      intro q
      by_cases hq : sInf Z < (q : ℝ)
      · obtain ⟨a, ha, haq⟩ := exists_lt_of_csInf_lt hZ hq
        have ha' : tail μ Y a = 0 := ha
        have h1 : tail μ Y q = 0 :=
          le_antisymm ((tail_antitone μ Y haq.le).trans ha'.le) (tail_nonneg _)
        have h2 : μ {ω | (q : ℝ) < Y ω} = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).mp h1 with h | h
          · exact h
          · exact absurd h (measure_ne_top _ _)
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h2] with ω h3 _ using not_lt.mp h3
      · exact Filter.Eventually.of_forall fun ω h => absurd h hq
    filter_upwards [ae_all_iff.mpr k1, ae_all_iff.mpr k2] with ω h1 h2
    constructor
    · by_contra h
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (not_le.mp h)
      linarith [h1 q q2]
    · by_contra h
      obtain ⟨q, q1, q2⟩ := exists_rat_btwn (not_le.mp h)
      linarith [h2 q q1]

/-- Heights between the two chosen levels, below and above them. -/
def bad (μ : Measure Ω) (Y : Ω → ℝ) (t1 t2 : ℝ) : Set ℝ :=
  {x | (0 < tail μ Y x ∧ tail μ Y x < 1) ∧ tail μ Y x ≠ t1 ∧ tail μ Y x ≠ t2}

lemma measurable_tail (Y : Ω → ℝ) : Measurable (tail μ Y) := (tail_antitone μ Y).measurable

lemma len_split (hY : ∀ ω, |Y ω| ≤ C) {t1 t2 : ℝ} (h0 : 0 < t1) (h12 : t1 < t2) (h1 : t2 < 1) :
    len {x | 0 < tail μ Y x ∧ tail μ Y x < 1} =
      len {x | tail μ Y x = t1} + len {x | tail μ Y x = t2} + len (bad μ Y t1 t2) := by
  have mt := measurable_tail (μ := μ) Y
  have m1 : MeasurableSet {x | tail μ Y x = t1} := mt (measurableSet_singleton t1)
  have m2 : MeasurableSet {x | tail μ Y x = t2} := mt (measurableSet_singleton t2)
  have m3 : MeasurableSet (bad μ Y t1 t2) := by
    have : bad μ Y t1 t2 = ({x | 0 < tail μ Y x} ∩ {x | tail μ Y x < 1}) ∩
        ({x | tail μ Y x = t1}ᶜ ∩ {x | tail μ Y x = t2}ᶜ) := by
      ext x; simp [bad]
    rw [this]
    exact ((measurableSet_lt measurable_const mt).inter (measurableSet_lt mt measurable_const)).inter
      (m1.compl.inter m2.compl)
  have hfin : ∀ s : Set ℝ, s ⊆ {x | 0 < tail μ Y x ∧ tail μ Y x < 1} → volume s ≠ ∞ := by
    intro s hs
    refine ne_top_of_le_ne_top ?_ (measure_mono
      (hs.trans fun x hx => mem_Icc_of_tail hY hx.1 hx.2))
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have s1 : {x | tail μ Y x = t1} ⊆ {x | 0 < tail μ Y x ∧ tail μ Y x < 1} := by
    intro x hx
    have hx' : tail μ Y x = t1 := hx
    constructor <;> rw [hx'] <;> linarith
  have s2 : {x | tail μ Y x = t2} ⊆ {x | 0 < tail μ Y x ∧ tail μ Y x < 1} := by
    intro x hx
    have hx' : tail μ Y x = t2 := hx
    constructor <;> rw [hx'] <;> linarith
  have s3 : bad μ Y t1 t2 ⊆ {x | 0 < tail μ Y x ∧ tail μ Y x < 1} := fun x hx => hx.1
  have hU : {x | 0 < tail μ Y x ∧ tail μ Y x < 1} =
      ({x | tail μ Y x = t1} ∪ {x | tail μ Y x = t2}) ∪ bad μ Y t1 t2 := by
    ext x
    constructor
    · intro hx
      by_cases a : tail μ Y x = t1
      · exact Or.inl (Or.inl a)
      · by_cases b : tail μ Y x = t2
        · exact Or.inl (Or.inr b)
        · exact Or.inr ⟨hx, a, b⟩
    · rintro ((h | h) | h)
      · exact s1 h
      · exact s2 h
      · exact s3 h
  have d1 : Disjoint {x | tail μ Y x = t1} {x | tail μ Y x = t2} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have a : tail μ Y x = t1 := hx
    have b : tail μ Y x = t2 := hx'
    linarith
  have d2 : Disjoint ({x | tail μ Y x = t1} ∪ {x | tail μ Y x = t2}) (bad μ Y t1 t2) := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hb
    · exact hb.2.1 hx
    · exact hb.2.2 hx
  unfold len
  rw [hU, measureReal_union d2 m3 (hfin _ (union_subset s1 s2)) (hfin _ s3),
    measureReal_union d1 m2 (hfin _ s1) (hfin _ s2)]

lemma len_nonneg (s : Set ℝ) : 0 ≤ len s := measureReal_nonneg

/-- **Shape.** Up to the length of the bad heights, `Y` is a constant plus a multiple of an
indicator of probability `t1` plus a multiple of a larger indicator of probability `t2`. -/
lemma shape (mY : Measurable Y) (hY : ∀ ω, |Y ω| ≤ C) {t1 t2 : ℝ}
    (h0 : 0 < t1) (h12 : t1 < t2) (h1 : t2 < 1) :
    ∃ (c : ℝ) (A1 A2 : Set Ω), A1 ⊆ A2 ∧ MeasurableSet A1 ∧ MeasurableSet A2 ∧
      (0 < len {x | tail μ Y x = t1} → μ.real A1 = t1) ∧
      (len {x | tail μ Y x = t1} = 0 → A1 = ∅) ∧
      (0 < len {x | tail μ Y x = t2} → μ.real A2 = t2) ∧
      (len {x | tail μ Y x = t2} = 0 → A2 = univ) ∧
      ∀ᵐ ω ∂μ, c + len {x | tail μ Y x = t1} * ind A1 ω + len {x | tail μ Y x = t2} * ind A2 ω
          ≤ Y ω ∧
        Y ω ≤ c + len {x | tail μ Y x = t1} * ind A1 ω + len {x | tail μ Y x = t2} * ind A2 ω
          + len (bad μ Y t1 t2) := by
  obtain ⟨c, c', hcc, hlen, hup, hlo, hrange⟩ := range_interval (μ := μ) mY hY
  rw [len_split hY h0 h12 h1] at hlen
  have n1 := len_nonneg {x | tail μ Y x = t1}
  have n2 := len_nonneg {x | tail μ Y x = t2}
  have n3 := len_nonneg (bad μ Y t1 t2)
  have hd1 := level_interval (μ := μ) hY h0 (h12.trans h1)
  have hd2 := level_interval (μ := μ) hY (h0.trans h12) h1
  generalize hL1 : len {x | tail μ Y x = t1} = L1 at *
  generalize hL2 : len {x | tail μ Y x = t2} = L2 at *
  generalize len (bad μ Y t1 t2) = Lb at *
  -- an interval of heights on one level lies in the range
  have inside : ∀ {l r t : ℝ}, 0 < t → t < 1 → l < r → (∀ x ∈ Ioo l r, tail μ Y x = t) →
      c ≤ l ∧ r ≤ c' := by
    intro l r t ht0 ht1 hlr h
    constructor
    · by_contra hc
      obtain ⟨x, x1, x2⟩ := exists_between (lt_min hlr (not_le.mp hc))
      have := hlo x (by rw [h x ⟨x1, x2.trans_le (min_le_left _ _)⟩]; exact ht1)
      linarith [x2.trans_le (min_le_right r c)]
    · by_contra hc
      obtain ⟨x, x1, x2⟩ := exists_between (max_lt hlr (not_le.mp hc))
      have := hup x (by rw [h x ⟨(le_max_left _ _).trans_lt x1, x2⟩]; exact ht0)
      linarith [(le_max_right l c').trans_lt x1]
  have mset : ∀ m : ℝ, MeasurableSet {ω | m < Y ω} := fun m => measurableSet_lt measurable_const mY
  rcases n1.eq_or_lt with z1 | p1 <;> rcases n2.eq_or_lt with z2 | p2
  · refine ⟨c, ∅, univ, empty_subset _, MeasurableSet.empty, MeasurableSet.univ,
      fun h => absurd h (by linarith), fun _ => rfl, fun h => absurd h (by linarith),
      fun _ => rfl, ?_⟩
    filter_upwards [hrange] with ω hω
    rw [← z1, ← z2]
    constructor <;> linarith [hω.1, hω.2]
  · obtain ⟨l2, r2, e2, v2⟩ := hd2 p2
    have q2 := inside (h0.trans h12) h1 (by linarith) v2
    refine ⟨c, ∅, {ω | (l2 + r2) / 2 < Y ω}, empty_subset _, MeasurableSet.empty, mset _,
      fun h => absurd h (by linarith), fun _ => rfl,
      fun _ => v2 _ ⟨by linarith, by linarith⟩, fun h => absurd h (by linarith), ?_⟩
    filter_upwards [hrange, no_mass mY v2] with ω hω h2
    rw [ind_not (notMem_empty ω), ← z1]
    by_cases i2 : (l2 + r2) / 2 < Y ω
    · rw [ind_mem (show ω ∈ {ω | (l2 + r2) / 2 < Y ω} from i2)]
      have : r2 ≤ Y ω := h2.resolve_left (by intro h; linarith)
      constructor <;> linarith [hω.1, hω.2, q2.1, q2.2]
    · rw [ind_not (show ω ∉ {ω | (l2 + r2) / 2 < Y ω} from i2)]
      have : Y ω ≤ l2 := h2.resolve_right (by intro h; exact i2 (by linarith))
      constructor <;> linarith [hω.1, hω.2, q2.1, q2.2]
  · obtain ⟨l1, r1, e1, v1⟩ := hd1 p1
    have q1 := inside h0 (h12.trans h1) (by linarith) v1
    refine ⟨c, {ω | (l1 + r1) / 2 < Y ω}, univ, subset_univ _, mset _, MeasurableSet.univ,
      fun _ => v1 _ ⟨by linarith, by linarith⟩, fun h => absurd h (by linarith),
      fun h => absurd h (by linarith), fun _ => rfl, ?_⟩
    filter_upwards [hrange, no_mass mY v1] with ω hω h2
    rw [ind_mem (mem_univ ω), ← z2]
    by_cases i2 : (l1 + r1) / 2 < Y ω
    · rw [ind_mem (show ω ∈ {ω | (l1 + r1) / 2 < Y ω} from i2)]
      have : r1 ≤ Y ω := h2.resolve_left (by intro h; linarith)
      constructor <;> linarith [hω.1, hω.2, q1.1, q1.2]
    · rw [ind_not (show ω ∉ {ω | (l1 + r1) / 2 < Y ω} from i2)]
      have : Y ω ≤ l1 := h2.resolve_right (by intro h; exact i2 (by linarith))
      constructor <;> linarith [hω.1, hω.2, q1.1, q1.2]
  · obtain ⟨l1, r1, e1, v1⟩ := hd1 p1
    obtain ⟨l2, r2, e2, v2⟩ := hd2 p2
    have q1 := inside h0 (h12.trans h1) (by linarith) v1
    have q2 := inside (h0.trans h12) h1 (by linarith) v2
    have q3 : r2 ≤ l1 := by
      by_contra hc
      obtain ⟨y, y1, y2⟩ := exists_between (lt_min (show l1 < r1 by linarith) (not_le.mp hc))
      obtain ⟨x, x1, x2⟩ := exists_between (max_lt (show l2 < r2 by linarith)
        (y2.trans_le (min_le_right _ _)))
      have hy := v1 y ⟨y1, y2.trans_le (min_le_left _ _)⟩
      have hx := v2 x ⟨(le_max_left _ _).trans_lt x1, x2⟩
      have := tail_antitone μ Y ((le_max_right l2 y).trans_lt x1).le
      linarith
    have q4 : (l2 + r2) / 2 ≤ (l1 + r1) / 2 := by linarith
    refine ⟨c, {ω | (l1 + r1) / 2 < Y ω}, {ω | (l2 + r2) / 2 < Y ω},
      fun ω h => lt_of_le_of_lt q4 h, mset _, mset _,
      fun _ => v1 _ ⟨by linarith, by linarith⟩, fun h => absurd h (by linarith),
      fun _ => v2 _ ⟨by linarith, by linarith⟩, fun h => absurd h (by linarith), ?_⟩
    filter_upwards [hrange, no_mass mY v1, no_mass mY v2] with ω hω g1 g2
    by_cases i1 : (l1 + r1) / 2 < Y ω
    · rw [ind_mem (show ω ∈ {ω | (l1 + r1) / 2 < Y ω} from i1),
        ind_mem (show ω ∈ {ω | (l2 + r2) / 2 < Y ω} from lt_of_le_of_lt q4 i1)]
      have : r1 ≤ Y ω := g1.resolve_left (by intro h; linarith)
      constructor <;> linarith [hω.1, hω.2, q1.1, q1.2, q2.1, q2.2]
    · rw [ind_not (show ω ∉ {ω | (l1 + r1) / 2 < Y ω} from i1)]
      have a1 : Y ω ≤ l1 := g1.resolve_right (by intro h; exact i1 (by linarith))
      by_cases i2 : (l2 + r2) / 2 < Y ω
      · rw [ind_mem (show ω ∈ {ω | (l2 + r2) / 2 < Y ω} from i2)]
        have : r2 ≤ Y ω := g2.resolve_left (by intro h; linarith)
        constructor <;> linarith [hω.1, hω.2, q1.1, q1.2, q2.1, q2.2]
      · rw [ind_not (show ω ∉ {ω | (l2 + r2) / 2 < Y ω} from i2)]
        have : Y ω ≤ l2 := g2.resolve_right (by intro h; exact i2 (by linarith))
        constructor <;> linarith [hω.1, hω.2, q1.1, q1.2, q2.1, q2.2]

end Levels

/-! ### Part C. Distortion riskmetrics -/

/-- The distortion riskmetric `ρ_h`, as in the paper:
`∫_0^∞ h(P(Y > x)) dx + ∫_{-∞}^0 (h(P(Y > x)) - h(1)) dx`. -/
noncomputable def rho (μ : Measure Ω) (h : ℝ → ℝ) (Y : Ω → ℝ) : ℝ :=
  (∫ x in Ioi (0 : ℝ), h (tail μ Y x)) + ∫ x in Iio (0 : ℝ), (h (tail μ Y x) - h 1)

lemma rho_congr {h : ℝ → ℝ} {Y Z : Ω → ℝ} (hYZ : Y =ᵐ[μ] Z) : rho μ h Y = rho μ h Z := by
  have : tail μ Y = tail μ Z := by
    funext x
    apply measureReal_congr
    filter_upwards [hYZ] with ω hω
    show x < Y ω ↔ x < Z ω
    rw [hω]
  rw [rho, rho, this]

lemma rho_eq_integral {h : ℝ → ℝ} (h1 : h 1 = 0) {Y : Ω → ℝ}
    (hi : Integrable (fun x => h (tail μ Y x))) : rho μ h Y = ∫ x, h (tail μ Y x) := by
  rw [rho, h1]
  simp only [sub_zero]
  rw [← integral_Iic_eq_integral_Iio, add_comm]
  have := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hi
  rwa [compl_Iic] at this

/-- The distortion functions used: value `v1` at `t1`, `v2` at `t2`, `M` elsewhere in `(0,1)`,
and 0 outside `(0,1)`. -/
noncomputable def hh (t1 v1 t2 v2 M p : ℝ) : ℝ :=
  if p = t1 then v1 else if p = t2 then v2 else if 0 < p ∧ p < 1 then M else 0

section Rho

variable [IsProbabilityMeasure μ] {Y : Ω → ℝ} {C : ℝ}

lemma rho_hh (hY : ∀ ω, |Y ω| ≤ C) {t1 t2 v1 v2 M : ℝ}
    (h0 : 0 < t1) (h12 : t1 < t2) (h1 : t2 < 1) :
    rho μ (hh t1 v1 t2 v2 M) Y = v1 * len {x | tail μ Y x = t1} + v2 * len {x | tail μ Y x = t2}
      + M * len (bad μ Y t1 t2) := by
  have mt := measurable_tail (μ := μ) Y
  have m1 : MeasurableSet {x | tail μ Y x = t1} := mt (measurableSet_singleton t1)
  have m2 : MeasurableSet {x | tail μ Y x = t2} := mt (measurableSet_singleton t2)
  have m3 : MeasurableSet (bad μ Y t1 t2) := by
    have : bad μ Y t1 t2 = ({x | 0 < tail μ Y x} ∩ {x | tail μ Y x < 1}) ∩
        ({x | tail μ Y x = t1}ᶜ ∩ {x | tail μ Y x = t2}ᶜ) := by
      ext x; simp [bad]
    rw [this]
    exact ((measurableSet_lt measurable_const mt).inter (measurableSet_lt mt measurable_const)).inter
      (m1.compl.inter m2.compl)
  have hfin : ∀ s : Set ℝ, (∀ x ∈ s, 0 < tail μ Y x ∧ tail μ Y x < 1) → volume s ≠ ∞ := by
    intro s hs
    refine ne_top_of_le_ne_top ?_ (measure_mono
      (fun x hx => mem_Icc_of_tail hY (hs x hx).1 (hs x hx).2))
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have f1 : volume {x | tail μ Y x = t1} ≠ ∞ := hfin _ fun x hx => by
    have hx' : tail μ Y x = t1 := hx
    constructor <;> rw [hx'] <;> linarith
  have f2 : volume {x | tail μ Y x = t2} ≠ ∞ := hfin _ fun x hx => by
    have hx' : tail μ Y x = t2 := hx
    constructor <;> rw [hx'] <;> linarith
  have f3 : volume (bad μ Y t1 t2) ≠ ∞ := hfin _ fun x hx => hx.1
  have i1 : Integrable ({x | tail μ Y x = t1}.indicator (fun _ => v1)) (volume : Measure ℝ) :=
    (integrableOn_const f1).integrable_indicator m1
  have i2 : Integrable ({x | tail μ Y x = t2}.indicator (fun _ => v2)) (volume : Measure ℝ) :=
    (integrableOn_const f2).integrable_indicator m2
  have i3 : Integrable ((bad μ Y t1 t2).indicator (fun _ => M)) (volume : Measure ℝ) :=
    (integrableOn_const f3).integrable_indicator m3
  have hfun : (fun x => hh t1 v1 t2 v2 M (tail μ Y x)) = fun x =>
      ({x | tail μ Y x = t1}.indicator (fun _ => v1) x
        + {x | tail μ Y x = t2}.indicator (fun _ => v2) x)
        + (bad μ Y t1 t2).indicator (fun _ => M) x := by
    funext x
    by_cases a : tail μ Y x = t1
    · have b : tail μ Y x ≠ t2 := by rw [a]; exact h12.ne
      simp [hh, indicator, bad, a, h12.ne]
    · by_cases b : tail μ Y x = t2
      · simp [hh, indicator, bad, b, h12.ne']
      · by_cases c : 0 < tail μ Y x ∧ tail μ Y x < 1
        · simp [hh, indicator, bad, a, b, c]
        · simp [hh, indicator, bad, a, b, c]
  have i12 : Integrable (fun x => {x | tail μ Y x = t1}.indicator (fun _ => v1) x
      + {x | tail μ Y x = t2}.indicator (fun _ => v2) x) (volume : Measure ℝ) := i1.add i2
  rw [rho_eq_integral, hfun, integral_add i12 i3, integral_add i1 i2,
    integral_indicator_const _ m1, integral_indicator_const _ m2, integral_indicator_const _ m3]
  · simp only [smul_eq_mul, len]; ring
  · have a : (1 : ℝ) ≠ t1 := (h12.trans h1).ne'
    have b : (1 : ℝ) ≠ t2 := h1.ne'
    simp [hh, a, b]
  · rw [hfun]; exact i12.add i3

end Rho

/-- The riskmetric of a variable whose tail has two steps. -/
lemma rho_two_steps {h : ℝ → ℝ} (h0 : h 0 = 0) (h1 : h 1 = 0) {Y : Ω → ℝ} {c m c' p q : ℝ}
    (hcm : c ≤ m) (hmc : m ≤ c') (a1 : ∀ x < c, tail μ Y x = 1)
    (a2 : ∀ x, c ≤ x → x < m → tail μ Y x = p) (a3 : ∀ x, m ≤ x → x < c' → tail μ Y x = q)
    (a4 : ∀ x, c' ≤ x → tail μ Y x = 0) :
    rho μ h Y = (m - c) * h p + (c' - m) * h q := by
  have hfun : (fun x => h (tail μ Y x)) = fun x =>
      (Ico c m).indicator (fun _ => h p) x + (Ico m c').indicator (fun _ => h q) x := by
    funext x
    rcases lt_or_ge x c with hx | hx
    · rw [a1 x hx, h1, indicator_of_notMem (notMem_Ico_of_lt hx),
        indicator_of_notMem (notMem_Ico_of_lt (hx.trans_le hcm))]; simp
    rcases lt_or_ge x m with hx2 | hx2
    · rw [a2 x hx hx2, indicator_of_mem (show x ∈ Ico c m from ⟨hx, hx2⟩),
        indicator_of_notMem (notMem_Ico_of_lt hx2)]; simp
    rcases lt_or_ge x c' with hx3 | hx3
    · rw [a3 x hx2 hx3, indicator_of_mem (show x ∈ Ico m c' from ⟨hx2, hx3⟩),
        indicator_of_notMem (notMem_Ico_of_ge hx2)]; simp
    · rw [a4 x hx3, h0, indicator_of_notMem (notMem_Ico_of_ge hx2),
        indicator_of_notMem (notMem_Ico_of_ge hx3)]; simp
  have f : ∀ u v : ℝ, volume (Ico u v) ≠ ∞ := fun u v => by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have i1 : Integrable ((Ico c m).indicator (fun _ => h p)) (volume : Measure ℝ) :=
    (integrableOn_const (f _ _)).integrable_indicator measurableSet_Ico
  have i2 : Integrable ((Ico m c').indicator (fun _ => h q)) (volume : Measure ℝ) :=
    (integrableOn_const (f _ _)).integrable_indicator measurableSet_Ico
  have v : ∀ u v : ℝ, u ≤ v → volume.real (Ico u v) = v - u := fun u v huv => by
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
  rw [rho_eq_integral h1 (by rw [hfun]; exact i1.add i2), hfun, integral_add i1 i2,
    integral_indicator_const _ measurableSet_Ico, integral_indicator_const _ measurableSet_Ico,
    v _ _ hcm, v _ _ hmc]
  simp only [smul_eq_mul]

/-! ### Bounded variation of the distortion functions -/

/-- Differences of increasing functions. -/
def DM (f : ℝ → ℝ) : Prop := ∃ u v : ℝ → ℝ, Monotone u ∧ Monotone v ∧ f = fun x => u x - v x

lemma DM.add {f g : ℝ → ℝ} (hf : DM f) (hg : DM g) : DM (fun x => f x + g x) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  obtain ⟨u', v', hu', hv', rfl⟩ := hg
  exact ⟨fun x => u x + u' x, fun x => v x + v' x, hu.add hu', hv.add hv', by funext x; ring⟩

lemma DM.neg {f : ℝ → ℝ} (hf : DM f) : DM (fun x => -f x) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  exact ⟨v, u, hv, hu, by funext x; ring⟩

lemma DM.mul {f : ℝ → ℝ} (hf : DM f) (c : ℝ) : DM (fun x => c * f x) := by
  have pos : ∀ {f : ℝ → ℝ}, DM f → ∀ c : ℝ, 0 ≤ c → DM (fun x => c * f x) := by
    rintro f ⟨u, v, hu, hv, rfl⟩ c hc
    exact ⟨fun x => c * u x, fun x => c * v x, hu.const_mul hc, hv.const_mul hc,
      by funext x; ring⟩
  rcases le_total 0 c with hc | hc
  · exact pos hf c hc
  · have := (pos hf (-c) (by linarith)).neg
    simpa using this

lemma dm_ge (t : ℝ) : DM (fun x => if t ≤ x then 1 else 0) := by
  refine ⟨fun x => if t ≤ x then 1 else 0, fun _ => 0, ?_, monotone_const, by funext x; simp⟩
  intro x y hxy
  by_cases h : t ≤ x
  · simp [h, h.trans hxy]
  · by_cases h' : t ≤ y <;> simp [h, h']

lemma dm_gt (t : ℝ) : DM (fun x => if t < x then 1 else 0) := by
  refine ⟨fun x => if t < x then 1 else 0, fun _ => 0, ?_, monotone_const, by funext x; simp⟩
  intro x y hxy
  by_cases h : t < x
  · simp [h, h.trans_le hxy]
  · by_cases h' : t < y <;> simp [h, h']

lemma dm_eq (t : ℝ) : DM (fun x => if x = t then 1 else 0) := by
  have := (dm_ge t).add (dm_gt t).neg
  convert this using 2 with x
  rcases lt_trichotomy x t with h | h | h
  · simp [h.ne, not_le.mpr h, not_lt.mpr h.le]
  · simp [h]
  · simp [h.ne', h.le, h]

lemma DM.boundedVariationOn {f : ℝ → ℝ} (hf : DM f) : BoundedVariationOn f (Icc 0 1) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hf
  have bu : BoundedVariationOn u (Icc 0 1) :=
    (hu.monotoneOn _).boundedVariationOn (C := max |u 0| |u 1|)
      fun x hx => abs_le_max_abs_abs (hu hx.1) (hu hx.2)
  have bv : BoundedVariationOn v (Icc 0 1) :=
    (hv.monotoneOn _).boundedVariationOn (C := max |v 0| |v 1|)
      fun x hx => abs_le_max_abs_abs (hv hx.1) (hv hx.2)
  have hle : eVariationOn (fun x => u x - v x) (Icc 0 1)
      ≤ eVariationOn u (Icc 0 1) + eVariationOn v (Icc 0 1) := by
    apply iSup_le
    rintro ⟨n, w, hw, hws⟩
    calc _ ≤ ∑ i ∈ Finset.range n, (edist (u (w (i + 1))) (u (w i))
          + edist (v (w (i + 1))) (v (w i))) := by
          apply Finset.sum_le_sum
          intro i _
          rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          apply ENNReal.ofReal_le_ofReal
          exact dist_sub_sub_le _ _ _ _
      _ = _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (eVariationOn.sum_le hw (fun i => hws i))
          (eVariationOn.sum_le hw (fun i => hws i))
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨bu, bv⟩) hle

lemma hh_bv {t1 v1 t2 v2 M : ℝ} (h0 : 0 < t1) (h12 : t1 < t2) (h1 : t2 < 1) :
    BoundedVariationOn (hh t1 v1 t2 v2 M) (Icc 0 1) := by
  apply DM.boundedVariationOn
  have := (((dm_eq t1).mul (v1 - M)).add ((dm_eq t2).mul (v2 - M))).add
    (((dm_gt 0).mul M).add ((dm_ge 1).mul (-M)))
  convert this using 2 with x
  unfold hh
  by_cases a : x = t1
  · subst a
    simp [h12.ne, h0, not_le.mpr (h12.trans h1)]
  by_cases b : x = t2
  · subst b
    simp [h12.ne', h0.trans h12, not_le.mpr h1]
  rcases lt_or_ge 0 x with c | c <;> rcases lt_or_ge x 1 with d | d
  · simp [a, b, c, d, not_le.mpr d]
  · simp [a, b, c, d, not_lt.mpr d]
  · simp [a, b, not_lt.mpr c, not_le.mpr d]
  · linarith

/-! ### Part D. Risk sharing -/

section Sharing

variable {ι : Type*} [Fintype ι]

/-- `Y` is an allocation of `X` in `L^∞`. -/
def IsAllocation (μ : Measure Ω) (X : Ω → ℝ) (Y : ι → Ω → ℝ) : Prop :=
  (∀ i, MemLp (Y i) ∞ μ) ∧ (fun ω => ∑ i, Y i ω) =ᵐ[μ] X

/-- Pareto optimality in the set of all allocations, as in the paper. -/
def ParetoOptimal (μ : Measure Ω) (h : ι → ℝ → ℝ) (X : Ω → ℝ) (Y : ι → Ω → ℝ) : Prop :=
  IsAllocation μ X Y ∧ ∀ Z, IsAllocation μ X Z → (∀ i, rho μ (h i) (Z i) ≤ rho μ (h i) (Y i)) →
    ∀ i, rho μ (h i) (Z i) = rho μ (h i) (Y i)

/-- `Y` attains the infimum of the weighted sum over all allocations of `X`. -/
def WeightedOptimal (μ : Measure Ω) (h : ι → ℝ → ℝ) (w : ι → ℝ) (X : Ω → ℝ)
    (Y : ι → Ω → ℝ) : Prop :=
  IsLeast {s | ∃ Z, IsAllocation μ X Z ∧ s = ∑ i, w i * rho μ (h i) (Z i)}
    (∑ i, w i * rho μ (h i) (Y i))

end Sharing

/-- The three distortion functions. -/
noncomputable def H3 : Fin 3 → ℝ → ℝ :=
  ![hh (1 / 20) (1 / 2) (1 / 10) (-1) 10000,
    hh (3 / 10) (1 / 2) (19 / 20) (-2) 10000,
    hh (7 / 10) (-2) (9 / 10) 1 10000]

lemma exists_bounded_version {Y : Ω → ℝ} (hY : MemLp Y ∞ μ) :
    ∃ Z : Ω → ℝ, ∃ C, Measurable Z ∧ (∀ ω, |Z ω| ≤ C) ∧ Y =ᵐ[μ] Z := by
  let C := (eLpNorm Y ∞ μ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hb : ∀ᵐ ω ∂μ, |Y ω| ≤ C := by
    have h1 : ∀ᵐ ω ∂μ, ‖Y ω‖ₑ ≤ eLpNorm Y ∞ μ := by
      rw [eLpNorm_exponent_top hY.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
    filter_upwards [h1] with ω h
    have := ENNReal.toReal_mono hY.eLpNorm_ne_top h
    simpa using this
  let W := hY.aestronglyMeasurable.mk Y
  have mW : Measurable W := hY.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine ⟨fun ω => max (-C) (min C (W ω)), C, measurable_const.max (measurable_const.min mW), ?_, ?_⟩
  · intro ω
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hb, hY.aestronglyMeasurable.ae_eq_mk] with ω h1 h2
    have h3 := abs_le.mp h1
    show Y ω = max (-C) (min C (W ω))
    rw [show W ω = Y ω from h2.symm, min_eq_right h3.2, max_eq_right h3.1]

lemma ind_compl (A : Set Ω) (ω : Ω) : ind Aᶜ ω = 1 - ind A ω := by
  by_cases h : ω ∈ A
  · rw [ind_mem h, ind_not (notMem_compl_iff.mpr h)]; ring
  · rw [ind_not h, ind_mem (show ω ∈ Aᶜ from h)]; ring

/-- No allocation of the zero risk is at least as good for all three and better for one. -/
lemma no_improvement [IsProbabilityMeasure μ] (Y : Fin 3 → Ω → ℝ)
    (hY : IsAllocation μ (fun _ => 0) Y) (hle : ∀ i, rho μ (H3 i) (Y i) ≤ 0) :
    ∀ i, rho μ (H3 i) (Y i) = 0 := by
  obtain ⟨Z1, C1, m1, b1, e1⟩ := exists_bounded_version (hY.1 0)
  obtain ⟨Z2, C2, m2, b2, e2⟩ := exists_bounded_version (hY.1 1)
  obtain ⟨Z3, C3, m3, b3, e3⟩ := exists_bounded_version (hY.1 2)
  have r1 : rho μ (H3 0) (Y 0) = _ := (rho_congr e1).trans
    (rho_hh (v1 := 1 / 2) (v2 := -1) (M := 10000) b1 (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : (1 / 20 : ℝ) < 1 / 10) (by norm_num))
  have r2 : rho μ (H3 1) (Y 1) = _ := (rho_congr e2).trans
    (rho_hh (v1 := 1 / 2) (v2 := -2) (M := 10000) b2 (by norm_num : (0 : ℝ) < 3 / 10)
      (by norm_num : (3 / 10 : ℝ) < 19 / 20) (by norm_num))
  have r3 : rho μ (H3 2) (Y 2) = _ := (rho_congr e3).trans
    (rho_hh (v1 := -2) (v2 := 1) (M := 10000) b3 (by norm_num : (0 : ℝ) < 7 / 10)
      (by norm_num : (7 / 10 : ℝ) < 9 / 10) (by norm_num))
  have l1 := hle 0
  have l2 := hle 1
  have l3 := hle 2
  rw [r1] at l1
  rw [r2] at l2
  rw [r3] at l3
  obtain ⟨c1, O, F, sOF, -, -, O1, O2, F1, F2, S1⟩ := shape (μ := μ) m1 b1
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1 / 10) (by norm_num)
  obtain ⟨c2, D, E, sDE, mD, mE, D1, D2, E1, E2, S2⟩ := shape (μ := μ) m2 b2
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num : (3 / 10 : ℝ) < 19 / 20) (by norm_num)
  obtain ⟨c3, P, Q, sPQ, mP, mQ, P1, P2, Q1, Q2, S3⟩ := shape (μ := μ) m3 b3
    (by norm_num : (0 : ℝ) < 7 / 10) (by norm_num : (7 / 10 : ℝ) < 9 / 10) (by norm_num)
  have hsum : ∀ᵐ ω ∂μ, Z1 ω + Z2 ω + Z3 ω = 0 := by
    filter_upwards [hY.2, e1, e2, e3] with ω h h1 h2 h3
    rw [Fin.sum_univ_three] at h
    rw [← h1, ← h2, ← h3]; exact h
  have key : len {x | tail μ Z1 x = 1 / 10} = 0 ∧ len {x | tail μ Z2 x = 19 / 20} = 0 ∧
      len {x | tail μ Z3 x = 7 / 10} = 0 := by
    have nγ := len_nonneg {x | tail μ Z1 x = 1 / 20}
    have nα := len_nonneg {x | tail μ Z1 x = 1 / 10}
    have nb := len_nonneg {x | tail μ Z2 x = 3 / 10}
    have ne := len_nonneg {x | tail μ Z2 x = 19 / 20}
    have nk := len_nonneg {x | tail μ Z3 x = 7 / 10}
    have ng := len_nonneg {x | tail μ Z3 x = 9 / 10}
    have n1 := len_nonneg (bad μ Z1 (1 / 20) (1 / 10))
    have n2 := len_nonneg (bad μ Z2 (3 / 10) (19 / 20))
    have n3 := len_nonneg (bad μ Z3 (7 / 10) (9 / 10))
    clear r1 r2 r3 hle
    generalize len {x | tail μ Z1 x = 1 / 20} = γ at *
    generalize len {x | tail μ Z1 x = 1 / 10} = α at *
    generalize len {x | tail μ Z2 x = 3 / 10} = b at *
    generalize len {x | tail μ Z2 x = 19 / 20} = e at *
    generalize len {x | tail μ Z3 x = 7 / 10} = k at *
    generalize len {x | tail μ Z3 x = 9 / 10} = g at *
    generalize len (bad μ Z1 (1 / 20) (1 / 10)) = β1 at *
    generalize len (bad μ Z2 (3 / 10) (19 / 20)) = β2 at *
    generalize len (bad μ Z3 (7 / 10) (9 / 10)) = β3 at *
    -- sets for the first agent
    obtain ⟨O', F', sOF', uO, uF, eF, i1⟩ : ∃ O' F' : Set Ω, O' ⊆ F' ∧ μ.real O' ≤ 1 / 20 ∧
        μ.real F' ≤ 1 / 10 ∧ (0 < α → μ.real F' = 1 / 10) ∧
        ∀ ω, γ * ind O ω + α * ind F ω = γ * ind O' ω + α * ind F' ω := by
      rcases nα.eq_or_lt with h | h
      · have hγ : γ = 0 := by linarith
        refine ⟨∅, ∅, subset_rfl, by rw [measureReal_empty]; norm_num, by rw [measureReal_empty]; norm_num, fun h' => absurd h' (by linarith), ?_⟩
        intro ω; rw [← h, hγ]; ring
      · refine ⟨O, F, sOF, ?_, (F1 h).le, F1, fun _ => rfl⟩
        rcases nγ.eq_or_lt with h' | h'
        · rw [O2 h'.symm]; simp
        · exact (O1 h').le
    -- sets for the third agent
    obtain ⟨D3, F3, s33, uD3, uF3, eD3, eF3, i3⟩ : ∃ D3 F3 : Set Ω, F3 ⊆ D3 ∧
        μ.real D3 ≤ 3 / 10 ∧ μ.real F3 ≤ 1 / 10 ∧ (0 < k → μ.real D3 = 3 / 10) ∧
        (0 < g → μ.real F3 = 1 / 10) ∧
        ∀ ω, k * ind P ω + g * ind Q ω = k * (1 - ind D3 ω) + g * (1 - ind F3 ω) := by
      rcases nk.eq_or_lt with h | h
      · have hg : g = 0 := by linarith
        refine ⟨∅, ∅, subset_rfl, by rw [measureReal_empty]; norm_num, by rw [measureReal_empty]; norm_num, fun h' => absurd h' (by linarith),
          fun h' => absurd h' (by linarith), ?_⟩
        intro ω; rw [← h, hg]; ring
      · have uP : μ.real Pᶜ = 3 / 10 := by rw [probReal_compl_eq_one_sub mP, P1 h]; norm_num
        have uQ : 0 < g → μ.real Qᶜ = 1 / 10 := fun h' => by
          rw [probReal_compl_eq_one_sub mQ, Q1 h']; norm_num
        refine ⟨Pᶜ, Qᶜ, compl_subset_compl.mpr sPQ, uP.le, ?_, fun _ => uP, uQ, ?_⟩
        · rcases ng.eq_or_lt with h' | h'
          · rw [Q2 h'.symm]; simp
          · exact (uQ h').le
        · intro ω; rw [ind_compl, ind_compl]; ring
    have uE : 0 < e → μ.real Eᶜ = 1 / 20 := fun h' => by
      rw [probReal_compl_eq_one_sub mE, E1 h']; norm_num
    refine set_argument (μ := μ) (O := O') (F := F') (D := D) (G := Eᶜ) (F3 := F3) (D3 := D3)
      sOF' (fun ω h h' => h' (sDE h)) s33 mE.compl mD (α := α) (γ := γ) (b := b) (e := e)
      (k := k) (g := g) (η := β1 + β2 + β3) (κ := c1 + c2 + c3 + e + k + g)
      nα nγ nb ne nk ng (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      uO uF ?_ ?_ uF3 uD3 eF D1 uE eF3 eD3 ?_
    · rcases nb.eq_or_lt with h' | h'
      · rw [D2 h'.symm, measureReal_empty]; norm_num
      · exact (D1 h').le
    · rcases ne.eq_or_lt with h' | h'
      · rw [E2 h'.symm]; simp
      · exact (uE h').le
    · filter_upwards [S1, S2, S3, hsum] with ω g1 g2 g3 g4
      have j1 := i1 ω
      have j3 := i3 ω
      rw [ind_compl]
      constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, g3.1, g3.2]
  obtain ⟨z1, z2, z3⟩ := key
  rw [z1] at l1 r1
  rw [z2] at l2 r2
  rw [z3] at l3 r3
  have nγ := len_nonneg {x | tail μ Z1 x = 1 / 20}
  have nb := len_nonneg {x | tail μ Z2 x = 3 / 10}
  have ng := len_nonneg {x | tail μ Z3 x = 9 / 10}
  have n1 := len_nonneg (bad μ Z1 (1 / 20) (1 / 10))
  have n2 := len_nonneg (bad μ Z2 (3 / 10) (19 / 20))
  have n3 := len_nonneg (bad μ Z3 (7 / 10) (9 / 10))
  intro i
  fin_cases i
  · show rho μ (H3 0) (Y 0) = 0
    rw [r1]; linarith
  · show rho μ (H3 1) (Y 1) = 0
    rw [r2]; linarith
  · show rho μ (H3 2) (Y 2) = 0
    rw [r3]; linarith

lemma H3_zero (i : Fin 3) : H3 i 0 = 0 := by
  fin_cases i <;> norm_num [H3, hh]

lemma H3_one (i : Fin 3) : H3 i 1 = 0 := by
  fin_cases i <;> norm_num [H3, hh]

lemma H3_bv (i : Fin 3) : BoundedVariationOn (H3 i) (Icc 0 1) := by
  fin_cases i
  · exact hh_bv (by norm_num) (by norm_num) (by norm_num)
  · exact hh_bv (by norm_num) (by norm_num) (by norm_num)
  · exact hh_bv (by norm_num) (by norm_num) (by norm_num)

lemma measurable_ind {A : Set Ω} (hA : MeasurableSet A) : Measurable (ind A) := by
  classical
  have : ind A = fun ω => if ω ∈ A then (1 : ℝ) else 0 := by
    funext ω
    by_cases h : ω ∈ A
    · rw [ind_mem h]; simp [h]
    · rw [ind_not h]; simp [h]
  rw [this]
  exact Measurable.ite hA measurable_const measurable_const

lemma memLp_of_bdd [IsProbabilityMeasure μ] {Y : Ω → ℝ} (mY : Measurable Y) (C : ℝ)
    (h : ∀ ω, |Y ω| ≤ C) : MemLp Y ∞ μ :=
  memLp_top_of_bound mY.aestronglyMeasurable C (Filter.Eventually.of_forall h)

lemma rho_zero [IsProbabilityMeasure μ] (i : Fin 3) : rho μ (H3 i) (fun _ => 0) = 0 := by
  rw [rho_two_steps (H3_zero i) (H3_one i) (c := 0) (m := 0) (c' := 0) (p := 0) (q := 0)
    le_rfl le_rfl ?_ (fun x h1 h2 => absurd h2 (not_lt.mpr h1))
    (fun x h1 h2 => absurd h2 (not_lt.mpr h1)) ?_]
  · ring
  · intro x hx; simp [tail, hx]
  · intro x hx; simp [tail, not_lt.mpr hx]

/-- Riskmetric of an indicator. -/
lemma rho_ind [IsProbabilityMeasure μ] {h : ℝ → ℝ} (h0 : h 0 = 0) (h1 : h 1 = 0) (A : Set Ω) :
    rho μ h (ind A) = h (μ.real A) := by
  rw [rho_two_steps h0 h1 (c := 0) (m := 1) (c' := 1) (p := μ.real A) (q := 0)
    zero_le_one le_rfl ?_ ?_ (fun x h1 h2 => absurd h2 (not_lt.mpr h1)) ?_]
  · ring
  · intro x hx
    have : {ω | x < ind A ω} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]; exact hx.trans_le (ind_nonneg A ω)
    rw [tail, this, probReal_univ]
  · intro x hx hx1
    have : {ω | x < ind A ω} = A := by
      ext ω
      by_cases hω : ω ∈ A
      · simp [ind_mem hω, hω, hx1]
      · simp [ind_not hω, hω, hx]
    rw [tail, this]
  · intro x hx
    have : {ω | x < ind A ω} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (ind_le_one A ω).trans hx
    rw [tail, this, measureReal_empty]

/-- Riskmetric of minus the sum of two nested indicators. -/
lemma rho_neg_two [IsProbabilityMeasure μ] {h : ℝ → ℝ} (h0 : h 0 = 0) (h1 : h 1 = 0)
    {A B : Set Ω} (hAB : A ⊆ B) (mA : MeasurableSet A) (mB : MeasurableSet B) :
    rho μ h (fun ω => -ind A ω - ind B ω) = h (1 - μ.real A) + h (1 - μ.real B) := by
  rw [rho_two_steps h0 h1 (c := -2) (m := -1) (c' := 0) (p := 1 - μ.real A) (q := 1 - μ.real B)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_]
  · ring
  · intro x hx
    have : {ω | x < -ind A ω - ind B ω} = univ := by
      ext ω; simp only [mem_setOf_eq, mem_univ, iff_true]
      linarith [ind_le_one A ω, ind_le_one B ω]
    rw [tail, this, probReal_univ]
  · intro x hx hx1
    have : {ω | x < -ind A ω - ind B ω} = Aᶜ := by
      ext ω
      by_cases hω : ω ∈ A
      · simp only [mem_setOf_eq, ind_mem hω, ind_mem (hAB hω), mem_compl_iff, hω,
          not_true_eq_false, iff_false, not_lt]; linarith
      · simp only [mem_setOf_eq, ind_not hω, mem_compl_iff, hω, not_false_eq_true, iff_true]
        linarith [ind_le_one B ω]
    rw [tail, this, probReal_compl_eq_one_sub mA]
  · intro x hx hx1
    have : {ω | x < -ind A ω - ind B ω} = Bᶜ := by
      ext ω
      by_cases hω : ω ∈ B
      · simp only [mem_setOf_eq, ind_mem hω, mem_compl_iff, hω,
          not_true_eq_false, iff_false, not_lt]; linarith [ind_nonneg A ω]
      · simp only [mem_setOf_eq, ind_not hω, ind_not (fun h => hω (hAB h)), mem_compl_iff, hω,
          not_false_eq_true, iff_true]; linarith
    rw [tail, this, probReal_compl_eq_one_sub mB]
  · intro x hx
    have : {ω | x < -ind A ω - ind B ω} = ∅ := by
      ext ω; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      linarith [ind_nonneg A ω, ind_nonneg B ω]
    rw [tail, this, measureReal_empty]

/-- Every nonnegative, nonzero choice of weights makes some allocation of the zero risk have a
negative weighted sum. -/
lemma weights_fail [IsProbabilityMeasure μ] {U : Ω → ℝ} (mU : Measurable U)
    (hU : ∀ p ∈ Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ p} = p) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw0 : w ≠ 0) : ∃ Z : Fin 3 → Ω → ℝ, IsAllocation μ (fun _ => 0) Z ∧
      ∑ i, w i * rho μ (H3 i) (Z i) < 0 := by
  let A : ℝ → Set Ω := fun p => {ω | U ω ≤ p}
  have mA : ∀ p, MeasurableSet (A p) := fun p => measurableSet_le mU measurable_const
  have bd : ∀ (p : ℝ) ω, |ind (A p) ω| ≤ 1 := fun p ω => by
    rw [abs_of_nonneg (ind_nonneg _ _)]; exact ind_le_one _ _
  have vF : μ.real (A (1 / 10)) = 1 / 10 := hU _ ⟨by norm_num, by norm_num⟩
  have vD : μ.real (A (3 / 10)) = 3 / 10 := hU _ ⟨by norm_num, by norm_num⟩
  have vO : μ.real (A (1 / 20)) = 1 / 20 := hU _ ⟨by norm_num, by norm_num⟩
  have hFD : A (1 / 10) ⊆ A (3 / 10) := fun ω (h : U ω ≤ 1 / 10) =>
    (h.trans (by norm_num) : U ω ≤ 3 / 10)
  -- first allocation
  let V : Fin 3 → Ω → ℝ := ![ind (A (1 / 10)), ind (A (3 / 10)),
    fun ω => -ind (A (1 / 10)) ω - ind (A (3 / 10)) ω]
  have aV : IsAllocation μ (fun _ => 0) V := by
    constructor
    · intro i
      fin_cases i
      · exact memLp_of_bdd (measurable_ind (mA _)) 1 (bd _)
      · exact memLp_of_bdd (measurable_ind (mA _)) 1 (bd _)
      · refine memLp_of_bdd ((measurable_ind (mA _)).neg.sub (measurable_ind (mA _))) 2 ?_
        intro ω
        have q1 := ind_nonneg (A (1 / 10)) ω
        have q2 := ind_nonneg (A (3 / 10)) ω
        have q3 := ind_le_one (A (1 / 10)) ω
        have q4 := ind_le_one (A (3 / 10)) ω
        show |-ind (A (1 / 10)) ω - ind (A (3 / 10)) ω| ≤ 2
        rw [abs_le]; constructor <;> linarith
    · refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Fin.sum_univ_three, V, Matrix.cons_val]
      ring
  have V1 : rho μ (H3 0) (V 0) = -1 := by
    show rho μ (H3 0) (ind (A (1 / 10))) = -1
    rw [rho_ind (H3_zero 0) (H3_one 0), vF]; norm_num [H3, hh]
  have V2 : rho μ (H3 1) (V 1) = 1 / 2 := by
    show rho μ (H3 1) (ind (A (3 / 10))) = 1 / 2
    rw [rho_ind (H3_zero 1) (H3_one 1), vD]; norm_num [H3, hh]
  have V3 : rho μ (H3 2) (V 2) = -1 := by
    show rho μ (H3 2) (fun ω => -ind (A (1 / 10)) ω - ind (A (3 / 10)) ω) = -1
    rw [rho_neg_two (H3_zero 2) (H3_one 2) hFD (mA _) (mA _), vF, vD]; norm_num [H3, hh]
  -- second allocation
  let R : Fin 3 → Ω → ℝ := ![ind (A (1 / 20)), fun ω => -ind ∅ ω - ind (A (1 / 20)) ω, fun _ => 0]
  have aR : IsAllocation μ (fun _ => 0) R := by
    constructor
    · intro i
      fin_cases i
      · exact memLp_of_bdd (measurable_ind (mA _)) 1 (bd _)
      · refine memLp_of_bdd ((measurable_ind MeasurableSet.empty).neg.sub
          (measurable_ind (mA _))) 1 ?_
        intro ω
        have q1 := ind_nonneg (A (1 / 20)) ω
        have q3 := ind_le_one (A (1 / 20)) ω
        show |-ind ∅ ω - ind (A (1 / 20)) ω| ≤ 1
        rw [ind_not (notMem_empty ω), abs_le]; constructor <;> linarith
      · exact memLp_of_bdd (Y := fun _ => (0 : ℝ)) measurable_const 0 (fun ω => by simp)
    · refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Fin.sum_univ_three, R, Matrix.cons_val, ind_not (notMem_empty ω)]
      ring
  have R1 : rho μ (H3 0) (R 0) = 1 / 2 := by
    show rho μ (H3 0) (ind (A (1 / 20))) = 1 / 2
    rw [rho_ind (H3_zero 0) (H3_one 0), vO]; norm_num [H3, hh]
  have R2 : rho μ (H3 1) (R 1) = -2 := by
    show rho μ (H3 1) (fun ω => -ind ∅ ω - ind (A (1 / 20)) ω) = -2
    rw [rho_neg_two (H3_zero 1) (H3_one 1) (empty_subset _) MeasurableSet.empty (mA _), vO,
      measureReal_empty]; norm_num [H3, hh]
  have R3 : rho μ (H3 2) (R 2) = 0 := rho_zero 2
  by_contra hcon
  push Not at hcon
  have k1 := hcon V aV
  have k2 := hcon R aR
  rw [Fin.sum_univ_three, V1, V2, V3] at k1
  rw [Fin.sum_univ_three, R1, R2, R3] at k2
  have w0 := hw 0
  have w1 := hw 1
  have w2 := hw 2
  apply hw0
  funext i
  fin_cases i
  · show w 0 = 0
    linarith
  · show w 1 = 0
    linarith
  · show w 2 = 0
    linarith

/-- **Answer to the question of Lauzier, Lin and Wang: no.** On every probability space that
carries a uniform random variable `U` there are three distortion functions of bounded variation
with `h i 0 = h i 1 = 0` such that, for the total risk 0, the zero allocation is Pareto optimal,
but for no weights `w ≥ 0`, not all zero, does it attain the infimum of the weighted sum. -/
theorem pareto_without_weights [IsProbabilityMeasure μ] {U : Ω → ℝ} (mU : Measurable U)
    (hU : ∀ p ∈ Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ p} = p) :
    ∃ h : Fin 3 → ℝ → ℝ,
      (∀ i, h i 0 = 0 ∧ h i 1 = 0 ∧ BoundedVariationOn (h i) (Icc 0 1)) ∧
      ParetoOptimal μ h (fun _ => 0) (fun _ _ => 0) ∧
      ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 →
        ¬ WeightedOptimal μ h w (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨H3, fun i => ⟨H3_zero i, H3_one i, H3_bv i⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i; exact memLp_of_bdd measurable_const 0 (fun ω => by simp)
  · exact Filter.Eventually.of_forall fun ω => by simp
  · intro Z hZ hle i
    rw [rho_zero]
    exact no_improvement Z hZ (fun j => (hle j).trans (rho_zero j).le) i
  · intro w hw hw0 hopt
    obtain ⟨Z, hZ, hneg⟩ := weights_fail mU hU hw hw0
    have := hopt.2 ⟨Z, hZ, rfl⟩
    simp only [rho_zero, mul_zero, Finset.sum_const_zero] at this
    linarith

/-- The same on the unit interval with Lebesgue measure. -/
theorem pareto_without_weights_unit_interval :
    ∃ h : Fin 3 → ℝ → ℝ,
      (∀ i, h i 0 = 0 ∧ h i 1 = 0 ∧ BoundedVariationOn (h i) (Icc 0 1)) ∧
      ParetoOptimal (volume.restrict (Icc (0 : ℝ) 1)) h (fun _ => 0) (fun _ _ => 0) ∧
      ∀ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 →
        ¬ WeightedOptimal (volume.restrict (Icc (0 : ℝ) 1)) h w (fun _ => 0) (fun _ _ => 0) := by
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  refine pareto_without_weights (U := id) measurable_id ?_
  intro p hp
  have : {ω : ℝ | id ω ≤ p} ∩ Icc 0 1 = Icc 0 p := by
    ext x; simp only [id, mem_inter_iff, mem_setOf_eq, mem_Icc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a⟩
    · rintro ⟨a, b⟩; exact ⟨b, a, b.trans hp.2⟩
  rw [Measure.real, Measure.restrict_apply (measurableSet_le measurable_id measurable_const), this,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hp.1])]
  ring

end RiskSharing

#print axioms RiskSharing.pareto_without_weights
#print axioms RiskSharing.pareto_without_weights_unit_interval
