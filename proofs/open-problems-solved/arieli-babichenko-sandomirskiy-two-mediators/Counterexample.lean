import Mathlib

/-!
# Full Formal Disproof: Finite Signals Do Not Suffice for Two Mediators and a Binary State

Formalizes a complete counterexample to the open question of:
Itai Arieli, Yakov Babichenko, and Fedor Sandomirskiy (2022),
*Bayesian Persuasion with Mediators*, `arXiv:2203.04285v2 [econ.TH]`, Section 5, p. 17:
> "What is the minimal number of signals sufficient for optimal persuasion with $n \ge 2$ mediators?
> We do not know even whether a finite number of signals is sufficient for two mediators and a binary state."

## Formulation (Theorem 4.2, p. 13; Appendix B, footnote 8, p. 23; Assumption 2.1, p. 7)
Using the paper's characterisation in Theorem 4.2 (with `Δ(Ω) ≅ [0, 1]` for binary state `Ω = {0, 1}`):
- `IsProb01 μ` : `μ` is a Borel probability measure on `ℝ` with `μ ([0, 1]ᶜ) = 0`.
- `HasMean μ p` : `∫ q, q ∂μ = p`.
- `IsMPC ν μ` : `ν ≼ μ` in the convex order, defined by
  `∀ φ : ℝ → ℝ, ConvexOn ℝ [0, 1] φ → ContinuousOn φ [0, 1] → ∫ φ dν ≤ ∫ φ dμ`
  (paper Appendix B, footnote 8, p. 23).
- `M2 v2` : `{μ | IsProb01 μ ∧ ∀ ν, IsProb01 ν → IsMPC ν μ → ∫ v2 dν ≤ ∫ v2 dμ}`.
- `M1 v1 v2` : `{μ ∈ M2 v2 | ∀ ν ∈ M2 v2, IsMPC ν μ → ∫ v1 dν ≤ ∫ v1 dμ}`.

## Main Theorem (`counterexample_two_mediators_binary_state`)
There exist `p ∈ (0, 1)`, continuous `v1, v2 : ℝ → ℝ`, bounded upper semicontinuous `vS : ℝ → ℝ`,
and a countably supported Borel probability measure `μStar ∈ M1 v1 v2` with mean `p` such that:
1. For every `μ ∈ M1 v1 v2` with mean `p`, `∫ vS dμ ≤ ∫ vS dμStar`
   (so `μStar` attains the supremum of `E[vS]` over all Borel probabilities in `M1 v1 v2` with mean `p`).
2. For every finitely supported `μ ∈ M1 v1 v2` with mean `p`, `∫ vS dμ < ∫ vS dμStar`
   (strictly worse).

Sequence indexing is 0-based (`k : ℕ` corresponds to paper index `k + 1 ≥ 1`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

noncomputable section

namespace TwoMediatorsCounterexample

/-! ### 1. Model definitions (Theorem 4.2 characterisation) -/

/-- The belief space `[0, 1]` for a binary state. -/
def I01 : Set ℝ := Set.Icc (0 : ℝ) 1

/-- A Borel probability measure on `ℝ` supported in `[0, 1]`. -/
def IsProb01 (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ I01ᶜ = 0

/-- Mean (barycentre) of a measure equals `p`. -/
def HasMean (μ : Measure ℝ) (p : ℝ) : Prop :=
  ∫ q, q ∂μ = p

/-- Mean-preserving contraction (`ν ≼ μ`), defined via convex continuous test functions on `[0, 1]`
    (Appendix B, footnote 8, p. 23 of `arXiv:2203.04285v2`). -/
def IsMPC (ν μ : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ I01 φ → ContinuousOn φ I01 → ∫ q, φ q ∂ν ≤ ∫ q, φ q ∂μ

/-- `M₂` from Theorem 4.2 (p. 13). -/
def M2 (v2 : ℝ → ℝ) : Set (Measure ℝ) :=
  {μ | IsProb01 μ ∧ ∀ ν, IsProb01 ν → IsMPC ν μ → ∫ q, v2 q ∂ν ≤ ∫ q, v2 q ∂μ}

/-- `M₁` from Theorem 4.2 (p. 13). -/
def M1 (v1 v2 : ℝ → ℝ) : Set (Measure ℝ) :=
  {μ ∈ M2 v2 | ∀ ν ∈ M2 v2, IsMPC ν μ → ∫ q, v1 q ∂ν ≤ ∫ q, v1 q ∂μ}

/-- A measure has finite support if its mass is concentrated on a finite set. -/
def HasFiniteSupport (μ : Measure ℝ) : Prop :=
  ∃ S : Finset ℝ, μ (S : Set ℝ)ᶜ = 0

/-! ### 2. General measure-theory helpers on `[0, 1]` -/

lemma isProb01_ae_mem {μ : Measure ℝ} (hμ : IsProb01 μ) : ∀ᵐ q ∂μ, q ∈ I01 := by
  exact ae_iff.mpr hμ.2

lemma isProb01_integrable_of_continuousOn {μ : Measure ℝ} (hμ : IsProb01 μ)
    {f : ℝ → ℝ} (hf : ContinuousOn f I01) : Integrable f μ := by
  have : IsProbabilityMeasure μ := hμ.1
  have hcomp : IsCompact I01 := isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f μ := by
    have hres : μ.restrict I01 = μ := Measure.restrict_eq_self_of_ae_mem (isProb01_ae_mem hμ)
    rw [← hres]
    exact hf.aestronglyMeasurable isClosed_Icc.measurableSet
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [isProb01_ae_mem hμ] with q hq
  exact hC q hq

lemma isProb01_integrable_of_bounded_measurable {μ : Measure ℝ} (hμ : IsProb01 μ)
    {f : ℝ → ℝ} (hm : Measurable f) (C : ℝ) (hC : ∀ q ∈ I01, ‖f q‖ ≤ C) : Integrable f μ := by
  have : IsProbabilityMeasure μ := hμ.1
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [isProb01_ae_mem hμ] with q hq
  exact hC q hq

lemma isMPC_refl (μ : Measure ℝ) : IsMPC μ μ :=
  fun _ _ _ => le_rfl

lemma isMPC_mean {ν μ : Measure ℝ} (h : IsMPC ν μ) : ∫ q, q ∂ν = ∫ q, q ∂μ := by
  have h1 := h id (convexOn_id (convex_Icc 0 1)) continuous_id.continuousOn
  have hneg_conv : ConvexOn ℝ I01 (fun q => -q) := (concaveOn_id (convex_Icc 0 1)).neg
  have h2 := h (fun q => -q) hneg_conv continuous_id.neg.continuousOn
  have h1' : ∫ q, q ∂ν ≤ ∫ q, q ∂μ := h1
  have h2' : -(∫ q, q ∂ν) ≤ -(∫ q, q ∂μ) := by
    have := integral_neg (μ := ν) (fun q : ℝ => q)
    have := integral_neg (μ := μ) (fun q : ℝ => q)
    linarith
  linarith

lemma isMPC_support_upper {ν μ : Measure ℝ} (hν : IsProb01 ν) (hμ : IsProb01 μ)
    (h : IsMPC ν μ) {b : ℝ} (hμb : ∀ᵐ q ∂μ, q ≤ b) :
    ν (Set.Ioi b) = 0 := by
  have : IsProbabilityMeasure ν := hν.1
  have : IsProbabilityMeasure μ := hμ.1
  let φ : ℝ → ℝ := fun q => max (q - b) 0
  have hconv : ConvexOn ℝ I01 φ := by
    refine ConvexOn.sup ?_ (convexOn_const 0 (convex_Icc 0 1))
    exact (convexOn_id (convex_Icc 0 1)).sub (concaveOn_const b (convex_Icc 0 1))
  have hcont : ContinuousOn φ I01 := by
    exact ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  have hle : ∫ q, φ q ∂ν ≤ ∫ q, φ q ∂μ := h φ hconv hcont
  have hμ0 : ∫ q, φ q ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hμb] with q hq
    exact max_eq_right (by linarith)
  rw [hμ0] at hle
  have hnn : 0 ≤ᵐ[ν] φ := ae_of_all _ (fun q => le_max_right _ _)
  have hν0 : ∫ q, φ q ∂ν = 0 := le_antisymm hle (integral_nonneg_of_ae hnn)
  have hint : Integrable φ ν := isProb01_integrable_of_continuousOn hν hcont
  have hae : φ =ᵐ[ν] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hν0
  have hsub : Set.Ioi b ⊆ {q | φ q ≠ 0} := by
    intro q hq
    show max (q - b) 0 ≠ 0
    have : 0 < q - b := by linarith [Set.mem_Ioi.mp hq]
    linarith [le_max_left (q - b) 0]
  exact measure_mono_null hsub (ae_iff.mp hae)

/-- Price-function lemma for `M₂`: if `φ` is convex and continuous on `[0, 1]`,
    `v ≤ φ` on `[0, 1]`, and `v = φ` `μ`-a.e., then `μ ∈ M2 v`. -/
lemma mem_M2_of_price {v φ : ℝ → ℝ} {μ : Measure ℝ}
    (hμ : IsProb01 μ)
    (hconv : ConvexOn ℝ I01 φ) (hcont : ContinuousOn φ I01)
    (hv_meas : Measurable v) (hv_bdd : ∃ C, ∀ q ∈ I01, ‖v q‖ ≤ C)
    (hle : ∀ q ∈ I01, v q ≤ φ q)
    (heq : ∀ᵐ q ∂μ, v q = φ q) :
    μ ∈ M2 v := by
  refine ⟨hμ, fun ν hν hmpc => ?_⟩
  obtain ⟨C, hC⟩ := hv_bdd
  have hvν : Integrable v ν := isProb01_integrable_of_bounded_measurable hν hv_meas C hC
  have hφν : Integrable φ ν := isProb01_integrable_of_continuousOn hν hcont
  have h1 : ∫ q, v q ∂ν ≤ ∫ q, φ q ∂ν := by
    refine integral_mono_ae hvν hφν ?_
    filter_upwards [isProb01_ae_mem hν] with q hq
    exact hle q hq
  have h2 : ∫ q, φ q ∂ν ≤ ∫ q, φ q ∂μ := hmpc φ hconv hcont
  have h3 : ∫ q, φ q ∂μ = ∫ q, v q ∂μ :=
    integral_congr_ae (heq.mono (fun _ h => h.symm))
  linarith

/-- Price-function upper bound for `M₁`: if `φ` is convex continuous on `[0, 1]`,
    `v1 ≤ φ` `ν`-a.e., and `∫ φ dμ = ∫ v1 dμ`, then `∫ v1 dν ≤ ∫ v1 dμ`. -/
lemma integral_le_of_price {v1 φ : ℝ → ℝ} {ν μ : Measure ℝ}
    (hν : IsProb01 ν)
    (hconv : ConvexOn ℝ I01 φ) (hcont : ContinuousOn φ I01)
    (hv1_int : Integrable v1 ν)
    (hmpc : IsMPC ν μ)
    (hle : ∀ᵐ q ∂ν, v1 q ≤ φ q)
    (heq : ∫ q, φ q ∂μ = ∫ q, v1 q ∂μ) :
    ∫ q, v1 q ∂ν ≤ ∫ q, v1 q ∂μ := by
  have hφν : Integrable φ ν := isProb01_integrable_of_continuousOn hν hcont
  calc ∫ q, v1 q ∂ν ≤ ∫ q, φ q ∂ν := integral_mono_ae hv1_int hφν hle
    _ ≤ ∫ q, φ q ∂μ := hmpc φ hconv hcont
    _ = ∫ q, v1 q ∂μ := heq

/-- General Jensen inequality for a finite nonzero measure `τ` supported in `[0, 1]`
    with barycentre `x₀ ∈ [0, 1]` and a continuous convex function `φ` on `[0, 1]`. -/
lemma jensen_finite_measure {τ : Measure ℝ} [IsFiniteMeasure τ]
    (hτ0 : τ I01ᶜ = 0) {x0 : ℝ} (hx0 : x0 ∈ I01)
    (hbary : ∫ q, (q - x0) ∂τ = 0)
    {φ : ℝ → ℝ} (hconv : ConvexOn ℝ I01 φ) (hcont : ContinuousOn φ I01) :
    (τ Set.univ).toReal * φ x0 ≤ ∫ q, φ q ∂τ := by
  by_cases hm : (τ Set.univ).toReal = 0
  · simp [hm]
    have hτz : τ = 0 := by
      have : τ Set.univ = 0 := by
        have hfin : τ Set.univ ≠ ⊤ := measure_ne_top τ Set.univ
        exact (ENNReal.toReal_eq_zero_iff (τ Set.univ)).mp hm |>.resolve_right hfin
      exact Measure.measure_univ_eq_zero.mp this
    simp [hτz]
  · have hm_pos : 0 < (τ Set.univ).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm)
    let μ := (τ Set.univ)⁻¹ • τ
    have hμ_prob : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, smul_apply, smul_eq_mul]
      have h0 : τ Set.univ ≠ 0 := by
        intro hz; exact hm (by simp [hz])
      exact ENNReal.inv_mul_cancel h0 (measure_ne_top τ Set.univ)
    have hμ_prob01 : IsProb01 μ := ⟨hμ_prob, by simp [μ, hτ0]⟩
    have hμ_mem : ∀ᵐ q ∂μ, q ∈ I01 := ae_iff.mpr hμ_prob01.2
    have hmean : ∫ q, q ∂μ = x0 := by
      have hsub : ∫ q, (q - x0) ∂μ = 0 := by
        simp [μ, integral_smul_measure, hbary]
      have hid_int : Integrable id μ :=
        isProb01_integrable_of_continuousOn hμ_prob01 continuous_id.continuousOn
      have hconst_int : Integrable (fun _ : ℝ => x0) μ := integrable_const x0
      have : ∫ q, q ∂μ - ∫ _, x0 ∂μ = 0 := by
        have := integral_sub hid_int hconst_int
        simpa [id] using this.symm.trans hsub
      simp at this
      linarith
    have hj := hconv.map_integral_le hcont isClosed_Icc hμ_mem
      (isProb01_integrable_of_continuousOn hμ_prob01 continuous_id.continuousOn)
      (isProb01_integrable_of_continuousOn hμ_prob01 hcont)
    rw [hmean] at hj
    have hsmul : ∫ q, φ q ∂μ = (τ Set.univ).toReal⁻¹ * ∫ q, φ q ∂τ := by
      simp [μ, integral_smul_measure, ENNReal.toReal_inv]
    rw [hsmul] at hj
    have := mul_le_mul_of_nonneg_left hj (le_of_lt hm_pos)
    field_simp [ne_of_gt hm_pos] at this
    exact this

/-- Elementary barycentre-merge contraction: replace `τ := α • μ.restrict A + β • μ.restrict B`
    (with `0 ≤ α ≤ 1`, `0 ≤ β ≤ 1`, `A, B` disjoint measurable) by a point mass at `x0 ∈ [0, 1]`
    having the same barycentre (`∫ (q - x0) dτ = 0`). The resulting measure is a probability
    measure supported in `[0, 1]` and a mean-preserving contraction of `μ`. -/
lemma merge_isProb01_and_isMPC {μ : Measure ℝ} (hμ : IsProb01 μ)
    {A B : Set ℝ} (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hdisj : Disjoint A B)
    {α β x0 : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hx0 : x0 ∈ I01)
    (hbary : α * ∫ q in A, (q - x0) ∂μ + β * ∫ q in B, (q - x0) ∂μ = 0) :
    let τ := ENNReal.ofReal α • μ.restrict A + ENNReal.ofReal β • μ.restrict B
    let rem := ENNReal.ofReal (1 - α) • μ.restrict A + ENNReal.ofReal (1 - β) • μ.restrict B +
               μ.restrict (A ∪ B)ᶜ
    let ν := rem + (τ Set.univ) • Measure.dirac x0
    IsProb01 ν ∧ IsMPC ν μ ∧
    (∀ f : ℝ → ℝ, Integrable f μ →
      ∫ q, f q ∂ν =
        (1 - α) * ∫ q in A, f q ∂μ + (1 - β) * ∫ q in B, f q ∂μ +
        ∫ q in (A ∪ B)ᶜ, f q ∂μ + (τ Set.univ).toReal * f x0) := by
  have : IsProbabilityMeasure μ := hμ.1
  intro τ rem ν
  have hdecomp : τ + rem = μ := by
    ext E hE
    simp only [τ, rem, add_apply, smul_apply, smul_eq_mul,
      Measure.restrict_apply hE]
    have hA : ENNReal.ofReal α * μ (E ∩ A) + ENNReal.ofReal (1 - α) * μ (E ∩ A) = μ (E ∩ A) := by
      rw [← add_mul, ← ENNReal.ofReal_add hα0 (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul]
    have hB : ENNReal.ofReal β * μ (E ∩ B) + ENNReal.ofReal (1 - β) * μ (E ∩ B) = μ (E ∩ B) := by
      rw [← add_mul, ← ENNReal.ofReal_add hβ0 (by linarith), add_sub_cancel, ENNReal.ofReal_one, one_mul]
    have hU : μ (E ∩ A) + μ (E ∩ B) + μ (E ∩ (A ∪ B)ᶜ) = μ E := by
      have hd1 : Disjoint (E ∩ A) (E ∩ B) := hdisj.mono Set.inter_subset_right Set.inter_subset_right
      have hu : (E ∩ A) ∪ (E ∩ B) = E ∩ (A ∪ B) := by ext q; simp [and_or_left]
      rw [← measure_union hd1 (hE.inter hBm), hu]
      have hd2 : Disjoint (E ∩ (A ∪ B)) (E ∩ (A ∪ B)ᶜ) :=
        disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right
      rw [← measure_union hd2 (hE.inter (hAm.union hBm).compl)]
      congr 1; ext q; simp; tauto
    calc (ENNReal.ofReal α * μ (E ∩ A) + ENNReal.ofReal β * μ (E ∩ B)) +
          (ENNReal.ofReal (1 - α) * μ (E ∩ A) + ENNReal.ofReal (1 - β) * μ (E ∩ B) +
            μ (E ∩ (A ∪ B)ᶜ))
        = (ENNReal.ofReal α * μ (E ∩ A) + ENNReal.ofReal (1 - α) * μ (E ∩ A)) +
          (ENNReal.ofReal β * μ (E ∩ B) + ENNReal.ofReal (1 - β) * μ (E ∩ B)) +
          μ (E ∩ (A ∪ B)ᶜ) := by ring
      _ = μ (E ∩ A) + μ (E ∩ B) + μ (E ∩ (A ∪ B)ᶜ) := by rw [hA, hB]
      _ = μ E := hU
  have hτ_fin : IsFiniteMeasure τ := by
    refine ⟨?_⟩
    have hle : τ ≤ τ + rem := Measure.le_add_right le_rfl
    calc τ Set.univ ≤ (τ + rem) Set.univ := hle Set.univ
      _ = μ Set.univ := by rw [hdecomp]
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hrem_fin : IsFiniteMeasure rem := by
    refine ⟨?_⟩
    have hle : rem ≤ τ + rem := Measure.le_add_left le_rfl
    calc rem Set.univ ≤ (τ + rem) Set.univ := hle Set.univ
      _ = μ Set.univ := by rw [hdecomp]
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hτ_supp : τ I01ᶜ = 0 := by
    have hle : τ ≤ τ + rem := Measure.le_add_right le_rfl
    have : τ I01ᶜ ≤ (τ + rem) I01ᶜ := hle I01ᶜ
    rw [hdecomp, hμ.2] at this
    exact le_antisymm this bot_le
  have hrem_supp : rem I01ᶜ = 0 := by
    have hle : rem ≤ τ + rem := Measure.le_add_left le_rfl
    have : rem I01ᶜ ≤ (τ + rem) I01ᶜ := hle I01ᶜ
    rw [hdecomp, hμ.2] at this
    exact le_antisymm this bot_le
  have hν_prob : IsProb01 ν := by
    constructor
    · constructor
      simp only [ν, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      have h1 : rem Set.univ + τ Set.univ = μ Set.univ := by
        rw [add_comm]; exact (add_apply τ rem Set.univ).symm.trans (by rw [hdecomp])
      rw [h1, measure_univ]
    · have h1 : ν I01ᶜ = rem I01ᶜ + τ Set.univ * Measure.dirac x0 I01ᶜ := by
        simp only [ν, add_apply, smul_apply, smul_eq_mul]
      rw [h1, hrem_supp, zero_add]
      have hdir : Measure.dirac x0 I01ᶜ = 0 := by
        have hm : MeasurableSet I01ᶜ := isClosed_Icc.measurableSet.compl
        rw [Measure.dirac_apply' _ hm]
        simp [hx0]
      simp [hdir]
  have hτ_bary : ∫ q, (q - x0) ∂τ = 0 := by
    have h1 : Integrable (fun q => q - x0) (μ.restrict A) :=
      (isProb01_integrable_of_continuousOn hμ (continuous_id.sub continuous_const).continuousOn).restrict
    have h2 : Integrable (fun q => q - x0) (μ.restrict B) :=
      (isProb01_integrable_of_continuousOn hμ (continuous_id.sub continuous_const).continuousOn).restrict
    simp only [τ, integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
      (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal hβ0, smul_eq_mul]
    exact hbary
  have hν_mpc : IsMPC ν μ := by
    intro φ hconv hcont
    have hφμ : Integrable φ μ := isProb01_integrable_of_continuousOn hμ hcont
    have hφτ : Integrable φ τ := hφμ.mono_measure (by rw [← hdecomp]; exact Measure.le_add_right le_rfl)
    have hφrem : Integrable φ rem := hφμ.mono_measure (by rw [← hdecomp]; exact Measure.le_add_left le_rfl)
    have hφd : Integrable φ (τ Set.univ • Measure.dirac x0) :=
      (integrable_dirac (by norm_num)).smul_measure (measure_ne_top τ Set.univ)
    have hμeq : ∫ q, φ q ∂μ = ∫ q, φ q ∂τ + ∫ q, φ q ∂rem := by
      rw [← hdecomp, integral_add_measure hφτ hφrem]
    have hνeq : ∫ q, φ q ∂ν = ∫ q, φ q ∂rem + (τ Set.univ).toReal * φ x0 := by
      simp only [ν, integral_add_measure hφrem hφd, integral_smul_measure, integral_dirac,
        smul_eq_mul]
    rw [hμeq, hνeq]
    linarith [jensen_finite_measure hτ_supp hx0 hτ_bary hconv hcont]
  have hν_int : ∀ f : ℝ → ℝ, Integrable f μ →
      ∫ q, f q ∂ν =
        (1 - α) * ∫ q in A, f q ∂μ + (1 - β) * ∫ q in B, f q ∂μ +
        ∫ q in (A ∪ B)ᶜ, f q ∂μ + (τ Set.univ).toReal * f x0 := by
    intro f hf
    have hfA : Integrable f (ENNReal.ofReal (1 - α) • μ.restrict A) :=
      hf.restrict.smul_measure ENNReal.ofReal_ne_top
    have hfB : Integrable f (ENNReal.ofReal (1 - β) • μ.restrict B) :=
      hf.restrict.smul_measure ENNReal.ofReal_ne_top
    have hfC : Integrable f (μ.restrict (A ∪ B)ᶜ) := hf.restrict
    have hfrem : Integrable f rem := (hfA.add_measure hfB).add_measure hfC
    have hfd : Integrable f (τ Set.univ • Measure.dirac x0) :=
      (integrable_dirac (by norm_num)).smul_measure (measure_ne_top τ Set.univ)
    simp only [ν, rem, integral_add_measure hfrem hfd,
      integral_add_measure (hfA.add_measure hfB) hfC,
      integral_add_measure hfA hfB,
      integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - α by linarith),
      ENNReal.toReal_ofReal (show 0 ≤ 1 - β by linarith),
      smul_eq_mul]
  exact ⟨hν_prob, hν_mpc, hν_int⟩

/-! ### 3. Explicit counterexample parameters -/

/-- Prior probability `p = 3/20 = 0.15`. -/
def p : ℝ := 3 / 20

/-- Deviation gap `t k = (1/5) * (1/2)^(k+1)`. -/
def t (k : ℕ) : ℝ := (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)

/-- Support point `y k = 3/4 + t k` (strictly decreasing to `3/4`). -/
def y (k : ℕ) : ℝ := 3 / 4 + t k

/-- Optimal weight `w k = (1/20) * (1/2)^(k+1)`. -/
def w (k : ℕ) : ℝ := (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)

/-- Optimal weight on `1/2`: `wHalf = 131/600`. -/
def wHalf : ℝ := 131 / 600

/-- Optimal weight on `0`: `wZero = 439/600`. -/
def wZero : ℝ := 439 / 600

/-- Upper branch of `v₁`: `v1Hi q = (q - 3/4)²`. -/
def v1Hi (q : ℝ) : ℝ := (q - 3 / 4) ^ 2

/-- Second mediator's five-piece continuous piecewise linear utility `v₂`:
    `(0,0) → (9/25,0) → (1/2,1) → (3/5,0) → (3/4,37/20) → (1,87/20)`. -/
def v2 (q : ℝ) : ℝ :=
  if q ≤ 9 / 25 then 0
  else if q ≤ 1 / 2 then (50 / 7 : ℝ) * (q - 9 / 25)
  else if q ≤ 3 / 5 then 1 - 10 * (q - 1 / 2)
  else if q ≤ 3 / 4 then (37 / 3 : ℝ) * (q - 3 / 5)
  else 10 * q - 113 / 20

/-- Threshold compatibility map `xOfY q = (4q - 113/40) / (10q - 133/20)`. -/
def xOfY (q : ℝ) : ℝ := (4 * q - 113 / 40) / (10 * q - 133 / 20)

/-- Limit threshold `xInf = xOfY (3/4) = 7/34`. -/
def xInf : ℝ := 7 / 34

/-- Threshold sequence `x 0 = 9/25`, `x (j+1) = xOfY (y j)`. -/
def x : ℕ → ℝ
  | 0 => 9 / 25
  | j + 1 => xOfY (y j)

/-- Exact tail sum `∑_{k ≥ j} v1Hi (y k) * w k = (2/875) * (1/8)^(j+1)`. -/
def num (j : ℕ) : ℝ := (2 / 875 : ℝ) * (1 / 8 : ℝ) ^ (j + 1)

/-- Exact remaining mean `p - ∑_{k < j} y k * w k`. -/
def den (j : ℕ) : ℝ :=
  p - (3 / 80 : ℝ) * (1 - (1 / 2 : ℝ) ^ j) - (1 / 300 : ℝ) * (1 - (1 / 4 : ℝ) ^ j)

/-- Required slope `s j = num j / den j` at threshold `x j`. -/
def s (j : ℕ) : ℝ := num j / den j

/-- Crossing point `qStar j ∈ (y j, y (j-1))` for `j ≥ 1`. -/
def qStar (j : ℕ) : ℝ := y (j - 1) - s j * y j / t j

/-- Midpoint threshold `m j = xOfY (qStar j) ∈ (x (j+1), x j)` for `j ≥ 1`. -/
def m (j : ℕ) : ℝ := xOfY (qStar j)

/-- Middle slope of the convex price function `π_j` on `[y j, y (j-1)]` for `j ≥ 1`. -/
def midSlope (j : ℕ) : ℝ := (v1Hi (y (j - 1)) - s j * y j) / (y (j - 1) - y j)

/-- Convex price function `π_j` for `j ≥ 1` (and `π_0 q = s 0 * q`). -/
def piFun (j : ℕ) (q : ℝ) : ℝ :=
  if j = 0 then s 0 * q
  else if q ≤ y j then s j * q
  else if q ≤ y (j - 1) then s j * y j + midSlope j * (q - y j)
  else v1Hi q

/-- Dual multiplier `λ_j = (1/2)^(j+1)` for `j ≥ 0`. -/
def lam (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

/-- The optimal countable support `K = {0, 1/2, 3/4} ∪ {y k | k : ℕ}`. -/
def K : Set ℝ := {0, 1 / 2, 3 / 4} ∪ Set.range y

/-! ### 4. Algebraic & analytic properties of the parameters -/

lemma t_pos (k : ℕ) : 0 < t k := by unfold t; positivity

lemma t_succ (k : ℕ) : t (k + 1) = t k / 2 := by unfold t; ring

lemma t_pred {j : ℕ} (hj : 1 ≤ j) : t (j - 1) = 2 * t j := by
  have : t j = t (j - 1) / 2 := by
    have h := t_succ (j - 1)
    rwa [Nat.sub_add_cancel hj] at h
  linarith

lemma y_gt_three_fourths (k : ℕ) : (3 / 4 : ℝ) < y k := by
  unfold y; linarith [t_pos k]

lemma y_le_seventeen_twentieths (k : ℕ) : y k ≤ 17 / 20 := by
  unfold y t
  have h : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := by ring
  linarith

lemma y_mem_I01 (k : ℕ) : y k ∈ I01 :=
  ⟨by linarith [y_gt_three_fourths k], by linarith [y_le_seventeen_twentieths k]⟩

lemma y_strictAnti : StrictAnti y := by
  intro a b hab
  unfold y t
  have h : (1 / 2 : ℝ) ^ (b + 1) < (1 / 2 : ℝ) ^ (a + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

lemma y_pred_sub {j : ℕ} (hj : 1 ≤ j) : y (j - 1) - y j = t j := by
  unfold y; rw [t_pred hj]; ring

lemma y_pred_sub_three_fourths {j : ℕ} (hj : 1 ≤ j) : y (j - 1) - 3 / 4 = 2 * t j := by
  unfold y; rw [t_pred hj]; ring

lemma v1Hi_y (k : ℕ) : v1Hi (y k) = (t k) ^ 2 := by unfold v1Hi y; ring

lemma v2_continuous : Continuous v2 := by
  unfold v2
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · continuity
    · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
      · continuity
      · refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
        · continuity
        · continuity
        · intro q hq; simp [hq]; norm_num
      · intro q hq; simp [hq]; norm_num
    · intro q hq; simp [hq]; norm_num
  · intro q hq; simp [hq]; norm_num

lemma v2_zero {q : ℝ} (hq : q ≤ 9 / 25) : v2 q = 0 := by
  unfold v2; simp [hq]

lemma v2_mid {q : ℝ} (hq1 : 9 / 25 < q) (hq2 : q ≤ 1 / 2) :
    v2 q = (50 / 7 : ℝ) * (q - 9 / 25) := by
  unfold v2; split_ifs <;> linarith

lemma v2_half : v2 (1 / 2) = 1 := by unfold v2; norm_num

lemma v2_seg3 {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q ≤ 3 / 5) :
    v2 q = 1 - 10 * (q - 1 / 2) := by
  unfold v2; split_ifs <;> linarith

lemma v2_seg4 {q : ℝ} (hq1 : 3 / 5 < q) (hq2 : q ≤ 3 / 4) :
    v2 q = (37 / 3 : ℝ) * (q - 3 / 5) := by
  unfold v2; split_ifs <;> linarith

lemma v2_seg5 {q : ℝ} (hq : 3 / 4 < q) : v2 q = 10 * q - 113 / 20 := by
  unfold v2; split_ifs <;> linarith

lemma v2_three_fourths : v2 (3 / 4) = 37 / 20 := by unfold v2; norm_num

lemma v2_seg5_ge {q : ℝ} (hq : 3 / 4 ≤ q) : v2 q = 10 * q - 113 / 20 := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [v2_three_fourths]; norm_num
  · exact v2_seg5 hlt

lemma xOfY_three_fourths : xOfY (3 / 4) = xInf := by unfold xOfY xInf; norm_num

lemma xInf_gt_p : p < xInf := by unfold p xInf; norm_num

lemma xOfY_strictMonoOn : StrictMonoOn xOfY (Set.Icc (3 / 4 : ℝ) 1) := by
  intro a ha b hb hab
  unfold xOfY
  have hda : 0 < 10 * a - 133 / 20 := by linarith [ha.1]
  have hdb : 0 < 10 * b - 133 / 20 := by linarith [hb.1]
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith

lemma xOfY_gt_xInf {q : ℝ} (hq1 : 3 / 4 < q) (hq2 : q ≤ 1) : xInf < xOfY q := by
  rw [← xOfY_three_fourths]
  exact xOfY_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨le_of_lt hq1, hq2⟩ hq1

lemma xOfY_le_x0 {q : ℝ} (hq1 : 3 / 4 ≤ q) (hq2 : q ≤ 17 / 20) : xOfY q < 9 / 25 := by
  have hle : xOfY q ≤ xOfY (17 / 20) :=
    xOfY_strictMonoOn.monotoneOn ⟨hq1, by linarith⟩ ⟨by norm_num, by norm_num⟩ hq2
  have hval : xOfY (17 / 20) < 9 / 25 := by unfold xOfY; norm_num
  linarith

lemma x_gt_xInf (j : ℕ) : xInf < x j := by
  cases j with
  | zero => unfold x xInf; norm_num
  | succ j =>
    unfold x
    exact xOfY_gt_xInf (y_gt_three_fourths j) (by linarith [y_le_seventeen_twentieths j])

lemma x_le_x0 (j : ℕ) : x j ≤ 9 / 25 := by
  cases j with
  | zero => unfold x; norm_num
  | succ j =>
    unfold x
    exact le_of_lt (xOfY_le_x0 (le_of_lt (y_gt_three_fourths j)) (y_le_seventeen_twentieths j))

lemma x_strictAnti : StrictAnti x := by
  refine strictAnti_nat_of_succ_lt ?_
  intro j
  cases j with
  | zero =>
    unfold x
    exact xOfY_le_x0 (le_of_lt (y_gt_three_fourths 0)) (y_le_seventeen_twentieths 0)
  | succ j =>
    unfold x
    exact xOfY_strictMonoOn (y_mem_I01 (j + 1) |> fun h => ⟨le_of_lt (y_gt_three_fourths (j + 1)), h.2⟩)
      (y_mem_I01 j |> fun h => ⟨le_of_lt (y_gt_three_fourths j), h.2⟩)
      (y_strictAnti (Nat.lt_succ_self j))

lemma num_pos (j : ℕ) : 0 < num j := by unfold num; positivity

lemma den_gt_lower (j : ℕ) : (131 / 1200 : ℝ) < den j := by
  unfold den p
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  have h4 : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
  linarith

lemma den_pos (j : ℕ) : 0 < den j := by linarith [den_gt_lower j]

lemma s_pos (j : ℕ) : 0 < s j := div_pos (num_pos j) (den_pos j)

lemma s_strictAnti : StrictAnti s := by
  have hstep : ∀ k : ℕ, s (k + 1) < s k := by
    intro k
    unfold s
    have hdk : 0 < den k := den_pos k
    have hdk1 : 0 < den (k + 1) := den_pos (k + 1)
    rw [div_lt_div_iff₀ hdk1 hdk]
    have hnum : num (k + 1) = num k / 8 := by unfold num; ring
    have hratio : den k / 8 < den (k + 1) := by
      have h1 : den k ≤ p := by
        unfold den
        have ha : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hb : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h2 : (131 / 1200 : ℝ) < den (k + 1) := den_gt_lower (k + 1)
      unfold p at h1; linarith
    rw [hnum]
    nlinarith [num_pos k]
  exact strictAnti_nat_of_succ_lt hstep

lemma s_le_s0 (j : ℕ) : s j ≤ s 0 :=
  s_strictAnti.antitone (Nat.zero_le j)

lemma s0_lt : s 0 < 1 / 500 := by
  unfold s num den p; norm_num

lemma s_lt_v1_div_y (j : ℕ) : s j < v1Hi (y j) / y j := by
  unfold s
  have hdj : (131 / 1200 : ℝ) < den j := den_gt_lower j
  have hdj_pos : 0 < den j := by linarith
  have hyj_pos : 0 < y j := by linarith [y_gt_three_fourths j]
  have hyj_le : y j ≤ 17 / 20 := y_le_seventeen_twentieths j
  rw [div_lt_div_iff₀ hdj_pos hyj_pos, v1Hi_y]
  unfold num t
  have hpow : (1 / 8 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
    rw [← mul_pow]; norm_num
  have hsq : ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) ^ 2 = (1 / 25 : ℝ) * (1 / 4 : ℝ) ^ (j + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
  rw [hpow, hsq]
  have h4pos : 0 < (1 / 4 : ℝ) ^ (j + 1) := by positivity
  have h2le : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := by ring
  have h2pos : 0 < (1 / 2 : ℝ) ^ (j + 1) := by positivity
  have hbound : (2 / 875 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) * y j < (1 / 25 : ℝ) * den j := by
    have h1 : (2 / 875 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) * y j ≤ (2 / 875 : ℝ) * (1 / 2) * (17 / 20) := by
      gcongr
    linarith
  nlinarith

lemma tendsto_s_zero : Tendsto s atTop (𝓝 0) := by
  have h : ∀ j : ℕ, 0 ≤ s j ∧ s j ≤ (2 / 875 : ℝ) / (131 / 1200 : ℝ) * (1 / 8 : ℝ) ^ (j + 1) := by
    intro j
    refine ⟨le_of_lt (s_pos j), ?_⟩
    unfold s num
    have hd : (131 / 1200 : ℝ) < den j := den_gt_lower j
    have h8 : 0 < (1 / 8 : ℝ) ^ (j + 1) := by positivity
    rw [mul_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine squeeze_zero (fun j => (h j).1) (fun j => (h j).2) ?_
  have hpow : Tendsto (fun j : ℕ => (1 / 8 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  simpa using hpow.const_mul ((2 / 875 : ℝ) / (131 / 1200 : ℝ))

lemma tendsto_x_xInf : Tendsto x atTop (𝓝 xInf) := by
  have ht0 : Tendsto t atTop (𝓝 0) := by
    unfold t
    have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul (1 / 5 : ℝ)
  have hy0 : Tendsto y atTop (𝓝 (3 / 4 : ℝ)) := by
    unfold y; simpa using ht0.const_add (3 / 4 : ℝ)
  have hx_cont : ContinuousAt xOfY (3 / 4) := by
    unfold xOfY
    have hnum : ContinuousAt (fun q : ℝ => 4 * q - 113 / 40) (3 / 4) :=
      (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt
    have hden : ContinuousAt (fun q : ℝ => 10 * q - 133 / 20) (3 / 4) :=
      (continuous_const.mul continuous_id |>.sub continuous_const).continuousAt
    exact hnum.div hden (by norm_num)
  have hsucc : Tendsto (fun j => x (j + 1)) atTop (𝓝 xInf) := by
    rw [← xOfY_three_fourths]
    exact hx_cont.tendsto.comp hy0
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

lemma qStar_mem_Ioo {j : ℕ} (hj : 1 ≤ j) : y j < qStar j ∧ qStar j < y (j - 1) := by
  unfold qStar
  have htj : 0 < t j := t_pos j
  have hdy : y (j - 1) - y j = t j := y_pred_sub hj
  have hs_lt : s j * y j < (t j) ^ 2 := by
    have h := s_lt_v1_div_y j
    rw [v1Hi_y] at h
    have hyj_pos : 0 < y j := by linarith [y_gt_three_fourths j]
    rwa [lt_div_iff₀ hyj_pos] at h
  constructor
  · have hdiv : s j * y j / t j < t j := by rw [div_lt_iff₀ htj]; linarith
    linarith
  · have hpos : 0 < s j * y j / t j :=
      div_pos (mul_pos (s_pos j) (by linarith [y_gt_three_fourths j])) htj
    linarith

lemma m_mem_Ioo {j : ℕ} (hj : 1 ≤ j) : x (j + 1) < m j ∧ m j < x j := by
  have ⟨h1, h2⟩ := qStar_mem_Ioo hj
  unfold m
  have hx_succ : x (j + 1) = xOfY (y j) := rfl
  have hx_j : x j = xOfY (y (j - 1)) := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega]
    rfl
  rw [hx_succ, hx_j]
  have hyj_mem : y j ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨le_of_lt (y_gt_three_fourths j), by linarith [y_le_seventeen_twentieths j]⟩
  have hyjm1_mem : y (j - 1) ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨le_of_lt (y_gt_three_fourths (j - 1)), by linarith [y_le_seventeen_twentieths (j - 1)]⟩
  have hqs_mem : qStar j ∈ Set.Icc (3 / 4 : ℝ) 1 := ⟨by linarith [hyj_mem.1], by linarith [hyjm1_mem.2]⟩
  exact ⟨xOfY_strictMonoOn hyj_mem hqs_mem h1, xOfY_strictMonoOn hqs_mem hyjm1_mem h2⟩

lemma midSlope_bounds {j : ℕ} (hj : 1 ≤ j) :
    s j ≤ midSlope j ∧ midSlope j < 2 * (y (j - 1) - 3 / 4) := by
  unfold midSlope
  have hdy : y (j - 1) - y j = t j := y_pred_sub hj
  have htm : y (j - 1) - 3 / 4 = 2 * t j := y_pred_sub_three_fourths hj
  have htj : 0 < t j := t_pos j
  have hv1jm1 : v1Hi (y (j - 1)) = 4 * (t j) ^ 2 := by unfold v1Hi; rw [htm]; ring
  rw [hdy, hv1jm1, htm]
  constructor
  · rw [le_div_iff₀ htj]
    have hlt : s j < v1Hi (y (j - 1)) / y (j - 1) := by
      calc s j < s (j - 1) := s_strictAnti (by omega)
        _ < v1Hi (y (j - 1)) / y (j - 1) := s_lt_v1_div_y (j - 1)
    have hypos : 0 < y (j - 1) := by linarith [y_gt_three_fourths (j - 1)]
    rw [lt_div_iff₀ hypos, hv1jm1] at hlt
    nlinarith
  · rw [div_lt_iff₀ htj]
    have hpos : 0 < s j * y j := mul_pos (s_pos j) (by linarith [y_gt_three_fourths j])
    linarith

/-! ### 5. Exact definition and continuity of `v₁`, `v_S` -/

/-- First mediator's utility `v₁` on `[0, 1]`. -/
def v1 (q : ℝ) : ℝ :=
  if h0 : q ≤ xInf then 0
  else if q ≤ x 1 then
    let j := Nat.find (show ∃ j : ℕ, 1 ≤ j ∧ x (j + 1) < q by
      have hlt : ∃ n : ℕ, x n < q :=
        (tendsto_x_xInf.eventually (gt_mem_nhds (not_le.mp h0))).exists
      obtain ⟨n, hn⟩ := hlt
      exact ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
    if q ≤ m j then s (j + 1) * x (j + 1) * (m j - q) / (m j - x (j + 1))
    else s j * x j * (q - m j) / (x j - m j)
  else if q ≤ x 0 then
    s 1 * x 1 + (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1)
  else if q ≤ 1 / 2 then
    s 0 * x 0 * (1 / 2 - q) / (1 / 2 - x 0)
  else if q ≤ 3 / 4 then 0
  else (q - 3 / 4) ^ 2

/-- For `q ∈ (x (j+1), x j]` with `j ≥ 1`, `v1 q` is given by the `j`-th sawtooth. -/
lemma v1_on_sawtooth {j : ℕ} (hj : 1 ≤ j) {q : ℝ} (hq1 : x (j + 1) < q) (hq2 : q ≤ x j) :
    v1 q =
      if q ≤ m j then s (j + 1) * x (j + 1) * (m j - q) / (m j - x (j + 1))
      else s j * x j * (q - m j) / (x j - m j) := by
  have hq_gt_xInf : ¬ q ≤ xInf := by linarith [x_gt_xInf (j + 1)]
  have hq_le_x1 : q ≤ x 1 := le_trans hq2 (x_strictAnti.antitone hj)
  unfold v1
  simp only [hq_gt_xInf, ↓reduceDIte, hq_le_x1, ↓reduceIte]
  have hfind : Nat.find (show ∃ k : ℕ, 1 ≤ k ∧ x (k + 1) < q by
      have hlt : ∃ n : ℕ, x n < q :=
        (tendsto_x_xInf.eventually (gt_mem_nhds (by linarith [x_gt_xInf (j + 1)]))).exists
      obtain ⟨n, hn⟩ := hlt
      exact ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩) = j := by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' _ ⟨hj, hq1⟩
    · by_contra hlt
      push Not at hlt
      have hspec := Nat.find_spec (show ∃ k : ℕ, 1 ≤ k ∧ x (k + 1) < q by
        have hlt' : ∃ n : ℕ, x n < q :=
          (tendsto_x_xInf.eventually (gt_mem_nhds (by linarith [x_gt_xInf (j + 1)]))).exists
        obtain ⟨n, hn⟩ := hlt'
        exact ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
      have hle : x j ≤ x (Nat.find _ + 1) := x_strictAnti.antitone (by omega)
      linarith [hspec.2]
  simp only [hfind]

lemma v1_at_x (j : ℕ) : v1 (x j) = s j * x j := by
  cases j with
  | zero =>
    have h1 : ¬ x 0 ≤ xInf := by linarith [x_gt_xInf 0]
    have h2 : ¬ x 0 ≤ x 1 := not_le.mpr (x_strictAnti (Nat.lt_succ_self 0))
    unfold v1
    simp only [h1, ↓reduceDIte, h2, le_rfl, ↓reduceIte]
    have hd : x 0 - x 1 ≠ 0 := by linarith [x_strictAnti (Nat.lt_succ_self 0)]
    field_simp; ring
  | succ j =>
    have h1 : ¬ x (j + 1) ≤ xInf := by linarith [x_gt_xInf (j + 1)]
    have h2 : x (j + 1) ≤ x 1 := x_strictAnti.antitone (by omega)
    rw [v1_on_sawtooth (Nat.succ_pos j) (x_strictAnti (Nat.lt_succ_self (j + 1))) le_rfl]
    have hnot : ¬ x (j + 1) ≤ m (j + 1) := not_le.mpr (m_mem_Ioo (Nat.succ_pos j)).2
    simp only [hnot, ↓reduceIte]
    have hd : x (j + 1) - m (j + 1) ≠ 0 := by linarith [(m_mem_Ioo (Nat.succ_pos j)).2]
    field_simp

lemma v1_le_xInf {q : ℝ} (hq : q ≤ xInf) : v1 q = 0 := by
  unfold v1; simp [hq]

lemma v1_on_ramp {q : ℝ} (hq1 : x 1 < q) (hq2 : q ≤ x 0) :
    v1 q = s 1 * x 1 + (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1) := by
  have h0 : ¬ q ≤ xInf := by linarith [x_gt_xInf 1]
  have h1 : ¬ q ≤ x 1 := not_le.mpr hq1
  unfold v1; simp only [h0, ↓reduceDIte, h1, hq2, ↓reduceIte]

lemma v1_on_drop {q : ℝ} (hq1 : x 0 < q) (hq2 : q ≤ 1 / 2) :
    v1 q = s 0 * x 0 * (1 / 2 - q) / (1 / 2 - x 0) := by
  have hx0v : x 0 = 9 / 25 := rfl
  have hx1 : x 1 < x 0 := x_strictAnti (Nat.lt_succ_self 0)
  have h0 : ¬ q ≤ xInf := by unfold xInf; linarith
  have h1 : ¬ q ≤ x 1 := by linarith
  have h2 : ¬ q ≤ x 0 := not_le.mpr hq1
  unfold v1; simp only [h0, h1, h2, hq2, ↓reduceDIte, ↓reduceIte]

lemma v1_on_flat {q : ℝ} (hq1 : 1 / 2 < q) (hq2 : q ≤ 3 / 4) : v1 q = 0 := by
  have hx0v : x 0 = 9 / 25 := rfl
  have hx1 : x 1 < x 0 := x_strictAnti (Nat.lt_succ_self 0)
  have h0 : ¬ q ≤ xInf := by unfold xInf; linarith
  have h1 : ¬ q ≤ x 1 := by linarith
  have h2 : ¬ q ≤ x 0 := by linarith
  have h3 : ¬ q ≤ 1 / 2 := not_le.mpr hq1
  unfold v1; simp only [h0, h1, h2, h3, hq2, ↓reduceDIte, ↓reduceIte]

lemma v1_on_high {q : ℝ} (hq : 3 / 4 < q) : v1 q = (q - 3 / 4) ^ 2 := by
  have hx0v : x 0 = 9 / 25 := rfl
  have hx1 : x 1 < x 0 := x_strictAnti (Nat.lt_succ_self 0)
  have h0 : ¬ q ≤ xInf := by unfold xInf; linarith
  have h1 : ¬ q ≤ x 1 := by linarith
  have h2 : ¬ q ≤ x 0 := by linarith
  have h3 : ¬ q ≤ 1 / 2 := by linarith
  have h4 : ¬ q ≤ 3 / 4 := not_le.mpr hq
  unfold v1; simp only [h0, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]

lemma v1_on_high_ge {q : ℝ} (hq : 3 / 4 ≤ q) : v1 q = (q - 3 / 4) ^ 2 := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · rw [v1_on_flat (by norm_num) le_rfl]; norm_num
  · exact v1_on_high hlt

lemma v1_zero : v1 0 = 0 := v1_le_xInf (by unfold xInf; norm_num)
lemma v1_half : v1 (1 / 2) = 0 := by rw [v1_on_drop (by unfold x; norm_num) le_rfl]; ring
lemma v1_half' : v1 2⁻¹ = 0 := by simpa [one_div] using v1_half
lemma v1_three_fourths : v1 (3 / 4) = 0 := v1_on_flat (by norm_num) le_rfl

lemma v1_nonneg (q : ℝ) : 0 ≤ v1 q := by
  by_cases h0 : q ≤ xInf
  · rw [v1_le_xInf h0]
  · push Not at h0
    by_cases h1 : q ≤ x 1
    · have hlt : ∃ n : ℕ, x n < q :=
        (tendsto_x_xInf.eventually (gt_mem_nhds h0)).exists
      obtain ⟨n, hn⟩ := hlt
      let k := Nat.find (show ∃ j : ℕ, 1 ≤ j ∧ x (j + 1) < q from
        ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
      have hk := Nat.find_spec (show ∃ j : ℕ, 1 ≤ j ∧ x (j + 1) < q from
        ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
      have hqk : q ≤ x k := by
        by_contra hgt
        push Not at hgt
        have hk2 : 2 ≤ k := by
          by_contra hc; have : k = 1 := by omega
          rw [this] at hgt; linarith
        have := Nat.find_min (show ∃ j : ℕ, 1 ≤ j ∧ x (j + 1) < q from
          ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
          (show k - 1 < k by omega)
        exact this ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
      rw [v1_on_sawtooth hk.1 hk.2 hqk]
      have ⟨hm1, hm2⟩ := m_mem_Ioo hk.1
      split_ifs with hqm
      · exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (s_pos (k + 1)))
          (by linarith [x_gt_xInf (k + 1), xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]))
          (by linarith)) (by linarith)
      · exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (s_pos k))
          (by linarith [x_gt_xInf k, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]))
          (by linarith)) (by linarith)
    · push Not at h1
      by_cases h2 : q ≤ x 0
      · rw [v1_on_ramp h1 h2]
        have hs0 : 0 < s 0 := s_pos 0
        have hs1 : 0 < s 1 := s_pos 1
        have hx01 : x 1 < x 0 := x_strictAnti (Nat.lt_succ_self 0)
        have hx1p : 0 < x 1 := by linarith [x_gt_xInf 1, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]
        have hinc : s 1 * x 1 ≤ s 0 * x 0 := by nlinarith [s_strictAnti (Nat.lt_succ_self 0)]
        have : 0 ≤ (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1) :=
          mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)
        nlinarith
      · push Not at h2
        by_cases h3 : q ≤ 1 / 2
        · rw [v1_on_drop h2 h3]
          have hx0v : x 0 = 9 / 25 := rfl
          exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (s_pos 0)) (by linarith)) (by linarith)) (by linarith)
        · push Not at h3
          by_cases h4 : q ≤ 3 / 4
          · rw [v1_on_flat h3 h4]
          · push Not at h4
            rw [v1_on_high h4]; positivity

lemma v1_le_s_mul_succ {j : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ x (j + 1)) : v1 q ≤ s (j + 1) * q := by
  by_cases h0 : q ≤ xInf
  · rw [v1_le_xInf h0]; exact mul_nonneg (le_of_lt (s_pos (j + 1))) hq0
  · push Not at h0
    have hlt : ∃ n : ℕ, x n < q :=
      (tendsto_x_xInf.eventually (gt_mem_nhds h0)).exists
    obtain ⟨n, hn⟩ := hlt
    let k := Nat.find (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
      ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
    have hk := Nat.find_spec (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
      ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
    have hqk : q ≤ x k := by
      by_contra hgt
      push Not at hgt
      have hk2 : 2 ≤ k := by
        by_contra hc; have : k = 1 := by omega
        rw [this] at hgt
        linarith [x_strictAnti.antitone (show 1 ≤ j + 1 by omega)]
      have := Nat.find_min (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
        ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
        (show k - 1 < k by omega)
      exact this ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    have hkj : j + 1 ≤ k := by
      by_contra hlt'
      push Not at hlt'
      have : x (j + 1) ≤ x (k + 1) := x_strictAnti.antitone (by omega)
      linarith [hk.2]
    rw [v1_on_sawtooth hk.1 hk.2 hqk]
    have ⟨hm1, hm2⟩ := m_mem_Ioo hk.1
    have hmp : 0 < m k := by linarith [x_gt_xInf (k + 1), xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]
    split_ifs with hqm
    · have hs : s (k + 1) ≤ s (j + 1) := s_strictAnti.antitone (by omega)
      have hd : 0 < m k - x (k + 1) := by linarith
      rw [div_le_iff₀ hd]
      have hstep : x (k + 1) * (m k - q) ≤ q * (m k - x (k + 1)) := by nlinarith
      calc s (k + 1) * x (k + 1) * (m k - q)
          = s (k + 1) * (x (k + 1) * (m k - q)) := by ring
        _ ≤ s (k + 1) * (q * (m k - x (k + 1))) := mul_le_mul_of_nonneg_left hstep (le_of_lt (s_pos (k + 1)))
        _ ≤ s (j + 1) * (q * (m k - x (k + 1))) := mul_le_mul_of_nonneg_right hs (by nlinarith)
        _ = s (j + 1) * q * (m k - x (k + 1)) := by ring
    · have hs : s k ≤ s (j + 1) := s_strictAnti.antitone hkj
      have hd : 0 < x k - m k := by linarith
      rw [div_le_iff₀ hd]
      have hstep : x k * (q - m k) ≤ q * (x k - m k) := by nlinarith
      calc s k * x k * (q - m k)
          = s k * (x k * (q - m k)) := by ring
        _ ≤ s k * (q * (x k - m k)) := mul_le_mul_of_nonneg_left hstep (le_of_lt (s_pos k))
        _ ≤ s (j + 1) * (q * (x k - m k)) := mul_le_mul_of_nonneg_right hs (by nlinarith)
        _ = s (j + 1) * q * (x k - m k) := by ring

lemma v1_le_s_mul {j : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ x j) : v1 q ≤ s j * q := by
  cases j with
  | succ j => exact v1_le_s_mul_succ hq0 hq1
  | zero =>
    by_cases hq_x1 : q ≤ x 1
    · have := v1_le_s_mul_succ (j := 0) hq0 hq_x1
      exact le_trans this (mul_le_mul_of_nonneg_right (le_of_lt (s_strictAnti (Nat.lt_succ_self 0))) hq0)
    · push Not at hq_x1
      rw [v1_on_ramp hq_x1 hq1]
      have hs10 : s 1 < s 0 := s_strictAnti (Nat.lt_succ_self 0)
      have hx10 : x 1 < x 0 := x_strictAnti (Nat.lt_succ_self 0)
      have hx1p : 0 < x 1 := by linarith [x_gt_xInf 1, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]
      have hdiff : 0 < x 0 - x 1 := by linarith
      have h1 : (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1) ≤ (s 0 * x 0 - s 0 * x 1) / (x 0 - x 1) * (q - x 1) + (s 0 * x 1 - s 1 * x 1) := by
        have hstep : (s 0 * x 0 - s 1 * x 1) * (q - x 1) ≤
            (s 0 * x 0 - s 0 * x 1) * (q - x 1) + (s 0 * x 1 - s 1 * x 1) * (x 0 - x 1) := by
          have : (s 0 * x 0 - s 0 * x 1) * (q - x 1) + (s 0 * x 1 - s 1 * x 1) * (x 0 - x 1) -
              (s 0 * x 0 - s 1 * x 1) * (q - x 1) =
              (s 0 - s 1) * x 1 * (x 0 - q) := by ring
          have hpos : 0 ≤ (s 0 - s 1) * x 1 * (x 0 - q) :=
            mul_nonneg (mul_nonneg (by linarith) (le_of_lt hx1p)) (by linarith)
          linarith
        have h := div_le_div_of_nonneg_right hstep (le_of_lt hdiff)
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        simpa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hdiff)] using h
      have h2 : (s 0 * x 0 - s 0 * x 1) / (x 0 - x 1) * (q - x 1) = s 0 * (q - x 1) := by
        rw [show s 0 * x 0 - s 0 * x 1 = s 0 * (x 0 - x 1) by ring,
          mul_div_cancel_right₀ _ (ne_of_gt hdiff)]
      linarith

lemma v1_le_s0_mul_on_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) : v1 q ≤ s 0 * q := by
  by_cases hx : q ≤ x 0
  · exact v1_le_s_mul hq0 hx
  · push Not at hx
    rw [v1_on_drop hx hq1]
    have hx0v : x 0 = 9 / 25 := rfl
    have hd : 0 < 1 / 2 - x 0 := by linarith
    rw [div_le_iff₀ hd]
    nlinarith [s_pos 0]

lemma v1_le_s0_mul_on_Icc01 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : v1 q ≤ max (s 0 * q) ((q - 3 / 4) ^ 2) := by
  by_cases h1 : q ≤ 1 / 2
  · exact le_trans (v1_le_s0_mul_on_half hq0 h1) (le_max_left _ _)
  · push Not at h1
    by_cases h2 : q ≤ 3 / 4
    · rw [v1_on_flat h1 h2]; exact le_trans (sq_nonneg _) (le_max_right _ _)
    · push Not at h2
      rw [v1_on_high h2]; exact le_max_right _ _

lemma v1_bounded_on_I01 {q : ℝ} (hq : q ∈ I01) : ‖v1 q‖ ≤ 1 / 16 := by
  rw [Real.norm_of_nonneg (v1_nonneg q)]
  by_cases h1 : q ≤ 1 / 2
  · have := v1_le_s0_mul_on_half hq.1 h1
    nlinarith [s0_lt, hq.1]
  · push Not at h1
    by_cases h2 : q ≤ 3 / 4
    · rw [v1_on_flat h1 h2]; norm_num
    · push Not at h2
      rw [v1_on_high h2]
      nlinarith [hq.2]

/-- `v₁` is continuous on all of `ℝ`. -/
lemma v1_continuous : Continuous v1 := by
  rw [continuous_iff_continuousAt]
  intro q0
  by_cases h1 : q0 < xInf
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds h1] with q hq
    exact (v1_le_xInf (le_of_lt hq)).symm
  · push Not at h1
    by_cases h2 : q0 = xInf
    · -- Continuity at xInf via squeeze: 0 ≤ v1 q ≤ s j * q → 0
      subst h2
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hsq : Tendsto (fun j : ℕ => s j * (9 / 25 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_s_zero.mul_const (9 / 25 : ℝ)
      obtain ⟨J, hJ⟩ := (hsq.eventually (gt_mem_nhds hε)).exists
      refine ⟨x J - xInf, by linarith [x_gt_xInf J], fun q hq => ?_⟩
      rw [v1_le_xInf le_rfl, Real.dist_eq, sub_zero, abs_of_nonneg (v1_nonneg q)]
      have hq_lt : q < x J := by
        rw [Real.dist_eq, abs_lt] at hq; linarith
      have hq_le : q ≤ 9 / 25 := le_trans (le_of_lt hq_lt) (x_le_x0 J)
      by_cases hle : q ≤ xInf
      · rw [v1_le_xInf hle]; exact hε
      · have hq_pos : 0 ≤ q := by unfold xInf at hle; linarith
        calc v1 q ≤ s J * q := v1_le_s_mul hq_pos (le_of_lt hq_lt)
          _ ≤ s J * (9 / 25) := mul_le_mul_of_nonneg_left hq_le (le_of_lt (s_pos J))
          _ < ε := hJ
    · have hgt : xInf < q0 := lt_of_le_of_ne h1 (Ne.symm h2)
      by_cases h3 : q0 < x 1
      · -- Inside (xInf, x 1): find j ≥ 1 with x (j+1) < q0 ≤ x j
        have hlt : ∃ n : ℕ, x n < q0 :=
          (tendsto_x_xInf.eventually (gt_mem_nhds hgt)).exists
        obtain ⟨n, hn⟩ := hlt
        let j := Nat.find (show ∃ k : ℕ, 1 ≤ k ∧ x (k + 1) < q0 from
          ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
        have hj := Nat.find_spec (show ∃ k : ℕ, 1 ≤ k ∧ x (k + 1) < q0 from
          ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
        have hqj : q0 ≤ x j := by
          by_contra hc; push Not at hc
          have hj2 : 2 ≤ j := by
            by_contra hlt2; have : j = 1 := by omega
            rw [this] at hc; linarith
          exact Nat.find_min (show ∃ k : ℕ, 1 ≤ k ∧ x (k + 1) < q0 from
            ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
            (show j - 1 < j by omega) ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
        by_cases heq : q0 = x j
        · -- Junction point q0 = x j (between sawtooth j and sawtooth j-1, or ramp if j = 1)
          have hj2 : 2 ≤ j := by
            by_contra hc; have : j = 1 := by omega
            rw [this] at heq; linarith
          rw [heq]
          have hleft : ContinuousWithinAt v1 (Set.Iic (x j)) (x j) := by
            have hf : ContinuousAt (fun q => s j * x j * (q - m j) / (x j - m j)) (x j) := by
              fun_prop
            refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
            · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (m_mem_Ioo hj.1).2), self_mem_nhdsWithin]
                with q hq1 hq2
              have hq1_lt : x (j + 1) < q := lt_trans (m_mem_Ioo hj.1).1 hq1
              have hq2_le : q ≤ x j := Set.mem_Iic.mp hq2
              rw [v1_on_sawtooth hj.1 hq1_lt hq2_le]
              have hnot : ¬ q ≤ m j := not_le.mpr hq1
              exact (if_neg hnot).symm ▸ rfl
            · rw [v1_at_x j]; have : x j - m j ≠ 0 := by linarith [(m_mem_Ioo hj.1).2]
              field_simp
          have hright : ContinuousWithinAt v1 (Set.Ici (x j)) (x j) := by
            have hj1 : 1 ≤ j - 1 := by omega
            have hidx : (j - 1) + 1 = j := Nat.sub_add_cancel (by omega)
            have hf : ContinuousAt
                (fun q => s j * x j * (m (j - 1) - q) / (m (j - 1) - x j)) (x j) := by
              fun_prop
            refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
            · have hm1 : x j < m (j - 1) := by
                have := (m_mem_Ioo hj1).1; rw [hidx] at this; exact this
              have hm2 : m (j - 1) < x (j - 1) := (m_mem_Ioo hj1).2
              filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hm1), self_mem_nhdsWithin]
                with q hq1 hq2
              rcases eq_or_lt_of_le (Set.mem_Ici.mp hq2) with rfl | hgt
              · rw [v1_at_x j]
                have hd : m (j - 1) - x j ≠ 0 := by linarith
                field_simp
              · rw [v1_on_sawtooth hj1 (by rw [hidx]; exact hgt) (by linarith)]
                have hle : q ≤ m (j - 1) := le_of_lt hq1
                simp only [hle, ↓reduceIte, hidx]
            · rw [v1_at_x j]
              have hm1 : x j < m (j - 1) := by simpa [hidx] using (m_mem_Ioo hj1).1
              have : m (j - 1) - x j ≠ 0 := by linarith
              field_simp
          exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
        · -- Strictly inside (x (j+1), x j)
          have hqj_lt : q0 < x j := lt_of_le_of_ne hqj heq
          let g : ℝ → ℝ := fun q =>
            if q ≤ m j then s (j + 1) * x (j + 1) * (m j - q) / (m j - x (j + 1))
            else s j * x j * (q - m j) / (x j - m j)
          have hg : Continuous g := by
            refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
            intro q hq; simp [hq]
          refine hg.continuousAt.congr ?_
          filter_upwards [Ioo_mem_nhds hj.2 hqj_lt] with q hq
          exact (v1_on_sawtooth hj.1 hq.1 (le_of_lt hq.2)).symm
      · push Not at h3
        by_cases h4 : q0 = x 1
        · subst h4
          have hleft : ContinuousWithinAt v1 (Set.Iic (x 1)) (x 1) := by
            have hf : ContinuousAt (fun q => s 1 * x 1 * (q - m 1) / (x 1 - m 1)) (x 1) := by fun_prop
            refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
            · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (m_mem_Ioo le_rfl).2), self_mem_nhdsWithin]
                with q hq1 hq2
              rw [v1_on_sawtooth le_rfl (lt_trans (m_mem_Ioo le_rfl).1 hq1) hq2]
              simp [not_le.mpr hq1]
            · rw [v1_at_x 1]
              have : x 1 - m 1 ≠ 0 := by linarith [(m_mem_Ioo le_rfl).2]
              field_simp
          have hright : ContinuousWithinAt v1 (Set.Ici (x 1)) (x 1) := by
            have hf : ContinuousAt
                (fun q => s 1 * x 1 + (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1)) (x 1) := by
              fun_prop
            refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
            · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (x_strictAnti (Nat.lt_succ_self 0))),
                self_mem_nhdsWithin] with q hq1 hq2
              rcases eq_or_lt_of_le (Set.mem_Ici.mp hq2) with rfl | hlt
              · rw [v1_at_x 1]; ring
              · exact v1_on_ramp hlt (le_of_lt hq1)
            · rw [v1_at_x 1]; ring
          exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
        · have h3' : x 1 < q0 := lt_of_le_of_ne h3 (Ne.symm h4)
          by_cases h5 : q0 < x 0
          · refine (show ContinuousAt (fun q => s 1 * x 1 + (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1)) q0 by fun_prop).congr ?_
            filter_upwards [Ioo_mem_nhds h3' h5] with q hq
            exact (v1_on_ramp hq.1 (le_of_lt hq.2)).symm
          · push Not at h5
            by_cases h6 : q0 = x 0
            · subst h6
              have hleft : ContinuousWithinAt v1 (Set.Iic (x 0)) (x 0) := by
                have hf : ContinuousAt (fun q => s 1 * x 1 + (s 0 * x 0 - s 1 * x 1) / (x 0 - x 1) * (q - x 1)) (x 0) := by fun_prop
                refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
                · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (x_strictAnti (Nat.lt_succ_self 0))),
                    self_mem_nhdsWithin] with q hq1 hq2
                  exact v1_on_ramp hq1 hq2
                · rw [v1_at_x 0]
                  have : x 0 - x 1 ≠ 0 := by linarith [x_strictAnti (Nat.lt_succ_self 0)]
                  field_simp; ring
              have hright : ContinuousWithinAt v1 (Set.Ici (x 0)) (x 0) := by
                have hf : ContinuousAt (fun q => s 0 * x 0 * (1 / 2 - q) / (1 / 2 - x 0)) (x 0) := by fun_prop
                refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
                · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show x 0 < 1 / 2 by unfold x; norm_num)),
                    self_mem_nhdsWithin] with q hq1 hq2
                  rcases eq_or_lt_of_le (Set.mem_Ici.mp hq2) with rfl | hlt
                  · rw [v1_at_x 0]
                    have hd : 1 / 2 - x 0 ≠ 0 := by unfold x; norm_num
                    rw [mul_div_cancel_right₀ _ hd]
                  · exact v1_on_drop hlt (le_of_lt hq1)
                · rw [v1_at_x 0]
                  have hd : 1 / 2 - x 0 ≠ 0 := by unfold x; norm_num
                  rw [mul_div_cancel_right₀ _ hd]
              exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
            · have h5' : x 0 < q0 := lt_of_le_of_ne h5 (Ne.symm h6)
              by_cases h7 : q0 < 1 / 2
              · refine (show ContinuousAt (fun q => s 0 * x 0 * (1 / 2 - q) / (1 / 2 - x 0)) q0 by fun_prop).congr ?_
                filter_upwards [Ioo_mem_nhds h5' h7] with q hq
                exact (v1_on_drop hq.1 (le_of_lt hq.2)).symm
              · push Not at h7
                by_cases h8 : q0 = 1 / 2
                · subst h8
                  have hleft : ContinuousWithinAt v1 (Set.Iic (1 / 2)) (1 / 2) := by
                    refine (show ContinuousAt (fun q => s 0 * x 0 * (1 / 2 - q) / (1 / 2 - x 0)) (1 / 2) by fun_prop).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
                    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show x 0 < 1 / 2 by unfold x; norm_num)),
                        self_mem_nhdsWithin] with q hq1 hq2
                      exact v1_on_drop hq1 hq2
                    · rw [v1_half]; ring
                  have hright : ContinuousWithinAt v1 (Set.Ici (1 / 2)) (1 / 2) := by
                    refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_ v1_half
                    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)),
                      self_mem_nhdsWithin] with q hq1 hq2
                    · rcases eq_or_lt_of_le (Set.mem_Ici.mp hq2) with rfl | hlt
                      · exact v1_half
                      · exact v1_on_flat hlt (le_of_lt hq1)
                  exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
                · have h7' : 1 / 2 < q0 := lt_of_le_of_ne h7 (Ne.symm h8)
                  by_cases h9 : q0 < 3 / 4
                  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
                    filter_upwards [Ioo_mem_nhds h7' h9] with q hq
                    exact (v1_on_flat hq.1 (le_of_lt hq.2)).symm
                  · push Not at h9
                    by_cases h10 : q0 = 3 / 4
                    · subst h10
                      have hleft : ContinuousWithinAt v1 (Set.Iic (3 / 4)) (3 / 4) := by
                        refine continuousAt_const.continuousWithinAt.congr_of_eventuallyEq ?_ v1_three_fourths
                        filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (1 / 2 : ℝ) < 3 / 4 by norm_num)),
                          self_mem_nhdsWithin] with q hq1 hq2
                        exact v1_on_flat hq1 hq2
                      have hright : ContinuousWithinAt v1 (Set.Ici (3 / 4)) (3 / 4) := by
                        refine (show ContinuousAt (fun q : ℝ => (q - 3 / 4) ^ 2) (3 / 4) by fun_prop).continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [v1_three_fourths]; norm_num)
                        filter_upwards [self_mem_nhdsWithin] with q hq
                        exact v1_on_high_ge hq
                      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
                    · have h9' : 3 / 4 < q0 := lt_of_le_of_ne h9 (Ne.symm h10)
                      refine (show ContinuousAt (fun q : ℝ => (q - 3 / 4) ^ 2) q0 by fun_prop).congr ?_
                      filter_upwards [lt_mem_nhds h9'] with q hq
                      exact (v1_on_high hq).symm

/-! ### 6. Dual cost `c'` and sender utility `v_S` (bounded u.s.c.) -/

/-- The `j`-th dual test function `g j q`:
    equals `s j * q` on `[0, x j] ∪ [y (j-1), 1]` and `v1 q` on `(x j, y (j-1))`.
    (For `j = 0`, the upper interval is empty, so `g 0 q = s 0 * q` on `[0, x 0]` and `v1 q` above.) -/
def gFun (j : ℕ) (q : ℝ) : ℝ :=
  if q ≤ x j then s j * q
  else if j = 0 then v1 q
  else if q < y (j - 1) then v1 q
  else s j * q

lemma gFun_nonneg {j : ℕ} {q : ℝ} (hq : 0 ≤ q) : 0 ≤ gFun j q := by
  unfold gFun
  split_ifs
  · exact mul_nonneg (le_of_lt (s_pos j)) hq
  · exact v1_nonneg q
  · exact v1_nonneg q
  · exact mul_nonneg (le_of_lt (s_pos j)) hq

lemma gFun_le_one {j : ℕ} {q : ℝ} (hq : q ∈ I01) : gFun j q ≤ 1 / 16 := by
  unfold gFun
  split_ifs
  · nlinarith [s_le_s0 j, s0_lt, hq.1, hq.2]
  · have := v1_bounded_on_I01 hq; rwa [Real.norm_of_nonneg (v1_nonneg q)] at this
  · have := v1_bounded_on_I01 hq; rwa [Real.norm_of_nonneg (v1_nonneg q)] at this
  · nlinarith [s_le_s0 j, s0_lt, hq.1, hq.2]

lemma gFun_measurable (j : ℕ) : Measurable (gFun j) := by
  unfold gFun
  refine Measurable.ite measurableSet_Iic (by fun_prop) ?_
  by_cases hj : j = 0
  · simp [hj]; exact v1_continuous.measurable
  · simp only [hj, ↓reduceIte]
    exact Measurable.ite measurableSet_Iio v1_continuous.measurable (by fun_prop)

lemma gFun_zero (j : ℕ) : gFun j 0 = 0 := by
  unfold gFun; simp [show (0 : ℝ) ≤ x j by linarith [x_gt_xInf j, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]]

lemma gFun_half (j : ℕ) : gFun j (1 / 2) = 0 := by
  unfold gFun
  have h1 : ¬ (1 / 2 : ℝ) ≤ x j := by linarith [x_le_x0 j]
  simp only [h1, ↓reduceIte]
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte]; exact v1_half
  · have hlt : (1 / 2 : ℝ) < y (j - 1) := by linarith [y_gt_three_fourths (j - 1)]
    simp only [hj, ↓reduceIte, hlt]; exact v1_half

lemma gFun_three_fourths (j : ℕ) : gFun j (3 / 4) = 0 := by
  unfold gFun
  have h1 : ¬ (3 / 4 : ℝ) ≤ x j := by linarith [x_le_x0 j]
  simp only [h1, ↓reduceIte]
  by_cases hj : j = 0
  · simp [hj, v1_three_fourths]
  · simp [hj, y_gt_three_fourths (j - 1), v1_three_fourths]

lemma gFun_y (j k : ℕ) :
    gFun j (y k) = if k < j then s j * y k else v1Hi (y k) := by
  unfold gFun
  have h1 : ¬ y k ≤ x j := by linarith [x_le_x0 j, y_gt_three_fourths k]
  simp only [h1, ↓reduceIte]
  by_cases hj : j = 0
  · simp [hj, v1_on_high (y_gt_three_fourths k), v1Hi]
  · simp only [hj, ↓reduceIte]
    by_cases hk : k < j
    · have hge : ¬ y k < y (j - 1) := not_lt.mpr (y_strictAnti.antitone (by omega))
      simp [hk, hge]
    · have hlt : y k < y (j - 1) := y_strictAnti (by omega)
      simp [hk, hlt, v1_on_high (y_gt_three_fourths k), v1Hi]

/-- The dual cost function `c' q = ∑_{j=0}^∞ lam j * gFun j q`. -/
def cPrime (q : ℝ) : ℝ := ∑' j : ℕ, lam j * gFun j q

lemma summable_lam : Summable lam := by
  unfold lam
  have h : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

lemma tsum_lam : ∑' j : ℕ, lam j = 1 := by
  unfold lam
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma summable_lam_s : Summable (fun j : ℕ => lam j * s j) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (by unfold lam; positivity) (le_of_lt (s_pos j)))
    (fun j => mul_le_mul_of_nonneg_left (s_le_s0 j) (by unfold lam; positivity))
    (summable_lam.mul_right (s 0))

/-- Dual lower bound `S_λ = ∑_{j=0}^∞ lam j * s j`. -/
def SLam : ℝ := ∑' j : ℕ, lam j * s j

lemma summable_cPrime {q : ℝ} (hq : q ∈ I01) : Summable (fun j : ℕ => lam j * gFun j q) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (by unfold lam; positivity) (gFun_nonneg hq.1))
    (fun j => mul_le_mul_of_nonneg_left (gFun_le_one hq) (by unfold lam; positivity))
    (summable_lam.mul_right (1 / 16 : ℝ))

lemma cPrime_nonneg {q : ℝ} (hq : q ∈ I01) : 0 ≤ cPrime q :=
  tsum_nonneg (fun j => mul_nonneg (by unfold lam; positivity) (gFun_nonneg hq.1))

lemma cPrime_le {q : ℝ} (hq : q ∈ I01) : cPrime q ≤ 1 / 16 := by
  unfold cPrime
  calc ∑' j : ℕ, lam j * gFun j q
      ≤ ∑' j : ℕ, lam j * (1 / 16 : ℝ) :=
        Summable.tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_left (gFun_le_one hq) (by unfold lam; positivity))
          (summable_cPrime hq) (summable_lam.mul_right (1 / 16 : ℝ))
    _ = (∑' j : ℕ, lam j) * (1 / 16 : ℝ) := tsum_mul_right
    _ = 1 / 16 := by rw [tsum_lam]; norm_num

lemma cPrime_measurable : Measurable cPrime := by
  unfold cPrime
  exact Measurable.tsum (fun j => (measurable_const.mul (gFun_measurable j)))

lemma cPrime_zero : cPrime 0 = 0 := by
  unfold cPrime; simp [gFun_zero]

lemma cPrime_half : cPrime (1 / 2) = 0 := by
  unfold cPrime
  have : ∀ j : ℕ, lam j * gFun j (1 / 2) = 0 := fun j => by rw [gFun_half, mul_zero]
  simp_rw [this, tsum_zero]

lemma cPrime_three_fourths : cPrime (3 / 4) = 0 := by
  unfold cPrime; simp [gFun_three_fourths]

lemma tendsto_cPrime_y : Tendsto (fun k : ℕ => cPrime (y k)) atTop (𝓝 0) := by
  have hle : ∀ k : ℕ, 0 ≤ cPrime (y k) ∧
      cPrime (y k) ≤ v1Hi (y k) + (s 0 * (17 / 20 : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    refine ⟨cPrime_nonneg (y_mem_I01 k), ?_⟩
    unfold cPrime
    have hsplit := (summable_cPrime (y_mem_I01 k)).sum_add_tsum_nat_add (k + 1)
    rw [← hsplit]
    have hhead : ∑ j ∈ Finset.range (k + 1), lam j * gFun j (y k) ≤ v1Hi (y k) := by
      have heq : ∑ j ∈ Finset.range (k + 1), lam j * gFun j (y k) =
          (∑ j ∈ Finset.range (k + 1), lam j) * v1Hi (y k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : ¬ k < j := by rw [Finset.mem_range] at hj; omega
        rw [gFun_y, if_neg hlt]
      rw [heq]
      have hlam_le : ∑ j ∈ Finset.range (k + 1), lam j ≤ 1 := by
        rw [← tsum_lam]
        exact Summable.sum_le_tsum (Finset.range (k + 1)) (fun _ _ => by unfold lam; positivity) summable_lam
      have hvnn : 0 ≤ v1Hi (y k) := sq_nonneg _
      nlinarith
    have htail : ∑' j : ℕ, lam (j + (k + 1)) * gFun (j + (k + 1)) (y k) ≤
        (s 0 * (17 / 20 : ℝ)) * (1 / 2 : ℝ) ^ k := by
      have hbd : ∀ j : ℕ, lam (j + (k + 1)) * gFun (j + (k + 1)) (y k) ≤
          (1 / 2 : ℝ) ^ (k + 1) * lam j * (s 0 * (17 / 20 : ℝ)) := by
        intro j
        have hlt : k < j + (k + 1) := by omega
        rw [gFun_y, if_pos hlt]
        have hlam_eq : lam (j + (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) * lam j := by
          unfold lam; rw [← pow_add]; congr 1; omega
        rw [hlam_eq]
        have h1 : s (j + (k + 1)) * y k ≤ s 0 * (17 / 20 : ℝ) :=
          mul_le_mul (s_le_s0 _) (y_le_seventeen_twentieths k)
            (by linarith [y_gt_three_fourths k]) (le_of_lt (s_pos 0))
        exact mul_le_mul_of_nonneg_left h1 (by unfold lam; positivity)
      calc ∑' j : ℕ, lam (j + (k + 1)) * gFun (j + (k + 1)) (y k)
          ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ (k + 1) * lam j * (s 0 * (17 / 20 : ℝ)) := by
            refine Summable.tsum_le_tsum hbd ?_ ?_
            · exact (summable_cPrime (y_mem_I01 k)).comp_injective (add_left_injective (k + 1))
            · simpa [mul_assoc] using (summable_lam.mul_left ((1 / 2 : ℝ) ^ (k + 1))).mul_right (s 0 * (17 / 20 : ℝ))
        _ = (1 / 2 : ℝ) ^ (k + 1) * (∑' j : ℕ, lam j) * (s 0 * (17 / 20 : ℝ)) := by
            simp_rw [mul_assoc]
            rw [tsum_mul_left, tsum_mul_right]
        _ ≤ (s 0 * (17 / 20 : ℝ)) * (1 / 2 : ℝ) ^ k := by
            rw [tsum_lam, mul_one]
            have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
              rw [pow_succ]; nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]
            calc (1 / 2 : ℝ) ^ (k + 1) * (s 0 * (17 / 20 : ℝ))
                ≤ (1 / 2 : ℝ) ^ k * (s 0 * (17 / 20 : ℝ)) :=
                  mul_le_mul_of_nonneg_right hpow (by linarith [s_pos 0])
              _ = (s 0 * (17 / 20 : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
    linarith
  refine squeeze_zero (fun k => (hle k).1) (fun k => (hle k).2) ?_
  have h1 : Tendsto (fun k : ℕ => v1Hi (y k)) atTop (𝓝 0) := by
    simp_rw [v1Hi_y]
    have ht0 : Tendsto t atTop (𝓝 0) := by
      unfold t
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).const_mul (1 / 5 : ℝ)
    simpa using ht0.pow 2
  have h2 : Tendsto (fun k : ℕ => (s 0 * (17 / 20 : ℝ)) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul
      (s 0 * (17 / 20 : ℝ))
  simpa using h1.add h2

/-- The sender's bounded upper semicontinuous indirect utility `v_S`. -/
def vS (q : ℝ) : ℝ :=
  if q ∈ K then 2 * q - cPrime q else -1

lemma isCompact_K : IsCompact K := by
  have h1 : IsCompact ({0, 1 / 2, 3 / 4} : Set ℝ) :=
    ((Set.finite_singleton (3 / 4 : ℝ)).insert (1 / 2) |>.insert 0).isCompact
  have h2 : IsCompact (insert (3 / 4 : ℝ) (Set.range y)) := by
    have ht0 : Tendsto t atTop (𝓝 0) := by
      unfold t
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)).const_mul (1 / 5 : ℝ)
    have hy0 : Tendsto y atTop (𝓝 (3 / 4 : ℝ)) := by unfold y; simpa using ht0.const_add (3 / 4 : ℝ)
    exact hy0.isCompact_insert_range
  have heq : K = {0, 1 / 2, 3 / 4} ∪ insert (3 / 4 : ℝ) (Set.range y) := by
    ext q; simp [K]
  rw [heq]
  exact h1.union h2

lemma K_subset_I01 : K ⊆ I01 := by
  rintro q ((rfl | rfl | rfl) | ⟨k, rfl⟩)
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact y_mem_I01 k

lemma vS_bounded : ∀ q ∈ I01, ‖vS q‖ ≤ 2 := by
  intro q hq
  unfold vS
  split_ifs
  · rw [Real.norm_eq_abs, abs_le]
    have h0 := cPrime_nonneg hq
    have h1 := cPrime_le hq
    constructor <;> linarith [hq.1, hq.2]
  · norm_num

lemma vS_measurable : Measurable vS := by
  unfold vS
  exact Measurable.ite isCompact_K.isClosed.measurableSet
    ((measurable_const.mul measurable_id).sub cPrime_measurable) measurable_const

lemma t_le_one_tenth (k : ℕ) : t k ≤ 1 / 10 := by
  unfold t
  calc (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
      = (1 / 5 : ℝ) * ((1 / 2 : ℝ) ^ k * (1 / 2)) := by ring
    _ ≤ (1 / 5 : ℝ) * (1 * (1 / 2)) := by
        gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = 1 / 10 := by norm_num

lemma vS_upperSemicontinuous : UpperSemicontinuous vS := by
  intro q0 b hb
  by_cases hq0 : q0 ∈ K
  · have hcontK : ContinuousWithinAt (fun q => 2 * q - cPrime q) K q0 := by
      rcases hq0 with (rfl | rfl | rfl) | ⟨k, rfl⟩
      · -- q0 = 0 is isolated in K
        have hiso : ({0} : Set ℝ) ∈ 𝓝[K] (0 : ℝ) := by
          refine mem_nhdsWithin.mpr ⟨Set.Iio (1 / 4 : ℝ), isOpen_Iio, by norm_num, ?_⟩
          rintro q ⟨hq1, (rfl | rfl | rfl) | ⟨k, rfl⟩⟩
          · rfl
          · norm_num at hq1
          · norm_num at hq1
          · have : (3 / 4 : ℝ) < y k := y_gt_three_fourths k
            linarith [Set.mem_Iio.mp hq1]
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
        filter_upwards [hiso] with q hq
        simp [Set.mem_singleton_iff.mp hq]
      · -- q0 = 1/2 is isolated in K
        have hiso : ({1 / 2} : Set ℝ) ∈ 𝓝[K] (1 / 2 : ℝ) := by
          refine mem_nhdsWithin.mpr ⟨Set.Ioo (1 / 4 : ℝ) (5 / 8), isOpen_Ioo, by norm_num, ?_⟩
          rintro q ⟨⟨hq1, hq2⟩, (rfl | rfl | rfl) | ⟨k, rfl⟩⟩
          · norm_num at hq1
          · rfl
          · norm_num at hq2
          · linarith [y_gt_three_fourths k]
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
        filter_upwards [hiso] with q hq
        simp [Set.mem_singleton_iff.mp hq]
      · -- q0 = 3/4: y k → 3/4 and cPrime (y k) → 0 = cPrime (3/4)
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hct : Tendsto (fun k : ℕ => cPrime (y k)) atTop (𝓝 0) := tendsto_cPrime_y
        obtain ⟨N, hN⟩ := (hct.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
        refine ⟨min (ε / 4) (t N), by positivity [t_pos N], fun q hqK hqd => ?_⟩
        rw [Real.dist_eq] at hqd ⊢
        rcases hqK with (rfl | rfl | rfl) | ⟨k, rfl⟩
        · have h1 := min_le_right (ε / 4) (t N)
          have h2 := t_le_one_tenth N
          norm_num at hqd; linarith
        · have h1 := min_le_right (ε / 4) (t N)
          have h2 := t_le_one_tenth N
          norm_num at hqd; linarith
        · simp
          exact hε
        · have hk_ge : N ≤ k := by
            by_contra hlt; push Not at hlt
            have : t N < t k := by
              unfold t
              have : (1 / 2 : ℝ) ^ (N + 1) < (1 / 2 : ℝ) ^ (k + 1) :=
                pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
              linarith
            have h1 : y k - 3 / 4 = t k := by unfold y; ring
            rw [h1, abs_of_pos (t_pos k)] at hqd
            linarith [min_le_right (ε / 4) (t N)]
          have hc_lt : cPrime (y k) < ε / 2 := hN k hk_ge
          have hcnn : 0 ≤ cPrime (y k) := cPrime_nonneg (y_mem_I01 k)
          have h1 : |y k - 3 / 4| < ε / 4 := lt_of_lt_of_le hqd (min_le_left _ _)
          rw [cPrime_three_fourths, sub_zero]
          have : (2 * y k - cPrime (y k)) - 2 * (3 / 4) = 2 * (y k - 3 / 4) - cPrime (y k) := by ring
          rw [this]
          calc |2 * (y k - 3 / 4) - cPrime (y k)|
              ≤ |2 * (y k - 3 / 4)| + |cPrime (y k)| := abs_sub _ _
            _ = 2 * |y k - 3 / 4| + cPrime (y k) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hcnn]
            _ < 2 * (ε / 4) + ε / 2 := by linarith
            _ = ε := by ring
      · -- q0 = y k is isolated in K
        have hgap : 0 < min (t k / 2) (if k = 0 then 1 else t (k - 1) - t k) := by
          split_ifs with hk0
          · positivity [t_pos k]
          · have : t k < t (k - 1) := by
              rw [t_pred (Nat.pos_of_ne_zero hk0)]; linarith [t_pos k]
            exact lt_min (half_pos (t_pos k)) (by linarith)
        have hiso : ({y k} : Set ℝ) ∈ 𝓝[K] (y k) := by
          refine mem_nhdsWithin.mpr ⟨Metric.ball (y k) (min (t k / 2) (if k = 0 then 1 else t (k - 1) - t k)),
            Metric.isOpen_ball, Metric.mem_ball_self hgap, ?_⟩
          rintro q ⟨hqb, (rfl | rfl | rfl) | ⟨i, rfl⟩⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [y_gt_three_fourths k])] at hqb
            linarith [y_gt_three_fourths k, min_le_left (t k / 2) (if k = 0 then 1 else t (k - 1) - t k), t_le_one_tenth k]
          · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [y_gt_three_fourths k])] at hqb
            linarith [y_gt_three_fourths k, min_le_left (t k / 2) (if k = 0 then 1 else t (k - 1) - t k), t_le_one_tenth k]
          · rw [Metric.mem_ball, Real.dist_eq] at hqb
            have : y k - 3 / 4 = t k := by unfold y; ring
            rw [abs_sub_comm, this, abs_of_pos (t_pos k)] at hqb
            linarith [min_le_left (t k / 2) (if k = 0 then 1 else t (k - 1) - t k)]
          · by_cases heq : i = k
            · rw [heq]; exact Set.mem_singleton _
            · exfalso
              rw [Metric.mem_ball, Real.dist_eq] at hqb
              rcases lt_or_gt_of_ne heq with hlt | hgt
              · have hk0 : k ≠ 0 := by omega
                have hdiff : t (k - 1) - t k ≤ y i - y k := by
                  unfold y
                  have : t (k - 1) ≤ t i := by
                    unfold t
                    have : (1 / 2 : ℝ) ^ (k - 1 + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                    linarith
                  linarith
                have hmin_r : min (t k / 2) (if k = 0 then 1 else t (k - 1) - t k) ≤ t (k - 1) - t k := by
                  have := min_le_right (t k / 2) (if k = 0 then 1 else t (k - 1) - t k)
                  simpa [hk0] using this
                rw [abs_of_pos (by linarith [y_strictAnti hlt])] at hqb
                linarith
              · have hdiff : t k / 2 ≤ y k - y i := by
                  unfold y
                  have : t i ≤ t (k + 1) := by
                    unfold t
                    have : (1 / 2 : ℝ) ^ (i + 1) ≤ (1 / 2 : ℝ) ^ (k + 1 + 1) :=
                      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
                    linarith
                  rw [t_succ] at this
                  linarith
                have := min_le_left (t k / 2) (if k = 0 then 1 else t (k - 1) - t k)
                rw [abs_sub_comm, abs_of_pos (by linarith [y_strictAnti hgt])] at hqb
                linarith
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
        filter_upwards [hiso] with q hq
        simp [Set.mem_singleton_iff.mp hq]
    have hval : 2 * q0 - cPrime q0 < b := by simpa [vS, hq0] using hb
    have hU : ∀ᶠ q in 𝓝[K] q0, 2 * q - cPrime q < b := hcontK.eventually (gt_mem_nhds hval)
    rw [eventually_nhdsWithin_iff] at hU
    filter_upwards [hU] with q hq
    unfold vS
    by_cases hqK : q ∈ K
    · simp [hqK]; exact hq hqK
    · simp only [hqK, ↓reduceIte]
      have hmin : (-1 : ℝ) < 2 * q0 - cPrime q0 := by
        have hq0I := K_subset_I01 hq0
        linarith [hq0I.1, cPrime_le hq0I]
      linarith
  · -- q0 ∉ K: Kᶜ is an open neighborhood on which vS = -1 < b
    have hval : (-1 : ℝ) < b := by simpa [vS, hq0] using hb
    filter_upwards [isCompact_K.isClosed.isOpen_compl.mem_nhds hq0] with q hq
    unfold vS; simp only [show q ∉ K from hq, ↓reduceIte]; exact hval

/-! ### 7. The optimal countable-support distribution `μStar` -/

/-- The optimal countable-support probability measure
    `μStar = wZero • δ_0 + wHalf • δ_{1/2} + ∑_{k=0}^∞ w k • δ_{y k}`. -/
def μStar : Measure ℝ :=
  ENNReal.ofReal wZero • Measure.dirac 0 +
  ENNReal.ofReal wHalf • Measure.dirac (1 / 2) +
  Measure.sum (fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (y k))

lemma summable_w : Summable w := by
  unfold w
  have h : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 := h.mul_left ((1 / 20 : ℝ) * (1 / 2 : ℝ))
  exact h1.congr fun k => by rw [pow_succ']; ring

lemma tsum_w : ∑' k : ℕ, w k = 1 / 20 := by
  unfold w
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

lemma summable_yw : Summable (fun k : ℕ => y k * w k) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by linarith [y_gt_three_fourths k]) (by unfold w; positivity))
    (fun k => mul_le_mul_of_nonneg_right (y_le_seventeen_twentieths k) (by unfold w; positivity))
    (summable_w.mul_left (17 / 20 : ℝ))

lemma tsum_yw : ∑' k : ℕ, y k * w k = 49 / 1200 := by
  have heq : ∀ k : ℕ, y k * w k = (3 / 80 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) +
      (1 / 100 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) := by
    intro k; unfold y t w
    have : (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    linarith
  simp_rw [heq]
  have hs1 : Summable (fun k : ℕ => (3 / 80 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact (h.mul_left ((3 / 80 : ℝ) * (1 / 2 : ℝ))).congr fun k => by rw [pow_succ']; ring
  have hs2 : Summable (fun k : ℕ => (1 / 100 : ℝ) * (1 / 4 : ℝ) ^ (k + 1)) := by
    have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    exact (h.mul_left ((1 / 100 : ℝ) * (1 / 4 : ℝ))).congr fun k => by rw [pow_succ']; ring
  rw [hs1.tsum_add hs2]
  have hv1 : ∑' k : ℕ, (3 / 80 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = 3 / 80 := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hv2 : ∑' k : ℕ, (1 / 100 : ℝ) * (1 / 4 : ℝ) ^ (k + 1) = 1 / 300 := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hv1, hv2]; norm_num

lemma sum_yw_range (j : ℕ) :
    ∑ k ∈ Finset.range j, y k * w k =
      (3 / 80 : ℝ) * (1 - (1 / 2 : ℝ) ^ j) + (1 / 300 : ℝ) * (1 - (1 / 4 : ℝ) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    unfold y t w
    have hpow : (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    have h2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j / 2 := by ring
    have h4 : (1 / 4 : ℝ) ^ (j + 1) = (1 / 4 : ℝ) ^ j / 4 := by ring
    linarith

lemma tsum_yw_tail (j : ℕ) :
    ∑' k : ℕ, y (k + j) * w (k + j) = den j - (p - 49 / 1200) := by
  have hsplit := summable_yw.sum_add_tsum_nat_add j
  rw [tsum_yw, sum_yw_range j] at hsplit
  unfold den
  linarith

lemma tsum_v1y_w_tail (j : ℕ) :
    ∑' k : ℕ, v1Hi (y (k + j)) * w (k + j) = num j := by
  have heq : ∀ k : ℕ, v1Hi (y (k + j)) * w (k + j) =
      (1 / 500 : ℝ) * (1 / 8 : ℝ) ^ (j + 1) * (1 / 8 : ℝ) ^ k := by
    intro k
    rw [v1Hi_y]
    unfold t w
    have h4 : ((1 / 2 : ℝ) ^ (k + j + 1)) ^ 2 = (1 / 4 : ℝ) ^ (k + j + 1) := by
      rw [← pow_mul, mul_comm (k + j + 1) 2, pow_mul]; norm_num
    have h8 : (1 / 4 : ℝ) ^ (k + j + 1) * (1 / 2 : ℝ) ^ (k + j + 1) = (1 / 8 : ℝ) ^ (k + j + 1) := by
      rw [← mul_pow]; norm_num
    have hsp : (1 / 8 : ℝ) ^ (k + j + 1) = (1 / 8 : ℝ) ^ (j + 1) * (1 / 8 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    calc ((1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + j + 1)) ^ 2 * ((1 / 20 : ℝ) * (1 / 2 : ℝ) ^ (k + j + 1))
        = (1 / 500 : ℝ) * (((1 / 2 : ℝ) ^ (k + j + 1)) ^ 2 * (1 / 2 : ℝ) ^ (k + j + 1)) := by ring
      _ = (1 / 500 : ℝ) * ((1 / 4 : ℝ) ^ (k + j + 1) * (1 / 2 : ℝ) ^ (k + j + 1)) := by rw [h4]
      _ = (1 / 500 : ℝ) * (1 / 8 : ℝ) ^ (k + j + 1) := by rw [h8]
      _ = (1 / 500 : ℝ) * (1 / 8 : ℝ) ^ (j + 1) * (1 / 8 : ℝ) ^ k := by rw [hsp]; ring
  simp_rw [heq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold num; ring

lemma μStar_isProb01 : IsProb01 μStar := by
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by unfold w; positivity
  have hsum_univ : Measure.sum (fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (y k)) Set.univ =
      ENNReal.ofReal (1 / 20 : ℝ) := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn summable_w, tsum_w]
  constructor
  · constructor
    simp only [μStar, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      hsum_univ]
    rw [← ENNReal.ofReal_add (by unfold wZero; norm_num) (by unfold wHalf; norm_num),
      ← ENNReal.ofReal_add (by unfold wZero wHalf; norm_num) (by norm_num)]
    unfold wZero wHalf; norm_num
  · have hmI : MeasurableSet I01ᶜ := isClosed_Icc.measurableSet.compl
    simp only [μStar, add_apply, smul_apply, smul_eq_mul, Measure.sum_apply _ hmI]
    have h0 : Measure.dirac (0 : ℝ) I01ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hmI]; simp [I01]
    have h1 : Measure.dirac (1 / 2 : ℝ) I01ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hmI]; simp [I01]; norm_num
    have hk : ∀ k : ℕ, Measure.dirac (y k) I01ᶜ = 0 := fun k => by
      rw [Measure.dirac_apply' _ hmI]; simp [y_mem_I01 k]
    simp only [h0, h1, hk, mul_zero, tsum_zero, add_zero]

lemma μStar_K_compl : μStar Kᶜ = 0 := by
  have hmK : MeasurableSet Kᶜ := isCompact_K.isClosed.measurableSet.compl
  simp only [μStar, add_apply, smul_apply, smul_eq_mul, Measure.sum_apply _ hmK]
  have h0 : Measure.dirac (0 : ℝ) Kᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmK]; simp [show (0 : ℝ) ∈ K from Or.inl (Or.inl rfl)]
  have h1 : Measure.dirac (1 / 2 : ℝ) Kᶜ = 0 := by
    rw [Measure.dirac_apply' _ hmK]
    exact Set.indicator_of_notMem (by
      rw [Set.mem_compl_iff, not_not]
      exact Or.inl (Or.inr (Or.inl rfl))) _
  have hk : ∀ k : ℕ, Measure.dirac (y k) Kᶜ = 0 := fun k => by
    rw [Measure.dirac_apply' _ hmK]; simp [show y k ∈ K from Or.inr ⟨k, rfl⟩]
  simp only [h0, h1, hk, mul_zero, tsum_zero, add_zero]

lemma μStar_ae_mem_K : ∀ᵐ q ∂μStar, q ∈ K := ae_iff.mpr μStar_K_compl

lemma μStar_integral_eq {f : ℝ → ℝ} (hf : Integrable f μStar)
    (hs : Summable (fun k : ℕ => f (y k) * w k)) :
    ∫ q, f q ∂μStar = wZero * f 0 + wHalf * f (1 / 2) + ∑' k : ℕ, f (y k) * w k := by
  have : IsProbabilityMeasure μStar := μStar_isProb01.1
  have h0 : Integrable f (ENNReal.ofReal wZero • Measure.dirac 0) :=
    hf.mono_measure (le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl))
  have h1 : Integrable f (ENNReal.ofReal wHalf • Measure.dirac (1 / 2)) :=
    hf.mono_measure (by
      calc ENNReal.ofReal wHalf • Measure.dirac (1 / 2)
          ≤ ENNReal.ofReal wZero • Measure.dirac 0 + ENNReal.ofReal wHalf • Measure.dirac (1 / 2) :=
            Measure.le_add_left le_rfl
        _ ≤ μStar := Measure.le_add_right le_rfl)
  have h2 : Integrable f (Measure.sum (fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (y k))) :=
    hf.mono_measure (Measure.le_add_left le_rfl)
  simp only [μStar, integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (show 0 ≤ wZero by unfold wZero; norm_num),
    ENNReal.toReal_ofReal (show 0 ≤ wHalf by unfold wHalf; norm_num), smul_eq_mul]
  congr 1
  have hsum_int : ∫ q, f q ∂(Measure.sum (fun k : ℕ => ENNReal.ofReal (w k) • Measure.dirac (y k))) =
      ∑' k : ℕ, ∫ q, f q ∂(ENNReal.ofReal (w k) • Measure.dirac (y k)) := by
    exact integral_sum_measure h2
  rw [hsum_int]
  refine tsum_congr fun k => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by unfold w; positivity),
    smul_eq_mul, mul_comm]

lemma μStar_hasMean : HasMean μStar p := by
  unfold HasMean
  have hid : Integrable (fun q : ℝ => q) μStar :=
    isProb01_integrable_of_continuousOn μStar_isProb01 continuous_id.continuousOn
  rw [μStar_integral_eq hid summable_yw, tsum_yw]
  unfold wZero wHalf p; norm_num

lemma μStar_integral_v1 : ∫ q, v1 q ∂μStar = num 0 := by
  have hs : Summable (fun k : ℕ => v1 (y k) * w k) := by
    have heq : ∀ k, v1 (y k) * w k = v1Hi (y k) * w k := fun k => by
      rw [v1_on_high (y_gt_three_fourths k), v1Hi]
    simp_rw [heq]
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (by unfold w; positivity))
      (fun k => by
        have h1 : v1Hi (y k) ≤ 1 := by rw [v1Hi_y]; nlinarith [t_pos k, t_le_one_tenth k]
        calc v1Hi (y k) * w k ≤ 1 * w k := mul_le_mul_of_nonneg_right h1 (by unfold w; positivity)
          _ = w k := one_mul _)
      summable_w
  rw [μStar_integral_eq
    (isProb01_integrable_of_continuousOn μStar_isProb01 v1_continuous.continuousOn) hs,
    v1_zero, v1_half]
  simp only [mul_zero, add_zero, zero_add]
  have heq : ∀ k : ℕ, v1 (y k) * w k = v1Hi (y (k + 0)) * w (k + 0) := fun k => by
    simp [v1_on_high (y_gt_three_fourths k), v1Hi]
  simp_rw [heq]
  exact tsum_v1y_w_tail 0

/-! ### 8. `μStar ∈ M2 v2` -/

/-- Explicit convex price function `φ_K` agreeing with `v₂` on `K` and dominating `v₂` on `[0, 1]`. -/
def phiK (q : ℝ) : ℝ :=
  if q ≤ 1 / 2 then 2 * q
  else if q ≤ 3 / 4 then 1 + (17 / 5 : ℝ) * (q - 1 / 2)
  else 10 * q - 113 / 20

lemma phiK_continuous : Continuous phiK := by
  unfold phiK
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro q hq; simp [hq]; norm_num
  · intro q hq; simp [hq]; norm_num

lemma phiK_convex : ConvexOn ℝ I01 phiK := by
  have hle1 : ∀ q : ℝ, 2 * q ≤ phiK q := fun q => by
    unfold phiK; split_ifs <;> linarith
  have hle2 : ∀ q : ℝ, 1 + (17 / 5 : ℝ) * (q - 1 / 2) ≤ phiK q := fun q => by
    unfold phiK; split_ifs <;> linarith
  have hle3 : ∀ q : ℝ, 10 * q - 113 / 20 ≤ phiK q := fun q => by
    unfold phiK; split_ifs <;> linarith
  refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv => ?_⟩
  simp only [smul_eq_mul]
  change phiK (u * a + v * b) ≤ u * phiK a + v * phiK b
  conv_lhs => unfold phiK
  split_ifs with hc1 hc2
  · have h := add_le_add (mul_le_mul_of_nonneg_left (hle1 a) hu) (mul_le_mul_of_nonneg_left (hle1 b) hv)
    have hr : 2 * (u * a + v * b) = u * (2 * a) + v * (2 * b) := by ring
    linarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left (hle2 a) hu) (mul_le_mul_of_nonneg_left (hle2 b) hv)
    have hr : 1 + (17 / 5 : ℝ) * (u * a + v * b - 1 / 2) =
        u * (1 + (17 / 5 : ℝ) * (a - 1 / 2)) + v * (1 + (17 / 5 : ℝ) * (b - 1 / 2)) := by
      calc 1 + (17 / 5 : ℝ) * (u * a + v * b - 1 / 2)
          = (u + v) * 1 + (17 / 5 : ℝ) * (u * a + v * b - (u + v) * (1 / 2)) := by rw [huv]; ring
        _ = u * (1 + (17 / 5 : ℝ) * (a - 1 / 2)) + v * (1 + (17 / 5 : ℝ) * (b - 1 / 2)) := by ring
    linarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left (hle3 a) hu) (mul_le_mul_of_nonneg_left (hle3 b) hv)
    have hr : 10 * (u * a + v * b) - 113 / 20 =
        u * (10 * a - 113 / 20) + v * (10 * b - 113 / 20) := by
      calc 10 * (u * a + v * b) - 113 / 20
          = 10 * (u * a + v * b) - (u + v) * (113 / 20) := by rw [huv]; ring
        _ = u * (10 * a - 113 / 20) + v * (10 * b - 113 / 20) := by ring
    linarith

lemma μStar_mem_M2 : μStar ∈ M2 v2 := by
  refine mem_M2_of_price μStar_isProb01 phiK_convex phiK_continuous.continuousOn
    v2_continuous.measurable ?_ ?_ ?_
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn v2_continuous.continuousOn
    exact ⟨C, hC⟩
  · intro q hq
    unfold v2 phiK
    split_ifs <;> linarith [hq.1, hq.2]
  · filter_upwards [μStar_ae_mem_K] with q hq
    rcases hq with (rfl | rfl | rfl) | ⟨k, rfl⟩
    · unfold v2 phiK; norm_num
    · unfold v2 phiK; norm_num
    · unfold v2 phiK; norm_num
    · rw [v2_seg5 (y_gt_three_fourths k)]
      unfold phiK
      split_ifs <;> linarith [y_gt_three_fourths k]

/-! ### 9. Convexity of `piFun j` and `μStar ∈ M1 v1 v2` -/

lemma piFun_continuous (j : ℕ) : Continuous (piFun j) := by
  unfold piFun
  by_cases hj : j = 0
  · simp [hj]; fun_prop
  · simp only [hj, ↓reduceIte]
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by unfold v1Hi; fun_prop) continuous_id continuous_const ?_
      intro q hq
      have hdy : y (j - 1) - y j ≠ 0 := by linarith [y_pred_sub hj1, t_pos j]
      simp only [hq, ↓reduceIte, midSlope]
      field_simp; ring
    · intro q hq
      have hle : y j ≤ y (j - 1) := y_strictAnti.antitone (by omega)
      simp only [hq, hle, ↓reduceIte]; ring

lemma piFun_convex (j : ℕ) : ConvexOn ℝ I01 (piFun j) := by
  by_cases hj : j = 0
  · unfold piFun; simp only [hj, ↓reduceIte]
    exact (convexOn_id (convex_Icc 0 1)).smul (le_of_lt (s_pos 0))
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    have ⟨hm1, hm2⟩ := midSlope_bounds hj1
    -- Express piFun j as the pointwise max of the linear pieces? Not quite on [0, y j] vs v1Hi,
    -- so prove ConvexOn directly from the three pieces with nondecreasing slopes!
    refine ⟨convex_Icc 0 1, ?_⟩
    intro a ha b hb u v hu hv huv
    simp only [smul_eq_mul]
    have hab_c : u * a + v * b ∈ I01 := (convex_Icc 0 1) ha hb hu hv huv
    -- Helper: the middle line lies below piFun j everywhere
    have hmid_le : ∀ q : ℝ, s j * y j + midSlope j * (q - y j) ≤ piFun j q := by
      intro q
      unfold piFun
      simp only [hj, ↓reduceIte]
      split_ifs with h1 h2
      · nlinarith
      · exact le_rfl
      · -- On q > y (j-1): v1Hi q ≥ tangent at y (j-1) ≥ middle line (since midSlope j < v1Hi' (y (j-1)))
        have hdy : y (j - 1) - y j = t j := y_pred_sub hj1
        have hval : s j * y j + midSlope j * (y (j - 1) - y j) = v1Hi (y (j - 1)) := by
          unfold midSlope
          have hne : y (j - 1) - y j ≠ 0 := by linarith [t_pos j]
          rw [div_mul_cancel₀ _ hne]; ring
        have htan : v1Hi (y (j - 1)) + 2 * (y (j - 1) - 3 / 4) * (q - y (j - 1)) ≤ v1Hi q := by
          unfold v1Hi; nlinarith
        nlinarith
    -- Helper: s j * q lies below piFun j everywhere
    have hs_le : ∀ q : ℝ, s j * q ≤ piFun j q := by
      intro q
      unfold piFun
      simp only [hj, ↓reduceIte]
      split_ifs with h1 h2
      · exact le_rfl
      · nlinarith
      · have hlt : s j < v1Hi (y (j - 1)) / y (j - 1) :=
          lt_trans (s_strictAnti (by omega)) (s_lt_v1_div_y (j - 1))
        have hypos : 0 < y (j - 1) := by linarith [y_gt_three_fourths (j - 1)]
        rw [lt_div_iff₀ hypos] at hlt
        have hslope_lt : s j < 2 * (y (j - 1) - 3 / 4) := lt_of_le_of_lt hm1 hm2
        have htan : v1Hi (y (j - 1)) + 2 * (y (j - 1) - 3 / 4) * (q - y (j - 1)) ≤ v1Hi q := by
          unfold v1Hi; nlinarith
        nlinarith
    -- Helper: v1Hi q lies below piFun j q for q ≥ y (j-1), and tangent at c lies below piFun j everywhere when c > y (j-1)
    unfold piFun
    simp only [hj, ↓reduceIte]
    have h_lhs : (if u * a + v * b ≤ y j then s j * (u * a + v * b)
        else if u * a + v * b ≤ y (j - 1) then s j * y j + midSlope j * (u * a + v * b - y j)
        else v1Hi (u * a + v * b)) ≤ u * piFun j a + v * piFun j b := by
      split_ifs with hc1 hc2
      · have ha_le : s j * a ≤ piFun j a := hs_le a
        have hb_le : s j * b ≤ piFun j b := hs_le b
        have h1 : s j * (u * a + v * b) = u * (s j * a) + v * (s j * b) := by ring
        linarith [add_le_add (mul_le_mul_of_nonneg_left ha_le hu) (mul_le_mul_of_nonneg_left hb_le hv)]
      · have ha_le : s j * y j + midSlope j * (a - y j) ≤ piFun j a := hmid_le a
        have hb_le : s j * y j + midSlope j * (b - y j) ≤ piFun j b := hmid_le b
        have h1 : s j * y j + midSlope j * (u * a + v * b - y j) =
            u * (s j * y j + midSlope j * (a - y j)) + v * (s j * y j + midSlope j * (b - y j)) := by
          calc s j * y j + midSlope j * (u * a + v * b - y j)
              = (u + v) * (s j * y j) + midSlope j * (u * a + v * b - (u + v) * y j) := by rw [huv]; ring
            _ = u * (s j * y j + midSlope j * (a - y j)) + v * (s j * y j + midSlope j * (b - y j)) := by ring
        linarith [add_le_add (mul_le_mul_of_nonneg_left ha_le hu) (mul_le_mul_of_nonneg_left hb_le hv)]
      · set c := u * a + v * b
        have htan_le : ∀ q : ℝ, v1Hi c + 2 * (c - 3 / 4) * (q - c) ≤ piFun j q := by
          intro q
          have hslope_c : 2 * (y (j - 1) - 3 / 4) < 2 * (c - 3 / 4) := by linarith
          have hval_jm1 : s j * y j + midSlope j * (y (j - 1) - y j) = v1Hi (y (j - 1)) := by
            unfold midSlope
            have hne : y (j - 1) - y j ≠ 0 := by linarith [y_pred_sub hj1, t_pos j]
            rw [div_mul_cancel₀ _ hne]; ring
          have htan_jm1 : v1Hi c + 2 * (c - 3 / 4) * (y (j - 1) - c) ≤ v1Hi (y (j - 1)) := by
            unfold v1Hi; nlinarith
          change _ ≤ if j = 0 then s 0 * q
            else if q ≤ y j then s j * q
            else if q ≤ y (j - 1) then s j * y j + midSlope j * (q - y j)
            else v1Hi q
          rw [if_neg hj]
          split_ifs with h1 h2
          · have h1' : v1Hi c + 2 * (c - 3 / 4) * (q - c) ≤ s j * y j + midSlope j * (q - y j) := by
              have hle_jm1 : q ≤ y (j - 1) := by linarith [y_pred_sub hj1, t_pos j]
              nlinarith
            have h2' : s j * y j + midSlope j * (q - y j) ≤ s j * q := by nlinarith
            exact le_trans h1' h2'
          · have hstep : 0 ≤ (2 * (c - 3 / 4) - midSlope j) * (y (j - 1) - q) :=
              mul_nonneg (by linarith) (by linarith)
            linarith [htan_jm1, hval_jm1, hstep]
          · unfold v1Hi; nlinarith [sq_nonneg (q - c)]
        have ha_le : v1Hi c + 2 * (c - 3 / 4) * (a - c) ≤ piFun j a := htan_le a
        have hb_le : v1Hi c + 2 * (c - 3 / 4) * (b - c) ≤ piFun j b := htan_le b
        have hcomb : u * (v1Hi c + 2 * (c - 3 / 4) * (a - c)) +
            v * (v1Hi c + 2 * (c - 3 / 4) * (b - c)) = v1Hi c := by
          calc u * (v1Hi c + 2 * (c - 3 / 4) * (a - c)) +
                v * (v1Hi c + 2 * (c - 3 / 4) * (b - c))
              = (u + v) * v1Hi c + 2 * (c - 3 / 4) * ((u * a + v * b) - (u + v) * c) := by ring
            _ = v1Hi c := by rw [huv]; simp [c]
        linarith [add_le_add (mul_le_mul_of_nonneg_left ha_le hu) (mul_le_mul_of_nonneg_left hb_le hv)]
    simpa only [piFun, hj, ↓reduceIte] using h_lhs

lemma μStar_integral_piFun (j : ℕ) : ∫ q, piFun j q ∂μStar = ∫ q, v1 q ∂μStar := by
  have hpi_int := isProb01_integrable_of_continuousOn μStar_isProb01 (piFun_continuous j).continuousOn
  have hs_pi : Summable (fun k : ℕ => piFun j (y k) * w k) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (piFun_continuous j).continuousOn
    refine Summable.of_norm_bounded (summable_w.mul_left C) fun k => ?_
    have hwk : 0 ≤ w k := by unfold w; positivity
    rw [norm_mul, Real.norm_of_nonneg hwk]
    exact mul_le_mul_of_nonneg_right (hC (y k) (y_mem_I01 k)) hwk
  rw [μStar_integral_eq hpi_int hs_pi, μStar_integral_v1]
  by_cases hj : j = 0
  · unfold piFun; simp only [hj, ↓reduceIte, mul_zero, zero_add]
    have : ∑' k : ℕ, s 0 * y k * w k = s 0 * ∑' k : ℕ, y k * w k := by
      simp_rw [mul_assoc]; exact tsum_mul_left
    rw [show wHalf * (s 0 * (1 / 2)) + ∑' k : ℕ, s 0 * y k * w k = s 0 * (wHalf * (1 / 2) + ∑' k : ℕ, y k * w k) by rw [this]; ring]
    rw [tsum_yw]
    have hmean : wHalf * (1 / 2) + 49 / 1200 = den 0 := by unfold wHalf den p; norm_num
    rw [hmean]; unfold s; field_simp [ne_of_gt (den_pos 0)]
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
    have hpi0 : piFun j 0 = 0 := by
      unfold piFun; simp [hj, show (0 : ℝ) ≤ y j by linarith [y_gt_three_fourths j]]
    have hpi_half : piFun j (1 / 2) = s j * (1 / 2) := by
      unfold piFun
      simp only [hj, ↓reduceIte, show (1 / 2 : ℝ) ≤ y j by linarith [y_gt_three_fourths j]]
    rw [hpi0, hpi_half, mul_zero, zero_add]
    have hsplit := hs_pi.sum_add_tsum_nat_add j
    rw [← hsplit]
    have hhead : ∑ k ∈ Finset.range j, piFun j (y k) * w k =
        ∑ k ∈ Finset.range j, v1Hi (y k) * w k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : k < j := Finset.mem_range.mp hk
      have hge : y (j - 1) ≤ y k := y_strictAnti.antitone (by omega)
      have hnot1 : ¬ y k ≤ y j := not_le.mpr (y_strictAnti hlt)
      unfold piFun; simp only [hj, ↓reduceIte, hnot1]
      split_ifs with hle
      · have heq : y k = y (j - 1) := le_antisymm hle hge
        rw [heq]; unfold midSlope
        have : y (j - 1) - y j ≠ 0 := by linarith [y_pred_sub hj1, t_pos j]
        field_simp; ring
      · rfl
    have htail : ∑' k : ℕ, piFun j (y (k + j)) * w (k + j) =
        s j * ∑' k : ℕ, y (k + j) * w (k + j) := by
      have heq : ∀ k : ℕ, piFun j (y (k + j)) * w (k + j) = s j * (y (k + j) * w (k + j)) := by
        intro k
        have hle : y (k + j) ≤ y j := y_strictAnti.antitone (Nat.le_add_left j k)
        unfold piFun
        simp only [hj, ↓reduceIte, hle]
        ring
      simp_rw [heq]; exact tsum_mul_left
    rw [hhead, htail, tsum_yw_tail j]
    have hnum_split : ∑ k ∈ Finset.range j, v1Hi (y k) * w k + num j = num 0 := by
      have h0 : ∑' k : ℕ, v1Hi (y k) * w k = num 0 := by simpa using tsum_v1y_w_tail 0
      have hsn : Summable (fun k : ℕ => v1Hi (y k) * w k) := by
        have hnn : ∀ k : ℕ, 0 ≤ v1Hi (y k) * w k := fun k =>
          mul_nonneg (sq_nonneg _) (by unfold w; positivity)
        have hle : ∀ k : ℕ, v1Hi (y k) * w k ≤ w k := fun k => by
          rw [v1Hi_y]
          have ht1 : t k ≤ 1 := by
            unfold t
            have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have hw_nn : 0 ≤ w k := by unfold w; positivity
          have ht_sq : (t k) ^ 2 ≤ 1 := by nlinarith [t_pos k]
          calc (t k) ^ 2 * w k ≤ 1 * w k := mul_le_mul_of_nonneg_right ht_sq hw_nn
            _ = w k := one_mul _
        exact Summable.of_nonneg_of_le hnn hle summable_w
      have hsj := hsn.sum_add_tsum_nat_add j
      rw [tsum_v1y_w_tail j, h0] at hsj
      exact hsj
    have hden_eq : wHalf * (1 / 2) + (den j - (p - 49 / 1200)) = den j := by
      unfold wHalf p; norm_num
    have hmul : wHalf * (s j * (1 / 2)) + s j * (den j - (p - 49 / 1200)) = num j := by
      calc wHalf * (s j * (1 / 2)) + s j * (den j - (p - 49 / 1200))
          = s j * (wHalf * (1 / 2) + (den j - (p - 49 / 1200))) := by ring
        _ = s j * den j := by rw [hden_eq]
        _ = num j := by unfold s; field_simp [ne_of_gt (den_pos j)]
    linarith

lemma piFun_ge_v1_on_qStar_yjm1 {j : ℕ} (hj : 1 ≤ j) {q : ℝ}
    (hq1 : qStar j ≤ q) (hq2 : q ≤ y (j - 1)) :
    v1Hi q ≤ piFun j q := by
  have ⟨hyq, _⟩ := qStar_mem_Ioo hj
  have hnot1 : ¬ q ≤ y j := by linarith
  have hj0 : j ≠ 0 := by omega
  unfold piFun
  simp only [hj0, ↓reduceIte, hnot1, hq2]
  have hdy : y (j - 1) - y j = t j := y_pred_sub hj
  have htm : y (j - 1) - 3 / 4 = 2 * t j := y_pred_sub_three_fourths hj
  have hyj_eq : y j = 3 / 4 + t j := rfl
  have hyjm1_eq : y (j - 1) = 3 / 4 + 2 * t j := by linarith
  have htj : 0 < t j := t_pos j
  have hfact : s j * y j + midSlope j * (q - y j) - v1Hi q = (y (j - 1) - q) * (q - qStar j) := by
    unfold qStar midSlope v1Hi
    rw [hdy, hyjm1_eq, hyj_eq]
    have htj_ne : t j ≠ 0 := ne_of_gt htj
    field_simp; ring
  nlinarith

lemma piFun_ge_v1_on_set {j : ℕ} (hj : 1 ≤ j) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) (x j) ∨ q = 1 / 2 ∨ q ∈ Set.Icc (qStar j) 1) :
    v1 q ≤ piFun j q := by
  have hj0 : j ≠ 0 := by omega
  rcases hq with ⟨hq0, hqx⟩ | rfl | ⟨hq1, hq2⟩
  · have hq_le_yj : q ≤ y j := by linarith [x_le_x0 j, y_gt_three_fourths j]
    unfold piFun; simp only [hj0, ↓reduceIte, hq_le_yj]
    exact v1_le_s_mul hq0 hqx
  · have hle : (1 / 2 : ℝ) ≤ y j := by linarith [y_gt_three_fourths j]
    unfold piFun; simp only [hj0, ↓reduceIte, hle]
    rw [v1_half]; linarith [s_pos j]
  · have hgt34 : 3 / 4 < q := lt_trans (y_gt_three_fourths j) (lt_of_lt_of_le (qStar_mem_Ioo hj).1 hq1)
    rw [v1_on_high hgt34]
    by_cases hle : q ≤ y (j - 1)
    · exact piFun_ge_v1_on_qStar_yjm1 hj hq1 hle
    · push Not at hle
      unfold piFun
      have hnot1 : ¬ q ≤ y j := by linarith [y_strictAnti (show j - 1 < j by omega)]
      simp [hj0, hnot1, not_le.mpr hle, v1Hi]

/-- Key `M₂` exclusion lemma: if `ν ∈ M2 v2`, `A ⊆ [0, 9/25]` or `A ⊆ (9/25, 1/2)` is an affine
    piece of `v2`, `B ⊆ (1/2, 1]` is an affine piece of `v2`, and the chord `(a, b)` passes strictly
    below `(1/2, 1)` for every `a ∈ A, b ∈ B`, then `ν A > 0 → ν B = 0`. -/
lemma M2_forbids_pair {ν : Measure ℝ} (hν : ν ∈ M2 v2)
    {A B : Set ℝ} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA_sub : A ⊆ Set.Ico (0 : ℝ) (1 / 2)) (hB_sub : B ⊆ Set.Ioc (1 / 2 : ℝ) 1)
    {a0 a1 b0 b1 : ℝ}
    (hA_aff : ∀ q ∈ A, v2 q = a0 + a1 * q)
    (hB_aff : ∀ q ∈ B, v2 q = b0 + b1 * q)
    (hbelow : ∀ a ∈ A, ∀ b ∈ B,
      ((b - 1 / 2) * (a0 + a1 * a) + (1 / 2 - a) * (b0 + b1 * b)) / (b - a) < 1)
    (hA_pos : 0 < ν A) :
    ν B = 0 := by
  by_contra hB_ne
  have hB_pos : 0 < ν B := pos_iff_ne_zero.mpr hB_ne
  have : IsProbabilityMeasure ν := hν.1.1
  have hA_fin : 0 < (ν A).toReal := ENNReal.toReal_pos (ne_of_gt hA_pos) (measure_ne_top ν A)
  have hB_fin : 0 < (ν B).toReal := ENNReal.toReal_pos (ne_of_gt hB_pos) (measure_ne_top ν B)
  -- Compute barycentres of A and B
  let DA := ∫ q in A, (1 / 2 - q) ∂ν
  let DB := ∫ q in B, (q - 1 / 2) ∂ν
  have hDA_pos : 0 < DA := by
    have hpos : ∀ᵐ q ∂(ν.restrict A), 0 < 1 / 2 - q := by
      filter_upwards [ae_restrict_mem hAm] with q hq
      linarith [(hA_sub hq).2]
    have hint : Integrable (fun q => 1 / 2 - q) (ν.restrict A) :=
      (isProb01_integrable_of_continuousOn hν.1 (continuous_const.sub continuous_id).continuousOn).restrict
    exact (setIntegral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => le_of_lt h) hint).mpr (by
      have : A ⊆ Function.support (fun q => 1 / 2 - q) := fun q hq => by
        show 1 / 2 - q ≠ 0; linarith [(hA_sub hq).2]
      exact lt_of_lt_of_le hA_pos (measure_mono (Set.subset_inter this subset_rfl)))
  have hDB_pos : 0 < DB := by
    have hpos : ∀ᵐ q ∂(ν.restrict B), 0 < q - 1 / 2 := by
      filter_upwards [ae_restrict_mem hBm] with q hq
      linarith [(hB_sub hq).1]
    have hint : Integrable (fun q => q - 1 / 2) (ν.restrict B) :=
      (isProb01_integrable_of_continuousOn hν.1 (continuous_id.sub continuous_const).continuousOn).restrict
    exact (setIntegral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => le_of_lt h) hint).mpr (by
      have : B ⊆ Function.support (fun q => q - 1 / 2) := fun q hq => by
        show q - 1 / 2 ≠ 0; linarith [(hB_sub hq).1]
      exact lt_of_lt_of_le hB_pos (measure_mono (Set.subset_inter this subset_rfl)))
  let α : ℝ := min 1 (DB / DA)
  let β : ℝ := min 1 (DA / DB)
  have hα0 : 0 < α := lt_min zero_lt_one (div_pos hDB_pos hDA_pos)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hβ0 : 0 < β := lt_min zero_lt_one (div_pos hDA_pos hDB_pos)
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hbal : α * DA = β * DB := by
    rcases le_total DA DB with h | h
    · have hαe : α = 1 := min_eq_left ((one_le_div hDA_pos).mpr h)
      have hβe : β = DA / DB := min_eq_right ((div_le_one hDB_pos).mpr h)
      rw [hαe, hβe]; field_simp
    · have hαe : α = DB / DA := min_eq_right ((div_le_one hDA_pos).mpr h)
      have hβe : β = 1 := min_eq_left ((one_le_div hDB_pos).mpr h)
      rw [hαe, hβe]; field_simp
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun q hqA hqB => by linarith [(hA_sub hqA).2, (hB_sub hqB).1]
  have hbary : α * ∫ q in A, (q - 1 / 2) ∂ν + β * ∫ q in B, (q - 1 / 2) ∂ν = 0 := by
    have : ∫ q in A, (q - 1 / 2) ∂ν = -DA := by
      show ∫ q in A, (q - 1 / 2) ∂ν = -(∫ q in A, (1 / 2 - q) ∂ν)
      rw [← integral_neg]; congr 1; ext q; ring
    rw [this]; show α * (-DA) + β * DB = 0; linarith
  have ⟨hρ_prob, hρ_mpc, hρ_int⟩ :=
    merge_isProb01_and_isMPC hν.1 hAm hBm hdisj (le_of_lt hα0) hα1 (le_of_lt hβ0) hβ1
      (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ I01) hbary
  have hle_v2 := hν.2 _ hρ_prob hρ_mpc
  have hv2_int := isProb01_integrable_of_continuousOn hν.1 v2_continuous.continuousOn
  rw [hρ_int v2 hv2_int] at hle_v2
  -- Rewrite ∫ v2 dν as sum over A, B, (A ∪ B)ᶜ
  have hν_decomp : ∫ q, v2 q ∂ν = ∫ q in A, v2 q ∂ν + ∫ q in B, v2 q ∂ν + ∫ q in (A ∪ B)ᶜ, v2 q ∂ν := by
    have h1 := setIntegral_union hdisj hBm hv2_int.integrableOn hv2_int.integrableOn
    have h2 := integral_add_compl (hAm.union hBm) hv2_int
    linarith
  rw [hν_decomp] at hle_v2
  -- Compute τ univ .toReal = α * (ν A).toReal + β * (ν B).toReal
  have hτ_mass : (ENNReal.ofReal α • ν.restrict A + ENNReal.ofReal β • ν.restrict B) Set.univ =
      ENNReal.ofReal (α * (ν A).toReal + β * (ν B).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg (le_of_lt hα0) ENNReal.toReal_nonneg)
        (mul_nonneg (le_of_lt hβ0) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (le_of_lt hα0), ENNReal.ofReal_mul (le_of_lt hβ0),
      ENNReal.ofReal_toReal (measure_ne_top ν A), ENNReal.ofReal_toReal (measure_ne_top ν B)]
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ]
  rw [hτ_mass, ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (le_of_lt hα0) ENNReal.toReal_nonneg)
      (mul_nonneg (le_of_lt hβ0) ENNReal.toReal_nonneg)), v2_half, mul_one] at hle_v2
  have hdiff : α * ∫ q in A, (1 - v2 q) ∂ν + β * ∫ q in B, (1 - v2 q) ∂ν ≤ 0 := by
    have hA_eq : ∫ q in A, (1 - v2 q) ∂ν = (ν A).toReal - ∫ q in A, v2 q ∂ν := by
      rw [integral_sub (integrable_const 1) hv2_int.integrableOn]
      simp [Measure.real]
    have hB_eq : ∫ q in B, (1 - v2 q) ∂ν = (ν B).toReal - ∫ q in B, v2 q ∂ν := by
      rw [integral_sub (integrable_const 1) hv2_int.integrableOn]
      simp [Measure.real]
    rw [hA_eq, hB_eq]; linarith
  have hid_sub_half : Integrable (fun q : ℝ => q - 1 / 2) ν :=
    isProb01_integrable_of_continuousOn hν.1 (continuous_id.sub continuous_const).continuousOn
  have hhalf_sub_id : Integrable (fun q : ℝ => 1 / 2 - q) ν :=
    isProb01_integrable_of_continuousOn hν.1 (continuous_const.sub continuous_id).continuousOn
  have hone_sub_v2 : Integrable (fun q : ℝ => 1 - v2 q) ν :=
    (integrable_const (1 : ℝ)).sub hv2_int
  have hinner : ∀ a : ℝ, ∫ b in B,
      ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν =
      DB * (1 - (a0 + a1 * a)) + (1 / 2 - a) * ∫ b in B, (1 - v2 b) ∂ν := by
    intro a
    have heq : Set.EqOn
        (fun b => (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b)))
        (fun b => (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - v2 b)) B := by
      intro b hb; dsimp only; rw [hB_aff b hb]
    rw [setIntegral_congr_fun hBm heq,
      integral_add (f := fun b => (b - 1 / 2) * (1 - (a0 + a1 * a)))
        (g := fun b => (1 / 2 - a) * (1 - v2 b))
        (hid_sub_half.mul_const _).integrableOn
        (hone_sub_v2.const_mul _).integrableOn,
      integral_mul_const, integral_const_mul]
  have hstrict : 0 < ∫ a in A, ∫ b in B,
      ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν ∂ν := by
    have hpos_int : ∀ a ∈ A, ∀ b ∈ B,
        0 < (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b)) := by
      intro a ha b hb
      have hbl := hbelow a ha b hb
      have hba : 0 < b - a := by linarith [(hA_sub ha).2, (hB_sub hb).1]
      rw [div_lt_one hba] at hbl
      linarith
    have hinner_pos : ∀ a ∈ A, 0 < ∫ b in B,
        ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν := by
      intro a ha
      have hint_b : Integrable (fun b =>
          (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) (ν.restrict B) :=
        (isProb01_integrable_of_continuousOn hν.1 (by fun_prop)).restrict
      have hae_b : ∀ᵐ b ∂(ν.restrict B),
          0 < (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b)) := by
        filter_upwards [ae_restrict_mem hBm] with b hb; exact hpos_int a ha b hb
      refine (setIntegral_pos_iff_support_of_nonneg_ae (hae_b.mono fun _ h => le_of_lt h) hint_b).mpr ?_
      have hsub : B ⊆ Function.support (fun b =>
          (b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) :=
        fun b hb => ne_of_gt (hpos_int a ha b hb)
      exact lt_of_lt_of_le hB_pos (measure_mono (Set.subset_inter hsub subset_rfl))
    have hint_a : Integrable (fun a => ∫ b in B,
        ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν) (ν.restrict A) := by
      simp_rw [hinner]
      exact (isProb01_integrable_of_continuousOn hν.1 (by fun_prop)).restrict
    have hae_a : ∀ᵐ a ∂(ν.restrict A), 0 < ∫ b in B,
        ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν := by
      filter_upwards [ae_restrict_mem hAm] with a ha; exact hinner_pos a ha
    refine (setIntegral_pos_iff_support_of_nonneg_ae (hae_a.mono fun _ h => le_of_lt h) hint_a).mpr ?_
    have hsub : A ⊆ Function.support (fun a => ∫ b in B,
        ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν) :=
      fun a ha => ne_of_gt (hinner_pos a ha)
    exact lt_of_lt_of_le hA_pos (measure_mono (Set.subset_inter hsub subset_rfl))
  have hdbl_eq : ∫ a in A, ∫ b in B,
      ((b - 1 / 2) * (1 - (a0 + a1 * a)) + (1 / 2 - a) * (1 - (b0 + b1 * b))) ∂ν ∂ν =
      DB * ∫ a in A, (1 - v2 a) ∂ν + DA * ∫ b in B, (1 - v2 b) ∂ν := by
    simp_rw [hinner]
    have heqA : Set.EqOn
        (fun a => DB * (1 - (a0 + a1 * a)) + (1 / 2 - a) * ∫ b in B, (1 - v2 b) ∂ν)
        (fun a => DB * (1 - v2 a) + (1 / 2 - a) * ∫ b in B, (1 - v2 b) ∂ν) A := by
      intro a ha; dsimp only; rw [hA_aff a ha]
    rw [setIntegral_congr_fun hAm heqA,
      integral_add (f := fun a => DB * (1 - v2 a))
        (g := fun a => (1 / 2 - a) * ∫ b in B, (1 - v2 b) ∂ν)
        (hone_sub_v2.const_mul _).integrableOn
        (hhalf_sub_id.mul_const _).integrableOn,
      integral_const_mul, integral_mul_const]
  rw [hdbl_eq] at hstrict
  -- Since α * DA = β * DB and α, β > 0, (α * DA) * (DB * IA + DA * IB) = DA * DB * (α * IA + β * IB)!
  have hrel : (α * DA) * (DB * ∫ a in A, (1 - v2 a) ∂ν + DA * ∫ b in B, (1 - v2 b) ∂ν) =
      (DA * DB) * (α * ∫ a in A, (1 - v2 a) ∂ν + β * ∫ b in B, (1 - v2 b) ∂ν) := by
    calc (α * DA) * (DB * ∫ a in A, (1 - v2 a) ∂ν + DA * ∫ b in B, (1 - v2 b) ∂ν)
        = (DA * DB) * (α * ∫ a in A, (1 - v2 a) ∂ν) + DA * (α * DA) * ∫ b in B, (1 - v2 b) ∂ν := by ring
      _ = (DA * DB) * (α * ∫ a in A, (1 - v2 a) ∂ν) + DA * (β * DB) * ∫ b in B, (1 - v2 b) ∂ν := by rw [hbal]
      _ = (DA * DB) * (α * ∫ a in A, (1 - v2 a) ∂ν + β * ∫ b in B, (1 - v2 b) ∂ν) := by ring
  have hpos1 : 0 < α * DA * (DB * ∫ a in A, (1 - v2 a) ∂ν + DA * ∫ b in B, (1 - v2 b) ∂ν) :=
    mul_pos (mul_pos hα0 hDA_pos) hstrict
  have hle2 : DA * DB * (α * ∫ a in A, (1 - v2 a) ∂ν + β * ∫ b in B, (1 - v2 b) ∂ν) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (mul_pos hDA_pos hDB_pos)) hdiff
  linarith

/-- Helper: if `ν ∈ M2 v2` and `0 < ν A` for `A ⊆ [0, 9/25]` with `∀ a ∈ A, xOfY q0 < a`
    (where `q0 ∈ [3/4, 1]`), then `ν (Set.Ioo (1/2) q0) = 0`. -/
lemma M2_forbids_Ioo_right {ν : Measure ℝ} (hν : ν ∈ M2 v2)
    {A : Set ℝ} (hAm : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (0 : ℝ) (9 / 25))
    {q0 : ℝ} (hq0_1 : 3 / 4 ≤ q0) (hq0_2 : q0 ≤ 1)
    (hgt : ∀ a ∈ A, xOfY q0 < a) (hA_pos : 0 < ν A) :
    ν (Set.Ioo (1 / 2) q0) = 0 := by
  have hA_ico : A ⊆ Set.Ico (0 : ℝ) (1 / 2) := fun a ha => ⟨(hA_sub ha).1, by linarith [(hA_sub ha).2]⟩
  have hA_aff : ∀ a ∈ A, v2 a = 0 + 0 * a := fun a ha => by
    rw [v2_zero (hA_sub ha).2]; ring
  -- Piece 1: (1/2, 3/5]
  have h1 : ν (Set.Ioc (1 / 2 : ℝ) (3 / 5)) = 0 := by
    refine M2_forbids_pair (a0 := 0) (a1 := 0) (b0 := 6) (b1 := -10) hν hAm measurableSet_Ioc hA_ico
      (fun b hb => ⟨hb.1, by linarith [hb.2]⟩) hA_aff
      (fun b hb => by rw [v2_seg3 hb.1 hb.2]; ring) ?_ hA_pos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [(hA_sub ha).2, hb.1]
    rw [div_lt_one hba]; nlinarith [(hA_sub ha).2, hb.1, hb.2]
  -- Piece 2: (3/5, 3/4]
  have h2 : ν (Set.Ioc (3 / 5 : ℝ) (3 / 4)) = 0 := by
    refine M2_forbids_pair (a0 := 0) (a1 := 0) (b0 := -37 / 5) (b1 := 37 / 3) hν hAm measurableSet_Ioc hA_ico
      (fun b hb => ⟨by linarith [hb.1], by linarith [hb.2]⟩) hA_aff
      (fun b hb => by rw [v2_seg4 hb.1 hb.2]; ring) ?_ hA_pos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [(hA_sub ha).2, hb.1]
    rw [div_lt_one hba]
    have hx_gt : xOfY (3 / 4) < a := by
      have : xOfY (3 / 4) ≤ xOfY q0 :=
        xOfY_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩ ⟨hq0_1, hq0_2⟩ hq0_1
      linarith [hgt a ha]
    rw [xOfY_three_fourths] at hx_gt
    unfold xInf at hx_gt
    nlinarith [(hA_sub ha).2, hb.1, hb.2]
  -- Piece 3: (3/4, q0)
  have h3 : ν (Set.Ioo (3 / 4) q0) = 0 := by
    refine M2_forbids_pair (a0 := 0) (a1 := 0) (b0 := -113 / 20) (b1 := 10) hν hAm measurableSet_Ioo hA_ico
      (fun b hb => ⟨by linarith [hb.1], by linarith [hb.2]⟩) hA_aff
      (fun b hb => by rw [v2_seg5 hb.1]; ring) ?_ hA_pos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [(hA_sub ha).2, hb.1]
    rw [div_lt_one hba]
    have hxb : xOfY b < a := lt_trans
      (xOfY_strictMonoOn ⟨le_of_lt hb.1, by linarith [hb.2]⟩ ⟨hq0_1, hq0_2⟩ hb.2) (hgt a ha)
    unfold xOfY at hxb
    have hdb : 0 < 10 * b - 133 / 20 := by linarith [hb.1]
    rw [div_lt_iff₀ hdb] at hxb
    linarith
  have hsub : Set.Ioo (1 / 2) q0 ⊆ Set.Ioc (1 / 2 : ℝ) (3 / 5) ∪ Set.Ioc (3 / 5 : ℝ) (3 / 4) ∪ Set.Ioo (3 / 4) q0 := by
    intro q ⟨hq1, hq2⟩
    by_cases hc1 : q ≤ 3 / 5
    · exact Or.inl (Or.inl ⟨hq1, hc1⟩)
    · by_cases hc2 : q ≤ 3 / 4
      · exact Or.inl (Or.inr ⟨by linarith, hc2⟩)
      · exact Or.inr ⟨by linarith, hq2⟩
  exact measure_mono_null hsub (by
    rw [measure_union_null (measure_union_null h1 h2) h3])

lemma not_mem_ae_of_null {ν : Measure ℝ} {S : Set ℝ} (hS : ν S = 0) :
    ∀ᵐ q ∂ν, q ∉ S := by
  refine ae_iff.mpr ?_
  simpa only [not_not, Set.setOf_mem_eq] using hS

/-- Helper: if `ν ∈ M2 v2` and `0 < ν (Set.Ioo (9/25) (1/2))`, then `ν (Set.Ioc (1/2) 1) = 0`. -/
lemma M2_forbids_mid_right {ν : Measure ℝ} (hν : ν ∈ M2 v2)
    (hpos : 0 < ν (Set.Ioo (9 / 25 : ℝ) (1 / 2))) :
    ν (Set.Ioc (1 / 2 : ℝ) 1) = 0 := by
  have hA_ico : Set.Ioo (9 / 25 : ℝ) (1 / 2) ⊆ Set.Ico (0 : ℝ) (1 / 2) :=
    fun a ha => ⟨by linarith [ha.1], ha.2⟩
  have hA_aff : ∀ a ∈ Set.Ioo (9 / 25 : ℝ) (1 / 2), v2 a = -18 / 7 + 50 / 7 * a := fun a ha => by
    rw [v2_mid ha.1 (le_of_lt ha.2)]; ring
  have h1 : ν (Set.Ioc (1 / 2 : ℝ) (3 / 5)) = 0 := by
    refine M2_forbids_pair (a0 := -18 / 7) (a1 := 50 / 7) (b0 := 6) (b1 := -10) hν measurableSet_Ioo measurableSet_Ioc hA_ico
      (fun b hb => ⟨hb.1, by linarith [hb.2]⟩) hA_aff
      (fun b hb => by rw [v2_seg3 hb.1 hb.2]; ring) ?_ hpos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [ha.2, hb.1]
    rw [div_lt_one hba]
    have hpos_rhs : 0 < (b - a) - ((b - 1 / 2) * (-18 / 7 + 50 / 7 * a) + (1 / 2 - a) * (6 + -10 * b)) := by
      have : (b - a) - ((b - 1 / 2) * (-18 / 7 + 50 / 7 * a) + (1 / 2 - a) * (6 + -10 * b)) =
          (1 / 2 - a) * (10 * (b - 1 / 2)) + (b - 1 / 2) * ((50 / 7) * (1 / 2 - a)) := by ring
      rw [this]
      have ha2 : 0 < 1 / 2 - a := by linarith [ha.2]
      have hb1 : 0 < b - 1 / 2 := by linarith [hb.1]
      positivity
    linarith
  have h2 : ν (Set.Ioc (3 / 5 : ℝ) (3 / 4)) = 0 := by
    refine M2_forbids_pair (a0 := -18 / 7) (a1 := 50 / 7) (b0 := -37 / 5) (b1 := 37 / 3) hν measurableSet_Ioo measurableSet_Ioc hA_ico
      (fun b hb => ⟨by linarith [hb.1], by linarith [hb.2]⟩) hA_aff
      (fun b hb => by rw [v2_seg4 hb.1 hb.2]; ring) ?_ hpos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [ha.2, hb.1]
    rw [div_lt_one hba]
    have ha2 : 0 < 1 / 2 - a := by linarith [ha.2]
    have hb1 : 0 < b - 1 / 2 := by linarith [hb.1]
    have hdiff_id : (b - a) - ((b - 1 / 2) * (-18 / 7 + 50 / 7 * a) + (1 / 2 - a) * (-37 / 5 + 37 / 3 * b)) =
        (1 / 2 - a) * ((50 / 7 : ℝ) * (b - 1 / 2) + 1 - (37 / 3 : ℝ) * (b - 3 / 5)) := by ring
    have hpos2 : 0 < (50 / 7 : ℝ) * (b - 1 / 2) + 1 - (37 / 3 : ℝ) * (b - 3 / 5) := by linarith [hb.1, hb.2]
    linarith [mul_pos ha2 hpos2]
  have h3 : ν (Set.Ioc (3 / 4 : ℝ) 1) = 0 := by
    refine M2_forbids_pair (a0 := -18 / 7) (a1 := 50 / 7) (b0 := -113 / 20) (b1 := 10) hν measurableSet_Ioo measurableSet_Ioc hA_ico
      (fun b hb => ⟨by linarith [hb.1], hb.2⟩) hA_aff
      (fun b hb => by rw [v2_seg5 hb.1]; ring) ?_ hpos
    intro a ha b hb
    have hba : 0 < b - a := by linarith [ha.2, hb.1]
    rw [div_lt_one hba]
    have ha2 : 0 < 1 / 2 - a := by linarith [ha.2]
    have hb1 : 0 < b - 1 / 2 := by linarith [hb.1]
    have : (b - a) - ((b - 1 / 2) * (-18 / 7 + 50 / 7 * a) + (1 / 2 - a) * (-113 / 20 + 10 * b)) =
        (1 / 2 - a) * (1 + (50 / 7 : ℝ) * (b - 1 / 2) - (10 * b - 113 / 20)) := by ring
    have hpos2 : 0 < 1 + (50 / 7 : ℝ) * (b - 1 / 2) - (10 * b - 113 / 20) := by linarith [hb.2]
    linarith [mul_pos ha2 hpos2]
  have hsub : Set.Ioc (1 / 2 : ℝ) 1 ⊆ Set.Ioc (1 / 2 : ℝ) (3 / 5) ∪ Set.Ioc (3 / 5 : ℝ) (3 / 4) ∪ Set.Ioc (3 / 4 : ℝ) 1 := by
    intro q ⟨hq1, hq2⟩
    by_cases hc1 : q ≤ 3 / 5
    · exact Or.inl (Or.inl ⟨hq1, hc1⟩)
    · by_cases hc2 : q ≤ 3 / 4
      · exact Or.inl (Or.inr ⟨by linarith, hc2⟩)
      · exact Or.inr ⟨by linarith, hq2⟩
  exact measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)

/-- `μStar ∈ M1 v1 v2`. -/
lemma μStar_mem_M1 : μStar ∈ M1 v1 v2 := by
  refine ⟨μStar_mem_M2, fun ν hν hmpc => ?_⟩
  have hv1_int : Integrable v1 ν :=
    isProb01_integrable_of_continuousOn hν.1 v1_continuous.continuousOn
  -- First, ν has no mass above y 0
  have hν_upper : ν (Set.Ioi (y 0)) = 0 := by
    refine isMPC_support_upper hν.1 μStar_isProb01 hmpc ?_
    filter_upwards [μStar_ae_mem_K] with q hq
    rcases hq with (rfl | rfl | rfl) | ⟨k, rfl⟩
    · linarith [y_gt_three_fourths 0]
    · linarith [y_gt_three_fourths 0]
    · linarith [y_gt_three_fourths 0]
    · exact y_strictAnti.antitone (Nat.zero_le k)
  -- Case 1: ν puts positive mass on (9/25, 1/2)
  by_cases hmid : 0 < ν (Set.Ioo (9 / 25 : ℝ) (1 / 2))
  · have hright0 := M2_forbids_mid_right hν hmid
    refine integral_le_of_price hν.1 (piFun_convex 0) (piFun_continuous 0).continuousOn
      hv1_int hmpc ?_ (μStar_integral_piFun 0)
    have hnot : ∀ᵐ q ∂ν, q ∉ Set.Ioc (1 / 2 : ℝ) 1 := not_mem_ae_of_null hright0
    filter_upwards [isProb01_ae_mem hν.1, hnot] with q hq hq2
    have hle : q ≤ 1 / 2 := by
      by_contra hgt; push Not at hgt; exact hq2 ⟨hgt, hq.2⟩
    unfold piFun; simp only [↓reduceIte]
    exact v1_le_s0_mul_on_half hq.1 hle
  · have hmid0 : ν (Set.Ioo (9 / 25 : ℝ) (1 / 2)) = 0 := le_antisymm (not_lt.mp hmid) bot_le
    have hnot_mid : ∀ᵐ q ∂ν, q ∉ Set.Ioo (9 / 25 : ℝ) (1 / 2) := not_mem_ae_of_null hmid0
    -- Case 2: ν puts zero mass on (xInf, 9/25]
    by_cases hlow : ν (Set.Ioc xInf (9 / 25 : ℝ)) = 0
    · let v1Tilde : ℝ → ℝ := fun q => (max (q - 3 / 4) 0) ^ 2
      have hconv : ConvexOn ℝ I01 v1Tilde := by
        have h1 : ConvexOn ℝ I01 (fun q => max (q - 3 / 4) 0) :=
          ((convexOn_id (convex_Icc 0 1)).sub (concaveOn_const (3 / 4) (convex_Icc 0 1))).sup
            (convexOn_const 0 (convex_Icc 0 1))
        refine ⟨convex_Icc 0 1, fun a ha b hb u v hu hv huv => ?_⟩
        have hle := h1.2 ha hb hu hv huv
        have hnn_c : 0 ≤ max (u * a + v * b - 3 / 4) 0 := le_max_right _ _
        have hnn_a : 0 ≤ max (a - 3 / 4) 0 := le_max_right _ _
        have hnn_b : 0 ≤ max (b - 3 / 4) 0 := le_max_right _ _
        have hsq : (max (u * a + v * b - 3 / 4) 0) ^ 2 ≤
            (u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0) ^ 2 := by
          have : 0 ≤ u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0 := by positivity
          exact sq_le_sq' (by linarith) hle
        have hjen : (u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0) ^ 2 ≤
            u * (max (a - 3 / 4) 0) ^ 2 + v * (max (b - 3 / 4) 0) ^ 2 := by
          have : u * (max (a - 3 / 4) 0) ^ 2 + v * (max (b - 3 / 4) 0) ^ 2 -
              (u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0) ^ 2 =
              u * v * (max (a - 3 / 4) 0 - max (b - 3 / 4) 0) ^ 2 := by
            calc u * (max (a - 3 / 4) 0) ^ 2 + v * (max (b - 3 / 4) 0) ^ 2 -
                  (u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0) ^ 2
                = (u + v) * (u * (max (a - 3 / 4) 0) ^ 2 + v * (max (b - 3 / 4) 0) ^ 2) -
                  (u * max (a - 3 / 4) 0 + v * max (b - 3 / 4) 0) ^ 2 := by rw [huv, one_mul]
              _ = u * v * (max (a - 3 / 4) 0 - max (b - 3 / 4) 0) ^ 2 := by ring
          linarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (max (a - 3 / 4) 0 - max (b - 3 / 4) 0))]
        exact le_trans hsq hjen
      have hcont : ContinuousOn v1Tilde I01 := by
        exact (((continuous_id.sub continuous_const).max continuous_const).pow 2).continuousOn
      have hμeq : ∫ q, v1Tilde q ∂μStar = ∫ q, v1 q ∂μStar := by
        refine integral_congr_ae ?_
        filter_upwards [μStar_ae_mem_K] with q hq
        rcases hq with (rfl | rfl | rfl) | ⟨k, rfl⟩
        · simp [v1Tilde, v1_zero]; norm_num
        · rw [v1_half]; simp [v1Tilde]; norm_num
        · simp [v1Tilde, v1_three_fourths]
        · have hy := y_gt_three_fourths k
          rw [v1_on_high hy]; simp [v1Tilde, max_eq_left (by linarith : (0 : ℝ) ≤ y k - 3 / 4)]
      refine integral_le_of_price hν.1 hconv hcont hv1_int hmpc ?_ hμeq
      have hnot_low : ∀ᵐ q ∂ν, q ∉ Set.Ioc xInf (9 / 25 : ℝ) := not_mem_ae_of_null hlow
      filter_upwards [isProb01_ae_mem hν.1, hnot_mid, hnot_low] with q hq hqm hql
      by_cases hc1 : q ≤ xInf
      · rw [v1_le_xInf hc1]; exact sq_nonneg _
      · push Not at hc1
        by_cases hc2 : q ≤ 9 / 25
        · exact absurd ⟨hc1, hc2⟩ hql
        · push Not at hc2
          by_cases hc3 : q < 1 / 2
          · exact absurd ⟨hc2, hc3⟩ hqm
          · push Not at hc3
            rcases eq_or_lt_of_le hc3 with rfl | hgt
            · rw [v1_half]; exact sq_nonneg _
            · by_cases hc4 : q ≤ 3 / 4
              · rw [v1_on_flat hgt hc4]; exact sq_nonneg _
              · push Not at hc4
                rw [v1_on_high hc4]; simp [v1Tilde, max_eq_left (by linarith : (0 : ℝ) ≤ q - 3 / 4)]
    · -- Case 3: ν (Ioc xInf (9/25)) > 0
      have hlow_pos : 0 < ν (Set.Ioc xInf (9 / 25 : ℝ)) := pos_iff_ne_zero.mpr hlow
      -- Partition (xInf, 9/25] = (x 1, x 0] ∪ ⋃_{j ≥ 1} ( (m j, x j] ∪ (x (j+1), m j] )
      have hcover : Set.Ioc xInf (9 / 25 : ℝ) ⊆
          Set.Ioc (x 1) (x 0) ∪
          ⋃ j : ℕ, (Set.Ioc (m (j + 1)) (x (j + 1)) ∪ Set.Ioc (x (j + 2)) (m (j + 1))) := by
        intro q ⟨hq1, hq2⟩
        by_cases hc : x 1 < q
        · exact Or.inl ⟨hc, hq2⟩
        · push Not at hc
          have hlt : ∃ n : ℕ, x n < q :=
            (tendsto_x_xInf.eventually (gt_mem_nhds hq1)).exists
          obtain ⟨n, hn⟩ := hlt
          let k := Nat.find (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
            ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
          have hk := Nat.find_spec (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
            ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
          have hqk : q ≤ x k := by
            by_contra hgt; push Not at hgt
            have hk2 : 2 ≤ k := by
              by_contra hlt2; have : k = 1 := by omega
              rw [this] at hgt; linarith
            exact Nat.find_min (show ∃ i : ℕ, 1 ≤ i ∧ x (i + 1) < q from
              ⟨max n 1, le_max_right n 1, lt_of_le_of_lt (x_strictAnti.antitone (by omega)) hn⟩)
              (show k - 1 < k by omega) ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
          refine Or.inr (Set.mem_iUnion.mpr ⟨k - 1, ?_⟩)
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
          have hk_eq2 : k - 1 + 2 = k + 1 := by omega
          rw [hk_eq, hk_eq2]
          by_cases hqm : q ≤ m k
          · exact Or.inr ⟨hk.2, hqm⟩
          · push Not at hqm; exact Or.inl ⟨hqm, hqk⟩
      -- Pick the largest piece (smallest index) with positive ν-measure!
      by_cases htop : 0 < ν (Set.Ioc (x 1) (x 0))
      · have hforb := M2_forbids_Ioo_right hν measurableSet_Ioc
          (fun a ha => ⟨by have ha1 : x 1 < a := ha.1; linarith [x_gt_xInf 1, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num], ha.2⟩)
          (le_of_lt (y_gt_three_fourths 0)) (by linarith [y_le_seventeen_twentieths 0])
          (fun a ha => ha.1) htop
        -- Also forbid q = y 0 using (x 1, x 0] and {y 0}
        have hforb_y0 : ν {y 0} = 0 := by
          refine M2_forbids_pair (a0 := 0) (a1 := 0) (b0 := -113 / 20) (b1 := 10)
            hν measurableSet_Ioc (measurableSet_singleton (y 0))
            (fun a ha => ⟨by linarith [x_gt_xInf 1, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num, ha.1],
              by linarith [ha.2, show x 0 = 9 / 25 from rfl]⟩)
            (fun b hb => by simp at hb; rw [hb]; exact ⟨by linarith [y_gt_three_fourths 0], by linarith [y_le_seventeen_twentieths 0]⟩)
            (fun a ha => by rw [v2_zero ha.2]; ring)
            (fun b hb => by simp at hb; rw [hb, v2_seg5 (y_gt_three_fourths 0)]; ring) ?_ htop
          intro a ha b hb
          simp at hb; rw [hb]
          have hba : 0 < y 0 - a := by linarith [ha.2, show x 0 = 9 / 25 from rfl, y_gt_three_fourths 0]
          rw [div_lt_one hba]
          have hxb : xOfY (y 0) < a := ha.1
          unfold xOfY at hxb
          have hdb : 0 < 10 * y 0 - 133 / 20 := by linarith [y_gt_three_fourths 0]
          rw [div_lt_iff₀ hdb] at hxb
          linarith
        refine integral_le_of_price hν.1 (piFun_convex 0) (piFun_continuous 0).continuousOn
          hv1_int hmpc ?_ (μStar_integral_piFun 0)
        have hnot1 : ∀ᵐ q ∂ν, q ∉ Set.Ioi (y 0) := not_mem_ae_of_null hν_upper
        have hnot2 : ∀ᵐ q ∂ν, q ∉ Set.Ioo (1 / 2) (y 0) := not_mem_ae_of_null hforb
        have hnot3 : ∀ᵐ q ∂ν, q ∉ ({y 0} : Set ℝ) := not_mem_ae_of_null hforb_y0
        filter_upwards [isProb01_ae_mem hν.1, hnot1, hnot2, hnot3] with q hq h1 h2 h3
        have hle : q ≤ 1 / 2 := by
          by_contra hgt; push Not at hgt
          by_cases hc : q < y 0
          · exact h2 ⟨hgt, hc⟩
          · push Not at hc
            rcases eq_or_lt_of_le hc with rfl | hgt'
            · exact h3 rfl
            · exact h1 hgt'
        unfold piFun; simp only [↓reduceIte]
        exact v1_le_s0_mul_on_half hq.1 hle
      · have htop0 : ν (Set.Ioc (x 1) (x 0)) = 0 := le_antisymm (not_lt.mp htop) bot_le
        have hex : ∃ j : ℕ, 0 < ν (Set.Ioc (m (j + 1)) (x (j + 1)) ∪ Set.Ioc (x (j + 2)) (m (j + 1))) := by
          by_contra hall
          push Not at hall
          have h0_iU : ν (⋃ j : ℕ, (Set.Ioc (m (j + 1)) (x (j + 1)) ∪ Set.Ioc (x (j + 2)) (m (j + 1)))) = 0 :=
            measure_iUnion_null (fun j => le_antisymm (hall j) bot_le)
          have := measure_mono_null hcover (measure_union_null htop0 h0_iU)
          exact hlow this
        let j0 := Nat.find hex
        have hj0 := Nat.find_spec hex
        have hprev_zero : ∀ i < j0, ν (Set.Ioc (x (i + 2)) (x (i + 1))) = 0 := by
          intro i hi
          have h0 := le_antisymm (not_lt.mp (Nat.find_min hex hi)) bot_le
          refine measure_mono_null (fun q ⟨hq1, hq2⟩ => ?_) h0
          by_cases hqm : q ≤ m (i + 1)
          · exact Or.inr ⟨hq1, hqm⟩
          · push Not at hqm; exact Or.inl ⟨hqm, hq2⟩
        have hν_oo : ν (Set.Ioo (x (j0 + 1)) (1 / 2)) = 0 := by
          have hsub : Set.Ioo (x (j0 + 1)) (1 / 2) ⊆
              Set.Ioo (9 / 25 : ℝ) (1 / 2) ∪ Set.Ioc (x 1) (x 0) ∪
              ⋃ i ∈ Finset.range j0, Set.Ioc (x (i + 2)) (x (i + 1)) := by
            intro q ⟨hq1, hq2⟩
            by_cases hc0 : 9 / 25 < q
            · exact Or.inl (Or.inl ⟨hc0, hq2⟩)
            · push Not at hc0
              by_cases hc1 : x 1 < q
              · exact Or.inl (Or.inr ⟨hc1, hc0⟩)
              · push Not at hc1
                have hlt : ∃ i < j0, x (i + 2) < q ∧ q ≤ x (i + 1) := by
                  have haux : ∀ n : ℕ, x (n + 1) < q → q ≤ x 1 → ∃ i < n, x (i + 2) < q ∧ q ≤ x (i + 1) := by
                    intro n
                    induction n with
                    | zero => intro ha hb; linarith
                    | succ n ih =>
                      intro ha hb
                      by_cases hc : q ≤ x (n + 1)
                      · exact ⟨n, Nat.lt_succ_self n, ha, hc⟩
                      · obtain ⟨i, hi, h1, h2⟩ := ih (not_le.mp hc) hb
                        exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self n), h1, h2⟩
                  exact haux j0 hq1 hc1
                obtain ⟨i, hi, h1, h2⟩ := hlt
                exact Or.inr (Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨h1, h2⟩)
          have hfin_u : ν (⋃ i ∈ Finset.range j0, Set.Ioc (x (i + 2)) (x (i + 1))) = 0 :=
            measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr
              (fun i hi => hprev_zero i (Finset.mem_range.mp hi))
          exact measure_mono_null hsub (measure_union_null (measure_union_null hmid0 htop0) hfin_u)
        -- Split hj0 into upper half (m (j0+1), x (j0+1)] vs lower half (x (j0+2), m (j0+1)]
        by_cases hup : 0 < ν (Set.Ioc (m (j0 + 1)) (x (j0 + 1)))
        · have hj1 : 1 ≤ j0 + 1 := Nat.succ_pos j0
          have hqs_mem := qStar_mem_Ioo hj1
          have hforb := M2_forbids_Ioo_right hν measurableSet_Ioc
            (fun a ha => ⟨by have ha1 : x (j0 + 2) < a := lt_trans (m_mem_Ioo hj1).1 ha.1; linarith [x_gt_xInf (j0 + 2), xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num],
              le_trans ha.2 (x_le_x0 (j0 + 1))⟩)
            (le_of_lt (lt_trans (y_gt_three_fourths (j0 + 1)) hqs_mem.1))
            (by have := hqs_mem.2; simp only [Nat.add_sub_cancel] at this; linarith [y_le_seventeen_twentieths j0])
            (fun a ha => ha.1) hup
          refine integral_le_of_price hν.1 (piFun_convex (j0 + 1)) (piFun_continuous (j0 + 1)).continuousOn
            hv1_int hmpc ?_ (μStar_integral_piFun (j0 + 1))
          have hnot1 : ∀ᵐ q ∂ν, q ∉ Set.Ioo (x (j0 + 1)) (1 / 2) := not_mem_ae_of_null hν_oo
          have hnot2 : ∀ᵐ q ∂ν, q ∉ Set.Ioo (1 / 2) (qStar (j0 + 1)) := not_mem_ae_of_null hforb
          filter_upwards [isProb01_ae_mem hν.1, hnot1, hnot2] with q hq h1 h2
          refine piFun_ge_v1_on_set hj1 ?_
          by_cases hc1 : q ≤ x (j0 + 1)
          · exact Or.inl ⟨hq.1, hc1⟩
          · push Not at hc1
            by_cases hc2 : q < 1 / 2
            · exact absurd ⟨hc1, hc2⟩ h1
            · push Not at hc2
              rcases eq_or_lt_of_le hc2 with rfl | hgt
              · exact Or.inr (Or.inl rfl)
              · by_cases hc3 : q < qStar (j0 + 1)
                · exact absurd ⟨hgt, hc3⟩ h2
                · exact Or.inr (Or.inr ⟨not_lt.mp hc3, hq.2⟩)
        · -- Lower half (x (j0+2), m (j0+1)] has positive measure → use π_{j0+2}
          have hup0 : ν (Set.Ioc (m (j0 + 1)) (x (j0 + 1))) = 0 := le_antisymm (not_lt.mp hup) bot_le
          have hlo : 0 < ν (Set.Ioc (x (j0 + 2)) (m (j0 + 1))) := by
            by_contra hc; have hlo0 := le_antisymm (not_lt.mp hc) bot_le
            exact absurd (measure_union_null hup0 hlo0) (ne_of_gt hj0)
          have hj2 : 1 ≤ j0 + 2 := by omega
          have hforb := M2_forbids_Ioo_right hν measurableSet_Ioc
            (fun a ha => ⟨by have ha1 : x (j0 + 2) < a := ha.1; linarith [x_gt_xInf (j0 + 2), xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num],
              le_trans ha.2 (le_trans (le_of_lt (m_mem_Ioo (Nat.succ_pos j0)).2) (x_le_x0 (j0 + 1)))⟩)
            (le_of_lt (y_gt_three_fourths (j0 + 1))) (by linarith [y_le_seventeen_twentieths (j0 + 1)])
            (fun a ha => ha.1) hlo
          refine integral_le_of_price hν.1 (piFun_convex (j0 + 2)) (piFun_continuous (j0 + 2)).continuousOn
            hv1_int hmpc ?_ (μStar_integral_piFun (j0 + 2))
          have hnot1 : ∀ᵐ q ∂ν, q ∉ Set.Ioo (x (j0 + 1)) (1 / 2) := not_mem_ae_of_null hν_oo
          have hnot2 : ∀ᵐ q ∂ν, q ∉ Set.Ioc (m (j0 + 1)) (x (j0 + 1)) := not_mem_ae_of_null hup0
          have hnot3 : ∀ᵐ q ∂ν, q ∉ Set.Ioo (1 / 2) (y (j0 + 1)) := not_mem_ae_of_null hforb
          filter_upwards [isProb01_ae_mem hν.1, hnot1, hnot2, hnot3] with q hq h1 h2 h3
          by_cases hc1 : q ≤ m (j0 + 1)
          · -- On [0, m (j0+1)], v1 q ≤ s (j0+2) * q = piFun (j0+2) q
            have hq_le_y : q ≤ y (j0 + 2) := by
              linarith [(m_mem_Ioo (Nat.succ_pos j0)).2, x_le_x0 (j0 + 1), y_gt_three_fourths (j0 + 2)]
            unfold piFun
            simp only [show j0 + 2 ≠ 0 by omega, ↓reduceIte, hq_le_y]
            by_cases hq_x2 : q ≤ x (j0 + 2)
            · exact v1_le_s_mul hq.1 hq_x2
            · push Not at hq_x2
              rw [v1_on_sawtooth (Nat.succ_pos j0) hq_x2 (le_trans hc1 (le_of_lt (m_mem_Ioo (Nat.succ_pos j0)).2))]
              simp only [hc1, ↓reduceIte]
              have hm1 := (m_mem_Ioo (Nat.succ_pos j0)).1
              have hd : 0 < m (j0 + 1) - x (j0 + 2) := by linarith
              rw [div_le_iff₀ hd]
              have hdiff_id : s (j0 + 2) * q * (m (j0 + 1) - x (j0 + 2)) -
                  s (j0 + 2) * x (j0 + 2) * (m (j0 + 1) - q) =
                  s (j0 + 2) * m (j0 + 1) * (q - x (j0 + 2)) := by ring
              have hnn : 0 ≤ s (j0 + 2) * m (j0 + 1) * (q - x (j0 + 2)) :=
                mul_nonneg (mul_nonneg (le_of_lt (s_pos (j0 + 2)))
                  (by linarith [x_gt_xInf (j0 + 2), xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]))
                  (by linarith)
              linarith
          · push Not at hc1
            by_cases hc2 : q ≤ x (j0 + 1)
            · exact absurd ⟨hc1, hc2⟩ h2
            · push Not at hc2
              by_cases hc3 : q < 1 / 2
              · exact absurd ⟨hc2, hc3⟩ h1
              · push Not at hc3
                rcases eq_or_lt_of_le hc3 with rfl | hgt
                · exact piFun_ge_v1_on_set hj2 (Or.inr (Or.inl rfl))
                · by_cases hc4 : q < y (j0 + 1)
                  · exact absurd ⟨hgt, hc4⟩ h3
                  · push Not at hc4
                    exact piFun_ge_v1_on_set hj2 (Or.inr (Or.inr ⟨le_trans (le_of_lt (qStar_mem_Ioo hj2).2) hc4, hq.2⟩))

/-! ### 10. Weak duality on ALL Borel probabilities in `M1 v1 v2` (repaired Part B) -/

/-- For every `μ ∈ M1 v1 v2` with mean `p = 3/20` and every `j : ℕ`,
    the repaired deterrence inequality `(*_j')` holds: `∫ gFun j dμ ≥ s j * p`. -/
lemma deterrence_ineq {μ : Measure ℝ} (hμ : μ ∈ M1 v1 v2) (hmean : HasMean μ p) (j : ℕ) :
    s j * p ≤ ∫ q, gFun j q ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  let L : Set ℝ := if j = 0 then Set.Icc (0 : ℝ) 1 else Set.Ico (0 : ℝ) (y (j - 1))
  have hLm : MeasurableSet L := by
    dsimp [L]; split_ifs; exact measurableSet_Icc; exact measurableSet_Ico
  let A : Set ℝ := L ∩ Set.Ioi (x j)
  let B : Set ℝ := Set.Ico (0 : ℝ) (x j)
  have hAm : MeasurableSet A := hLm.inter measurableSet_Ioi
  have hBm : MeasurableSet B := measurableSet_Ico
  have hdisj : Disjoint A B :=
    Set.disjoint_left.mpr fun q hqA hqB => by
      linarith [Set.mem_Ioi.mp hqA.2, (Set.mem_Ico.mp hqB).2]
  have hxj_pos : 0 < x j := by linarith [x_gt_xInf j, xInf_gt_p, show (0 : ℝ) < p by unfold p; norm_num]
  have hxj_le : x j ≤ 9 / 25 := x_le_x0 j
  have hxj_mem : x j ∈ I01 := ⟨le_of_lt hxj_pos, by linarith⟩
  -- Mass of L ≥ 4/5 via Markov's inequality
  have hm_ge : (4 / 5 : ℝ) ≤ (μ L).toReal := by
    by_cases hj : j = 0
    · have hLu : μ L = 1 := by
        simp only [L, hj, ↓reduceIte]
        have := measure_add_measure_compl (s := I01) isClosed_Icc.measurableSet (μ := μ)
        rw [hμ.1.1.2, add_zero, measure_univ] at this; exact this
      rw [hLu]; norm_num
    · have hLcompl_le : (μ (Set.Ici (y (j - 1)))).toReal ≤ 1 / 5 := by
        have hid_int : Integrable (fun q : ℝ => q) μ :=
    isProb01_integrable_of_continuousOn hμ.1.1 continuous_id.continuousOn
        have hmark : (3 / 4 : ℝ) * (μ (Set.Ici (y (j - 1)))).toReal ≤ ∫ q in Set.Ici (y (j - 1)), q ∂μ := by
          have : ∫ q in Set.Ici (y (j - 1)), (3 / 4 : ℝ) ∂μ ≤ ∫ q in Set.Ici (y (j - 1)), q ∂μ := by
            refine setIntegral_mono_on (integrable_const _).integrableOn hid_int.integrableOn
              measurableSet_Ici fun q hq => by linarith [y_gt_three_fourths (j - 1), Set.mem_Ici.mp hq]
          simpa [Measure.real, mul_comm] using this
        have hle_p : ∫ q in Set.Ici (y (j - 1)), q ∂μ ≤ p := by
          rw [← hmean]
          refine setIntegral_le_integral hid_int ?_
          filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact hq.1
        unfold p at hle_p; linarith
      have hsum : (μ L).toReal + (μ (Set.Ici (y (j - 1)))).toReal = 1 := by
        have hsub : Set.Icc (0 : ℝ) 1 ⊆ L ∪ Set.Ici (y (j - 1)) := by
          intro q hq; dsimp [L]; simp only [hj, ↓reduceIte]
          by_cases hc : q < y (j - 1)
          · exact Or.inl ⟨hq.1, hc⟩
          · exact Or.inr (not_lt.mp hc)
        have hd : Disjoint L (Set.Ici (y (j - 1))) :=
          Set.disjoint_left.mpr fun q hq1 hq2 => by
            dsimp [L] at hq1; simp only [hj, ↓reduceIte] at hq1
            linarith [hq1.2, Set.mem_Ici.mp hq2]
        have h1 : μ (L ∪ Set.Ici (y (j - 1))) = 1 := by
          have := measure_mono (μ := μ) hsub
          have hI01 : μ I01 = 1 := by
            have h := measure_add_measure_compl (s := I01) isClosed_Icc.measurableSet (μ := μ)
            rw [hμ.1.1.2, add_zero, measure_univ] at h; exact h
          change μ I01 ≤ _ at this; rw [hI01] at this
          exact le_antisymm (prob_le_one) this
        rw [measure_union hd measurableSet_Ici] at h1
        have := congrArg ENNReal.toReal h1
        rwa [ENNReal.toReal_add (measure_ne_top μ L) (measure_ne_top μ _), ENNReal.toReal_one] at this
      linarith
  -- Compute A_val = ∫_A (q - x j) dμ ≥ 0 and B_val = ∫_B (x j - q) dμ > 0
  let Aval := ∫ q in A, (q - x j) ∂μ
  let Bval := ∫ q in B, (x j - q) ∂μ
  have hid_int : Integrable (fun q : ℝ => q) μ :=
    isProb01_integrable_of_continuousOn hμ.1.1 continuous_id.continuousOn
  have hAval_nn : 0 ≤ Aval := by
    refine setIntegral_nonneg hAm fun q hq => by linarith [Set.mem_Ioi.mp hq.2]
  have hdiff_neg : Aval - Bval < 0 := by
    have hL_eq : ∫ q in L, (q - x j) ∂μ = Aval - Bval := by
      have hL_split : L = A ∪ B ∪ (L ∩ {x j}) := by
        ext q; simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ico,
          Set.mem_singleton_iff]
        constructor
        · intro hqL
          have hq0 : 0 ≤ q := by
            dsimp [L] at hqL; split_ifs at hqL <;> exact hqL.1
          rcases lt_trichotomy q (x j) with hlt | rfl | hgt
          · exact Or.inl (Or.inr ⟨hq0, hlt⟩)
          · exact Or.inr ⟨hqL, rfl⟩
          · exact Or.inl (Or.inl ⟨hqL, hgt⟩)
        · rintro ((⟨hqL, _⟩ | ⟨hq0, hqlt⟩) | ⟨hqL, _⟩)
          · exact hqL
          · dsimp [L]; split_ifs
            · exact ⟨hq0, by linarith⟩
            · exact ⟨hq0, by linarith [y_gt_three_fourths (j - 1)]⟩
          · exact hqL
      have hL_int : Integrable (fun q => q - x j) μ := hid_int.sub (integrable_const _)
      have hd1 : Disjoint (A ∪ B) (L ∩ {x j}) :=
        Set.disjoint_left.mpr fun q hq1 hq2 => by
          have : q = x j := hq2.2
          subst this
          rcases hq1 with hqA | hqB
          · linarith [Set.mem_Ioi.mp hqA.2]
          · linarith [(Set.mem_Ico.mp hqB).2]
      have hzero : ∫ q in L ∩ {x j}, (q - x j) ∂μ = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => by
          rw [Set.mem_singleton_iff.mp hq.2, sub_self]
      conv_lhs => rw [hL_split]
      rw [setIntegral_union hd1 (hLm.inter (measurableSet_singleton _)) hL_int.integrableOn hL_int.integrableOn,
        hzero, add_zero, setIntegral_union hdisj hBm hL_int.integrableOn hL_int.integrableOn]
      have hB_neg : ∫ q in B, (q - x j) ∂μ = -Bval := by
        show _ = -(∫ q in B, (x j - q) ∂μ); rw [← integral_neg]; congr 1; ext q; ring
      rw [hB_neg]; ring
    have hML : ∫ q in L, q ∂μ ≤ p := by
      rw [← hmean]
      refine setIntegral_le_integral hid_int ?_
      filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact hq.1
    have hL_calc : ∫ q in L, (q - x j) ∂μ = ∫ q in L, q ∂μ - (μ L).toReal * x j := by
      rw [integral_sub hid_int.integrableOn (integrable_const _).integrableOn]
      simp [Measure.real]
    have hmx_gt_p : p < (μ L).toReal * x j := by
      have h1 : (4 / 5 : ℝ) * xInf ≤ (μ L).toReal * x j :=
        mul_le_mul hm_ge (le_of_lt (x_gt_xInf j)) (by unfold xInf; norm_num) (by linarith)
      have h2 : p < (4 / 5 : ℝ) * xInf := by unfold xInf p; norm_num
      linarith
    linarith
  have hBval_pos : 0 < Bval := by linarith
  let θ : ℝ := Aval / Bval
  have hθ0 : 0 ≤ θ := div_nonneg hAval_nn (le_of_lt hBval_pos)
  have hθ1 : θ ≤ 1 := by rw [div_le_one hBval_pos]; linarith
  have hbary : θ * ∫ q in B, (q - x j) ∂μ + 1 * ∫ q in A, (q - x j) ∂μ = 0 := by
    have : ∫ q in B, (q - x j) ∂μ = -Bval := by
      show _ = -(∫ q in B, (x j - q) ∂μ); rw [← integral_neg]; congr 1; ext q; ring
    rw [this]; show (Aval / Bval) * (-Bval) + 1 * Aval = 0
    field_simp [ne_of_gt hBval_pos]; ring
  have ⟨hν_prob, hν_mpc, hν_int⟩ :=
    merge_isProb01_and_isMPC hμ.1.1 hBm hAm hdisj.symm hθ0 hθ1 zero_le_one le_rfl hxj_mem hbary
  -- Show ν ∈ M2 v2 via an explicit convex price function φ_j
  let ν : Measure ℝ :=
    ENNReal.ofReal (1 - θ) • μ.restrict B + ENNReal.ofReal (1 - 1) • μ.restrict A +
    μ.restrict (B ∪ A)ᶜ +
    (ENNReal.ofReal θ • μ.restrict B + ENNReal.ofReal 1 • μ.restrict A) Set.univ • Measure.dirac (x j)
  have hν_M2 : ν ∈ M2 v2 := by
    let φ : ℝ → ℝ :=
      if j = 0 then
        fun q => if q ≤ x 0 then 0 else (50 / 7 : ℝ) * (q - x 0)
      else
        fun q =>
          if q ≤ x j then 0
          else if q ≤ y (j - 1) then v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j)
          else 10 * q - 113 / 20
    have hφ_cont : ContinuousOn φ I01 := by
      dsimp [φ]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        refine (Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_).continuousOn
        intro q hq; change q = x 0 at hq; rw [hq]; ring
      · simp only [hj, ↓reduceIte]
        refine (Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_).continuousOn
        · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
          intro q hq
          change q = y (j - 1) at hq
          have hv2y := v2_seg5 (y_gt_three_fourths (j - 1))
          have hd : y (j - 1) - x j ≠ 0 := by linarith [x_le_x0 j, y_gt_three_fourths (j - 1)]
          rw [hq, hv2y]
          field_simp
        · intro q hq
          change q = x j at hq
          rw [hq, if_pos (by linarith [x_le_x0 j, y_gt_three_fourths (j - 1)])]; ring
    have hφ_conv : ConvexOn ℝ I01 φ := by
      dsimp [φ]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        have heq : ∀ q : ℝ, (if q ≤ x 0 then (0 : ℝ) else (50 / 7 : ℝ) * (q - x 0)) =
            max 0 ((50 / 7 : ℝ) * (q - x 0)) := by
          intro q
          split_ifs with h
          · exact (max_eq_left (by linarith)).symm
          · exact (max_eq_right (by linarith)).symm
        exact ((convexOn_const 0 (convex_Icc 0 1)).sup
          (((convexOn_id (convex_Icc 0 1)).sub (concaveOn_const (x 0) (convex_Icc 0 1))).smul
            (by norm_num : (0 : ℝ) ≤ 50 / 7))).congr (fun q _ => (heq q).symm)
      · simp only [hj, ↓reduceIte]
        have hxj_eq : x j = xOfY (y (j - 1)) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          simp [x]
        have hdy_pos : 0 < y (j - 1) - x j := by linarith [x_le_x0 j, y_gt_three_fourths (j - 1)]
        have hv2y : v2 (y (j - 1)) = 10 * y (j - 1) - 113 / 20 := v2_seg5 (y_gt_three_fourths (j - 1))
        have hmid_pos : 0 ≤ v2 (y (j - 1)) / (y (j - 1) - x j) := by
          rw [hv2y]; exact div_nonneg (by linarith [y_gt_three_fourths (j - 1)]) (le_of_lt hdy_pos)
        have hmid_lt10 : v2 (y (j - 1)) / (y (j - 1) - x j) < 10 := by
          rw [div_lt_iff₀ hdy_pos, hv2y]
          linarith [x_le_x0 j, show (9 / 25 : ℝ) < 113 / 200 by norm_num]
        have heq : ∀ q : ℝ,
            (if q ≤ x j then 0
              else if q ≤ y (j - 1) then v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j)
              else 10 * q - 113 / 20) =
            max (max 0 (v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j))) (10 * q - 113 / 20) := by
          intro q
          have hval_y : v2 (y (j - 1)) / (y (j - 1) - x j) * (y (j - 1) - x j) = 10 * y (j - 1) - 113 / 20 := by
            rw [div_mul_cancel₀ _ (ne_of_gt hdy_pos), hv2y]
          split_ifs with h1 h2
          · have h_m : v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hmid_pos (by linarith)
            have h_r : 10 * q - 113 / 20 ≤ 0 := by linarith [x_le_x0 j]
            rw [max_eq_left h_m, max_eq_left h_r]
          · have h_m : 0 ≤ v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j) :=
              mul_nonneg hmid_pos (by linarith)
            have h_r : 10 * q - 113 / 20 ≤ v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j) := by
              nlinarith
            rw [max_eq_right h_m, max_eq_left h_r]
          · have h_r : v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j) ≤ 10 * q - 113 / 20 := by
              nlinarith
            have h_0 : 0 ≤ 10 * q - 113 / 20 := by linarith [y_gt_three_fourths (j - 1)]
            exact (max_eq_right (max_le h_0 h_r)).symm
        exact ((ConvexOn.sup (convexOn_const 0 (convex_Icc 0 1))
          (((convexOn_id (convex_Icc 0 1)).sub (concaveOn_const (x j) (convex_Icc 0 1))).smul hmid_pos)).sup
          (((convexOn_id (convex_Icc 0 1)).smul (by norm_num : (0 : ℝ) ≤ 10)).sub
            (concaveOn_const (113 / 20) (convex_Icc 0 1)))).congr (fun q _ => (heq q).symm)
    refine mem_M2_of_price hν_prob hφ_conv hφ_cont v2_continuous.measurable ?_ ?_ ?_
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn v2_continuous.continuousOn
      exact ⟨C, hC⟩
    · intro q hq
      dsimp [φ]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        have hx0 : x 0 = 9 / 25 := rfl
        rw [hx0]
        by_cases h1 : q ≤ 9 / 25
        · rw [if_pos h1, v2_zero h1]
        · rw [if_neg h1]; push Not at h1
          by_cases h2 : q ≤ 1 / 2
          · rw [v2_mid h1 h2]
          · push Not at h2
            by_cases h3 : q ≤ 3 / 5
            · rw [v2_seg3 h2 h3]; linarith
            · push Not at h3
              by_cases h4 : q ≤ 3 / 4
              · rw [v2_seg4 h3 h4]; linarith
              · push Not at h4
                rw [v2_seg5 h4]; linarith [hq.2]
      · simp only [hj, ↓reduceIte]
        have hxj_eq : x j = xOfY (y (j - 1)) := by
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          simp [x]
        have hdy_pos : 0 < y (j - 1) - x j := by linarith [x_le_x0 j, y_gt_three_fourths (j - 1)]
        have hv2y : v2 (y (j - 1)) = 10 * y (j - 1) - 113 / 20 := v2_seg5 (y_gt_three_fourths (j - 1))
        -- Chord (x j, y (j-1)) passes right through (1/2, 1)!
        have hhalf_eq : v2 (y (j - 1)) / (y (j - 1) - x j) * (1 / 2 - x j) = 1 := by
          have hx_lin : (10 * y (j - 1) - 133 / 20) * x j = 4 * y (j - 1) - 113 / 40 := by
            rw [hxj_eq]; unfold xOfY
            have hden : 10 * y (j - 1) - 133 / 20 ≠ 0 := by linarith [y_gt_three_fourths (j - 1)]
            exact mul_div_cancel₀ _ hden
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq (ne_of_gt hdy_pos), hv2y]
          linarith
        have hslope_pos : 0 < v2 (y (j - 1)) / (y (j - 1) - x j) := by
          rw [hv2y]; exact div_nonneg (by linarith [y_gt_three_fourths (j - 1)]) (le_of_lt hdy_pos) |>.lt_of_ne' (by
            intro hc; rw [div_eq_zero_iff] at hc
            rcases hc with h1 | h2 <;> linarith [y_gt_three_fourths (j - 1)])
        have hslope_lt10 : v2 (y (j - 1)) / (y (j - 1) - x j) < 10 := by
          rw [div_lt_iff₀ hdy_pos, hv2y]; linarith [x_le_x0 j]
        split_ifs with h1 h2
        · exact le_of_eq (v2_zero (le_trans h1 (x_le_x0 j)))
        · by_cases hs1 : q ≤ 9 / 25
          · rw [v2_zero hs1]; exact mul_nonneg (le_of_lt hslope_pos) (by linarith)
          · push Not at hs1
            by_cases hs2 : q ≤ 1 / 2
            · rw [v2_mid hs1 hs2]
              have hval_half : v2 (y (j - 1)) / (y (j - 1) - x j) * (1 / 2 - x j) = 1 := hhalf_eq
              have : v2 (y (j - 1)) / (y (j - 1) - x j) < 50 / 7 := by
                have hx_lt : x j < 9 / 25 := by
                  rw [hxj_eq]; exact xOfY_le_x0 (le_of_lt (y_gt_three_fourths (j - 1))) (y_le_seventeen_twentieths (j - 1))
                nlinarith
              nlinarith
            · push Not at hs2
              by_cases hs3 : q ≤ 3 / 5
              · rw [v2_seg3 hs2 hs3]; nlinarith
              · push Not at hs3
                by_cases hs4 : q ≤ 3 / 4
                · rw [v2_seg4 hs3 hs4]
                  have hslope_gt : (17 / 5 : ℝ) ≤ v2 (y (j - 1)) / (y (j - 1) - x j) := by
                    have hx_gt : xInf < x j := x_gt_xInf j
                    unfold xInf at hx_gt
                    nlinarith [hhalf_eq]
                  have h35 : 0 ≤ v2 (y (j - 1)) / (y (j - 1) - x j) * (3 / 5 - x j) :=
                    mul_nonneg (le_of_lt hslope_pos) (by linarith [x_le_x0 j])
                  have h34 : 37 / 20 ≤ v2 (y (j - 1)) / (y (j - 1) - x j) * (3 / 4 - x j) := by
                    nlinarith [hhalf_eq, hslope_gt]
                  have hlin : (3 / 4 - q) * (v2 (y (j - 1)) / (y (j - 1) - x j) * (3 / 5 - x j)) +
                      (q - 3 / 5) * (v2 (y (j - 1)) / (y (j - 1) - x j) * (3 / 4 - x j)) =
                      (3 / 20 : ℝ) * (v2 (y (j - 1)) / (y (j - 1) - x j) * (q - x j)) := by ring
                  nlinarith
                · push Not at hs4
                  rw [v2_seg5 hs4]
                  have hval_y : v2 (y (j - 1)) / (y (j - 1) - x j) * (y (j - 1) - x j) = 10 * y (j - 1) - 113 / 20 := by
                    rw [div_mul_cancel₀ _ (ne_of_gt hdy_pos), hv2y]
                  nlinarith
        · push Not at h2
          rw [v2_seg5 (lt_trans (y_gt_three_fourths (j - 1)) h2)]
    · -- v2 = φ almost everywhere under ν (supported in [0, x j] ∪ [y (j-1), 1])
      let E : Set ℝ := Set.Icc 0 (x j) ∪ (if j = 0 then ∅ else Set.Ici (y (j - 1)))
      have hEm : MeasurableSet E := by
        dsimp [E]; split_ifs
        · exact measurableSet_Icc.union MeasurableSet.empty
        · exact measurableSet_Icc.union measurableSet_Ici
      have hE_eq : ∀ q ∈ E, v2 q = φ q := by
        intro q hq; dsimp [E, φ] at hq ⊢
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte, Set.union_empty] at hq ⊢
          rw [v2_zero (le_trans hq.2 (x_le_x0 0)), if_pos hq.2]
        · simp only [hj, ↓reduceIte] at hq ⊢
          rcases hq with ⟨_, hqx⟩ | hqy
          · rw [v2_zero (le_trans hqx (x_le_x0 j)), if_pos hqx]
          · rw [v2_seg5_ge (le_trans (le_of_lt (y_gt_three_fourths (j - 1))) hqy)]
            have hnot1 : ¬ q ≤ x j := by linarith [x_le_x0 j, y_gt_three_fourths (j - 1), Set.mem_Ici.mp hqy]
            simp only [hnot1, ↓reduceIte]
            split_ifs with hle
            · have heq : q = y (j - 1) := le_antisymm hle hqy
              rw [heq, div_mul_cancel₀ _ (ne_of_gt (by linarith [x_le_x0 j, y_gt_three_fourths (j - 1)] : 0 < y (j - 1) - x j)),
                v2_seg5 (y_gt_three_fourths (j - 1))]
            · rfl
      refine (ae_iff.mpr ?_).mono fun q hq => hE_eq q hq
      have hE_compl_zero : ∀ F : Set ℝ, MeasurableSet F → F ⊆ Eᶜ →
          ((ENNReal.ofReal (1 - θ) • μ.restrict B + ENNReal.ofReal (1 - 1) • μ.restrict A +
            μ.restrict (B ∪ A)ᶜ) +
            (ENNReal.ofReal θ • μ.restrict B + ENNReal.ofReal 1 • μ.restrict A) Set.univ •
            Measure.dirac (x j)) Eᶜ = 0 := by
        intro _ _ _
        simp only [sub_self, ENNReal.ofReal_zero, zero_smul, add_zero, add_apply,
          smul_apply, smul_eq_mul, Measure.restrict_apply hEm.compl]
        have h1 : Eᶜ ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hqE, hqB⟩ =>
          hqE (Or.inl ⟨hqB.1, le_of_lt hqB.2⟩)
        have h2 : Eᶜ ∩ (B ∪ A)ᶜ ⊆ I01ᶜ := by
          intro q ⟨hqE, hqBA⟩ hqI
          apply hqE
          by_cases hq_le : q ≤ x j
          · exact Or.inl ⟨hqI.1, hq_le⟩
          · push Not at hq_le
            by_cases hj : j = 0
            · exfalso; apply hqBA; exact Or.inr ⟨by dsimp [L]; simp [hj]; exact hqI, hq_le⟩
            · by_contra hc
              have hlt : q < y (j - 1) := not_le.mp (fun h => hc (Or.inr (by show q ∈ if j = 0 then ∅ else Set.Ici (y (j - 1)); simp [hj]; exact h)))
              exact hqBA (Or.inr ⟨by dsimp [L]; simp [hj]; exact ⟨hqI.1, hlt⟩, hq_le⟩)
        have hdir : Measure.dirac (x j) Eᶜ = 0 := by
          rw [Measure.dirac_apply' _ hEm.compl]
          have hmem : x j ∈ E := Or.inl ⟨le_of_lt hxj_pos, le_rfl⟩
          exact Set.indicator_of_notMem (by simp [hmem]) _
        have h2_zero : μ (Eᶜ ∩ (B ∪ A)ᶜ) = 0 := measure_mono_null h2 hμ.1.1.2
        rw [h1, measure_empty, mul_zero, zero_add, h2_zero, hdir, mul_zero, add_zero]
      exact hE_compl_zero Eᶜ hEm.compl subset_rfl
  -- Now apply M1 deterrence: ∫ v1 dν ≤ ∫ v1 dμ
  have hdet := hμ.2 _ hν_M2 hν_mpc
  have hv1_int := isProb01_integrable_of_continuousOn hμ.1.1 v1_continuous.continuousOn
  rw [hν_int v1 hv1_int] at hdet
  have hμ_decomp : ∫ q, v1 q ∂μ = ∫ q in B, v1 q ∂μ + ∫ q in A, v1 q ∂μ + ∫ q in (B ∪ A)ᶜ, v1 q ∂μ := by
    have h1 := setIntegral_union hdisj.symm hAm hv1_int.integrableOn hv1_int.integrableOn
    have h2 := integral_add_compl (hBm.union hAm) hv1_int
    linarith
  rw [hμ_decomp] at hdet
  have hτ_mass : (ENNReal.ofReal θ • μ.restrict B + ENNReal.ofReal 1 • μ.restrict A) Set.univ =
      ENNReal.ofReal (θ * (μ B).toReal + (μ A).toReal) := by
    rw [ENNReal.ofReal_add (mul_nonneg hθ0 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul hθ0, ENNReal.ofReal_toReal (measure_ne_top μ B),
      ENNReal.ofReal_toReal (measure_ne_top μ A)]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, ENNReal.ofReal_one, one_mul]
  rw [hτ_mass, ENNReal.toReal_ofReal (by positivity), v1_at_x j] at hdet
  have hstep1 : θ * ∫ q in B, (s j * x j - v1 q) ∂μ + ∫ q in A, (s j * x j - v1 q) ∂μ ≤ 0 := by
    have hB_eq : ∫ q in B, (s j * x j - v1 q) ∂μ = (μ B).toReal * (s j * x j) - ∫ q in B, v1 q ∂μ := by
      rw [integral_sub (integrable_const _).integrableOn hv1_int.integrableOn]; simp [Measure.real]
    have hA_eq : ∫ q in A, (s j * x j - v1 q) ∂μ = (μ A).toReal * (s j * x j) - ∫ q in A, v1 q ∂μ := by
      rw [integral_sub (integrable_const _).integrableOn hv1_int.integrableOn]; simp [Measure.real]
    rw [hB_eq, hA_eq]; linarith
  -- Rewrite using θ * s j * Bval = s j * Aval
  have hBA_bal : θ * (s j * Bval) = s j * Aval := by
    show (Aval / Bval) * (s j * Bval) = s j * Aval
    field_simp [ne_of_gt hBval_pos]
  have hB_rewrite : ∫ q in B, (s j * x j - v1 q) ∂μ = s j * Bval + ∫ q in B, (s j * q - v1 q) ∂μ := by
    have : (fun q => s j * x j - v1 q) = (fun q => s j * (x j - q) + (s j * q - v1 q)) := by
      ext q; ring
    have hi1 : Integrable (fun q => s j * (x j - q)) μ :=
      ((integrable_const (x j)).sub hid_int).const_mul (s j)
    have hi2 : Integrable (fun q => s j * q - v1 q) μ :=
      (hid_int.const_mul (s j)).sub hv1_int
    rw [this, integral_add hi1.integrableOn hi2.integrableOn, integral_const_mul]
  have hA_rewrite : ∫ q in A, (s j * x j - v1 q) ∂μ = -(s j * Aval) + ∫ q in A, (s j * q - v1 q) ∂μ := by
    have : (fun q => s j * x j - v1 q) = (fun q => -(s j * (q - x j)) + (s j * q - v1 q)) := by
      ext q; ring
    have hi1 : Integrable (fun q => -(s j * (q - x j))) μ :=
      ((hid_int.sub (integrable_const (x j))).const_mul (s j)).neg
    have hi2 : Integrable (fun q => s j * q - v1 q) μ :=
      (hid_int.const_mul (s j)).sub hv1_int
    rw [this, integral_add hi1.integrableOn hi2.integrableOn, integral_neg, integral_const_mul]
  rw [hB_rewrite, hA_rewrite] at hstep1
  have hstep2 : θ * ∫ q in B, (s j * q - v1 q) ∂μ + ∫ q in A, (s j * q - v1 q) ∂μ ≤ 0 := by linarith
  have hB_nn : 0 ≤ ∫ q in B, (s j * q - v1 q) ∂μ :=
    setIntegral_nonneg hBm fun q hq => by linarith [v1_le_s_mul hq.1 (le_of_lt hq.2)]
  have hA_le : ∫ q in A, (s j * q - v1 q) ∂μ ≤ 0 := by nlinarith
  -- Compare ∫ (gFun j q - s j * q) dμ with -∫_A (s j * q - v1 q) dμ!
  have hg_diff : ∫ q, (gFun j q - s j * q) ∂μ = ∫ q in A, (v1 q - s j * q) ∂μ := by
    have hsplit : ∫ q, (gFun j q - s j * q) ∂μ =
        ∫ q in A, (gFun j q - s j * q) ∂μ + ∫ q in Aᶜ, (gFun j q - s j * q) ∂μ :=
      (integral_add_compl hAm
        ((isProb01_integrable_of_bounded_measurable hμ.1.1 (gFun_measurable j) (1 / 16) (fun q hq => by
          rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq)).sub
          (hid_int.const_mul _))).symm
    rw [hsplit]
    have h1 : ∫ q in A, (gFun j q - s j * q) ∂μ = ∫ q in A, (v1 q - s j * q) ∂μ := by
      refine setIntegral_congr_fun hAm fun q hq => ?_
      unfold gFun
      have hnot : ¬ q ≤ x j := not_le.mpr hq.2
      simp only [hnot, ↓reduceIte]
      by_cases hj : j = 0
      · simp [hj]
      · simp [hj, show q < y (j - 1) by have := hq.1; dsimp [L] at this; simp only [hj, ↓reduceIte] at this; exact this.2]
    have h2 : ∫ q in Aᶜ, (gFun j q - s j * q) ∂μ = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [isProb01_ae_mem hμ.1.1] with q hq hqAc
      unfold gFun
      by_cases hle : q ≤ x j
      · simp [hle]
      · push Not at hle
        simp only [hle.not_ge, ↓reduceIte]
        by_cases hj : j = 0
        · exfalso; exact hqAc ⟨by dsimp [L]; simp [hj]; exact hq, hle⟩
        · simp only [hj, ↓reduceIte]
          by_cases hlt : q < y (j - 1)
          · exfalso; exact hqAc ⟨by dsimp [L]; simp [hj]; exact ⟨hq.1, hlt⟩, hle⟩
          · simp [hlt]
    rw [h1, h2, add_zero]
  have hneg : ∫ q in A, (v1 q - s j * q) ∂μ = -(∫ q in A, (s j * q - v1 q) ∂μ) := by
    rw [← integral_neg]; congr 1; ext q; ring
  have hg_int : Integrable (gFun j) μ :=
    isProb01_integrable_of_bounded_measurable hμ.1.1 (gFun_measurable j) (1 / 16) (fun q hq => by
      rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq)
  have hsub := integral_sub hg_int (hid_int.const_mul (s j))
  rw [integral_const_mul, hmean] at hsub
  linarith

/-- Weak duality on ALL Borel probability measures in `M1 v1 v2` with mean `p`. -/
lemma integral_cPrime_ge {μ : Measure ℝ} (hμ : μ ∈ M1 v1 v2) (hmean : HasMean μ p) :
    p * SLam ≤ ∫ q, cPrime q ∂μ := by
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hswap : ∫ q, cPrime q ∂μ = ∑' j : ℕ, lam j * ∫ q, gFun j q ∂μ := by
    unfold cPrime
    rw [integral_tsum (f := fun j q => lam j * gFun j q)
      (fun j => (measurable_const.mul (gFun_measurable j)).aestronglyMeasurable)
      (by
        have hbd : ∀ j : ℕ, ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μ ≤ ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := by
          intro j
          calc ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μ
              ≤ ∫⁻ _, ENNReal.ofReal (lam j * (1 / 16 : ℝ)) ∂μ := by
                refine lintegral_mono_ae ?_
                filter_upwards [isProb01_ae_mem hμ.1.1] with q hq
                rw [Real.enorm_eq_ofReal (mul_nonneg (by unfold lam; positivity) (gFun_nonneg hq.1))]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (gFun_le_one hq) (by unfold lam; positivity))
            _ = ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := by simp
        refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' j : ℕ, lam j * (1 / 16 : ℝ))))
        calc ∑' j : ℕ, ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μ
            ≤ ∑' j : ℕ, ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' j : ℕ, lam j * (1 / 16 : ℝ)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold lam; positivity)
                (summable_lam.mul_right (1 / 16 : ℝ))).symm)]
    refine tsum_congr fun j => integral_const_mul (lam j) (gFun j)
  rw [hswap]
  have hs_rhs : Summable (fun j : ℕ => lam j * (s j * p)) := by
    simpa [mul_assoc] using summable_lam_s.mul_right p
  have hs_lhs : Summable (fun j : ℕ => lam j * ∫ q, gFun j q ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (by unfold lam; positivity)
        (integral_nonneg_of_ae (by filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact gFun_nonneg hq.1)))
      (fun j => mul_le_mul_of_nonneg_left (by
        calc ∫ q, gFun j q ∂μ ≤ ∫ _, (1 / 16 : ℝ) ∂μ :=
              integral_mono_ae
                (isProb01_integrable_of_bounded_measurable hμ.1.1 (gFun_measurable j) (1 / 16) (fun q hq => by
                  rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq))
                (integrable_const _)
                (by filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact gFun_le_one hq)
            _ = 1 / 16 := by simp) (by unfold lam; positivity))
      (summable_lam.mul_right (1 / 16 : ℝ))
  calc p * SLam = ∑' j : ℕ, lam j * (s j * p) := by
        unfold SLam; rw [← tsum_mul_left]; refine tsum_congr fun j => by ring
    _ ≤ ∑' j : ℕ, lam j * ∫ q, gFun j q ∂μ :=
        Summable.tsum_le_tsum
          (fun j => mul_le_mul_of_nonneg_left (deterrence_ineq hμ hmean j) (by unfold lam; positivity))
          hs_rhs hs_lhs

lemma μStar_integral_cPrime : ∫ q, cPrime q ∂μStar = p * SLam := by
  have hswap : ∫ q, cPrime q ∂μStar = ∑' j : ℕ, lam j * ∫ q, gFun j q ∂μStar := by
    unfold cPrime
    have : IsProbabilityMeasure μStar := μStar_isProb01.1
    rw [integral_tsum (f := fun j q => lam j * gFun j q)
      (fun j => (measurable_const.mul (gFun_measurable j)).aestronglyMeasurable)
      (by
        have hbd : ∀ j : ℕ, ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μStar ≤ ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := by
          intro j
          calc ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μStar
              ≤ ∫⁻ _, ENNReal.ofReal (lam j * (1 / 16 : ℝ)) ∂μStar := by
                refine lintegral_mono_ae ?_
                filter_upwards [isProb01_ae_mem μStar_isProb01] with q hq
                rw [Real.enorm_eq_ofReal (mul_nonneg (by unfold lam; positivity) (gFun_nonneg hq.1))]
                exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (gFun_le_one hq) (by unfold lam; positivity))
            _ = ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := by simp
        refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' j : ℕ, lam j * (1 / 16 : ℝ))))
        calc ∑' j : ℕ, ∫⁻ q, ‖lam j * gFun j q‖ₑ ∂μStar
            ≤ ∑' j : ℕ, ENNReal.ofReal (lam j * (1 / 16 : ℝ)) := tsum_le_tsum hbd
          _ = ENNReal.ofReal (∑' j : ℕ, lam j * (1 / 16 : ℝ)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun j => by unfold lam; positivity)
                (summable_lam.mul_right (1 / 16 : ℝ))).symm)]
    refine tsum_congr fun j => integral_const_mul (lam j) (gFun j)
  rw [hswap]
  have htight : ∀ j : ℕ, ∫ q, gFun j q ∂μStar = s j * p := by
    intro j
    have hg_int := isProb01_integrable_of_bounded_measurable μStar_isProb01 (gFun_measurable j) (1 / 16)
      (fun q hq => by rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq)
    have hs_g : Summable (fun k : ℕ => gFun j (y k) * w k) := by
      refine Summable.of_nonneg_of_le
        (fun k => mul_nonneg (gFun_nonneg (y_mem_I01 k).1) (by unfold w; positivity))
        (fun k => mul_le_mul_of_nonneg_right (gFun_le_one (y_mem_I01 k)) (by unfold w; positivity))
        (summable_w.mul_left (1 / 16 : ℝ))
    rw [μStar_integral_eq hg_int hs_g, gFun_zero, gFun_half, mul_zero, mul_zero, zero_add, zero_add]
    have hsplit := hs_g.sum_add_tsum_nat_add j
    rw [← hsplit]
    have hhead : ∑ k ∈ Finset.range j, gFun j (y k) * w k =
        s j * ∑ k ∈ Finset.range j, y k * w k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [gFun_y, if_pos (Finset.mem_range.mp hk)]; ring
    have htail : ∑' k : ℕ, gFun j (y (k + j)) * w (k + j) = num j := by
      have heq : ∀ k : ℕ, gFun j (y (k + j)) * w (k + j) = v1Hi (y (k + j)) * w (k + j) := by
        intro k; rw [gFun_y, if_neg (by omega)]
      simp_rw [heq]; exact tsum_v1y_w_tail j
    rw [hhead, htail, sum_yw_range j]
    have hden_eq : den j = p - ((3 / 80 : ℝ) * (1 - (1 / 2 : ℝ) ^ j) + (1 / 300 : ℝ) * (1 - (1 / 4 : ℝ) ^ j)) := by
      unfold den; ring
    have hnum_eq : num j = s j * den j := by unfold s; field_simp [ne_of_gt (den_pos j)]
    rw [hnum_eq, hden_eq]; ring
  simp_rw [htight]
  unfold SLam; rw [← tsum_mul_left]; refine tsum_congr fun j => by ring

lemma μStar_integral_vS : ∫ q, vS q ∂μStar = 2 * p - p * SLam := by
  have hvS_int := isProb01_integrable_of_bounded_measurable μStar_isProb01 vS_measurable 2 vS_bounded
  have hc_int := isProb01_integrable_of_bounded_measurable μStar_isProb01 cPrime_measurable (1 / 16)
    (fun q hq => by rw [Real.norm_of_nonneg (cPrime_nonneg hq)]; exact cPrime_le hq)
  have hid_int : Integrable (fun q : ℝ => q) μStar :=
    isProb01_integrable_of_continuousOn μStar_isProb01 continuous_id.continuousOn
  have heq : ∫ q, vS q ∂μStar = ∫ q, (2 * q - cPrime q) ∂μStar := by
    refine integral_congr_ae ?_
    filter_upwards [μStar_ae_mem_K] with q hq
    unfold vS; simp [hq]
  rw [heq, integral_sub (hid_int.const_mul 2) hc_int, integral_const_mul,
    show ∫ q, q ∂μStar = p from μStar_hasMean, μStar_integral_cPrime]

lemma vS_le_dual {q : ℝ} (hq : q ∈ I01) : vS q ≤ 2 * q - cPrime q := by
  unfold vS
  split_ifs
  · exact le_rfl
  · linarith [hq.1, cPrime_le hq]

lemma vS_lt_dual_of_not_mem_K {q : ℝ} (hq : q ∈ I01) (hqK : q ∉ K) : vS q < 2 * q - cPrime q := by
  unfold vS; simp only [hqK, ↓reduceIte]
  linarith [hq.1, cPrime_le hq]

lemma vS_le_opt {μ : Measure ℝ} (hμ : μ ∈ M1 v1 v2) (hmean : HasMean μ p) :
    ∫ q, vS q ∂μ ≤ ∫ q, vS q ∂μStar := by
  have hvS_int := isProb01_integrable_of_bounded_measurable hμ.1.1 vS_measurable 2 vS_bounded
  have hc_int := isProb01_integrable_of_bounded_measurable hμ.1.1 cPrime_measurable (1 / 16)
    (fun q hq => by rw [Real.norm_of_nonneg (cPrime_nonneg hq)]; exact cPrime_le hq)
  have hid_int : Integrable (fun q : ℝ => q) μ :=
    isProb01_integrable_of_continuousOn hμ.1.1 continuous_id.continuousOn
  rw [μStar_integral_vS]
  calc ∫ q, vS q ∂μ ≤ ∫ q, (2 * q - cPrime q) ∂μ := by
        refine integral_mono_ae hvS_int ((hid_int.const_mul 2).sub hc_int) ?_
        filter_upwards [isProb01_ae_mem hμ.1.1] with q hq
        exact vS_le_dual hq
    _ = 2 * p - ∫ q, cPrime q ∂μ := by
        rw [integral_sub (hid_int.const_mul 2) hc_int, integral_const_mul, hmean]
    _ ≤ 2 * p - p * SLam := by linarith [integral_cPrime_ge hμ hmean]

/-! ### 11. Strict suboptimality of every finitely supported `μ ∈ M1 v1 v2` -/

lemma finite_support_strictly_worse {μ : Measure ℝ} (hμ : μ ∈ M1 v1 v2)
    (hmean : HasMean μ p) (hfin : HasFiniteSupport μ) :
    ∫ q, vS q ∂μ < ∫ q, vS q ∂μStar := by
  refine lt_of_le_of_ne (vS_le_opt hμ hmean) ?_
  intro heq
  have : IsProbabilityMeasure μ := hμ.1.1.1
  have hvS_int := isProb01_integrable_of_bounded_measurable hμ.1.1 vS_measurable 2 vS_bounded
  have hc_int := isProb01_integrable_of_bounded_measurable hμ.1.1 cPrime_measurable (1 / 16)
    (fun q hq => by rw [Real.norm_of_nonneg (cPrime_nonneg hq)]; exact cPrime_le hq)
  have hid_int : Integrable (fun q : ℝ => q) μ :=
    isProb01_integrable_of_continuousOn hμ.1.1 continuous_id.continuousOn
  rw [μStar_integral_vS] at heq
  -- Step 1: μ(Kᶜ) = 0
  have h1 : ∫ q, (2 * q - cPrime q) ∂μ = 2 * p - p * SLam := by
    have hle1 : ∫ q, vS q ∂μ ≤ ∫ q, (2 * q - cPrime q) ∂μ := by
      refine integral_mono_ae hvS_int ((hid_int.const_mul 2).sub hc_int) ?_
      filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact vS_le_dual hq
    have hle2 : ∫ q, (2 * q - cPrime q) ∂μ ≤ 2 * p - p * SLam := by
      rw [integral_sub (hid_int.const_mul 2) hc_int, integral_const_mul, hmean]
      linarith [integral_cPrime_ge hμ hmean]
    linarith
  have hμ_Kc : μ Kᶜ = 0 := by
    have hdiff0 : ∫ q, ((2 * q - cPrime q) - vS q) ∂μ = 0 := by
      rw [integral_sub (f := fun q => 2 * q - cPrime q) (g := vS) ((hid_int.const_mul 2).sub hc_int) hvS_int]
      linarith
    have hnn : 0 ≤ᵐ[μ] fun q => (2 * q - cPrime q) - vS q := by
      filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact sub_nonneg.mpr (vS_le_dual hq)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (((hid_int.const_mul 2).sub hc_int).sub hvS_int)).mp hdiff0
    have hsub : Kᶜ ∩ I01 ⊆ {q | (2 * q - cPrime q) - vS q ≠ 0} := by
      intro q ⟨hqK, hqI⟩
      show (2 * q - cPrime q) - vS q ≠ 0
      linarith [vS_lt_dual_of_not_mem_K hqI hqK]
    have h0 := measure_mono_null hsub (ae_iff.mp hae)
    have hsplit : μ Kᶜ ≤ μ (Kᶜ ∩ I01) + μ I01ᶜ := by
      calc μ Kᶜ ≤ μ ((Kᶜ ∩ I01) ∪ I01ᶜ) := measure_mono fun q hq => by
            by_cases hI : q ∈ I01; exact Or.inl ⟨hq, hI⟩; exact Or.inr hI
        _ ≤ μ (Kᶜ ∩ I01) + μ I01ᶜ := measure_union_le _ _
    rw [h0, hμ.1.1.2, add_zero] at hsplit
    exact le_antisymm hsplit bot_le
  -- Step 2: every deterrence inequality holds with equality
  have hc_eq : ∫ q, cPrime q ∂μ = p * SLam := by
    rw [integral_sub (hid_int.const_mul 2) hc_int, integral_const_mul, hmean] at h1
    linarith
  have hdet_eq : ∀ j : ℕ, ∫ q, gFun j q ∂μ = s j * p := by
    intro j
    by_contra hne
    have hgt : s j * p < ∫ q, gFun j q ∂μ :=
      lt_of_le_of_ne (deterrence_ineq hμ hmean j) (Ne.symm hne)
    have hsum_gt : p * SLam < ∫ q, cPrime q ∂μ := by
      have hswap : ∫ q, cPrime q ∂μ = ∑' i : ℕ, lam i * ∫ q, gFun i q ∂μ := by
        unfold cPrime
        rw [integral_tsum (f := fun i q => lam i * gFun i q)
          (fun i => (measurable_const.mul (gFun_measurable i)).aestronglyMeasurable)
          (by
            have hbd : ∀ i : ℕ, ∫⁻ q, ‖lam i * gFun i q‖ₑ ∂μ ≤ ENNReal.ofReal (lam i * (1 / 16 : ℝ)) := by
              intro i
              calc ∫⁻ q, ‖lam i * gFun i q‖ₑ ∂μ
                  ≤ ∫⁻ _, ENNReal.ofReal (lam i * (1 / 16 : ℝ)) ∂μ := by
                    refine lintegral_mono_ae ?_
                    filter_upwards [isProb01_ae_mem hμ.1.1] with q hq
                    rw [Real.enorm_eq_ofReal (mul_nonneg (by unfold lam; positivity) (gFun_nonneg hq.1))]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (gFun_le_one hq) (by unfold lam; positivity))
                _ = ENNReal.ofReal (lam i * (1 / 16 : ℝ)) := by simp
            refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' i : ℕ, lam i * (1 / 16 : ℝ))))
            calc ∑' i : ℕ, ∫⁻ q, ‖lam i * gFun i q‖ₑ ∂μ
                ≤ ∑' i : ℕ, ENNReal.ofReal (lam i * (1 / 16 : ℝ)) := tsum_le_tsum hbd
              _ = ENNReal.ofReal (∑' i : ℕ, lam i * (1 / 16 : ℝ)) :=
                  (ENNReal.ofReal_tsum_of_nonneg (fun i => by unfold lam; positivity)
                    (summable_lam.mul_right (1 / 16 : ℝ))).symm)]
        refine tsum_congr fun i => integral_const_mul (lam i) (gFun i)
      rw [hswap]
      have hs_rhs : Summable (fun i : ℕ => lam i * (s i * p)) := by
        simpa [mul_assoc] using summable_lam_s.mul_right p
      have hs_lhs : Summable (fun i : ℕ => lam i * ∫ q, gFun i q ∂μ) := by
        refine Summable.of_nonneg_of_le
          (fun i => mul_nonneg (by unfold lam; positivity)
            (integral_nonneg_of_ae (by filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact gFun_nonneg hq.1)))
          (fun i => mul_le_mul_of_nonneg_left (by
            calc ∫ q, gFun i q ∂μ ≤ ∫ _, (1 / 16 : ℝ) ∂μ :=
                  integral_mono_ae
                    (isProb01_integrable_of_bounded_measurable hμ.1.1 (gFun_measurable i) (1 / 16) (fun q hq => by
                      rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq))
                    (integrable_const _)
                    (by filter_upwards [isProb01_ae_mem hμ.1.1] with q hq; exact gFun_le_one hq)
                _ = 1 / 16 := by simp) (by unfold lam; positivity))
          (summable_lam.mul_right (1 / 16 : ℝ))
      calc p * SLam = ∑' i : ℕ, lam i * (s i * p) := by
            unfold SLam; rw [← tsum_mul_left]; refine tsum_congr fun i => by ring
        _ < ∑' i : ℕ, lam i * ∫ q, gFun i q ∂μ :=
            Summable.tsum_lt_tsum (i := j)
              (fun i => mul_le_mul_of_nonneg_left (deterrence_ineq hμ hmean i) (by unfold lam; positivity))
              (mul_lt_mul_of_pos_left hgt (by unfold lam; positivity))
              hs_rhs hs_lhs
    linarith
  -- Step 3: finite support contradiction
  obtain ⟨S, hS⟩ := hfin
  let w' : ℕ → ℝ := fun k => (μ {y k}).toReal
  have hw'_nn : ∀ k, 0 ≤ w' k := fun _ => ENNReal.toReal_nonneg
  have hexN : ∃ N : ℕ, ∀ k ≥ N, w' k = 0 := by
    have hfin_pre : (y ⁻¹' (S : Set ℝ)).Finite :=
      S.finite_toSet.preimage (y_strictAnti.injective.injOn)
    obtain ⟨N, hN⟩ := hfin_pre.bddAbove
    refine ⟨N + 1, fun k hk => ?_⟩
    have hnot : y k ∉ (S : Set ℝ) := fun hmem => by
      have : k ≤ N := hN hmem
      omega
    have hzero : μ {y k} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) hS
    simp [w', hzero]
  obtain ⟨N, hN⟩ := hexN
  -- Compute ∫ gFun j dμ as finite sum over k < N using support in S ∩ K
  have hsum_eval : ∀ j : ℕ,
      (∑ k ∈ Finset.Ico j N, v1Hi (y k) * w' k) +
      s j * (∑ k ∈ Finset.range j, y k * w' k) = s j * p := by
    intro j
    rw [← hdet_eq j]
    let T : Finset ℝ := S.filter (fun q => q ∈ K)
    have hTc : μ (T : Set ℝ)ᶜ = 0 := by
      have hsub : (T : Set ℝ)ᶜ ⊆ (S : Set ℝ)ᶜ ∪ Kᶜ := by
        intro q hq
        simp only [T, Finset.coe_filter, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or] at hq
        exact hq
      exact measure_mono_null hsub (measure_union_null hS hμ_Kc)
    have hfin_int : ∫ q, gFun j q ∂μ = ∑ q ∈ T, (μ {q}).toReal * gFun j q := by
      have hg_int := isProb01_integrable_of_bounded_measurable hμ.1.1 (gFun_measurable j) (1 / 16) (fun q hq => by
        rw [Real.norm_of_nonneg (gFun_nonneg hq.1)]; exact gFun_le_one hq)
      have hsplit := integral_add_compl (T.measurableSet) hg_int
      rw [setIntegral_measure_zero _ hTc, add_zero] at hsplit
      rw [← hsplit]
      have hsum_set : ∀ U : Finset ℝ, ∫ q in (U : Set ℝ), gFun j q ∂μ = ∑ q ∈ U, (μ {q}).toReal * gFun j q := by
        intro U
        induction U using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.coe_insert, Finset.sum_insert ha,
            show insert a (U : Set ℝ) = {a} ∪ (U : Set ℝ) from rfl,
            setIntegral_union (Set.disjoint_singleton_left.mpr ha) U.measurableSet
              hg_int.integrableOn hg_int.integrableOn,
            MeasureTheory.integral_singleton, ih, smul_eq_mul]
          rfl
      exact hsum_set T
    rw [hfin_int]
    have hT_eq' : ∑ q ∈ T, (μ {q}).toReal * gFun j q = ∑ k ∈ Finset.range N, w' k * gFun j (y k) := by
      have hdrop : ∑ q ∈ T, (μ {q}).toReal * gFun j q =
          ∑ q ∈ T.filter (fun q => q ∈ Set.range y), (μ {q}).toReal * gFun j q := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun q hqT hqnot => ?_
        have hqK : q ∈ K := (Finset.mem_filter.mp hqT).2
        have hnotr : q ∉ Set.range y := fun hr => hqnot (Finset.mem_filter.mpr ⟨hqT, hr⟩)
        rcases hqK with (rfl | rfl | rfl) | hr
        · simp [gFun_zero]
        · rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num] at *
          have : gFun j 2⁻¹ = 0 := by simpa [one_div] using gFun_half j
          simp [this]
        · simp [gFun_three_fourths]
        · exact absurd hr hnotr
      rw [hdrop]
      have hzero_out : ∀ q ∈ T.filter (fun q => q ∈ Set.range y), q ∉ (Finset.range N).image y →
          (μ {q}).toReal * gFun j q = 0 := by
        intro q hq hnot
        obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hq).2
        have hge : N ≤ k := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩)
        rw [show (μ {y k}).toReal = w' k from rfl, hN k hge, zero_mul]
      have hzero_in : ∀ k ∈ Finset.range N, y k ∉ T.filter (fun q => q ∈ Set.range y) →
          w' k * gFun j (y k) = 0 := by
        intro k _ hnot
        have hnotS : y k ∉ (S : Set ℝ) := fun hmem =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, Or.inr ⟨k, rfl⟩⟩, ⟨k, rfl⟩⟩)
        have hzero : μ {y k} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hnotS) hS
        simp [w', hzero]
      rw [show ∑ k ∈ Finset.range N, w' k * gFun j (y k) =
            ∑ q ∈ (Finset.range N).image y, (μ {q}).toReal * gFun j q by
          exact (Finset.sum_image (f := fun q => (μ {q}).toReal * gFun j q)
            (fun a _ b _ h => y_strictAnti.injective h)).symm]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.range N).image y)
        (p := fun q => q ∈ T.filter (fun q => q ∈ Set.range y))]
      have hzero1 : ∑ q ∈ ((Finset.range N).image y).filter (fun q => q ∉ T.filter (fun q => q ∈ Set.range y)),
          (μ {q}).toReal * gFun j q = 0 :=
        Finset.sum_eq_zero fun q hq => by
          obtain ⟨⟨k, hk, rfl⟩, hnot⟩ := by
            simpa [Finset.mem_filter, Finset.mem_image] using hq
          exact hzero_in k (Finset.mem_range.mpr hk) (fun hm =>
            let ⟨h1, h2⟩ := Finset.mem_filter.mp hm
            let ⟨i, hi⟩ := h2
            hnot h1 i hi)
      rw [hzero1, add_zero]
      refine Finset.sum_subset (fun (q : ℝ) hq => by
        simp only [Finset.mem_filter] at hq ⊢; exact hq.2) ?_
      · intro q hq1 hq2
        have hmem_T : q ∈ T.filter (fun q => q ∈ Set.range y) := hq1
        have hnot_img : q ∉ (Finset.range N).image y := fun himg =>
          hq2 (Finset.mem_filter.mpr ⟨himg, hmem_T⟩)
        exact hzero_out q hmem_T hnot_img
    rw [hT_eq']
    -- Split ∑ k ∈ Finset.range N into k < j and j ≤ k < N
    by_cases hjN : j ≤ N
    · rw [← Finset.sum_range_add_sum_Ico _ hjN]
      have h1 : ∑ k ∈ Finset.range j, w' k * gFun j (y k) =
          s j * ∑ k ∈ Finset.range j, y k * w' k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [gFun_y, if_pos (Finset.mem_range.mp hk)]; ring
      have h2 : ∑ k ∈ Finset.Ico j N, w' k * gFun j (y k) =
          ∑ k ∈ Finset.Ico j N, v1Hi (y k) * w' k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [gFun_y, if_neg (by linarith [(Finset.mem_Ico.mp hk).1])]; ring
      rw [h1, h2]; ring
    · push Not at hjN
      have hIco : Finset.Ico j N = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hIco, Finset.sum_empty, zero_add]
      have h1 : ∑ k ∈ Finset.range N, w' k * gFun j (y k) =
          s j * ∑ k ∈ Finset.range N, y k * w' k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [gFun_y, if_pos (lt_trans (Finset.mem_range.mp hk) hjN)]; ring
      have h2 : ∑ k ∈ Finset.range N, y k * w' k = ∑ k ∈ Finset.range j, y k * w' k := by
        refine Finset.sum_subset (Finset.range_mono (le_of_lt hjN)) fun k _ hnot => ?_
        rw [hN k (by rw [Finset.mem_range] at hnot; omega), mul_zero]
      rw [h1, h2]
  -- Apply the 3-line contradiction!
  have hN_eq := hsum_eval N
  rw [Finset.Ico_self, Finset.sum_empty, zero_add] at hN_eq
  have hsum_eq_p : ∑ k ∈ Finset.range N, y k * w' k = p :=
    mul_left_cancel₀ (ne_of_gt (s_pos N)) hN_eq
  have hne : ((Finset.range N).filter (fun k => 0 < w' k)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ k ∈ Finset.range N, w' k = 0 := fun k hk => by
      by_contra hnz
      have hmem : k ∈ (Finset.range N).filter (fun k => 0 < w' k) :=
        Finset.mem_filter.mpr ⟨hk, lt_of_le_of_ne (hw'_nn k) (Ne.symm hnz)⟩
      rw [h] at hmem; exact Finset.notMem_empty k hmem
    have hzero : ∑ k ∈ Finset.range N, y k * w' k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hall k hk, mul_zero]
    rw [hsum_eq_p] at hzero; unfold p at hzero; norm_num at hzero
  let P := (Finset.range N).filter (fun k => 0 < w' k)
  let kstar := P.max' hne
  have hkstar_mem : kstar ∈ P := Finset.max'_mem P hne
  have hkstar_lt : kstar < N := Finset.mem_range.mp (Finset.mem_filter.mp hkstar_mem).1
  have hkstar_pos : 0 < w' kstar := (Finset.mem_filter.mp hkstar_mem).2
  have hgt_zero : ∀ k, kstar < k → k < N → w' k = 0 := fun k hk1 hk2 => by
    by_contra hnz
    have hmem : k ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2,
      lt_of_le_of_ne (hw'_nn k) (Ne.symm hnz)⟩
    have := Finset.le_max' P k hmem; omega
  have hk := hsum_eval kstar
  have hico : ∑ k ∈ Finset.Ico kstar N, v1Hi (y k) * w' k = v1Hi (y kstar) * w' kstar := by
    rw [Finset.sum_eq_single kstar]
    · intro k hkmem hne_k
      rw [hgt_zero k (lt_of_le_of_ne (Finset.mem_Ico.mp hkmem).1 (Ne.symm hne_k))
        (Finset.mem_Ico.mp hkmem).2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨le_rfl, hkstar_lt⟩) hnot
  have hsplit : ∑ k ∈ Finset.range N, y k * w' k =
      (∑ k ∈ Finset.range kstar, y k * w' k) + y kstar * w' kstar := by
    have h1 : ∑ k ∈ Finset.range (kstar + 1), y k * w' k = ∑ k ∈ Finset.range N, y k * w' k :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun k hk1 hk2 => by
        rw [hgt_zero k (by rw [Finset.mem_range] at hk2; omega) (Finset.mem_range.mp hk1), mul_zero]
    rw [← h1, Finset.sum_range_succ]
  rw [hico] at hk
  rw [hsplit] at hsum_eq_p
  rw [← hsum_eq_p] at hk
  have hv_eq : v1Hi (y kstar) = s kstar * y kstar :=
    mul_right_cancel₀ (ne_of_gt hkstar_pos) (by linarith)
  have hlt := s_lt_v1_div_y kstar
  rw [lt_div_iff₀ (by linarith [y_gt_three_fourths kstar])] at hlt
  linarith

/-! ### 12. Main theorem -/

/-- **Main Theorem (Counterexample to Arieli, Babichenko, and Sandomirskiy 2022, Sec. 5, p. 17).**
    Under Assumption 2.1 (`p ∈ (0, 1)`, `v₁, v₂` continuous, `v_S` bounded and upper semicontinuous)
    and the Theorem 4.2 characterisation of `M₂` and `M₁` over all Borel probability measures on
    `[0, 1]`, there exists a countably supported `μ* ∈ M₁(v₁, v₂)` with mean `p` that attains the
    supremum of `E[v_S]` over all `μ ∈ M₁(v₁, v₂)` with mean `p`, while every finitely supported
    `μ ∈ M₁(v₁, v₂)` with mean `p` achieves strictly less. -/
theorem counterexample_two_mediators_binary_state :
    ∃ (p : ℝ) (v1 v2 vS : ℝ → ℝ) (μOpt : Measure ℝ),
      0 < p ∧ p < 1 ∧
      Continuous v1 ∧ Continuous v2 ∧
      (∃ C : ℝ, ∀ q ∈ I01, ‖vS q‖ ≤ C) ∧ UpperSemicontinuous vS ∧
      μOpt ∈ M1 v1 v2 ∧ HasMean μOpt p ∧
      (∀ μ ∈ M1 v1 v2, HasMean μ p → ∫ q, vS q ∂μ ≤ ∫ q, vS q ∂μOpt) ∧
      (∀ μ ∈ M1 v1 v2, HasMean μ p → HasFiniteSupport μ → ∫ q, vS q ∂μ < ∫ q, vS q ∂μOpt) :=
  ⟨p, v1, v2, vS, μStar,
    by unfold p; norm_num,
    by unfold p; norm_num,
    v1_continuous,
    v2_continuous,
    ⟨2, vS_bounded⟩,
    vS_upperSemicontinuous,
    μStar_mem_M1,
    μStar_hasMean,
    fun _ hμ hm => vS_le_opt hμ hm,
    fun _ hμ hm hf => finite_support_strictly_worse hμ hm hf⟩

#print axioms counterexample_two_mediators_binary_state

end TwoMediatorsCounterexample

end
