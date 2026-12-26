/-
  Babaioff, Immorlica, Li, and Lucier,
  "Making Auctions Robust to Aftermarkets" (arXiv:2107.05853v2, ITCS 2023),
  Theorem 7, footnote 22 (p. 30):

    "We conjecture that this assumption is unnecessary and that any BNE of
     the combined market is efficient, even without this assumption."

  The assumption removed is that the buyers' bid functions in the auction M1
  are non-decreasing in their valuations.

  This file defines the full two-round combined market game G(M1, Γ, M2) from
  Sections 2.1.2 and 2.1.3 of arXiv:2107.05853v2:
    - two i.i.d. buyers with atomless bounded valuation distribution ν on [0, H]
      (positive density everywhere on the support is not required),
    - independent private random seeds (Ω1, ρ1) and (Ω2, ρ2) for mixed strategies:
      each buyer's bid and second-stage action depend on her value and private seed,
      and the second-stage action also observes the drawn allocation and her own payment,
    - a public random seed (Ωc, ρc) for randomized tie-breaking (drawing a winner),
      randomized signaling protocol Γ, and randomized secondary market M2,
    - first-round auction M1 ∈ {firstPrice, allPay} with a drawn winner on ties,
    - secondary market M2 = (xM2, pM2) satisfying voluntary participation (for each
      buyer, value v ≥ 0, and drawn allocation x, some action optOut(v, x) guarantees
      at least the initial allocation value regardless of the opponent's action) and
      weak budget balance (transfers sum to ≥ 0),
    - Bayesian Nash equilibrium in expectation over all seeds (for ν-a.e. value, no
      alternative mixed strategy yields strictly higher expected payoff), with NO
      monotonicity assumption on bids.

  From these definitions we derive feasibility, weak-budget-balance welfare bound, and
  almost-everywhere deviation bounds, then apply the quantile rearrangement argument to
  prove that every BNE is efficient: finalWelfare equals max(v1, v2) almost surely
  (over values and all random seeds) and in expectation.
-/

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section
namespace BabaioffAftermarket

/-! ### 1. CDF and Quantile Transform for Atomless Distributions -/

/-- The cumulative distribution function `F(x) = μ((-∞, x])` as a real number. -/
def cdfReal (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ (Iic x)).toReal

/-- Quantile (generalized inverse CDF) of a probability measure `μ` supported on `[0, ∞)`.
    Defined to be `0` outside `(0, 1)` so it is globally non-negative. -/
def quantile (μ : Measure ℝ) (q : ℝ) : ℝ :=
  if 0 < q ∧ q < 1 then
    sInf {b : ℝ | 0 ≤ b ∧ q ≤ cdfReal μ b}
  else
    0

lemma measure_Iio_eq_Iic (μ : Measure ℝ) [NullSingletonClass μ] (x : ℝ) :
    μ (Iio x) = μ (Iic x) := by
  apply le_antisymm (measure_mono Iio_subset_Iic_self)
  rw [← Iio_union_right (a := x)]
  calc μ (Iio x ∪ {x}) ≤ μ (Iio x) + μ {x} := measure_union_le _ _
    _ = μ (Iio x) := by rw [measure_singleton, add_zero]

lemma cdfReal_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ cdfReal μ x :=
  ENNReal.toReal_nonneg

lemma cdfReal_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdfReal μ x ≤ 1 := by
  unfold cdfReal
  calc (μ (Iic x)).toReal ≤ (μ univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))
    _ = 1 := by simp

lemma cdfReal_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdfReal μ) := by
  intro x y hxy
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Iic_subset_Iic.mpr hxy))

lemma cdfReal_right_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    Tendsto (fun n : ℕ => cdfReal μ (b + 1 / (↑n + 1 : ℝ))) atTop (𝓝 (cdfReal μ b)) := by
  have h_inter : (⋂ n : ℕ, Iic (b + 1 / (↑n + 1 : ℝ))) = Iic b := by
    ext x
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro h
      by_contra hxb
      push Not at hxb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxb)
      linarith [h n]
    · intro h n
      have : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
      linarith
  have h_anti : Antitone (fun n : ℕ => Iic (b + 1 / (↑n + 1 : ℝ))) := by
    intro m n hmn
    apply Iic_subset_Iic.mpr
    have h1 : (1 : ℝ) / (↑n + 1 : ℝ) ≤ 1 / (↑m + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmn 1
    linarith
  have h_tend := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_Iic).nullMeasurableSet) h_anti ⟨0, measure_ne_top μ _⟩
  rw [h_inter] at h_tend
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h_tend

lemma cdfReal_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => cdfReal μ (-(n : ℝ))) atTop (𝓝 0) := by
  have h_inter : (⋂ n : ℕ, Iic (-(n : ℝ))) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by linarith⟩
  have h_anti : Antitone (fun n : ℕ => Iic (-(n : ℝ))) := by
    intro m n hmn
    apply Iic_subset_Iic.mpr
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have h_tend := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_Iic).nullMeasurableSet) h_anti ⟨0, measure_ne_top μ _⟩
  rw [h_inter, measure_empty] at h_tend
  have h_t := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp h_tend
  rw [ENNReal.toReal_zero] at h_t
  exact h_t

lemma cdfReal_tendsto_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => cdfReal μ (n : ℝ)) atTop (𝓝 1) := by
  have h_union : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    exact exists_nat_ge x
  have h_mono : Monotone (fun n : ℕ => Iic (n : ℝ)) := by
    intro m n hmn
    apply Iic_subset_Iic.mpr
    exact Nat.cast_le.mpr hmn
  have h_tend := tendsto_measure_iUnion_atTop (μ := μ) h_mono
  rw [h_union, measure_univ] at h_tend
  have h_t := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp h_tend
  rw [ENNReal.toReal_one] at h_t
  exact h_t

lemma cdfReal_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdfReal μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h_right : Tendsto (cdfReal μ) (𝓝[≥] x) (𝓝 (cdfReal μ x)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (cdfReal_right_continuous μ x) ε hε
    refine ⟨1 / (↑N + 1 : ℝ), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hxy : x ≤ y := hy
    have hle : y ≤ x + 1 / (↑N + 1 : ℝ) := by
      have := (abs_lt.mp hdist).2
      linarith
    have h1 : cdfReal μ x ≤ cdfReal μ y := cdfReal_mono μ hxy
    have h2 : cdfReal μ y ≤ cdfReal μ (x + 1 / (↑N + 1 : ℝ)) := cdfReal_mono μ hle
    have h3 : cdfReal μ (x + 1 / (↑N + 1 : ℝ)) - cdfReal μ x < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq] at this
      exact (abs_lt.mp this).2
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  have h_left_seq : Tendsto (fun n : ℕ => cdfReal μ (x - 1 / (↑n + 1 : ℝ))) atTop (𝓝 (cdfReal μ x)) := by
    have h_union : (⋃ n : ℕ, Iic (x - 1 / (↑n + 1 : ℝ))) = Iio x := by
      ext y
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
        linarith
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        exact ⟨n, by linarith⟩
    have h_mono : Monotone (fun n : ℕ => Iic (x - 1 / (↑n + 1 : ℝ))) := by
      intro m n hmn
      apply Iic_subset_Iic.mpr
      have h1 : (1 : ℝ) / (↑n + 1 : ℝ) ≤ 1 / (↑m + 1 : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hmn 1
      linarith
    have h_tend := tendsto_measure_iUnion_atTop (μ := μ) h_mono
    rw [h_union, measure_Iio_eq_Iic μ x] at h_tend
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h_tend
  have h_left : Tendsto (cdfReal μ) (𝓝[≤] x) (𝓝 (cdfReal μ x)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_left_seq ε hε
    refine ⟨1 / (↑N + 1 : ℝ), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hyx : y ≤ x := hy
    have hge : x - 1 / (↑N + 1 : ℝ) ≤ y := by
      have := (abs_lt.mp hdist).1
      linarith
    have h1 : cdfReal μ y ≤ cdfReal μ x := cdfReal_mono μ hyx
    have h2 : cdfReal μ (x - 1 / (↑N + 1 : ℝ)) ≤ cdfReal μ y := cdfReal_mono μ hge
    have h3 : cdfReal μ x - cdfReal μ (x - 1 / (↑N + 1 : ℝ)) < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).1]
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith
  exact continuousAt_iff_continuous_left'_right'.mpr
    ⟨h_left.mono_left (nhdsWithin_mono x Iio_subset_Iic_self),
     h_right.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)⟩

lemma measure_cdfReal_le (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ν {v : ℝ | cdfReal ν v ≤ t} = ENNReal.ofReal t := by
  set S : Set ℝ := {v : ℝ | cdfReal ν v ≤ t}
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddAbove S
    · set x₀ : ℝ := sSup S
      have h_cont := cdfReal_continuous ν
      have h_closed : IsClosed S := isClosed_le h_cont continuous_const
      have hx₀_mem : x₀ ∈ S := h_closed.csSup_mem hne hbdd
      have hS_eq : S = Iic x₀ := by
        ext v
        constructor
        · intro hv; exact le_csSup hbdd hv
        · intro hv; exact le_trans (cdfReal_mono ν hv) hx₀_mem
      have h_cdf_eq : cdfReal ν x₀ = t := by
        apply le_antisymm hx₀_mem
        by_contra hlt
        push Not at hlt
        have h_pos : 0 < t - cdfReal ν x₀ := sub_pos.mpr hlt
        obtain ⟨δ, hδ, hclose⟩ :=
          Metric.continuousAt_iff.mp (h_cont.continuousAt (x := x₀)) (t - cdfReal ν x₀) h_pos
        have h_dist : dist (x₀ + δ / 2) x₀ < δ := by
          rw [Real.dist_eq]
          have : x₀ + δ / 2 - x₀ = δ / 2 := by ring
          rw [this, abs_of_pos (by linarith)]
          linarith
        have h_in : x₀ + δ / 2 ∈ S := by
          have hc := hclose h_dist
          rw [Real.dist_eq] at hc
          have h2 : cdfReal ν (x₀ + δ / 2) - cdfReal ν x₀ < t - cdfReal ν x₀ := (abs_lt.mp hc).2
          show cdfReal ν (x₀ + δ / 2) ≤ t
          linarith
        have := le_csSup hbdd h_in
        linarith
      rw [hS_eq, ← h_cdf_eq]
      unfold cdfReal
      exact (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    · have hS_univ : S = univ := by
        ext v
        simp only [mem_univ, iff_true]
        by_contra hv
        apply hbdd
        refine ⟨v, fun w hw => ?_⟩
        by_contra hvw
        push Not at hvw
        exact hv (le_trans (cdfReal_mono ν hvw.le) hw)
      have ht_eq : t = 1 := by
        apply le_antisymm ht1
        have h_le : ∀ n : ℕ, cdfReal ν (n : ℝ) ≤ t := fun n => by
          have : (n : ℝ) ∈ S := by rw [hS_univ]; trivial
          exact this
        exact le_of_tendsto (cdfReal_tendsto_one ν) (Eventually.of_forall h_le)
      rw [hS_univ, measure_univ, ht_eq, ENNReal.ofReal_one]
  · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have ht_eq : t = 0 := by
      apply le_antisymm _ ht0
      by_contra hpos
      push Not at hpos
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (cdfReal_tendsto_zero ν) t hpos
      have h1 := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cdfReal_nonneg ν _)] at h1
      exact hne ⟨-(n : ℝ), h1.le⟩
    rw [hS_empty, measure_empty, ht_eq, ENNReal.ofReal_zero]

lemma ae_cdfReal_mem_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ v ∂ν, 0 < cdfReal ν v ∧ cdfReal ν v < 1 := by
  have h0 : ν {v : ℝ | cdfReal ν v ≤ 0} = 0 := by
    rw [measure_cdfReal_le ν le_rfl zero_le_one, ENNReal.ofReal_zero]
  have h1 : ν {v : ℝ | 1 ≤ cdfReal ν v} = 0 := by
    have h_sub : {v : ℝ | 1 ≤ cdfReal ν v} ⊆
        (⋃ n : ℕ, {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)})ᶜ := by
      intro v hv
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_le]
      intro n
      have hpos : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
      have hv' : 1 ≤ cdfReal ν v := hv
      linarith
    have h_mono : Monotone (fun n : ℕ => {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)}) := by
      intro m n hmn v hv
      have h1 : (1 : ℝ) / (↑n + 1 : ℝ) ≤ 1 / (↑m + 1 : ℝ) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hmn 1
      have hv' : cdfReal ν v ≤ 1 - 1 / (↑m + 1 : ℝ) := hv
      show cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)
      linarith
    have h_meas_u : ν (⋃ n : ℕ, {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)}) = 1 := by
      have h_tend := tendsto_measure_iUnion_atTop (μ := ν) h_mono
      have h_eq : ∀ n : ℕ, ν {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)} =
          ENNReal.ofReal (1 - 1 / (↑n + 1 : ℝ)) := by
        intro n
        apply measure_cdfReal_le ν
        · have : (1 : ℝ) / (↑n + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        · have : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
          linarith
      have h_eq' : (fun n : ℕ => ν {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)}) =
          (fun n : ℕ => ENNReal.ofReal (1 - 1 / (↑n + 1 : ℝ))) := funext h_eq
      change Tendsto (fun n : ℕ => ν {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)}) atTop _ at h_tend
      rw [h_eq'] at h_tend
      have h_r : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (↑n + 1 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have h_e : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 1 / (↑n + 1 : ℝ))) atTop (𝓝 (1 : ℝ≥0∞)) := by
        simpa using ENNReal.tendsto_ofReal h_r
      exact tendsto_nhds_unique h_tend h_e
    have h_compl : ν (⋃ n : ℕ, {v : ℝ | cdfReal ν v ≤ 1 - 1 / (↑n + 1 : ℝ)})ᶜ = 0 := by
      rw [measure_compl (MeasurableSet.iUnion (fun n =>
        (isClosed_le (cdfReal_continuous ν) continuous_const).measurableSet))
        (measure_ne_top ν _), h_meas_u, measure_univ, tsub_self]
    exact measure_mono_null h_sub h_compl
  have h0' : ∀ᵐ v ∂ν, 0 < cdfReal ν v := by
    rw [ae_iff]; convert h0 using 2; ext v; simp
  have h1' : ∀ᵐ v ∂ν, cdfReal ν v < 1 := by
    rw [ae_iff]; convert h1 using 2; ext v; simp
  exact h0'.and h1'

lemma quantile_nonneg (μ : Measure ℝ) (q : ℝ) : 0 ≤ quantile μ q := by
  unfold quantile
  split_ifs
  · exact Real.sInf_nonneg (fun (_ : ℝ) hb => hb.1)
  · rfl

lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {b : ℝ} (hb : 0 ≤ b) :
    quantile μ q ≤ b ↔ q ≤ cdfReal μ b := by
  unfold quantile
  simp only [hq0, hq1, and_self, ↓reduceIte]
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ q ≤ cdfReal μ x}
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (cdfReal_tendsto_one μ) (1 - q) (sub_pos.mpr hq1)
    have h1 := hn n le_rfl
    rw [Real.dist_eq] at h1
    exact ⟨(n : ℝ), Nat.cast_nonneg n, by linarith [(abs_lt.mp h1).1]⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx => hx.1⟩
  constructor
  · intro hle
    have h_step : ∀ n : ℕ, q ≤ cdfReal μ (b + 1 / (↑n + 1 : ℝ)) := by
      intro n
      have hlt : sInf S < b + 1 / (↑n + 1 : ℝ) := by
        have : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
        linarith
      obtain ⟨x, hxS, hxb⟩ := exists_lt_of_csInf_lt hne hlt
      exact le_trans hxS.2 (cdfReal_mono μ hxb.le)
    exact ge_of_tendsto (cdfReal_right_continuous μ b) (Eventually.of_forall h_step)
  · intro hq
    exact csInf_le hbdd ⟨hb, hq⟩

lemma measurable_quantile_cdfReal (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] [IsProbabilityMeasure μ] :
    Measurable (fun v => quantile μ (cdfReal ν v)) := by
  have hcdf_m : Measurable (cdfReal ν) := (cdfReal_continuous ν).measurable
  refine measurable_of_Iic (fun b => ?_)
  have h_eq : (fun v => quantile μ (cdfReal ν v)) ⁻¹' Iic b =
      (cdfReal ν ⁻¹' Ioo 0 1 ∩ {v | quantile μ (cdfReal ν v) ≤ b}) ∪
      ((cdfReal ν ⁻¹' Ioo 0 1)ᶜ ∩ {v | (0 : ℝ) ≤ b}) := by
    ext v
    by_cases hv : cdfReal ν v ∈ Ioo 0 1
    · simp [hv]
    · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff,
        hv, false_and, not_false_eq_true, true_and, false_or, mem_ofPred_eq]
      have hnot : ¬(0 < cdfReal ν v ∧ cdfReal ν v < 1) := hv
      simp [quantile, hnot]
  rw [h_eq]
  apply MeasurableSet.union
  · by_cases hb : 0 ≤ b
    · have h_sub : (cdfReal ν ⁻¹' Ioo 0 1 ∩ {v | quantile μ (cdfReal ν v) ≤ b}) =
          (cdfReal ν ⁻¹' Ioo 0 1 ∩ {v | cdfReal ν v ≤ cdfReal μ b}) := by
        ext v
        simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_ofPred_eq]
        constructor
        · rintro ⟨hv, hq⟩; exact ⟨hv, (quantile_le_iff μ hv.1 hv.2 hb).mp hq⟩
        · rintro ⟨hv, hq⟩; exact ⟨hv, (quantile_le_iff μ hv.1 hv.2 hb).mpr hq⟩
      rw [h_sub]
      exact (hcdf_m measurableSet_Ioo).inter
        (isClosed_le (cdfReal_continuous ν) continuous_const).measurableSet
    · push Not at hb
      have h_emp : (cdfReal ν ⁻¹' Ioo 0 1 ∩ {v | quantile μ (cdfReal ν v) ≤ b}) = ∅ := by
        ext v
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
        intro _; linarith [quantile_nonneg μ (cdfReal ν v)]
      rw [h_emp]; exact MeasurableSet.empty
  · exact (hcdf_m measurableSet_Ioo).compl.inter (MeasurableSet.const _)

lemma map_quantile_cdfReal (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] [IsProbabilityMeasure μ]
    (hμ_nonneg : μ (Iio 0) = 0) :
    ν.map (fun v => quantile μ (cdfReal ν v)) = μ := by
  have hf_meas : Measurable (fun v => quantile μ (cdfReal ν v)) :=
    measurable_quantile_cdfReal ν μ
  have : IsProbabilityMeasure (ν.map (fun v => quantile μ (cdfReal ν v))) :=
    ⟨by rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro b
  rw [Measure.map_apply hf_meas measurableSet_Iic]
  have h_ae : ∀ᵐ v ∂ν, (quantile μ (cdfReal ν v) ≤ b ↔ (0 ≤ b ∧ cdfReal ν v ≤ cdfReal μ b)) := by
    filter_upwards [ae_cdfReal_mem_Ioo ν] with v hv
    by_cases hb : 0 ≤ b
    · simp [hb, quantile_le_iff μ hv.1 hv.2 hb]
    · push Not at hb
      constructor
      · intro hq; exfalso; linarith [quantile_nonneg μ (cdfReal ν v)]
      · intro h; exfalso; linarith
  have h_meas_eq : ν ((fun v => quantile μ (cdfReal ν v)) ⁻¹' Iic b) =
      ν {v | 0 ≤ b ∧ cdfReal ν v ≤ cdfReal μ b} := by
    apply measure_congr
    filter_upwards [h_ae] with v hv
    simpa only [mem_preimage, mem_Iic, mem_ofPred_eq] using hv
  rw [h_meas_eq]
  by_cases hb : 0 ≤ b
  · simp only [hb, true_and]
    rw [measure_cdfReal_le ν (cdfReal_nonneg μ b) (cdfReal_le_one μ b)]
    unfold cdfReal
    exact ENNReal.ofReal_toReal (measure_ne_top μ _)
  · push Not at hb
    have h_not : ¬(0 ≤ b) := not_le.mpr hb
    simp only [h_not, false_and, ofPred_false, measure_empty]
    have h_sub : Iic b ⊆ Iio 0 := fun x hx => lt_of_le_of_lt hx hb
    exact (measure_mono_null h_sub hμ_nonneg).symm

/-! ### 2. Key Product-Measure Symmetry Identities -/

lemma integral_lt_indicator_mul (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (g : ℝ → ℝ) (hg_nonneg : ∀ v, 0 ≤ g v) (hg_int : Integrable g ν) :
    ∫ p, (if p.2 < p.1 then g p.1 else 0) ∂(ν.prod ν) = ∫ v, g v * cdfReal ν v ∂ν := by
  have h_int_prod : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then g p.1 else 0) (ν.prod ν) := by
    have h_dom : Integrable (fun p : ℝ × ℝ => g p.1) (ν.prod ν) := hg_int.comp_fst ν
    refine h_dom.mono' ?_ ?_
    · have h_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        measurableSet_lt measurable_snd measurable_fst
      exact (hg_int.aestronglyMeasurable.comp_fst.mono_measure Measure.restrict_le_self).piecewise
        h_meas.nullMeasurableSet aestronglyMeasurable_const
    · filter_upwards with p
      split_ifs
      · simp [abs_of_nonneg (hg_nonneg p.1)]
      · simp [hg_nonneg p.1]
  rw [integral_prod _ h_int_prod]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have h_eq : (fun w => if w < v then g v else 0) = (Iio v).indicator (fun _ => g v) := by
    ext w; simp [Set.indicator]
  rw [h_eq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  unfold Measure.real cdfReal
  rw [measure_Iio_eq_Iic ν v]

lemma integral_lt_indicator_mul_snd (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (g : ℝ → ℝ) (hg_nonneg : ∀ v, 0 ≤ g v) (hg_int : Integrable g ν) :
    ∫ p, (if p.1 < p.2 then g p.2 else 0) ∂(ν.prod ν) = ∫ v, g v * cdfReal ν v ∂ν := by
  have h_int_prod : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then g p.2 else 0) (ν.prod ν) := by
    have h_dom : Integrable (fun p : ℝ × ℝ => g p.2) (ν.prod ν) := hg_int.comp_snd ν
    refine h_dom.mono' ?_ ?_
    · have h_meas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
        measurableSet_lt measurable_fst measurable_snd
      exact (hg_int.aestronglyMeasurable.comp_snd.mono_measure Measure.restrict_le_self).piecewise
        h_meas.nullMeasurableSet aestronglyMeasurable_const
    · filter_upwards with p
      split_ifs
      · simp [abs_of_nonneg (hg_nonneg p.2)]
      · simp [hg_nonneg p.2]
  rw [integral_prod_symm _ h_int_prod]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have h_eq : (fun w => if w < v then g v else 0) = (Iio v).indicator (fun _ => g v) := by
    ext w; simp [Set.indicator]
  rw [h_eq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
  congr 1
  unfold Measure.real cdfReal
  rw [measure_Iio_eq_Iic ν v]

lemma integral_max_eq_two_integral_mul_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (h_int : Integrable (fun v : ℝ => v) ν) (h_nonneg : ∀ᵐ v ∂ν, 0 ≤ v) :
    ∫ p, max p.1 p.2 ∂(ν.prod ν) = 2 * ∫ v, v * cdfReal ν v ∂ν := by
  have h_fst_nn : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae h_nonneg
  have h_snd_nn : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), 0 ≤ p.2 :=
    Measure.quasiMeasurePreserving_snd.ae h_nonneg
  have h_int1 : Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then p.1 else 0) (ν.prod ν) := by
    have h_dom : Integrable (fun p : ℝ × ℝ => p.1) (ν.prod ν) := h_int.comp_fst ν
    refine h_dom.mono' ?_ ?_
    · exact (h_int.aestronglyMeasurable.comp_fst.mono_measure Measure.restrict_le_self).piecewise
        (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet aestronglyMeasurable_const
    · filter_upwards [h_fst_nn] with p hp
      split_ifs <;> simp [abs_of_nonneg hp, hp]
  have h_int2 : Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then p.2 else 0) (ν.prod ν) := by
    have h_dom : Integrable (fun p : ℝ × ℝ => p.2) (ν.prod ν) := h_int.comp_snd ν
    refine h_dom.mono' ?_ ?_
    · exact (h_int.aestronglyMeasurable.comp_snd.mono_measure Measure.restrict_le_self).piecewise
        (measurableSet_lt measurable_fst measurable_snd).nullMeasurableSet aestronglyMeasurable_const
    · filter_upwards [h_snd_nn] with p hp
      split_ifs <;> simp [abs_of_nonneg hp, hp]
  have h_diag_zero : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have h_eq : ∀ v : ℝ, ν (Prod.mk v ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro v
      have : Prod.mk v ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {v} := by ext w; simp [eq_comm]
      rw [this]
      exact measure_singleton v
    simp_rw [h_eq]
    simp
  have h_ae_eq : (fun p : ℝ × ℝ => max p.1 p.2) =ᵐ[ν.prod ν]
      (fun p : ℝ × ℝ => (if p.2 < p.1 then p.1 else 0) + (if p.1 < p.2 then p.2 else 0)) := by
    have h_ne : ∀ᵐ p ∂(ν.prod ν), p.1 ≠ p.2 := by
      rw [ae_iff]; convert h_diag_zero using 2; ext p; simp
    filter_upwards [h_ne] with p hp
    rcases lt_or_gt_of_ne hp with h | h
    · simp [h, not_lt.mpr h.le, max_eq_right h.le]
    · simp [h, not_lt.mpr h.le, max_eq_left h.le]
  rw [integral_congr_ae h_ae_eq, integral_add h_int1 h_int2]
  have h_part1 : ∫ p, (if p.2 < p.1 then p.1 else 0) ∂(ν.prod ν) = ∫ v, v * cdfReal ν v ∂ν := by
    rw [integral_prod _ h_int1]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have h_eq : (fun w => if w < v then v else 0) = (Iio v).indicator (fun _ => v) := by
      ext w; simp [Set.indicator]
    rw [h_eq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    unfold Measure.real cdfReal
    rw [measure_Iio_eq_Iic ν v]
  have h_part2 : ∫ p, (if p.1 < p.2 then p.2 else 0) ∂(ν.prod ν) = ∫ v, v * cdfReal ν v ∂ν := by
    rw [integral_prod_symm _ h_int2]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have h_eq : (fun w => if w < v then v else 0) = (Iio v).indicator (fun _ => v) := by
      ext w; simp [Set.indicator]
    rw [h_eq, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    unfold Measure.real cdfReal
    rw [measure_Iio_eq_Iic ν v]
  linarith

/-! ### 3. Two-Round Combined Market Game `G(M1, Γ, M2)` with Mixed Strategies & Public Randomness -/

/-- The two auction formats in Theorem 7 of Babaioff–Immorlica–Li–Lucier (2023). -/
inductive AuctionFormat
  | firstPrice
  | allPay

/-- A feasible single-item allocation between two buyers: `x1, x2 ≥ 0` and `x1 + x2 ≤ 1`.
    In the auction `M1`, ties are broken by a random draw into `(1, 0)` or `(0, 1)`. -/
structure Allocation where
  x1 : ℝ
  x2 : ℝ
  x1_nonneg : 0 ≤ x1
  x2_nonneg : 0 ≤ x2
  sum_le_one : x1 + x2 ≤ 1

/-- Drawn single-item allocation for buyer 1 (`true` → `(1, 0)`) or buyer 2 (`false` → `(0, 1)`). -/
def winnerAlloc (b : Bool) : Allocation :=
  if b then ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  else ⟨0, 1, by norm_num, by norm_num, by norm_num⟩

/-- First-round single-item auction allocation with randomized tie-breaking draw `tie ωc b1 b2`.
    Strict higher bid always wins; ties draw a winner `(1, 0)` or `(0, 1)`. -/
def auctionAlloc {Ωc : Type} (tie : Ωc → ℝ → ℝ → Bool) (ωc : Ωc) (b1 b2 : ℝ) : Allocation :=
  if b2 < b1 then winnerAlloc true
  else if b1 < b2 then winnerAlloc false
  else winnerAlloc (tie ωc b1 b2)

/-- First-round auction payment rule `(p1, p2)` for first-price and all-pay auctions. -/
def auctionPay {Ωc : Type} (M1 : AuctionFormat) (tie : Ωc → ℝ → ℝ → Bool)
    (ωc : Ωc) (b1 b2 : ℝ) : ℝ × ℝ :=
  match M1 with
  | .firstPrice =>
      let x := auctionAlloc tie ωc b1 b2
      (b1 * x.x1, b2 * x.x2)
  | .allPay => (b1, b2)

/-- Total auction revenue for a bid pair `(b1, b2)`. -/
def auctionRevenue : AuctionFormat → ℝ → ℝ → ℝ
  | .firstPrice, b1, b2 => max b1 b2
  | .allPay, b1, b2 => b1 + b2

lemma auctionPay_sum {Ωc : Type} (M1 : AuctionFormat) (tie : Ωc → ℝ → ℝ → Bool)
    (ωc : Ωc) (b1 b2 : ℝ) :
    (auctionPay M1 tie ωc b1 b2).1 + (auctionPay M1 tie ωc b1 b2).2 = auctionRevenue M1 b1 b2 := by
  cases M1 with
  | firstPrice =>
    dsimp only [auctionPay, auctionRevenue, auctionAlloc, winnerAlloc]
    by_cases h1 : b2 < b1
    · simp [h1, max_eq_left h1.le]
    · by_cases h2 : b1 < b2
      · simp [h1, h2, max_eq_right h2.le]
      · have heq : b1 = b2 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        cases tie ωc b1 b2 <;> simp [heq]
  | allPay =>
    rfl

/-- A mixed strategy in the combined market `G(M1, Γ, M2)`:
    - `bid v ω` is a measurable non-negative bid depending on value `v` and private seed `ω`,
      with NO monotonicity assumption;
    - `after v ω x p s` is the second-stage action depending on value `v`, private seed `ω`,
      drawn auction allocation `x`, own auction payment `p`, and observed signal `s`. -/
structure Strategy (Ω Sig A : Type) [MeasurableSpace Ω] where
  bid : ℝ → Ω → ℝ
  bid_nonneg : ∀ v ω, 0 ≤ bid v ω
  bid_meas : Measurable (fun q : ℝ × Ω => bid q.1 q.2)
  after : ℝ → Ω → Allocation → ℝ → Sig → A

/-- Full specification of the two-round combined market `G(M1, Γ, M2)` with two i.i.d.
    buyers, atomless bounded valuation distribution `ν` on `[0, H]`, independent private
    random seeds `(Ω1, ρ1)`, `(Ω2, ρ2)`, and a public random seed `(Ωc, ρc)` driving
    tie-breaking draws, signaling protocol `Γ`, and secondary market `M2`. -/
structure CombinedMarketGame (M1 : AuctionFormat) where
  ν : Measure ℝ
  prob_ν : IsProbabilityMeasure ν
  noAtoms_ν : NullSingletonClass ν
  H : ℝ
  H_nonneg : 0 ≤ H
  support_ν : ν (Icc 0 H)ᶜ = 0
  /-- Private random seeds for buyers 1 and 2 (mixed strategies). -/
  Ω1 : Type
  Ω2 : Type
  mΩ1 : MeasurableSpace Ω1
  mΩ2 : MeasurableSpace Ω2
  ρ1 : Measure Ω1
  ρ2 : Measure Ω2
  prob_ρ1 : IsProbabilityMeasure ρ1
  prob_ρ2 : IsProbabilityMeasure ρ2
  /-- Public random seed for ties, signals, and secondary market randomness. -/
  Ωc : Type
  mΩc : MeasurableSpace Ωc
  ρc : Measure Ωc
  prob_ρc : IsProbabilityMeasure ρc
  /-- Randomized tie-breaking draw in `M1`: `true` gives buyer 1 the item, `false` buyer 2. -/
  tie : Ωc → ℝ → ℝ → Bool
  /-- Signal spaces and randomized signaling protocol `Γ`. -/
  Sig1 : Type
  Sig2 : Type
  sig1 : Ωc → ℝ → ℝ → Allocation → ℝ × ℝ → Sig1
  sig2 : Ωc → ℝ → ℝ → Allocation → ℝ × ℝ → Sig2
  /-- Secondary market action spaces and randomized outcome functions `M2 = (xM2, pM2)`. -/
  A1 : Type
  A2 : Type
  xM2 : Ωc → Allocation → A1 → A2 → Allocation
  pM2 : Ωc → Allocation → A1 → A2 → ℝ × ℝ
  /-- Voluntary participation in `M2` (Definition 1, Section 2.1.2, p. 9): for each buyer,
      value `v ≥ 0`, and initial allocation `x`, there is an action `optOut(v, x)` keeping
      at least the initial allocation value regardless of the opponent's action. -/
  optOut1 : ℝ → Allocation → A1
  optOut2 : ℝ → Allocation → A2
  vp_1 : ∀ (ωc : Ωc) (x : Allocation) (v : ℝ), 0 ≤ v → ∀ (a2 : A2),
    v * x.x1 ≤ v * (xM2 ωc x (optOut1 v x) a2).x1 - (pM2 ωc x (optOut1 v x) a2).1
  vp_2 : ∀ (ωc : Ωc) (x : Allocation) (v : ℝ), 0 ≤ v → ∀ (a1 : A1),
    v * x.x2 ≤ v * (xM2 ωc x a1 (optOut2 v x)).x2 - (pM2 ωc x a1 (optOut2 v x)).2
  /-- Weak budget balance in `M2` (Section 2.1.2, p. 9): transfers sum to `≥ 0`. -/
  wbb_M2 : ∀ (ωc : Ωc) (x : Allocation) (a1 : A1) (a2 : A2),
    0 ≤ (pM2 ωc x a1 a2).1 + (pM2 ωc x a1 a2).2

attribute [instance] CombinedMarketGame.prob_ν CombinedMarketGame.noAtoms_ν
  CombinedMarketGame.mΩ1 CombinedMarketGame.mΩ2 CombinedMarketGame.mΩc
  CombinedMarketGame.prob_ρ1 CombinedMarketGame.prob_ρ2 CombinedMarketGame.prob_ρc

namespace CombinedMarketGame

variable {M1 : AuctionFormat} (G : CombinedMarketGame M1)

/-- Full outcome space `((v1, ω1), (v2, ω2), ωc)`. -/
abbrev Outcome := ((ℝ × G.Ω1) × (ℝ × G.Ω2)) × G.Ωc

/-- Joint probability measure `((ν × ρ1) × (ν × ρ2)) × ρc`. -/
def jointMeas : Measure G.Outcome :=
  ((G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2)).prod G.ρc

instance : IsProbabilityMeasure G.jointMeas := by
  unfold CombinedMarketGame.jointMeas; infer_instance

/-- Final allocation produced by `G(M1, Γ, M2)` under mixed strategy profile `(s1, s2)`. -/
def finalAlloc (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) : Allocation :=
  let v1 := z.1.1.1; let ω1 := z.1.1.2
  let v2 := z.1.2.1; let ω2 := z.1.2.2
  let ωc := z.2
  let b1 := s1.bid v1 ω1
  let b2 := s2.bid v2 ω2
  let x := auctionAlloc G.tie ωc b1 b2
  let pay := auctionPay M1 G.tie ωc b1 b2
  G.xM2 ωc x
    (s1.after v1 ω1 x pay.1 (G.sig1 ωc b1 b2 x pay))
    (s2.after v2 ω2 x pay.2 (G.sig2 ωc b1 b2 x pay))

/-- Secondary market transfers `(t1, t2)`. -/
def finalTransfer (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) : ℝ × ℝ :=
  let v1 := z.1.1.1; let ω1 := z.1.1.2
  let v2 := z.1.2.1; let ω2 := z.1.2.2
  let ωc := z.2
  let b1 := s1.bid v1 ω1
  let b2 := s2.bid v2 ω2
  let x := auctionAlloc G.tie ωc b1 b2
  let pay := auctionPay M1 G.tie ωc b1 b2
  G.pM2 ωc x
    (s1.after v1 ω1 x pay.1 (G.sig1 ωc b1 b2 x pay))
    (s2.after v2 ω2 x pay.2 (G.sig2 ωc b1 b2 x pay))

/-- Final welfare `v1 * x̃1 + v2 * x̃2` after `M2`. -/
def finalWelfare (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) : ℝ :=
  let x := G.finalAlloc s1 s2 z
  z.1.1.1 * x.x1 + z.1.2.1 * x.x2

/-- Buyer 1's ex post payoff. -/
def payoff1 (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) : ℝ :=
  let b1 := s1.bid z.1.1.1 z.1.1.2
  let b2 := s2.bid z.1.2.1 z.1.2.2
  let pay1 := auctionPay M1 G.tie z.2 b1 b2
  let x := G.finalAlloc s1 s2 z
  let t := G.finalTransfer s1 s2 z
  z.1.1.1 * x.x1 - t.1 - pay1.1

/-- Buyer 2's ex post payoff. -/
def payoff2 (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) : ℝ :=
  let b1 := s1.bid z.1.1.1 z.1.1.2
  let b2 := s2.bid z.1.2.1 z.1.2.2
  let pay1 := auctionPay M1 G.tie z.2 b1 b2
  let x := G.finalAlloc s1 s2 z
  let t := G.finalTransfer s1 s2 z
  z.1.2.1 * x.x2 - t.2 - pay1.2

/-- Buyer 1's interim expected payoff at valuation `v1`. -/
def interim1 (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2) (v1 : ℝ) : ℝ :=
  ∫ ω1, ∫ r, G.payoff1 s1 s2 (((v1, ω1), r.1), r.2) ∂((G.ν.prod G.ρ2).prod G.ρc) ∂G.ρ1

/-- Buyer 2's interim expected payoff at valuation `v2`. -/
def interim2 (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2) (v2 : ℝ) : ℝ :=
  ∫ ω2, ∫ r, G.payoff2 s1 s2 ((r.1, (v2, ω2)), r.2) ∂((G.ν.prod G.ρ1).prod G.ρc) ∂G.ρ2

/-- Constant-bid voluntary-participation deviation strategy for buyer 1. -/
def devStrategy1 (b : ℝ) (hb : 0 ≤ b) : Strategy G.Ω1 G.Sig1 G.A1 :=
  ⟨fun _ _ => b, fun _ _ => hb, measurable_const, fun v _ x _ _ => G.optOut1 v x⟩

/-- Constant-bid voluntary-participation deviation strategy for buyer 2. -/
def devStrategy2 (b : ℝ) (hb : 0 ≤ b) : Strategy G.Ω2 G.Sig2 G.A2 :=
  ⟨fun _ _ => b, fun _ _ => hb, measurable_const, fun v _ x _ _ => G.optOut2 v x⟩

/-- Pointwise feasibility bound: `finalWelfare z ≤ max v1 v2` for `v1 ≥ 0`. -/
lemma finalWelfare_le_max_pt (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    {z : G.Outcome} (hv1 : 0 ≤ z.1.1.1) :
    G.finalWelfare s1 s2 z ≤ max z.1.1.1 z.1.2.1 := by
  dsimp only [finalWelfare]
  set x := G.finalAlloc s1 s2 z
  have h1 : z.1.1.1 * x.x1 ≤ max z.1.1.1 z.1.2.1 * x.x1 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) x.x1_nonneg
  have h2 : z.1.2.1 * x.x2 ≤ max z.1.1.1 z.1.2.1 * x.x2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) x.x2_nonneg
  have h3 : max z.1.1.1 z.1.2.1 * (x.x1 + x.x2) ≤ max z.1.1.1 z.1.2.1 * 1 :=
    mul_le_mul_of_nonneg_left x.sum_le_one (le_trans hv1 (le_max_left _ _))
  linarith

/-- Pointwise weak-budget-balance bound:
    `payoff1 + payoff2 + auctionRevenue ≤ finalWelfare`. -/
lemma payoff_sum_le_finalWelfare (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (z : G.Outcome) :
    G.payoff1 s1 s2 z + G.payoff2 s1 s2 z +
      auctionRevenue M1 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ≤
      G.finalWelfare s1 s2 z := by
  dsimp only [payoff1, payoff2, finalWelfare, finalAlloc, finalTransfer]
  have h_pay := auctionPay_sum M1 G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)
  have h_wbb := G.wbb_M2 z.2
    (auctionAlloc G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))
    (s1.after z.1.1.1 z.1.1.2
      (auctionAlloc G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))
      (auctionPay M1 G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)).1
      (G.sig1 z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)
        (auctionAlloc G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))
        (auctionPay M1 G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))))
    (s2.after z.1.2.1 z.1.2.2
      (auctionAlloc G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))
      (auctionPay M1 G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)).2
      (G.sig2 z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)
        (auctionAlloc G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))
        (auctionPay M1 G.tie z.2 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2))))
  linarith

/-- Pointwise deviation lower bound from voluntary participation for buyer 1. -/
lemma vp_dev_lb_1 (s2 : Strategy G.Ω2 G.Sig2 G.A2) {v1 b : ℝ} (hv1 : 0 ≤ v1) (hb : 0 ≤ b)
    (ω1 : G.Ω1) (r : (ℝ × G.Ω2) × G.Ωc) :
    (match M1 with
     | .firstPrice => (v1 - b) * (auctionAlloc G.tie r.2 b (s2.bid r.1.1 r.1.2)).x1
     | .allPay => v1 * (auctionAlloc G.tie r.2 b (s2.bid r.1.1 r.1.2)).x1 - b) ≤
    G.payoff1 (G.devStrategy1 b hb) s2 (((v1, ω1), r.1), r.2) := by
  dsimp only [payoff1, finalAlloc, finalTransfer, devStrategy1]
  have h_vp := G.vp_1 r.2 (auctionAlloc G.tie r.2 b (s2.bid r.1.1 r.1.2)) v1 hv1
    (s2.after r.1.1 r.1.2
      (auctionAlloc G.tie r.2 b (s2.bid r.1.1 r.1.2))
      (auctionPay M1 G.tie r.2 b (s2.bid r.1.1 r.1.2)).2
      (G.sig2 r.2 b (s2.bid r.1.1 r.1.2)
        (auctionAlloc G.tie r.2 b (s2.bid r.1.1 r.1.2))
        (auctionPay M1 G.tie r.2 b (s2.bid r.1.1 r.1.2))))
  cases M1 with
  | firstPrice => dsimp only [auctionPay] at h_vp ⊢; linarith
  | allPay => dsimp only [auctionPay] at h_vp ⊢; linarith

/-- Pointwise deviation lower bound from voluntary participation for buyer 2. -/
lemma vp_dev_lb_2 (s1 : Strategy G.Ω1 G.Sig1 G.A1) {v2 b : ℝ} (hv2 : 0 ≤ v2) (hb : 0 ≤ b)
    (ω2 : G.Ω2) (r : (ℝ × G.Ω1) × G.Ωc) :
    (match M1 with
     | .firstPrice => (v2 - b) * (auctionAlloc G.tie r.2 (s1.bid r.1.1 r.1.2) b).x2
     | .allPay => v2 * (auctionAlloc G.tie r.2 (s1.bid r.1.1 r.1.2) b).x2 - b) ≤
    G.payoff2 s1 (G.devStrategy2 b hb) ((r.1, (v2, ω2)), r.2) := by
  dsimp only [payoff2, finalAlloc, finalTransfer, devStrategy2]
  have h_vp := G.vp_2 r.2 (auctionAlloc G.tie r.2 (s1.bid r.1.1 r.1.2) b) v2 hv2
    (s1.after r.1.1 r.1.2
      (auctionAlloc G.tie r.2 (s1.bid r.1.1 r.1.2) b)
      (auctionPay M1 G.tie r.2 (s1.bid r.1.1 r.1.2) b).1
      (G.sig1 r.2 (s1.bid r.1.1 r.1.2) b
        (auctionAlloc G.tie r.2 (s1.bid r.1.1 r.1.2) b)
        (auctionPay M1 G.tie r.2 (s1.bid r.1.1 r.1.2) b)))
  cases M1 with
  | firstPrice => dsimp only [auctionPay] at h_vp ⊢; linarith
  | allPay => dsimp only [auctionPay] at h_vp ⊢; linarith

/-- A Bayesian Nash equilibrium of `G(M1, Γ, M2)` over mixed strategies and public randomness:
    for `ν`-almost every valuation, no alternative mixed strategy achieves strictly higher
    expected payoff. Integrability fields ensure all expectations in the definition exist. -/
structure IsBNE (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2) : Prop where
  payoff1_int : Integrable (G.payoff1 s1 s2) G.jointMeas
  payoff2_int : Integrable (G.payoff2 s1 s2) G.jointMeas
  finalWelfare_int : Integrable (G.finalWelfare s1 s2) G.jointMeas
  rev_int : Integrable (fun z : G.Outcome =>
    auctionRevenue M1 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2)) G.jointMeas
  dev1_int : ∀ (v1 b : ℝ) (hb : 0 ≤ b),
    Integrable (fun q : G.Ω1 × ((ℝ × G.Ω2) × G.Ωc) =>
      G.payoff1 (G.devStrategy1 b hb) s2 (((v1, q.1), q.2.1), q.2.2))
      (G.ρ1.prod ((G.ν.prod G.ρ2).prod G.ρc))
  dev2_int : ∀ (v2 b : ℝ) (hb : 0 ≤ b),
    Integrable (fun q : G.Ω2 × ((ℝ × G.Ω1) × G.Ωc) =>
      G.payoff2 s1 (G.devStrategy2 b hb) ((q.2.1, (v2, q.1)), q.2.2))
      (G.ρ2.prod ((G.ν.prod G.ρ1).prod G.ρc))
  best_response_1 : ∀ᵐ v1 ∂G.ν, ∀ s1' : Strategy G.Ω1 G.Sig1 G.A1,
    Integrable (fun q : G.Ω1 × ((ℝ × G.Ω2) × G.Ωc) =>
      G.payoff1 s1' s2 (((v1, q.1), q.2.1), q.2.2))
      (G.ρ1.prod ((G.ν.prod G.ρ2).prod G.ρc)) →
    G.interim1 s1' s2 v1 ≤ G.interim1 s1 s2 v1
  best_response_2 : ∀ᵐ v2 ∂G.ν, ∀ s2' : Strategy G.Ω2 G.Sig2 G.A2,
    Integrable (fun q : G.Ω2 × ((ℝ × G.Ω1) × G.Ωc) =>
      G.payoff2 s1 s2' ((q.2.1, (v2, q.1)), q.2.2))
      (G.ρ2.prod ((G.ν.prod G.ρ1).prod G.ρc)) →
    G.interim2 s1 s2' v2 ≤ G.interim2 s1 s2 v2

/-- Derived BNE + voluntary participation lower bound for buyer 1 (for `ν`-a.e. `v1`). -/
lemma bne_ir_1_ae {s1 : Strategy G.Ω1 G.Sig1 G.A1} {s2 : Strategy G.Ω2 G.Sig2 G.A2}
    (hBNE : G.IsBNE s1 s2) :
    ∀ᵐ v1 ∂G.ν, ∀ b, 0 ≤ b →
      (match M1 with
       | .firstPrice => (v1 - b) * (((G.ν.prod G.ρ2).map (fun q => s2.bid q.1 q.2)) (Iio b)).toReal
       | .allPay => v1 * (((G.ν.prod G.ρ2).map (fun q => s2.bid q.1 q.2)) (Iio b)).toReal - b) ≤
      G.interim1 s1 s2 v1 := by
  have hv_nn : ∀ᵐ v ∂G.ν, 0 ≤ v := by
    rw [ae_iff]; exact measure_mono_null (fun v hv => by simp [Icc] at hv ⊢; intro h; linarith) G.support_ν
  let R := (G.ν.prod G.ρ2).prod G.ρc
  filter_upwards [hv_nn, hBNE.best_response_1] with v1 hv1 hbr b hb
  let E_lt : Set ((ℝ × G.Ω2) × G.Ωc) := {r | s2.bid r.1.1 r.1.2 < b}
  have hE_meas : MeasurableSet E_lt := measurableSet_lt (s2.bid_meas.comp measurable_fst) measurable_const
  have h_ind_int : Integrable (fun r : (ℝ × G.Ω2) × G.Ωc => E_lt.indicator (fun _ => (1 : ℝ)) r) R :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have h_ind_eq : ∫ r, E_lt.indicator (fun _ => (1 : ℝ)) r ∂R =
      (((G.ν.prod G.ρ2).map (fun q => s2.bid q.1 q.2)) (Iio b)).toReal := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hE_prod : E_lt = ((fun q : ℝ × G.Ω2 => s2.bid q.1 q.2) ⁻¹' Iio b) ×ˢ (univ : Set G.Ωc) := by
      ext r; simp [E_lt]
    have hR_eq : R E_lt = ((G.ν.prod G.ρ2).map (fun q => s2.bid q.1 q.2)) (Iio b) := by
      rw [hE_prod, Measure.prod_prod, measure_univ, mul_one,
          Measure.map_apply s2.bid_meas measurableSet_Iio]
    show (R E_lt).toReal = _
    rw [hR_eq]
  have h_dev := hbr (G.devStrategy1 b hb) (hBNE.dev1_int v1 b hb)
  have h_dev_eq : G.interim1 (G.devStrategy1 b hb) s2 v1 =
      ∫ q, G.payoff1 (G.devStrategy1 b hb) s2 (((v1, q.1), q.2.1), q.2.2) ∂(G.ρ1.prod R) :=
    (integral_prod _ (hBNE.dev1_int v1 b hb)).symm
  cases M1 with
  | firstPrice =>
    dsimp only
    by_cases hvb : 0 ≤ v1 - b
    · have h_step : ∫ q : G.Ω1 × ((ℝ × G.Ω2) × G.Ωc),
          (v1 - b) * E_lt.indicator (fun _ => (1 : ℝ)) q.2 ∂(G.ρ1.prod R) ≤
          ∫ q, G.payoff1 (G.devStrategy1 b hb) s2 (((v1, q.1), q.2.1), q.2.2) ∂(G.ρ1.prod R) := by
        refine integral_mono ((h_ind_int.const_mul (v1 - b)).comp_snd G.ρ1)
          (hBNE.dev1_int v1 b hb) (fun q => ?_)
        have h_vp := G.vp_dev_lb_1 s2 hv1 hb q.1 q.2
        dsimp only at h_vp
        refine le_trans ?_ h_vp
        apply mul_le_mul_of_nonneg_left _ hvb
        dsimp only [auctionAlloc, winnerAlloc, Set.indicator]
        by_cases hlt : s2.bid q.2.1.1 q.2.1.2 < b
        · simp [E_lt, hlt]
        · simp only [E_lt, mem_ofPred_eq, hlt, ↓reduceIte]
          split_ifs <;> norm_num
      rw [integral_prod_symm _ ((h_ind_int.const_mul (v1 - b)).comp_snd G.ρ1)] at h_step
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        integral_const_mul, h_ind_eq] at h_step
      exact le_trans h_step (le_of_eq_of_le h_dev_eq.symm h_dev)
    · push Not at hvb
      have h_zero : 0 ≤ G.interim1 (G.devStrategy1 0 le_rfl) s2 v1 := by
        rw [show G.interim1 (G.devStrategy1 0 le_rfl) s2 v1 =
          ∫ q, G.payoff1 (G.devStrategy1 0 le_rfl) s2 (((v1, q.1), q.2.1), q.2.2) ∂(G.ρ1.prod R) from
          (integral_prod _ (hBNE.dev1_int v1 0 le_rfl)).symm]
        refine integral_nonneg (fun q => show (0 : ℝ) ≤ _ from ?_)
        have h_vp := G.vp_dev_lb_1 s2 hv1 le_rfl q.1 q.2
        dsimp only at h_vp
        have : 0 ≤ (v1 - 0) * (auctionAlloc G.tie q.2.2 0 (s2.bid q.2.1.1 q.2.1.2)).x1 :=
          mul_nonneg (by linarith) (auctionAlloc G.tie q.2.2 0 (s2.bid q.2.1.1 q.2.1.2)).x1_nonneg
        linarith
      have h_neg : (v1 - b) * (((G.ν.prod G.ρ2).map (fun q => s2.bid q.1 q.2)) (Iio b)).toReal ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hvb.le ENNReal.toReal_nonneg
      exact le_trans h_neg (le_trans h_zero (hbr (G.devStrategy1 0 le_rfl) (hBNE.dev1_int v1 0 le_rfl)))
  | allPay =>
    dsimp only
    have h_step : ∫ q : G.Ω1 × ((ℝ × G.Ω2) × G.Ωc),
        (v1 * E_lt.indicator (fun _ => (1 : ℝ)) q.2 - b) ∂(G.ρ1.prod R) ≤
        ∫ q, G.payoff1 (G.devStrategy1 b hb) s2 (((v1, q.1), q.2.1), q.2.2) ∂(G.ρ1.prod R) := by
      refine integral_mono (((h_ind_int.const_mul v1).sub (integrable_const b)).comp_snd G.ρ1)
        (hBNE.dev1_int v1 b hb) (fun q => ?_)
      have h_vp := G.vp_dev_lb_1 s2 hv1 hb q.1 q.2
      dsimp only at h_vp
      refine le_trans ?_ h_vp
      have h_alloc : E_lt.indicator (fun _ => (1 : ℝ)) q.2 ≤
          (auctionAlloc G.tie q.2.2 b (s2.bid q.2.1.1 q.2.1.2)).x1 := by
        dsimp only [auctionAlloc, winnerAlloc, Set.indicator]
        by_cases hlt : s2.bid q.2.1.1 q.2.1.2 < b
        · simp [E_lt, hlt]
        · simp only [E_lt, mem_ofPred_eq, hlt, ↓reduceIte]
          split_ifs <;> norm_num
      linarith [mul_le_mul_of_nonneg_left h_alloc hv1]
    rw [integral_prod_symm (fun q : G.Ω1 × ((ℝ × G.Ω2) × G.Ωc) =>
          v1 * E_lt.indicator (fun _ => (1 : ℝ)) q.2 - b)
          (((h_ind_int.const_mul v1).sub (integrable_const b)).comp_snd G.ρ1)] at h_step
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_step
    rw [integral_sub (h_ind_int.const_mul v1) (integrable_const b), integral_const_mul,
        h_ind_eq, integral_const] at h_step
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_step
    exact le_trans h_step (le_of_eq_of_le h_dev_eq.symm h_dev)

/-- Derived BNE + voluntary participation lower bound for buyer 2 (for `ν`-a.e. `v2`). -/
lemma bne_ir_2_ae {s1 : Strategy G.Ω1 G.Sig1 G.A1} {s2 : Strategy G.Ω2 G.Sig2 G.A2}
    (hBNE : G.IsBNE s1 s2) :
    ∀ᵐ v2 ∂G.ν, ∀ b, 0 ≤ b →
      (match M1 with
       | .firstPrice => (v2 - b) * (((G.ν.prod G.ρ1).map (fun q => s1.bid q.1 q.2)) (Iio b)).toReal
       | .allPay => v2 * (((G.ν.prod G.ρ1).map (fun q => s1.bid q.1 q.2)) (Iio b)).toReal - b) ≤
      G.interim2 s1 s2 v2 := by
  have hv_nn : ∀ᵐ v ∂G.ν, 0 ≤ v := by
    rw [ae_iff]; exact measure_mono_null (fun v hv => by simp [Icc] at hv ⊢; intro h; linarith) G.support_ν
  let R := (G.ν.prod G.ρ1).prod G.ρc
  filter_upwards [hv_nn, hBNE.best_response_2] with v2 hv2 hbr b hb
  let E_lt : Set ((ℝ × G.Ω1) × G.Ωc) := {r | s1.bid r.1.1 r.1.2 < b}
  have hE_meas : MeasurableSet E_lt := measurableSet_lt (s1.bid_meas.comp measurable_fst) measurable_const
  have h_ind_int : Integrable (fun r : (ℝ × G.Ω1) × G.Ωc => E_lt.indicator (fun _ => (1 : ℝ)) r) R :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have h_ind_eq : ∫ r, E_lt.indicator (fun _ => (1 : ℝ)) r ∂R =
      (((G.ν.prod G.ρ1).map (fun q => s1.bid q.1 q.2)) (Iio b)).toReal := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hE_prod : E_lt = ((fun q : ℝ × G.Ω1 => s1.bid q.1 q.2) ⁻¹' Iio b) ×ˢ (univ : Set G.Ωc) := by
      ext r; simp [E_lt]
    have hR_eq : R E_lt = ((G.ν.prod G.ρ1).map (fun q => s1.bid q.1 q.2)) (Iio b) := by
      rw [hE_prod, Measure.prod_prod, measure_univ, mul_one,
          Measure.map_apply s1.bid_meas measurableSet_Iio]
    show (R E_lt).toReal = _
    rw [hR_eq]
  have h_dev := hbr (G.devStrategy2 b hb) (hBNE.dev2_int v2 b hb)
  have h_dev_eq : G.interim2 s1 (G.devStrategy2 b hb) v2 =
      ∫ q, G.payoff2 s1 (G.devStrategy2 b hb) ((q.2.1, (v2, q.1)), q.2.2) ∂(G.ρ2.prod R) :=
    (integral_prod _ (hBNE.dev2_int v2 b hb)).symm
  cases M1 with
  | firstPrice =>
    dsimp only
    by_cases hvb : 0 ≤ v2 - b
    · have h_step : ∫ q : G.Ω2 × ((ℝ × G.Ω1) × G.Ωc),
          (v2 - b) * E_lt.indicator (fun _ => (1 : ℝ)) q.2 ∂(G.ρ2.prod R) ≤
          ∫ q, G.payoff2 s1 (G.devStrategy2 b hb) ((q.2.1, (v2, q.1)), q.2.2) ∂(G.ρ2.prod R) := by
        refine integral_mono ((h_ind_int.const_mul (v2 - b)).comp_snd G.ρ2)
          (hBNE.dev2_int v2 b hb) (fun q => ?_)
        have h_vp := G.vp_dev_lb_2 s1 hv2 hb q.1 q.2
        dsimp only at h_vp
        refine le_trans ?_ h_vp
        apply mul_le_mul_of_nonneg_left _ hvb
        dsimp only [auctionAlloc, winnerAlloc, Set.indicator]
        by_cases hlt : s1.bid q.2.1.1 q.2.1.2 < b
        · simp [E_lt, hlt, not_lt.mpr hlt.le]
        · simp only [E_lt, mem_ofPred_eq, hlt, ↓reduceIte]
          split_ifs <;> norm_num
      rw [integral_prod_symm _ ((h_ind_int.const_mul (v2 - b)).comp_snd G.ρ2)] at h_step
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        integral_const_mul, h_ind_eq] at h_step
      exact le_trans h_step (le_of_eq_of_le h_dev_eq.symm h_dev)
    · push Not at hvb
      have h_zero : 0 ≤ G.interim2 s1 (G.devStrategy2 0 le_rfl) v2 := by
        rw [show G.interim2 s1 (G.devStrategy2 0 le_rfl) v2 =
          ∫ q, G.payoff2 s1 (G.devStrategy2 0 le_rfl) ((q.2.1, (v2, q.1)), q.2.2) ∂(G.ρ2.prod R) from
          (integral_prod _ (hBNE.dev2_int v2 0 le_rfl)).symm]
        refine integral_nonneg (fun q => show (0 : ℝ) ≤ _ from ?_)
        have h_vp := G.vp_dev_lb_2 s1 hv2 le_rfl q.1 q.2
        dsimp only at h_vp
        have : 0 ≤ (v2 - 0) * (auctionAlloc G.tie q.2.2 (s1.bid q.2.1.1 q.2.1.2) 0).x2 :=
          mul_nonneg (by linarith) (auctionAlloc G.tie q.2.2 (s1.bid q.2.1.1 q.2.1.2) 0).x2_nonneg
        linarith
      have h_neg : (v2 - b) * (((G.ν.prod G.ρ1).map (fun q => s1.bid q.1 q.2)) (Iio b)).toReal ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hvb.le ENNReal.toReal_nonneg
      exact le_trans h_neg (le_trans h_zero (hbr (G.devStrategy2 0 le_rfl) (hBNE.dev2_int v2 0 le_rfl)))
  | allPay =>
    dsimp only
    have h_step : ∫ q : G.Ω2 × ((ℝ × G.Ω1) × G.Ωc),
        (v2 * E_lt.indicator (fun _ => (1 : ℝ)) q.2 - b) ∂(G.ρ2.prod R) ≤
        ∫ q, G.payoff2 s1 (G.devStrategy2 b hb) ((q.2.1, (v2, q.1)), q.2.2) ∂(G.ρ2.prod R) := by
      refine integral_mono (((h_ind_int.const_mul v2).sub (integrable_const b)).comp_snd G.ρ2)
        (hBNE.dev2_int v2 b hb) (fun q => ?_)
      have h_vp := G.vp_dev_lb_2 s1 hv2 hb q.1 q.2
      dsimp only at h_vp
      refine le_trans ?_ h_vp
      have h_alloc : E_lt.indicator (fun _ => (1 : ℝ)) q.2 ≤
          (auctionAlloc G.tie q.2.2 (s1.bid q.2.1.1 q.2.1.2) b).x2 := by
        dsimp only [auctionAlloc, winnerAlloc, Set.indicator]
        by_cases hlt : s1.bid q.2.1.1 q.2.1.2 < b
        · simp [E_lt, hlt, not_lt.mpr hlt.le]
        · simp only [E_lt, mem_ofPred_eq, hlt, ↓reduceIte]
          split_ifs <;> norm_num
      linarith [mul_le_mul_of_nonneg_left h_alloc hv2]
    rw [integral_prod_symm (fun q : G.Ω2 × ((ℝ × G.Ω1) × G.Ωc) =>
          v2 * E_lt.indicator (fun _ => (1 : ℝ)) q.2 - b)
          (((h_ind_int.const_mul v2).sub (integrable_const b)).comp_snd G.ρ2)] at h_step
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_step
    rw [integral_sub (h_ind_int.const_mul v2) (integrable_const b), integral_const_mul,
        h_ind_eq, integral_const] at h_step
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h_step
    exact le_trans h_step (le_of_eq_of_le h_dev_eq.symm h_dev)

end CombinedMarketGame

/-! ### 4. Quantile Deviation Lemmas and Main Theorem (ITCS 2023, Footnote 22) -/

lemma cdfReal_le_Iio_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (b0 : ℝ) (n : ℕ) :
    cdfReal μ b0 ≤ (μ (Iio (b0 + 1 / (↑n + 1 : ℝ)))).toReal := by
  unfold cdfReal
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono
  intro x hx
  have hx' : x ≤ b0 := hx
  have hpos : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
  show x < b0 + 1 / (↑n + 1 : ℝ)
  linarith

lemma quantile_lb_fpa {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hμ_nn : μ (Iio 0) = 0) {v u : ℝ} (_hv0 : 0 ≤ v) (hF0 : 0 < cdfReal ν v) (hF1 : cdfReal ν v < 1)
    (h_ir : ∀ b, 0 ≤ b → (v - b) * (μ (Iio b)).toReal ≤ u) :
    (v - quantile μ (cdfReal ν v)) * cdfReal ν v ≤ u := by
  set b0 := quantile μ (cdfReal ν v)
  have hb0_nn : 0 ≤ b0 := quantile_nonneg μ (cdfReal ν v)
  have h_zero : 0 ≤ u := by
    have h := h_ir 0 le_rfl
    rw [hμ_nn, ENNReal.toReal_zero, mul_zero] at h
    exact h
  by_cases hvb : v ≤ b0
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hvb) hF0.le]
  · push Not at hvb
    have h_eps : ∀ n : ℕ, (v - (b0 + 1 / (↑n + 1 : ℝ))) * cdfReal ν v ≤ u := by
      intro n
      have hpos : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
      have hb_nn : 0 ≤ b0 + 1 / (↑n + 1 : ℝ) := by linarith
      have h_b := h_ir (b0 + 1 / (↑n + 1 : ℝ)) hb_nn
      have h_cdf_le : cdfReal ν v ≤ (μ (Iio (b0 + 1 / (↑n + 1 : ℝ)))).toReal :=
        le_trans ((quantile_le_iff μ hF0 hF1 hb0_nn).mp le_rfl) (cdfReal_le_Iio_add μ b0 n)
      by_cases hsign : 0 ≤ v - (b0 + 1 / (↑n + 1 : ℝ))
      · exact le_trans (mul_le_mul_of_nonneg_left h_cdf_le hsign) h_b
      · push Not at hsign
        linarith [mul_nonpos_of_nonpos_of_nonneg hsign.le hF0.le]
    have h_tend : Tendsto (fun n : ℕ => (v - (b0 + 1 / (↑n + 1 : ℝ))) * cdfReal ν v)
        atTop (𝓝 ((v - b0) * cdfReal ν v)) := by
      have h1 : Tendsto (fun n : ℕ => v - (b0 + 1 / (↑n + 1 : ℝ))) atTop (𝓝 (v - (b0 + 0))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero] at h1
      exact h1.mul_const (cdfReal ν v)
    exact le_of_tendsto h_tend (Eventually.of_forall h_eps)

lemma quantile_lb_allPay {ν μ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {v u : ℝ} (hv0 : 0 ≤ v) (hF0 : 0 < cdfReal ν v) (hF1 : cdfReal ν v < 1)
    (h_ir : ∀ b, 0 ≤ b → v * (μ (Iio b)).toReal - b ≤ u) :
    v * cdfReal ν v - quantile μ (cdfReal ν v) ≤ u := by
  set b0 := quantile μ (cdfReal ν v)
  have hb0_nn : 0 ≤ b0 := quantile_nonneg μ (cdfReal ν v)
  have h_eps : ∀ n : ℕ, v * cdfReal ν v - (b0 + 1 / (↑n + 1 : ℝ)) ≤ u := by
    intro n
    have hpos : (0 : ℝ) < 1 / (↑n + 1 : ℝ) := by positivity
    have hb_nn : 0 ≤ b0 + 1 / (↑n + 1 : ℝ) := by linarith
    have h_b := h_ir (b0 + 1 / (↑n + 1 : ℝ)) hb_nn
    have h_cdf_le : cdfReal ν v ≤ (μ (Iio (b0 + 1 / (↑n + 1 : ℝ)))).toReal :=
      le_trans ((quantile_le_iff μ hF0 hF1 hb0_nn).mp le_rfl) (cdfReal_le_Iio_add μ b0 n)
    linarith [mul_le_mul_of_nonneg_left h_cdf_le hv0]
  have h_tend : Tendsto (fun n : ℕ => v * cdfReal ν v - (b0 + 1 / (↑n + 1 : ℝ)))
      atTop (𝓝 (v * cdfReal ν v - (b0 + 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [add_zero] at h_tend
  exact le_of_tendsto h_tend (Eventually.of_forall h_eps)

/-- **Main Theorem (Babaioff, Immorlica, Li & Lucier, ITCS 2023, Conjecture in Footnote 22):**
    For any combined market `G(M1, Γ, M2)` with two i.i.d. buyers having atomless bounded
    valuation distribution `ν` on `[0, H]`, auction format `M1 ∈ {firstPrice, allPay}` with
    randomized tie-breaking draw, arbitrary randomized signaling protocol `Γ`, and any
    randomized secondary market `M2` satisfying voluntary participation and weak budget balance:
    **every** Bayesian Nash equilibrium `(s1, s2)` (including mixed strategies, with **no
    monotonicity assumption** on bids) is efficient:
    `finalWelfare z = max v1 v2` almost surely under `jointMeas`, and expected final welfare
    equals `∫ max(v1, v2)`. -/
theorem babaioff_aftermarket_nonmonotone_efficient {M1 : AuctionFormat}
    (G : CombinedMarketGame M1)
    (s1 : Strategy G.Ω1 G.Sig1 G.A1) (s2 : Strategy G.Ω2 G.Sig2 G.A2)
    (hBNE : G.IsBNE s1 s2) :
    (∀ᵐ z ∂G.jointMeas, G.finalWelfare s1 s2 z = max z.1.1.1 z.1.2.1) ∧
    (∫ z, G.finalWelfare s1 s2 z ∂G.jointMeas = ∫ z, max z.1.1.1 z.1.2.1 ∂G.jointMeas) := by
  let b1F : ℝ × G.Ω1 → ℝ := fun q => s1.bid q.1 q.2
  let b2F : ℝ × G.Ω2 → ℝ := fun q => s2.bid q.1 q.2
  -- Marginal bid distributions μ1, μ2 on [0, ∞).
  set μ1 : Measure ℝ := (G.ν.prod G.ρ1).map b1F
  set μ2 : Measure ℝ := (G.ν.prod G.ρ2).map b2F
  have : IsProbabilityMeasure μ1 :=
    ⟨by rw [Measure.map_apply s1.bid_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ2 :=
    ⟨by rw [Measure.map_apply s2.bid_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hμ1_nn : μ1 (Iio 0) = 0 := by
    rw [Measure.map_apply s1.bid_meas measurableSet_Iio]
    have : b1F ⁻¹' Iio 0 = ∅ := by
      ext q; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact s1.bid_nonneg q.1 q.2
    rw [this, measure_empty]
  have hμ2_nn : μ2 (Iio 0) = 0 := by
    rw [Measure.map_apply s2.bid_meas measurableSet_Iio]
    have : b2F ⁻¹' Iio 0 = ∅ := by
      ext q; simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact s2.bid_nonneg q.1 q.2
    rw [this, measure_empty]
  -- Support, integrability, and optimal welfare identity.
  have hv_Icc : ∀ᵐ v ∂G.ν, 0 ≤ v ∧ v ≤ G.H := by
    rw [ae_iff]; convert G.support_ν using 2; ext v; simp [Icc]
  have hv_nn : ∀ᵐ v ∂G.ν, 0 ≤ v := hv_Icc.mono (fun _ hv => hv.1)
  have h_id_int : Integrable (fun v : ℝ => v) G.ν := by
    refine Integrable.of_bound aestronglyMeasurable_id G.H ?_
    filter_upwards [hv_Icc] with v hv; simp [abs_of_nonneg hv.1, hv.2]
  have h_vf_int : Integrable (fun v : ℝ => v * cdfReal G.ν v) G.ν := by
    refine Integrable.of_bound
      (aestronglyMeasurable_id.mul (cdfReal_continuous G.ν).aestronglyMeasurable) G.H ?_
    filter_upwards [hv_Icc] with v hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 (cdfReal_nonneg G.ν v))]
    nlinarith [cdfReal_le_one G.ν v]
  have h_max_vv_int : Integrable (fun p : ℝ × ℝ => max p.1 p.2) (G.ν.prod G.ν) :=
    (h_id_int.comp_fst G.ν).sup (h_id_int.comp_snd G.ν)
  have h_opt_eq : ∫ p, max p.1 p.2 ∂(G.ν.prod G.ν) = 2 * ∫ v, v * cdfReal G.ν v ∂G.ν :=
    integral_max_eq_two_integral_mul_cdf G.ν h_id_int hv_nn
  have h_max_z_int : Integrable (fun z : G.Outcome => max z.1.1.1 z.1.2.1) G.jointMeas := by
    have h1 : Integrable (fun z : G.Outcome => z.1.1.1) G.jointMeas :=
      ((h_id_int.comp_fst G.ρ1).comp_fst (G.ν.prod G.ρ2)).comp_fst G.ρc
    have h2 : Integrable (fun z : G.Outcome => z.1.2.1) G.jointMeas :=
      ((h_id_int.comp_fst G.ρ2).comp_snd (G.ν.prod G.ρ1)).comp_fst G.ρc
    exact h1.sup h2
  have h_max_z_eq : ∫ z, max z.1.1.1 z.1.2.1 ∂G.jointMeas = ∫ p, max p.1 p.2 ∂(G.ν.prod G.ν) := by
    have h_map_vv : G.jointMeas.map (fun z : G.Outcome => (z.1.1.1, z.1.2.1)) = G.ν.prod G.ν := by
      have hm : Measurable (fun z : G.Outcome => (z.1.1.1, z.1.2.1)) :=
        (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have h_fst1 : (G.ν.prod G.ρ1).map Prod.fst = G.ν := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have h_fst2 : (G.ν.prod G.ρ2).map Prod.fst = G.ν := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      have h_fst_c : G.jointMeas.map Prod.fst = (G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2) := by
        unfold CombinedMarketGame.jointMeas; rw [Measure.map_fst_prod, measure_univ, one_smul]
      calc G.jointMeas.map (fun z : G.Outcome => (z.1.1.1, z.1.2.1))
          = (G.jointMeas.map Prod.fst).map (Prod.map Prod.fst Prod.fst) := by
              rw [Measure.map_map (measurable_fst.prodMap measurable_fst) measurable_fst]; rfl
        _ = ((G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2)).map (Prod.map Prod.fst Prod.fst) := by
              rw [h_fst_c]
        _ = ((G.ν.prod G.ρ1).map Prod.fst).prod ((G.ν.prod G.ρ2).map Prod.fst) :=
              (Measure.map_prod_map _ _ measurable_fst measurable_fst).symm
        _ = G.ν.prod G.ν := by rw [h_fst1, h_fst2]
    rw [← h_map_vv]
    exact (integral_map (μ := G.jointMeas)
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
       (measurable_fst.comp (measurable_snd.comp measurable_fst))).aemeasurable
      (measurable_fst.max measurable_snd).aestronglyMeasurable).symm
  -- Interim integrals equal total integrals over `jointMeas` via Fubini.
  have hmp1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm)
      ((G.ν.prod G.ρ1).prod ((G.ν.prod G.ρ2).prod G.ρc)) G.jointMeas :=
    (measurePreserving_prodAssoc (G.ν.prod G.ρ1) (G.ν.prod G.ρ2) G.ρc).symm
  let e2 : ((ℝ × G.Ω2) × ((ℝ × G.Ω1) × G.Ωc)) ≃ᵐ G.Outcome :=
    MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))
  have hmp2 : MeasurePreserving e2
      ((G.ν.prod G.ρ2).prod ((G.ν.prod G.ρ1).prod G.ρc)) G.jointMeas :=
    ((measurePreserving_prodAssoc (G.ν.prod G.ρ2) (G.ν.prod G.ρ1) G.ρc).symm).trans
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))
  have h_p1 : Integrable (fun q : (ℝ × G.Ω1) × ((ℝ × G.Ω2) × G.Ωc) =>
      G.payoff1 s1 s2 ((q.1, q.2.1), q.2.2)) ((G.ν.prod G.ρ1).prod ((G.ν.prod G.ρ2).prod G.ρc)) :=
    (hmp1.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hBNE.payoff1_int
  have h_p2 : Integrable (fun q : (ℝ × G.Ω2) × ((ℝ × G.Ω1) × G.Ωc) =>
      G.payoff2 s1 s2 ((q.2.1, q.1), q.2.2)) ((G.ν.prod G.ρ2).prod ((G.ν.prod G.ρ1).prod G.ρc)) :=
    (hmp2.integrable_comp_emb e2.measurableEmbedding).mpr hBNE.payoff2_int
  have hu1_int : Integrable (G.interim1 s1 s2) G.ν :=
    h_p1.integral_prod_left.integral_prod_left
  have hu2_int : Integrable (G.interim2 s1 s2) G.ν :=
    h_p2.integral_prod_left.integral_prod_left
  have h_u1_eq_total : ∫ v1, G.interim1 s1 s2 v1 ∂G.ν = ∫ z, G.payoff1 s1 s2 z ∂G.jointMeas := by
    have h_eq1 := hmp1.integral_comp MeasurableEquiv.prodAssoc.symm.measurableEmbedding (G.payoff1 s1 s2)
    have h_iter : ∫ v1, G.interim1 s1 s2 v1 ∂G.ν =
        ∫ q : (ℝ × G.Ω1) × ((ℝ × G.Ω2) × G.Ωc), G.payoff1 s1 s2 ((q.1, q.2.1), q.2.2)
          ∂((G.ν.prod G.ρ1).prod ((G.ν.prod G.ρ2).prod G.ρc)) := by
      rw [integral_prod _ h_p1, integral_prod _ h_p1.integral_prod_left]; rfl
    exact h_iter.trans h_eq1
  have h_u2_eq_total : ∫ v2, G.interim2 s1 s2 v2 ∂G.ν = ∫ z, G.payoff2 s1 s2 z ∂G.jointMeas := by
    have h_eq2 := hmp2.integral_comp e2.measurableEmbedding (G.payoff2 s1 s2)
    have h_iter : ∫ v2, G.interim2 s1 s2 v2 ∂G.ν =
        ∫ q : (ℝ × G.Ω2) × ((ℝ × G.Ω1) × G.Ωc), G.payoff2 s1 s2 ((q.2.1, q.1), q.2.2)
          ∂((G.ν.prod G.ρ2).prod ((G.ν.prod G.ρ1).prod G.ρc)) := by
      rw [integral_prod _ h_p2, integral_prod _ h_p2.integral_prod_left]; rfl
    exact h_iter.trans h_eq2
  -- Weak budget balance and feasibility bounds.
  have h_wbb_bound :
      (∫ v1, G.interim1 s1 s2 v1 ∂G.ν) + (∫ v2, G.interim2 s1 s2 v2 ∂G.ν) +
        (∫ z, auctionRevenue M1 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas) ≤
        ∫ z, G.finalWelfare s1 s2 z ∂G.jointMeas := by
    rw [h_u1_eq_total, h_u2_eq_total]
    have h_sum_int := (hBNE.payoff1_int.add hBNE.payoff2_int).add hBNE.rev_int
    have h_mono := integral_mono h_sum_int hBNE.finalWelfare_int (G.payoff_sum_le_finalWelfare s1 s2)
    have h12 := integral_add hBNE.payoff1_int hBNE.payoff2_int
    have h123 := integral_add (hBNE.payoff1_int.add hBNE.payoff2_int) hBNE.rev_int
    dsimp only [Pi.add_apply] at h_mono h12 h123
    linarith
  have h_wel_le_max : ∀ᵐ z ∂G.jointMeas, G.finalWelfare s1 s2 z ≤ max z.1.1.1 z.1.2.1 := by
    have hv1_nn : ∀ᵐ z : G.Outcome ∂G.jointMeas, 0 ≤ z.1.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hv_nn))
    filter_upwards [hv1_nn] with z hz
    exact G.finalWelfare_le_max_pt s1 s2 hz
  -- Bid integrability from rev_int.
  have h_b1_int_p : Integrable b1F (G.ν.prod G.ρ1) := by
    have h_le : Integrable (fun z : G.Outcome => s1.bid z.1.1.1 z.1.1.2) G.jointMeas := by
      refine hBNE.rev_int.mono'
        (s1.bid_meas.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (s1.bid_nonneg _ _)]
      cases M1 <;> simp only [auctionRevenue]
      · exact le_max_left _ _
      · linarith [s2.bid_nonneg z.1.2.1 z.1.2.2]
    have h1 : Integrable (fun p : (ℝ × G.Ω1) × (ℝ × G.Ω2) => s1.bid p.1.1 p.1.2)
        ((G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2)) := by
      simpa using h_le.integral_prod_left
    simpa using h1.integral_prod_left
  have h_b2_int_p : Integrable b2F (G.ν.prod G.ρ2) := by
    have h_le : Integrable (fun z : G.Outcome => s2.bid z.1.2.1 z.1.2.2) G.jointMeas := by
      refine hBNE.rev_int.mono'
        (s2.bid_meas.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (s2.bid_nonneg _ _)]
      cases M1 <;> simp only [auctionRevenue]
      · exact le_max_right _ _
      · linarith [s1.bid_nonneg z.1.1.1 z.1.1.2]
    have h1 : Integrable (fun p : (ℝ × G.Ω1) × (ℝ × G.Ω2) => s2.bid p.2.1 p.2.2)
        ((G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2)) := by
      simpa using h_le.integral_prod_left
    simpa using h1.integral_prod_right
  have h_b1_int_μ : Integrable (fun b : ℝ => b) μ1 :=
    (integrable_map_measure aestronglyMeasurable_id s1.bid_meas.aemeasurable).mpr h_b1_int_p
  have h_b2_int_μ : Integrable (fun b : ℝ => b) μ2 :=
    (integrable_map_measure aestronglyMeasurable_id s2.bid_meas.aemeasurable).mpr h_b2_int_p
  -- Quantile rearrangement b̂_i(v) = quantile μ_i (cdfReal ν v).
  have h_map1 : G.ν.map (fun v => quantile μ1 (cdfReal G.ν v)) = μ1 :=
    map_quantile_cdfReal G.ν μ1 hμ1_nn
  have h_map2 : G.ν.map (fun v => quantile μ2 (cdfReal G.ν v)) = μ2 :=
    map_quantile_cdfReal G.ν μ2 hμ2_nn
  have h_bhat1_meas : Measurable (fun v => quantile μ1 (cdfReal G.ν v)) :=
    measurable_quantile_cdfReal G.ν μ1
  have h_bhat2_meas : Measurable (fun v => quantile μ2 (cdfReal G.ν v)) :=
    measurable_quantile_cdfReal G.ν μ2
  have h_bhat1_int : Integrable (fun v => quantile μ1 (cdfReal G.ν v)) G.ν := by
    have : Integrable (fun b : ℝ => b) (G.ν.map (fun v => quantile μ1 (cdfReal G.ν v))) := by
      rwa [h_map1]
    exact (integrable_map_measure aestronglyMeasurable_id h_bhat1_meas.aemeasurable).mp this
  have h_bhat2_int : Integrable (fun v => quantile μ2 (cdfReal G.ν v)) G.ν := by
    have : Integrable (fun b : ℝ => b) (G.ν.map (fun v => quantile μ2 (cdfReal G.ν v))) := by
      rwa [h_map2]
    exact (integrable_map_measure aestronglyMeasurable_id h_bhat2_meas.aemeasurable).mp this
  -- Derived a.e. BNE + voluntary participation lower bounds.
  have h_ir1 := G.bne_ir_1_ae hBNE
  have h_ir2 := G.bne_ir_2_ae hBNE
  -- Revenue-surplus lower bound.
  have h_rev_lb :
      ∫ z, max z.1.1.1 z.1.2.1 ∂G.jointMeas ≤
        (∫ v1, G.interim1 s1 s2 v1 ∂G.ν) + (∫ v2, G.interim2 s1 s2 v2 ∂G.ν) +
          (∫ z, auctionRevenue M1 (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas) := by
    rw [h_max_z_eq, h_opt_eq]
    have h_map_bids : G.jointMeas.map (fun z : G.Outcome => (s1.bid z.1.1.1 z.1.1.2, s2.bid z.1.2.1 z.1.2.2)) =
        μ1.prod μ2 := by
      have h_fst_c : G.jointMeas.map Prod.fst = (G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2) := by
        unfold CombinedMarketGame.jointMeas; rw [Measure.map_fst_prod, measure_univ, one_smul]
      calc G.jointMeas.map (fun z : G.Outcome => (s1.bid z.1.1.1 z.1.1.2, s2.bid z.1.2.1 z.1.2.2))
          = (G.jointMeas.map Prod.fst).map (Prod.map b1F b2F) := by
              rw [Measure.map_map (s1.bid_meas.prodMap s2.bid_meas) measurable_fst]; rfl
        _ = ((G.ν.prod G.ρ1).prod (G.ν.prod G.ρ2)).map (Prod.map b1F b2F) := by rw [h_fst_c]
        _ = μ1.prod μ2 := (Measure.map_prod_map _ _ s1.bid_meas s2.bid_meas).symm
    cases M1 with
    | firstPrice =>
      have h_b1F_int : Integrable (fun v => quantile μ1 (cdfReal G.ν v) * cdfReal G.ν v) G.ν := by
        refine h_bhat1_int.mono'
          (h_bhat1_int.aestronglyMeasurable.mul (cdfReal_continuous G.ν).aestronglyMeasurable) ?_
        filter_upwards with v
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (quantile_nonneg _ _) (cdfReal_nonneg _ _))]
        nlinarith [cdfReal_le_one G.ν v, quantile_nonneg μ1 (cdfReal G.ν v)]
      have h_b2F_int : Integrable (fun v => quantile μ2 (cdfReal G.ν v) * cdfReal G.ν v) G.ν := by
        refine h_bhat2_int.mono'
          (h_bhat2_int.aestronglyMeasurable.mul (cdfReal_continuous G.ν).aestronglyMeasurable) ?_
        filter_upwards with v
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (quantile_nonneg _ _) (cdfReal_nonneg _ _))]
        nlinarith [cdfReal_le_one G.ν v, quantile_nonneg μ2 (cdfReal G.ν v)]
      have h_u1_lb : ∫ v, (v - quantile μ2 (cdfReal G.ν v)) * cdfReal G.ν v ∂G.ν ≤ ∫ v, G.interim1 s1 s2 v ∂G.ν := by
        refine integral_mono_ae ?_ hu1_int ?_
        · have : (fun v => (v - quantile μ2 (cdfReal G.ν v)) * cdfReal G.ν v) =
              (fun v => v * cdfReal G.ν v - quantile μ2 (cdfReal G.ν v) * cdfReal G.ν v) := by ext v; ring
          rw [this]; exact h_vf_int.sub h_b2F_int
        · filter_upwards [hv_nn, ae_cdfReal_mem_Ioo G.ν, h_ir1] with v hv hF hir
          exact quantile_lb_fpa hμ2_nn hv hF.1 hF.2 hir
      have h_u2_lb : ∫ v, (v - quantile μ1 (cdfReal G.ν v)) * cdfReal G.ν v ∂G.ν ≤ ∫ v, G.interim2 s1 s2 v ∂G.ν := by
        refine integral_mono_ae ?_ hu2_int ?_
        · have : (fun v => (v - quantile μ1 (cdfReal G.ν v)) * cdfReal G.ν v) =
              (fun v => v * cdfReal G.ν v - quantile μ1 (cdfReal G.ν v) * cdfReal G.ν v) := by ext v; ring
          rw [this]; exact h_vf_int.sub h_b1F_int
        · filter_upwards [hv_nn, ae_cdfReal_mem_Ioo G.ν, h_ir2] with v hv hF hir
          exact quantile_lb_fpa hμ1_nn hv hF.1 hF.2 hir
      have h_u1_exp :
          ∫ v, (v - quantile μ2 (cdfReal G.ν v)) * cdfReal G.ν v ∂G.ν =
            (∫ v, v * cdfReal G.ν v ∂G.ν) - ∫ v, quantile μ2 (cdfReal G.ν v) * cdfReal G.ν v ∂G.ν := by
        rw [← integral_sub h_vf_int h_b2F_int]; congr 1; ext v; ring
      have h_u2_exp :
          ∫ v, (v - quantile μ1 (cdfReal G.ν v)) * cdfReal G.ν v ∂G.ν =
            (∫ v, v * cdfReal G.ν v ∂G.ν) - ∫ v, quantile μ1 (cdfReal G.ν v) * cdfReal G.ν v ∂G.ν := by
        rw [← integral_sub h_vf_int h_b1F_int]; congr 1; ext v; ring
      have h_sym1 := (integral_lt_indicator_mul G.ν (fun v => quantile μ1 (cdfReal G.ν v))
        (fun v => quantile_nonneg _ _) h_bhat1_int).symm
      have h_sym2 := (integral_lt_indicator_mul_snd G.ν (fun v => quantile μ2 (cdfReal G.ν v))
        (fun v => quantile_nonneg _ _) h_bhat2_int).symm
      have h_map_prod_q :
          (G.ν.prod G.ν).map (Prod.map (fun v => quantile μ1 (cdfReal G.ν v))
            (fun v => quantile μ2 (cdfReal G.ν v))) = μ1.prod μ2 := by
        rw [← Measure.map_prod_map G.ν G.ν h_bhat1_meas h_bhat2_meas, h_map1, h_map2]
      have h_rev_eq :
          ∫ z, auctionRevenue .firstPrice (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas =
            ∫ p, max (quantile μ1 (cdfReal G.ν p.1)) (quantile μ2 (cdfReal G.ν p.2)) ∂(G.ν.prod G.ν) := by
        dsimp only [auctionRevenue]
        have h_s : ∫ z, max (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas =
            ∫ p, max p.1 p.2 ∂(μ1.prod μ2) := by
          rw [← h_map_bids]
          exact (integral_map (μ := G.jointMeas)
            ((s1.bid_meas.comp (measurable_fst.comp measurable_fst)).prodMk
             (s2.bid_meas.comp (measurable_snd.comp measurable_fst))).aemeasurable
            (measurable_fst.max measurable_snd).aestronglyMeasurable).symm
        have h_q : ∫ p, max (quantile μ1 (cdfReal G.ν p.1)) (quantile μ2 (cdfReal G.ν p.2)) ∂(G.ν.prod G.ν) =
            ∫ p, max p.1 p.2 ∂(μ1.prod μ2) := by
          rw [← h_map_prod_q]
          exact (integral_map (μ := G.ν.prod G.ν) (h_bhat1_meas.prodMap h_bhat2_meas).aemeasurable
            (measurable_fst.max measurable_snd).aestronglyMeasurable).symm
        exact h_s.trans h_q.symm
      have h_ind1_int : Integrable (fun p : ℝ × ℝ =>
          if p.2 < p.1 then quantile μ1 (cdfReal G.ν p.1) else 0) (G.ν.prod G.ν) := by
        refine (h_bhat1_int.comp_fst G.ν).mono' ?_ ?_
        · exact (h_bhat1_int.aestronglyMeasurable.comp_fst.mono_measure Measure.restrict_le_self).piecewise
            (measurableSet_lt measurable_snd measurable_fst).nullMeasurableSet aestronglyMeasurable_const
        · filter_upwards with p; split_ifs <;> simp [abs_of_nonneg (quantile_nonneg _ _), quantile_nonneg]
      have h_ind2_int : Integrable (fun p : ℝ × ℝ =>
          if p.1 < p.2 then quantile μ2 (cdfReal G.ν p.2) else 0) (G.ν.prod G.ν) := by
        refine (h_bhat2_int.comp_snd G.ν).mono' ?_ ?_
        · exact (h_bhat2_int.aestronglyMeasurable.comp_snd.mono_measure Measure.restrict_le_self).piecewise
            (measurableSet_lt measurable_fst measurable_snd).nullMeasurableSet aestronglyMeasurable_const
        · filter_upwards with p; split_ifs <;> simp [abs_of_nonneg (quantile_nonneg _ _), quantile_nonneg]
      have h_max_bhat_int : Integrable (fun p : ℝ × ℝ =>
          max (quantile μ1 (cdfReal G.ν p.1)) (quantile μ2 (cdfReal G.ν p.2))) (G.ν.prod G.ν) :=
        (h_bhat1_int.comp_fst G.ν).sup (h_bhat2_int.comp_snd G.ν)
      have h_ptwise :
          (∫ p, (if p.2 < p.1 then quantile μ1 (cdfReal G.ν p.1) else 0) ∂(G.ν.prod G.ν)) +
          (∫ p, (if p.1 < p.2 then quantile μ2 (cdfReal G.ν p.2) else 0) ∂(G.ν.prod G.ν)) ≤
            ∫ p, max (quantile μ1 (cdfReal G.ν p.1)) (quantile μ2 (cdfReal G.ν p.2)) ∂(G.ν.prod G.ν) := by
        rw [← integral_add h_ind1_int h_ind2_int]
        refine integral_mono (h_ind1_int.add h_ind2_int) h_max_bhat_int (fun p => ?_)
        by_cases h1 : p.2 < p.1
        · simp [h1, not_lt.mpr h1.le]
        · by_cases h2 : p.1 < p.2
          · simp [h1, h2]
          · simp [h1, h2, le_max_of_le_left (quantile_nonneg _ _)]
      linarith
    | allPay =>
      have h_u1_lb : ∫ v, (v * cdfReal G.ν v - quantile μ2 (cdfReal G.ν v)) ∂G.ν ≤ ∫ v, G.interim1 s1 s2 v ∂G.ν := by
        refine integral_mono_ae (h_vf_int.sub h_bhat2_int) hu1_int ?_
        filter_upwards [hv_nn, ae_cdfReal_mem_Ioo G.ν, h_ir1] with v hv hF hir
        exact quantile_lb_allPay hv hF.1 hF.2 hir
      have h_u2_lb : ∫ v, (v * cdfReal G.ν v - quantile μ1 (cdfReal G.ν v)) ∂G.ν ≤ ∫ v, G.interim2 s1 s2 v ∂G.ν := by
        refine integral_mono_ae (h_vf_int.sub h_bhat1_int) hu2_int ?_
        filter_upwards [hv_nn, ae_cdfReal_mem_Ioo G.ν, h_ir2] with v hv hF hir
        exact quantile_lb_allPay hv hF.1 hF.2 hir
      have h_b1_eq : ∫ v, quantile μ1 (cdfReal G.ν v) ∂G.ν = ∫ b, b ∂μ1 := by
        have hq := integral_map (μ := G.ν) h_bhat1_meas.aemeasurable (f := fun b : ℝ => b) aestronglyMeasurable_id
        rw [h_map1] at hq; exact hq.symm
      have h_b2_eq : ∫ v, quantile μ2 (cdfReal G.ν v) ∂G.ν = ∫ b, b ∂μ2 := by
        have hq := integral_map (μ := G.ν) h_bhat2_meas.aemeasurable (f := fun b : ℝ => b) aestronglyMeasurable_id
        rw [h_map2] at hq; exact hq.symm
      have h_rev_eq :
          ∫ z, auctionRevenue .allPay (s1.bid z.1.1.1 z.1.1.2) (s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas =
            (∫ b, b ∂μ1) + (∫ b, b ∂μ2) := by
        dsimp only [auctionRevenue]
        have h_s : ∫ z, (s1.bid z.1.1.1 z.1.1.2 + s2.bid z.1.2.1 z.1.2.2) ∂G.jointMeas =
            ∫ p, (p.1 + p.2) ∂(μ1.prod μ2) := by
          rw [← h_map_bids]
          exact (integral_map (μ := G.jointMeas)
            ((s1.bid_meas.comp (measurable_fst.comp measurable_fst)).prodMk
             (s2.bid_meas.comp (measurable_snd.comp measurable_fst))).aemeasurable
            (measurable_fst.add measurable_snd).aestronglyMeasurable).symm
        rw [h_s, integral_add (h_b1_int_μ.comp_fst μ2) (h_b2_int_μ.comp_snd μ1),
            integral_prod _ (h_b1_int_μ.comp_fst μ2),
            integral_prod_symm _ (h_b2_int_μ.comp_snd μ1)]
        simp
      rw [integral_sub h_vf_int h_bhat2_int] at h_u1_lb
      rw [integral_sub h_vf_int h_bhat1_int] at h_u2_lb
      linarith
  have h_wel_le : ∫ z, G.finalWelfare s1 s2 z ∂G.jointMeas ≤ ∫ z, max z.1.1.1 z.1.2.1 ∂G.jointMeas :=
    integral_mono_ae hBNE.finalWelfare_int h_max_z_int h_wel_le_max
  have h_wel_eq : ∫ z, G.finalWelfare s1 s2 z ∂G.jointMeas = ∫ z, max z.1.1.1 z.1.2.1 ∂G.jointMeas :=
    le_antisymm h_wel_le (le_trans h_rev_lb h_wbb_bound)
  have h_gap_ae : ∀ᵐ z ∂G.jointMeas, G.finalWelfare s1 s2 z = max z.1.1.1 z.1.2.1 := by
    have h_diff_int : Integrable (fun z => max z.1.1.1 z.1.2.1 - G.finalWelfare s1 s2 z) G.jointMeas :=
      h_max_z_int.sub hBNE.finalWelfare_int
    have h_diff_nn : 0 ≤ᵐ[G.jointMeas] (fun z => max z.1.1.1 z.1.2.1 - G.finalWelfare s1 s2 z) :=
      h_wel_le_max.mono (fun _ h => sub_nonneg.mpr h)
    have h_diff_zero : ∫ z, (max z.1.1.1 z.1.2.1 - G.finalWelfare s1 s2 z) ∂G.jointMeas = 0 := by
      rw [integral_sub h_max_z_int hBNE.finalWelfare_int, h_wel_eq, sub_self]
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae h_diff_nn h_diff_int).mp h_diff_zero
    filter_upwards [h_ae_zero] with z hz
    linarith [sub_eq_zero.mp hz]
  exact ⟨h_gap_ae, h_wel_eq⟩

#print axioms babaioff_aftermarket_nonmonotone_efficient

end BabaioffAftermarket
