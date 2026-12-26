import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Hajiaghayi, Hajiaghayi, Peng, Shin, "Gains-from-Trade in Bilateral Trade with a Broker"
(arXiv 2410.17444v2), Section 5: is a constant-factor approximation of the first-best
gains from trade possible for regular and one-sided MHR distributions when the broker
runs an optimal posted-pricing mechanism?  Answer proved here: no.
-/

noncomputable section
open MeasureTheory Set
namespace Broker

/-- density of the trader's value: `1/x²` on `(1,b]`, the tangent value `1/b²` on `(b,2b]` -/
def f (b x : ℝ) : ℝ := if x ≤ b then (x ^ 2)⁻¹ else (b ^ 2)⁻¹

/-- distribution function on `[1, 2b]` -/
def F (b x : ℝ) : ℝ :=
  if x < 1 then 0 else if x ≤ b then 1 - x⁻¹ else
  if x ≤ 2 * b then 1 - b⁻¹ + (x - b) * (b ^ 2)⁻¹ else 1

/-- the law of the value -/
def μ (b : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 1 (2 * b))).withDensity (fun x => ENNReal.ofReal (f b x))

/-- broker's expected profit at buyer price `p`, seller price `q` -/
def profit (m : Measure ℝ) (p q : ℝ) : ℝ := (p - q) * m.real (Ici p) * m.real (Iic q)

/-- gains from trade of the posted prices; buyer value `v ~ m`, seller cost `c ~ m` -/
def GFT (m : Measure ℝ) (p q : ℝ) : ℝ :=
  ∫ v, ∫ c, (if p ≤ v ∧ c ≤ q then v - c else 0) ∂m ∂m

/-- first-best gains from trade -/
def FB (m : Measure ℝ) : ℝ := ∫ v, ∫ c, max (v - c) 0 ∂m ∂m

/-- `(p,q)` is a profit-maximizing pair of posted prices -/
def Optimal (m : Measure ℝ) (p q : ℝ) : Prop := ∀ p' q', profit m p' q' ≤ profit m p q

section
variable {b : ℝ} (hb : 2 < b)
include hb

lemma f_meas : Measurable (f b) := by
  unfold f
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma f_nonneg (x : ℝ) : 0 ≤ f b x := by
  unfold f; split <;> positivity

lemma integral_μ (g : ℝ → ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫ x in s, g x ∂(μ b) = ∫ x in s ∩ Ioc 1 (2 * b), f b x * g x := by
  unfold μ
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f_meas hb).ennreal_ofReal (by simp) g hs, Measure.restrict_restrict hs]
  simp [ENNReal.toReal_ofReal, f_nonneg hb]

lemma f_int_left (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ b) : ∫ t in Ioc 1 x, f b t = 1 - x⁻¹ := by
  rw [← intervalIntegral.integral_of_le h1]
  have : ∫ t in (1:ℝ)..x, f b t = ∫ t in (1:ℝ)..x, (t ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h1] at ht
    simp [f, le_trans ht.2 h2]
  rw [this]
  have hd : ∀ t ∈ uIcc 1 x, HasDerivAt (fun t : ℝ => -t⁻¹) ((t ^ 2)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le h1] at ht
    have ht0 : t ≠ 0 := by have := ht.1; positivity
    exact (hasDerivAt_inv ht0).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
    intro t ht
    rw [uIcc_of_le h1] at ht
    have : (0:ℝ) < t := by linarith [ht.1]
    exact pow_ne_zero 2 this.ne'

lemma f_integrableOn (a c : ℝ) (ha : 1 ≤ a) : IntegrableOn (f b) (Ioc a c) := by
  apply IntegrableOn.of_bound (C := 1) measure_Ioc_lt_top (f_meas hb).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (f_nonneg hb t)]
  unfold f
  split
  · have : 1 ≤ t := le_trans ha ht.1.le
    exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))

lemma f_int_F (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2 * b) : ∫ t in Ioc 1 x, f b t = F b x := by
  unfold F
  rw [if_neg (not_lt.2 h1)]
  by_cases hx : x ≤ b
  · rw [if_pos hx, f_int_left hb x h1 hx]
  · rw [if_neg hx, if_pos h2]
    have hbx : b ≤ x := le_of_lt (not_le.1 hx)
    have hb1 : (1:ℝ) ≤ b := by linarith
    rw [← Ioc_union_Ioc_eq_Ioc hb1 hbx, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (f_integrableOn hb _ _ le_rfl) (f_integrableOn hb _ _ hb1),
      f_int_left hb b hb1 le_rfl]
    have : ∫ t in Ioc b x, f b t = ∫ t in Ioc b x, (b ^ 2)⁻¹ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      simp [f, not_le.2 ht.1]
    rw [this]
    simp [hbx]

lemma real_Iic (q : ℝ) : (μ b).real (Iic q) = F b q := by
  have h := integral_μ hb (fun _ => 1) (Iic q) measurableSet_Iic
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  by_cases hq : q < 1
  · have : Iic q ∩ Ioc 1 (2 * b) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨a, c, _⟩; linarith
    simp [this, F, hq]
  · have hq1 := not_lt.1 hq
    by_cases hq2 : q ≤ 2 * b
    · have : Iic q ∩ Ioc 1 (2 * b) = Ioc 1 q := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        constructor
        · rintro ⟨a, c, _⟩; exact ⟨c, a⟩
        · rintro ⟨a, c⟩; exact ⟨c, a, le_trans c hq2⟩
      rw [this, f_int_F hb q hq1 hq2]
    · have : Iic q ∩ Ioc 1 (2 * b) = Ioc 1 (2 * b) := by
        apply inter_eq_right.2
        intro t ht; exact le_trans ht.2 (le_of_not_ge hq2)
      rw [this, f_int_F hb _ (by linarith) le_rfl]
      have a1 : ¬ (2 * b < 1) := by linarith
      have a2 : ¬ (2 * b ≤ b) := by linarith
      have a3 : ¬ (q ≤ b) := by intro h; exact hq2 (by linarith)
      simp only [F, if_neg a1, if_neg a2, if_neg hq, if_neg a3, if_neg hq2, le_refl, if_true]
      field_simp
      ring

lemma F_top : F b (2 * b) = 1 := by
  have a1 : ¬ (2 * b < 1) := by linarith
  have a2 : ¬ (2 * b ≤ b) := by linarith
  simp only [F, if_neg a1, if_neg a2, le_refl, if_true]
  field_simp; ring

lemma prob : IsProbabilityMeasure (μ b) := by
  have h1 : μ b (Iic (2 * b))ᶜ = 0 := by
    unfold μ
    apply withDensity_absolutelyContinuous
    rw [Measure.restrict_apply measurableSet_Iic.compl]
    have : (Iic (2 * b))ᶜ ∩ Ioc 1 (2 * b) = ∅ := by
      ext t; simp only [mem_inter_iff, mem_compl_iff, mem_Iic, mem_Ioc, mem_empty_iff_false,
        iff_false]
      rintro ⟨a, _, c⟩; exact a c
    rw [this, measure_empty]
  have h2 : (μ b).real (Iic (2 * b)) = 1 := by rw [real_Iic hb, F_top hb]
  refine ⟨?_⟩
  rw [← measure_add_measure_compl (μ := μ b) (measurableSet_Iic (a := 2 * b)), h1, add_zero]
  exact (ENNReal.toReal_eq_one_iff _).1 h2

lemma ae_supp : ∀ᵐ x ∂(μ b), 1 < x ∧ x ≤ 2 * b :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)

lemma no_atoms : NullSingletonClass (μ b) := by unfold μ; infer_instance

lemma real_Ici (p : ℝ) : (μ b).real (Ici p) = 1 - F b p := by
  have := prob hb
  have := no_atoms hb
  have h : (μ b).real (Iio p) = F b p := by
    rw [measureReal_congr Iio_ae_eq_Iic, real_Iic hb]
  rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, h]

lemma F_cont : ContinuousOn (F b) (Icc 1 (2 * b)) := by
  have : EqOn (F b) (fun x => if x ≤ b then 1 - x⁻¹ else 1 - b⁻¹ + (x - b) * (b ^ 2)⁻¹)
      (Icc 1 (2 * b)) := by
    intro x hx
    simp [F, not_lt.2 hx.1, hx.2]
  refine ContinuousOn.congr ?_ this
  apply ContinuousOn.if
  · intro x hx
    have : x = b := by
      have h := hx.2
      rw [show {a : ℝ | a ≤ b} = Iic b from rfl, frontier_Iic] at h
      exact h
    subst this; simp
  · apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    have := hx.1.1; simp only [id]; positivity
  · fun_prop

lemma profit_eq (p q : ℝ) : profit (μ b) p q = (p - q) * (1 - F b p) * F b q := by
  rw [profit, real_Ici hb, real_Iic hb]

lemma F_mem (x : ℝ) : 0 ≤ F b x ∧ F b x ≤ 1 := by
  have := prob hb
  rw [← real_Iic hb]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- a profit-maximizing pair exists, so the statement below is not empty -/
lemma exists_optimal : ∃ p q, Optimal (μ b) p q := by
  have hne : (Icc 1 (2 * b) ×ˢ Icc 1 (2 * b)).Nonempty :=
    ⟨(1, 1), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩
  have hc : ContinuousOn (fun z : ℝ × ℝ => (z.1 - z.2) * (1 - F b z.1) * F b z.2)
      (Icc 1 (2 * b) ×ˢ Icc 1 (2 * b)) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.mul (continuous_fst.sub continuous_snd).continuousOn
      exact continuousOn_const.sub ((F_cont hb).comp continuousOn_fst (fun z hz => hz.1))
    · exact (F_cont hb).comp continuousOn_snd (fun z hz => hz.2)
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hc
  refine ⟨z.1, z.2, fun p q => ?_⟩
  rw [profit_eq hb, profit_eq hb]
  have h0 : 0 ≤ (z.1 - z.2) * (1 - F b z.1) * F b z.2 := by
    have := hmax (show ((1:ℝ), (1:ℝ)) ∈ Icc 1 (2 * b) ×ˢ Icc 1 (2 * b) from
      ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
    simpa using this
  have hP := F_mem hb p
  have hQ := F_mem hb q
  by_cases hpq : p ≤ q
  · have : (p - q) * (1 - F b p) * F b q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hQ.1
    linarith
  have hqp := not_le.1 hpq
  by_cases hq : q < 1
  · have : F b q = 0 := by simp [F, hq]
    rw [this, mul_zero]; exact h0
  by_cases hp : 2 * b < p
  · have : F b p = 1 := by
      have a1 : ¬ (p < 1) := by linarith
      have a2 : ¬ (p ≤ b) := by linarith
      simp [F, a1, a2, not_le.2 hp]
    rw [this, sub_self, mul_zero, zero_mul]; exact h0
  exact hmax (show (p, q) ∈ Icc 1 (2 * b) ×ˢ Icc 1 (2 * b) from
    ⟨⟨by linarith [not_lt.1 hq], not_lt.1 hp⟩, ⟨not_lt.1 hq, by linarith [not_lt.1 hp]⟩⟩)

/-- every profit-maximizing broker asks the buyer at least `b` -/
lemma optimal_price {p q : ℝ} (h : Optimal (μ b) p q) : b ≤ p := by
  have hb0 : (0:ℝ) < b := by linarith
  have hpos : 0 < profit (μ b) p q := by
    refine lt_of_lt_of_le ?_ (h b (3 / 2))
    have e1 : F b b = 1 - b⁻¹ := by simp [F, not_lt.2 (show (1:ℝ) ≤ b by linarith)]
    have e2 : F b (3 / 2) = 1 / 3 := by
      have a1 : ¬ ((3:ℝ) / 2 < 1) := by norm_num
      have a2 : (3:ℝ) / 2 ≤ b := by linarith
      simp only [F, if_neg a1, if_pos a2]; norm_num
    rw [profit_eq hb, e1, e2]
    have : 0 < b - 3 / 2 := by linarith
    have : 0 < b⁻¹ := by positivity
    have e3 : (b - 3 / 2) * (1 - (1 - b⁻¹)) * (1 / 3) = (b - 3 / 2) * b⁻¹ * (1 / 3) := by ring
    rw [e3]; positivity
  have h' := h b q
  rw [profit_eq hb] at hpos
  rw [profit_eq hb, profit_eq hb] at h'
  have hP := F_mem hb p
  have hQ := F_mem hb q
  have hQpos : 0 < F b q := by
    rcases hQ.1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  have hq1 : 1 ≤ q := by
    by_contra hc
    simp [F, not_le.1 hc] at hQpos
  have hpq : q < p := by
    by_contra hc
    have : (p - q) * (1 - F b p) * F b q ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 hc]) (by linarith [hP.2])) hQ.1
    linarith
  by_contra hc
  have hpb : p < b := not_le.1 hc
  have hp0 : (0:ℝ) < p := by linarith
  have e1 : F b p = 1 - p⁻¹ := by
    simp [F, not_lt.2 (show (1:ℝ) ≤ p by linarith), hpb.le]
  have e2 : F b b = 1 - b⁻¹ := by simp [F, not_lt.2 (show (1:ℝ) ≤ b by linarith)]
  rw [e1, e2] at h'
  have lt : (p - q) * (1 - (1 - p⁻¹)) < (b - q) * (1 - (1 - b⁻¹)) := by
    have l : (p - q) * (1 - (1 - p⁻¹)) = 1 - q * p⁻¹ := by field_simp; ring
    have r : (b - q) * (1 - (1 - b⁻¹)) = 1 - q * b⁻¹ := by field_simp; ring
    have : q * b⁻¹ < q * p⁻¹ :=
      mul_lt_mul_of_pos_left (inv_strictAnti₀ hp0 hpb) (by linarith)
    rw [l, r]; linarith
  have := mul_lt_mul_of_pos_right lt hQpos
  linarith

lemma int_of_bound (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (h : ∀ x, 1 < x → x ≤ 2 * b → |g x| ≤ C) : Integrable g (μ b) := by
  have := prob hb
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_supp hb] with x hx
  exact h x hx.1 hx.2

/-- the gains from trade of any profit-maximizing prices are at most `3/2` -/
lemma GFT_le {p q : ℝ} (h : Optimal (μ b) p q) : GFT (μ b) p q ≤ 3 / 2 := by
  have := prob hb
  have hbp := optimal_price hb h
  let G : ℝ → ℝ := fun v => if b < v then v else 0
  have hG : Measurable G := Measurable.ite measurableSet_Ioi measurable_id measurable_const
  have hGi : Integrable G (μ b) := by
    refine int_of_bound hb G hG (2 * b) (fun x h1 h2 => ?_)
    simp only [G]; split
    · rw [abs_of_pos (by linarith)]; exact h2
    · simp; linarith
  have hG0 : ∀ᵐ v ∂(μ b), 0 ≤ G v := by
    filter_upwards [ae_supp hb] with v hv
    simp only [G]; split <;> linarith [hv.1]
  have hne : ∀ᵐ v ∂(μ b), v ≠ b := by
    have := no_atoms hb
    exact Measure.ae_ne (μ b) b
  have le : GFT (μ b) p q ≤ ∫ v, G v ∂(μ b) := by
    unfold GFT
    refine integral_mono_of_nonneg ?_ hGi ?_
    · filter_upwards with v
      apply integral_nonneg_of_ae
      filter_upwards with c
      show (0:ℝ) ≤ if p ≤ v ∧ c ≤ q then v - c else 0
      split
      · rename_i hh
        have hqp : q ≤ p := by
          by_contra hc
          have hP := F_mem hb p
          have hQ := F_mem hb q
          have hpos : 0 < profit (μ b) p q := by
            refine lt_of_lt_of_le ?_ (h b (3 / 2))
            have e1 : F b b = 1 - b⁻¹ := by
              simp [F, not_lt.2 (show (1:ℝ) ≤ b by linarith)]
            have e2 : F b (3 / 2) = 1 / 3 := by
              have a1 : ¬ ((3:ℝ) / 2 < 1) := by norm_num
              have a2 : (3:ℝ) / 2 ≤ b := by linarith
              simp only [F, if_neg a1, if_pos a2]; norm_num
            rw [profit_eq hb, e1, e2]
            have : 0 < b - 3 / 2 := by linarith
            have : 0 < b⁻¹ := by
              have : (0:ℝ) < b := by linarith
              positivity
            have e3 : (b - 3 / 2) * (1 - (1 - b⁻¹)) * (1 / 3)
                = (b - 3 / 2) * b⁻¹ * (1 / 3) := by ring
            rw [e3]; positivity
          rw [profit_eq hb] at hpos
          have : (p - q) * (1 - F b p) * F b q ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hc]) (by linarith [hP.2])) hQ.1
          linarith
        linarith [hh.1, hh.2]
      · exact le_rfl
    · filter_upwards [hG0, hne, ae_supp hb] with v hv hvb hvs
      have : ∫ c, (if p ≤ v ∧ c ≤ q then v - c else 0) ∂(μ b) ≤ ∫ _, G v ∂(μ b) := by
        refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
        · filter_upwards [ae_supp hb] with c hc
          show (0:ℝ) ≤ if p ≤ v ∧ c ≤ q then v - c else 0
          split
          · rename_i hh
            -- trade needs `c ≤ q ≤ p ≤ v`
            have hqp : q ≤ p := by
              by_contra hcon
              have hP := F_mem hb p
              have hQ := F_mem hb q
              have h1 : (p - q) * (1 - F b p) * F b q ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg
                  (mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hcon])
                    (by linarith [hP.2])) hQ.1
              have h2 := h b (3 / 2)
              have e1 : F b b = 1 - b⁻¹ := by
                simp [F, not_lt.2 (show (1:ℝ) ≤ b by linarith)]
              have e2 : F b (3 / 2) = 1 / 3 := by
                have a1 : ¬ ((3:ℝ) / 2 < 1) := by norm_num
                have a2 : (3:ℝ) / 2 ≤ b := by linarith
                simp only [F, if_neg a1, if_pos a2]; norm_num
              rw [profit_eq hb, profit_eq hb, e1, e2] at h2
              have : 0 < b - 3 / 2 := by linarith
              have : 0 < b⁻¹ := by
                have : (0:ℝ) < b := by linarith
                positivity
              have e3 : (b - 3 / 2) * (1 - (1 - b⁻¹)) * (1 / 3)
                  = (b - 3 / 2) * b⁻¹ * (1 / 3) := by ring
              have : 0 < (b - 3 / 2) * b⁻¹ * (1 / 3) := by positivity
              linarith
            linarith [hh.1, hh.2]
          · exact le_rfl
        · filter_upwards [ae_supp hb] with c hc
          show (if p ≤ v ∧ c ≤ q then v - c else 0) ≤ G v
          split
          · rename_i hh
            have : b < v := lt_of_le_of_ne (le_trans hbp hh.1) (Ne.symm hvb)
            simp only [G, if_pos this]; linarith [hc.1]
          · exact hv
      simpa using this
  have val : ∫ v, G v ∂(μ b) = 3 / 2 := by
    have h1 := integral_μ hb G univ MeasurableSet.univ
    rw [setIntegral_univ, univ_inter] at h1
    rw [h1]
    have : (fun x => f b x * G x) = (Ioi b).indicator (fun x => (b ^ 2)⁻¹ * x) := by
      funext x
      by_cases hx : b < x
      · simp [f, G, hx, not_le.2 hx]
      · simp [G, hx]
    rw [this, setIntegral_indicator measurableSet_Ioi]
    have : Ioc 1 (2 * b) ∩ Ioi b = Ioc b (2 * b) := by
      rw [Ioc_inter_Ioi, max_eq_right (by linarith)]
    rw [this, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, integral_id]
    have : b ≠ 0 := by linarith
    field_simp; ring
  linarith

/-- the first-best gains from trade are at least `(log (b/2) - 1) / 3` -/
lemma FB_ge : (Real.log (b / 2) - 1) / 3 ≤ FB (μ b) := by
  have := prob hb
  let H : ℝ → ℝ := fun v => max (v - 2) 0
  have hH : Measurable H := by fun_prop
  have hHi : Integrable H (μ b) := by
    refine int_of_bound hb H hH (2 * b) (fun x h1 h2 => ?_)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith)
  have low : ∫ v, H v / 3 ∂(μ b) ≤ FB (μ b) := by
    have half : (μ b).real (Iic (3 / 2)) = 1 / 3 := by
      have a1 : ¬ ((3:ℝ) / 2 < 1) := by norm_num
      have a2 : (3:ℝ) / 2 ≤ b := by linarith
      rw [real_Iic hb]; simp only [F, if_neg a1, if_pos a2]; norm_num
    have inner : ∀ v, 1 < v → v ≤ 2 * b → Integrable (fun c => max (v - c) 0) (μ b) := by
      intro v h1 h2
      refine int_of_bound hb _ (by fun_prop) (2 * b) (fun c c1 c2 => ?_)
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith) (by linarith)
    have outer : Integrable (fun v => ∫ c, max (v - c) 0 ∂(μ b)) (μ b) := by
      have hm : Measurable (fun v => ∫ c, max (v - c) 0 ∂(μ b)) := by
        have : Measurable (fun z : ℝ × ℝ => max (z.1 - z.2) 0) := by fun_prop
        exact (this.stronglyMeasurable.integral_prod_right' (ν := μ b)).measurable
      refine int_of_bound hb _ hm (2 * b) (fun v h1 h2 => ?_)
      rw [abs_of_nonneg (integral_nonneg fun c => le_max_right _ _)]
      have : ∫ c, max (v - c) 0 ∂(μ b) ≤ ∫ _, 2 * b ∂(μ b) := by
        refine integral_mono_ae (inner v h1 h2) (integrable_const _) ?_
        filter_upwards [ae_supp hb] with c hc
        exact max_le (by linarith [hc.1]) (by linarith)
      simpa using this
    unfold FB
    refine integral_mono_ae (hHi.div_const 3) outer ?_
    filter_upwards [ae_supp hb] with v hv
    have : ∫ c, (Iic (3 / 2)).indicator (fun _ => H v) c ∂(μ b) ≤ ∫ c, max (v - c) 0 ∂(μ b) := by
      refine integral_mono_ae ((integrable_const _).indicator measurableSet_Iic)
        (inner v hv.1 hv.2) ?_
      filter_upwards with c
      by_cases hc : c ∈ Iic (3 / 2 : ℝ)
      · rw [indicator_of_mem hc]
        simp only [mem_Iic] at hc
        exact max_le_max (by linarith) le_rfl
      · rw [indicator_of_notMem hc]; exact le_max_right _ _
    rw [integral_indicator_const _ measurableSet_Iic, half, smul_eq_mul] at this
    linarith
  have val : Real.log (b / 2) - 1 ≤ ∫ v, H v ∂(μ b) := by
    have h1 := integral_μ hb H univ MeasurableSet.univ
    rw [setIntegral_univ, univ_inter] at h1
    rw [h1]
    have hint : IntegrableOn (fun x => f b x * H x) (Ioc 1 (2 * b)) := by
      apply IntegrableOn.of_bound (C := 2 * b) measure_Ioc_lt_top
        ((f_meas hb).mul hH).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h0 : 0 ≤ H t := le_max_right _ _
      show ‖f b t * H t‖ ≤ 2 * b
      rw [Real.norm_of_nonneg (mul_nonneg (f_nonneg hb t) h0)]
      have hf : f b t ≤ 1 := by
        unfold f; split
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ ht.1.le)
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      calc f b t * H t ≤ 1 * H t := mul_le_mul_of_nonneg_right hf h0
        _ ≤ 2 * b := by rw [one_mul]; exact max_le (by linarith [ht.2]) (by linarith)
    have sub : ∫ x in Ioc 2 b, f b x * H x ≤ ∫ x in Ioc 1 (2 * b), f b x * H x := by
      refine setIntegral_mono_set hint ?_ ?_
      · filter_upwards with t
        exact mul_nonneg (f_nonneg hb t) (le_max_right _ _)
      · exact Filter.Eventually.of_forall fun x hx =>
          Ioc_subset_Ioc (show (1:ℝ) ≤ 2 by norm_num) (show b ≤ 2 * b by linarith) hx
    have e : ∫ x in Ioc 2 b, f b x * H x = Real.log (b / 2) - 1 + 2 / b := by
      have : ∫ x in Ioc 2 b, f b x * H x = ∫ x in (2:ℝ)..b, (x⁻¹ - 2 * (x ^ 2)⁻¹) := by
        rw [intervalIntegral.integral_of_le hb.le]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        have h2 : (0:ℝ) ≤ x - 2 := by linarith [hx.1]
        have : x ≠ 0 := by linarith [hx.1]
        simp only [f, H, if_pos hx.2, max_eq_left h2]
        field_simp
      rw [this]
      have hd : ∀ t ∈ uIcc 2 b, HasDerivAt (fun t : ℝ => Real.log t + 2 * t⁻¹)
          (t⁻¹ - 2 * (t ^ 2)⁻¹) t := by
        intro t ht
        rw [uIcc_of_le hb.le] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        exact ((Real.hasDerivAt_log ht0).add ((hasDerivAt_inv ht0).const_mul 2)).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
      · have : b ≠ 0 := by linarith
        rw [Real.log_div this (by norm_num)]
        ring
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hb.le]
        apply ContinuousOn.sub
        · exact continuousOn_id.inv₀ (fun t ht => by simp only [id]; linarith [ht.1])
        · apply ContinuousOn.const_smul (c := (2:ℝ))
          apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
          intro t ht
          have : (0:ℝ) < t := by linarith [ht.1]
          exact pow_ne_zero 2 this.ne'
    have : 0 ≤ 2 / b := by
      have : (0:ℝ) < b := by linarith
      positivity
    linarith
  rw [integral_div] at low
  have : (0:ℝ) ≤ ∫ v, H v ∂(μ b) := integral_nonneg fun v => le_max_right _ _
  linarith

/-- regular buyer: virtual value nondecreasing -/
lemma regular_buyer : MonotoneOn (fun x => x - (1 - F b x) / f b x) (Icc 1 (2 * b)) := by
  have hb0 : b ≠ 0 := by linarith
  have key : ∀ x ∈ Icc 1 (2 * b), x - (1 - F b x) / f b x = if x ≤ b then 0 else 2 * x - 2 * b := by
    intro x hx
    have x0 : x ≠ 0 := by linarith [hx.1]
    by_cases h : x ≤ b
    · simp only [F, f, if_neg (not_lt.2 hx.1), if_pos h]; field_simp; ring
    · simp only [F, f, if_neg (not_lt.2 hx.1), if_neg h, if_pos hx.2]; field_simp; ring
  intro x hx y hy hxy
  show x - (1 - F b x) / f b x ≤ y - (1 - F b y) / f b y
  rw [key x hx, key y hy]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith
  · exact absurd (le_trans hxy h2) h1
  · linarith

lemma F_mono : MonotoneOn (F b) (Icc 1 (2 * b)) := by
  intro x _ y _ hxy
  have := prob hb
  rw [← real_Iic hb, ← real_Iic hb]
  exact measureReal_mono (Iic_subset_Iic.2 hxy)

lemma f_pos (x : ℝ) (hx : 0 < x) : 0 < f b x := by
  have : (0:ℝ) < b := by linarith
  unfold f; split <;> positivity

lemma f_anti : AntitoneOn (f b) (Icc 1 (2 * b)) := by
  intro x hx y _ hxy
  have x0 : (0:ℝ) < x := by linarith [hx.1]
  have b0 : (0:ℝ) < b := by linarith
  unfold f
  split_ifs with h1 h2 h2
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ x0.le hxy 2)
  · exact absurd (le_trans hxy h1) h2
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ x0.le h2 2)
  · exact le_rfl

/-- regular seller: virtual cost nondecreasing -/
lemma regular_seller : MonotoneOn (fun x => x + F b x / f b x) (Icc 1 (2 * b)) := by
  intro x hx y hy hxy
  have x0 : (0:ℝ) < x := by linarith [hx.1]
  have y0 : (0:ℝ) < y := by linarith [hy.1]
  have : F b x / f b x ≤ F b y / f b y :=
    div_le_div₀ (F_mem hb y).1 (F_mono hb hx hy hxy) (f_pos hb y y0) (f_anti hb hx hy hxy)
  show x + F b x / f b x ≤ y + F b y / f b y
  linarith

lemma F_pos (x : ℝ) (hx : x ∈ Ioc 1 (2 * b)) : 0 < F b x := by
  have x0 : (0:ℝ) < x := by linarith [hx.1]
  unfold F
  rw [if_neg (not_lt.2 hx.1.le)]
  split_ifs with h
  · have : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx.1
    linarith
  · have : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have : 0 ≤ (x - b) * (b ^ 2)⁻¹ :=
      mul_nonneg (by linarith [not_le.1 h]) (by positivity)
    linarith
  · exact one_pos

/-- monotone hazard rate on the seller's side: `g/G` nonincreasing -/
lemma mhr_seller : AntitoneOn (fun x => f b x / F b x) (Ioc 1 (2 * b)) := by
  intro x hx y hy hxy
  have y0 : (0:ℝ) < y := by linarith [hy.1]
  exact div_le_div₀ (f_nonneg hb x) (f_anti hb (Ioc_subset_Icc_self hx)
    (Ioc_subset_Icc_self hy) hxy) (F_pos hb x hx)
    (F_mono hb (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hy) hxy)

/-! The mirrored law: value `2b+1-x`. It has the same support `[1,2b]`. -/

def ν (b : ℝ) : Measure ℝ := (μ b).map (fun x => 2 * b + 1 - x)

omit hb in
lemma refl_emb : MeasurableEmbedding (fun x : ℝ => 2 * b + 1 - x) :=
  (MeasurableEquiv.subLeft (2 * b + 1)).measurableEmbedding

omit hb in
lemma real_ν (s : Set ℝ) : (ν b).real s = (μ b).real ((fun x => 2 * b + 1 - x) ⁻¹' s) := by
  unfold ν
  rw [measureReal_def, measureReal_def, refl_emb.map_apply]

omit hb in
lemma profit_ν (p q : ℝ) : profit (ν b) p q = profit (μ b) (2 * b + 1 - q) (2 * b + 1 - p) := by
  unfold profit
  rw [real_ν, real_ν]
  have e1 : (fun x => 2 * b + 1 - x) ⁻¹' Ici p = Iic (2 * b + 1 - p) := by
    ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro <;> linarith
  have e2 : (fun x => 2 * b + 1 - x) ⁻¹' Iic q = Ici (2 * b + 1 - q) := by
    ext x; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro <;> linarith
  rw [e1, e2]; ring

lemma swap_int (h : ℝ → ℝ → ℝ) (hm : Measurable (Function.uncurry h)) (C : ℝ)
    (hC : ∀ v c, 1 < v → v ≤ 2 * b → 1 < c → c ≤ 2 * b → |h v c| ≤ C) :
    ∫ v, ∫ c, h v c ∂(μ b) ∂(μ b) = ∫ c, ∫ v, h v c ∂(μ b) ∂(μ b) := by
  have := prob hb
  apply integral_integral_swap
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  have := (ae_supp hb)
  have h2 : ∀ᵐ z ∂(μ b).prod (μ b), (1 < z.1 ∧ z.1 ≤ 2 * b) ∧ (1 < z.2 ∧ z.2 ≤ 2 * b) :=
    (Measure.quasiMeasurePreserving_fst.ae this).and (Measure.quasiMeasurePreserving_snd.ae this)
  filter_upwards [h2] with z hz
  exact hC z.1 z.2 hz.1.1 hz.1.2 hz.2.1 hz.2.2

lemma GFT_ν (p q : ℝ) : GFT (ν b) p q = GFT (μ b) (2 * b + 1 - q) (2 * b + 1 - p) := by
  unfold GFT ν
  simp only [refl_emb.integral_map]
  have hm : Measurable (Function.uncurry fun v c : ℝ =>
      if p ≤ 2 * b + 1 - v ∧ 2 * b + 1 - c ≤ q then (2 * b + 1 - v) - (2 * b + 1 - c) else 0) := by
    have h1 : Measurable (fun z : ℝ × ℝ => 2 * b + 1 - z.1) := measurable_const.sub measurable_fst
    have h2 : Measurable (fun z : ℝ × ℝ => 2 * b + 1 - z.2) := measurable_const.sub measurable_snd
    exact Measurable.ite ((measurableSet_le measurable_const h1).inter
      (measurableSet_le h2 measurable_const)) (h1.sub h2) measurable_const
  rw [swap_int hb _ hm (4 * b) (fun v c h1 h2 h3 h4 => by
    split
    · rw [abs_le]; constructor <;> linarith
    · simp; linarith)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have : (p ≤ 2 * b + 1 - y ∧ 2 * b + 1 - x ≤ q) ↔ (2 * b + 1 - q ≤ x ∧ y ≤ 2 * b + 1 - p) := by
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  simp only [this]
  split <;> ring

lemma FB_ν : FB (ν b) = FB (μ b) := by
  unfold FB ν
  simp only [refl_emb.integral_map]
  have hm : Measurable (Function.uncurry fun v c : ℝ =>
      max ((2 * b + 1 - v) - (2 * b + 1 - c)) 0) := by
    unfold Function.uncurry; fun_prop
  rw [swap_int hb _ hm (4 * b) (fun v c h1 h2 h3 h4 => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show max _ _ = max _ _
  congr 1; ring

/-- distribution function and density of the mirrored law -/
def G (b x : ℝ) : ℝ := 1 - F b (2 * b + 1 - x)
def g (b x : ℝ) : ℝ := f b (2 * b + 1 - x)

lemma cdf_ν (x : ℝ) : (ν b).real (Iic x) = G b x := by
  have e : (fun x => 2 * b + 1 - x) ⁻¹' Iic x = Ici (2 * b + 1 - x) := by
    ext y; simp only [mem_preimage, mem_Ici, mem_Iic]; constructor <;> intro <;> linarith
  rw [real_ν, e, real_Ici hb, G]

omit hb in
lemma ν_density : ν b
    = (volume.restrict (Icc 1 (2 * b))).withDensity (fun x => ENNReal.ofReal (g b x)) := by
  ext s hs
  unfold ν μ g
  rw [refl_emb.map_apply, withDensity_apply _ (refl_emb.measurable hs), withDensity_apply _ hs,
    Measure.restrict_restrict (refl_emb.measurable hs), Measure.restrict_restrict hs]
  have mp : MeasurePreserving (fun x : ℝ => 2 * b + 1 - x) volume volume :=
    by
    have neg : MeasurePreserving (fun x : ℝ => (-1) * x) volume volume :=
      ⟨by fun_prop, by rw [Real.map_volume_mul_left (by norm_num)]; simp⟩
    have := (measurePreserving_add_left volume (2 * b + 1)).comp neg
    have e : (fun x : ℝ => 2 * b + 1 - x) = (fun y => 2 * b + 1 + y) ∘ (fun x => (-1) * x) := by
      funext x; simp [sub_eq_add_neg]
    rw [e]; exact this
  have key := mp.setLIntegral_comp_preimage_emb refl_emb
    (fun x => ENNReal.ofReal (f b (2 * b + 1 - x))) (s ∩ Ico 1 (2 * b))
  have e : (fun x : ℝ => 2 * b + 1 - x) ⁻¹' (s ∩ Ico 1 (2 * b))
      = (fun x : ℝ => 2 * b + 1 - x) ⁻¹' s ∩ Ioc 1 (2 * b) := by
    rw [preimage_inter]; congr 1
    ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have e2 : ∀ x, 2 * b + 1 - (2 * b + 1 - x) = x := fun x => by ring
  simp only [e, e2] at key
  rw [key]
  exact setLIntegral_congr (Filter.EventuallyEqSet.inter Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc)

omit hb in
lemma mem_refl {x : ℝ} (hx : x ∈ Icc 1 (2 * b)) : 2 * b + 1 - x ∈ Icc 1 (2 * b) :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma regular_buyer_ν : MonotoneOn (fun x => x - (1 - G b x) / g b x) (Icc 1 (2 * b)) := by
  intro x hx y hy hxy
  have := regular_seller hb (mem_refl hy) (mem_refl hx) (by linarith)
  simp only [G, g, sub_sub_cancel] at this ⊢
  linarith

lemma regular_seller_ν : MonotoneOn (fun x => x + G b x / g b x) (Icc 1 (2 * b)) := by
  intro x hx y hy hxy
  have := regular_buyer hb (mem_refl hy) (mem_refl hx) (by linarith)
  simp only [G, g] at this ⊢
  linarith

/-- monotone hazard rate on the buyer's side: `g/(1-G)` nondecreasing -/
lemma mhr_buyer_ν : MonotoneOn (fun x => g b x / (1 - G b x)) (Ico 1 (2 * b)) := by
  intro x hx y hy hxy
  have m1 : 2 * b + 1 - y ∈ Ioc 1 (2 * b) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have m2 : 2 * b + 1 - x ∈ Ioc 1 (2 * b) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h := mhr_seller hb m1 m2 (by linarith)
  simp only [G, g, sub_sub_cancel] at h ⊢
  exact h

end

/-- Both traders have the law `m`; every profit-maximizing posted-price pair loses all but a
fraction `ε` of the first-best gains from trade, and such a pair exists. -/
def Bad (m : Measure ℝ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure m ∧ 0 < FB m ∧ (∃ p q, Optimal m p q) ∧
    ∀ p q, Optimal m p q → GFT m p q < ε * FB m

/-- **The answer is no.** For every `ε > 0` there are two laws on `[1, 2b]`, given to both
traders (so buyer and seller are identically distributed):
* `μ b`, with density `f b` and cdf `F b`: regular as buyer and as seller, and the seller's
  side condition of monotone hazard rate (`f/F` nonincreasing) holds;
* `ν b`, with density `g b` and cdf `G b`: regular as buyer and as seller, and the buyer's
  side condition (`g/(1-G)` nondecreasing) holds;
and in both cases every optimal posted-pricing broker gives `GFT < ε · FB`.
So there is no constant-factor approximation for regular, nor for one-sided MHR, traders. -/
theorem no_constant_factor (ε : ℝ) (hε : 0 < ε) : ∃ b : ℝ, 2 < b ∧
    (Bad (μ b) ε ∧ Bad (ν b) ε) ∧
    (μ b = (volume.restrict (Ioc 1 (2 * b))).withDensity (fun x => ENNReal.ofReal (f b x)) ∧
      (∀ x, (μ b).real (Iic x) = F b x) ∧
      (∀ x ∈ Icc 1 (2 * b), 0 < f b x) ∧
      MonotoneOn (fun x => x - (1 - F b x) / f b x) (Icc 1 (2 * b)) ∧
      MonotoneOn (fun x => x + F b x / f b x) (Icc 1 (2 * b)) ∧
      AntitoneOn (fun x => f b x / F b x) (Ioc 1 (2 * b))) ∧
    (ν b = (volume.restrict (Icc 1 (2 * b))).withDensity (fun x => ENNReal.ofReal (g b x)) ∧
      (∀ x, (ν b).real (Iic x) = G b x) ∧
      (∀ x ∈ Icc 1 (2 * b), 0 < g b x) ∧
      MonotoneOn (fun x => x - (1 - G b x) / g b x) (Icc 1 (2 * b)) ∧
      MonotoneOn (fun x => x + G b x / g b x) (Icc 1 (2 * b)) ∧
      MonotoneOn (fun x => g b x / (1 - G b x)) (Ico 1 (2 * b))) := by
  set b := 2 * Real.exp (9 / (2 * ε) + 2) with hbdef
  have h9 : 0 < 9 / (2 * ε) := by positivity
  have hb : 2 < b := by
    have : 1 < Real.exp (9 / (2 * ε) + 2) := Real.one_lt_exp_iff.2 (by linarith)
    linarith
  have hlog : Real.log (b / 2) = 9 / (2 * ε) + 2 := by
    rw [hbdef, mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
  have hFB : 3 / (2 * ε) < FB (μ b) := by
    have h := FB_ge hb
    rw [hlog] at h
    have e : (9 / (2 * ε) + 2 - 1) / 3 = 3 / (2 * ε) + 1 / 3 := by ring
    linarith
  have hFB0 : 0 < FB (μ b) := lt_trans (by positivity) hFB
  have key : 3 / 2 < ε * FB (μ b) := by
    have := mul_lt_mul_of_pos_left hFB hε
    have e : ε * (3 / (2 * ε)) = 3 / 2 := by field_simp
    linarith
  obtain ⟨p0, q0, h0⟩ := exists_optimal hb
  have bad1 : Bad (μ b) ε :=
    ⟨prob hb, hFB0, ⟨p0, q0, h0⟩, fun p q h => lt_of_le_of_lt (GFT_le hb h) key⟩
  have bad2 : Bad (ν b) ε := by
    have := prob hb
    refine ⟨⟨by unfold ν; rw [refl_emb.map_apply, preimage_univ, measure_univ]⟩,
      by rw [FB_ν hb]; exact hFB0, ?_, ?_⟩
    · refine ⟨2 * b + 1 - q0, 2 * b + 1 - p0, fun p q => ?_⟩
      rw [profit_ν, profit_ν, sub_sub_cancel, sub_sub_cancel]
      exact h0 _ _
    · intro p q h
      rw [FB_ν hb, GFT_ν hb]
      refine lt_of_le_of_lt (GFT_le hb (fun p' q' => ?_)) key
      have := h (2 * b + 1 - q') (2 * b + 1 - p')
      rwa [profit_ν, profit_ν, sub_sub_cancel, sub_sub_cancel] at this
  have b0 : (0:ℝ) < b := by linarith
  exact ⟨b, hb, ⟨bad1, bad2⟩,
    ⟨rfl, real_Iic hb, fun x hx => f_pos hb x (by linarith [hx.1]), regular_buyer hb,
      regular_seller hb, mhr_seller hb⟩,
    ν_density, cdf_ν hb, fun x hx => f_pos hb _ (by linarith [hx.2]),
    regular_buyer_ν hb, regular_seller_ν hb, mhr_buyer_ν hb⟩

end Broker

#print axioms Broker.no_constant_factor
