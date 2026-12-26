import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Set

noncomputable section
namespace CurryFanParkes

/-- A trade: the units of good 1 and good 2 that the trader receives (negative: gives), and the payment
of the trader to the market maker. -/
structure Trade where
  a1 : ℝ
  a2 : ℝ
  pay : ℝ

/-- The type space: the trader's values for the two goods, in the unit square (uniform distribution). -/
def X : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Utility of a trader with values `x` from a trade: value of the goods minus the payment. -/
def util (m : Trade) (x : ℝ × ℝ) : ℝ := m.a1 * x.1 + m.a2 * x.2 - m.pay

/-- Profit of the market maker from a trade, at the belief c = (1/3, 1/3), without adverse selection. -/
def gain (m : Trade) : ℝ := m.pay - (m.a1 * (1/3) + m.a2 * (1/3))

/-- A direct mechanism: a trade for each type. -/
abbrev Mechanism := ℝ × ℝ → Trade

/-- Expected profit when the type is uniform on the unit square. -/
def profit (M : Mechanism) : ℝ := ∫ x in X, gain (M x)

/-- The constraints of the paper: at most one unit of each good in either direction, strategyproof,
individually rational, no gain for the trader whose values equal the belief c; and the profit is a
well-defined integral. -/
structure Feasible (M : Mechanism) : Prop where
  bound1 : ∀ x ∈ X, |(M x).a1| ≤ 1
  bound2 : ∀ x ∈ X, |(M x).a2| ≤ 1
  strategyproof : ∀ x ∈ X, ∀ y ∈ X, util (M y) x ≤ util (M x) x
  rational : ∀ x ∈ X, 0 ≤ util (M x) x
  atBelief : util (M (1/3, 1/3)) (1/3, 1/3) = 0
  integrable : IntegrableOn (fun x => gain (M x)) X

/-- A mechanism is optimal if it is feasible and no feasible mechanism has a larger expected profit. -/
def Optimal (M : Mechanism) : Prop := Feasible M ∧ ∀ M', Feasible M' → profit M' ≤ profit M

/-- Payment for the trades (1,-1) and (-1,1) in Table 3. -/
def p : ℝ := 2/63 * (-√(2*(67 - 41*√2)) - 9*√2 + √(2*(155 + 107*√2)) + 6)
/-- Payment for the trade (1,1) in Table 3. -/
def g : ℝ := 2/63 * (√(2*(67 - 41*√2)) - 15*√2 + √(2*(155 + 107*√2)) + 31)

/-- The seven trades of the menu in Table 3. -/
def menu : Fin 7 → Trade := ![⟨0,0,0⟩, ⟨-1,0,-1/9⟩, ⟨0,-1,-1/9⟩, ⟨-1,-1,1/9*(-2-√2)⟩,
  ⟨1,-1,p⟩, ⟨-1,1,p⟩, ⟨1,1,g⟩]

/-- `M` is the mechanism of Table 3: every type gets a trade of the menu that is best for that type
(ties may be broken in any way), and the choice is measurable. -/
structure IsTable3 (M : Mechanism) : Prop where
  mem : ∀ x ∈ X, ∃ i, M x = menu i
  best : ∀ x ∈ X, ∀ i, util (menu i) x ≤ util (M x) x
  meas : Measurable fun x => gain (M x)

lemma s2 : (1.41421:ℝ) < √2 ∧ √2 < 1.41422 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma sA : (4.246:ℝ) < √(2*(67 - 41*√2)) ∧ √(2*(67 - 41*√2)) < 4.2475 := by
  have h := s2
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num; linarith [h.1, h.2]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [h.1, h.2]

lemma sB : (24.751:ℝ) < √(2*(155 + 107*√2)) ∧ √(2*(155 + 107*√2)) < 24.752 := by
  have h := s2
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num; linarith [h.1, h.2]
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith [h.1, h.2]

lemma p_bounds : 0.437 < p ∧ p < 0.438 := by
  have h := s2; have a := sA; have b := sB
  unfold p; constructor <;> linarith [h.1, h.2, a.1, a.2, b.1, b.2]

lemma g_bounds : 1.231 < g ∧ g < 1.232 := by
  have h := s2; have a := sA; have b := sB
  unfold g; constructor <;> linarith [h.1, h.2, a.1, a.2, b.1, b.2]

/-- The new offer: one unit of good 1 alone, at the price 4/5. -/
def newTrade : Trade := ⟨1, 0, 4/5⟩

/-- The types who take the new offer. -/
def T : Set (ℝ × ℝ) := Ioc (4/5) 1 ×ˢ Ioo (4/5 - p) (g - 4/5)

open Classical in
/-- The conjectured mechanism with the one new offer added to its menu. -/
def improved (M : Mechanism) : Mechanism := fun x => if x ∈ T then newTrade else M x

lemma T_sub_X : T ⊆ X := by
  have hp := p_bounds; have hg := g_bounds
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  simp only [mem_Ioc, mem_Ioo] at hx hy
  exact ⟨⟨by linarith [hx.1], hx.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

lemma T_meas : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioo

lemma util_menu (x : ℝ × ℝ) (b : ℝ) (h : ∀ i, util (menu i) x ≤ b) :
    0 ≤ b ∧ -x.1 + 1/9 ≤ b ∧ -x.2 + 1/9 ≤ b ∧ -x.1 - x.2 + 1/9*(2+√2) ≤ b ∧
    x.1 - x.2 - p ≤ b ∧ -x.1 + x.2 - p ≤ b ∧ x.1 + x.2 - g ≤ b := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  simp [util, menu] at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Any trade of the menu is worth no more than the best choice, and a menu trade has size at most one. -/
lemma feasible_improved {M : Mechanism} (hM : IsTable3 M) : Feasible (improved M) := by
  have hp := p_bounds; have hg := g_bounds; have hs := s2
  have key : ∀ x ∈ X, (util newTrade x ≤ util (improved M x) x) ∧
      ∀ i, util (menu i) x ≤ util (improved M x) x := by
    intro x hx
    by_cases hT : x ∈ T
    · have e : improved M x = newTrade := by simp [improved, hT]
      rw [e]; refine ⟨le_rfl, ?_⟩
      obtain ⟨h1, h2⟩ := hT
      simp only [mem_Ioc, mem_Ioo] at h1 h2
      intro i; fin_cases i <;> simp [util, menu, newTrade] <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have e : improved M x = M x := by simp [improved, hT]
      rw [e]; refine ⟨?_, hM.best x hx⟩
      obtain ⟨b0, -, -, -, b4, -, b6⟩ := util_menu x _ (hM.best x hx)
      obtain ⟨h1, h2⟩ := hx
      simp only [mem_Icc] at h1 h2
      have : ¬ (4/5 < x.1 ∧ 4/5 - p < x.2 ∧ x.2 < g - 4/5) := by
        rintro ⟨u, v, w⟩; exact hT ⟨⟨u, h1.2⟩, ⟨v, w⟩⟩
      simp only [util, newTrade] at *
      by_cases c1 : 4/5 < x.1
      · by_cases c2 : 4/5 - p < x.2
        · have c3 : g - 4/5 ≤ x.2 := by
            by_contra c; exact this ⟨c1, c2, not_le.mp c⟩
          linarith
        · linarith [not_lt.mp c2]
      · linarith [not_lt.mp c1]
  have mem : ∀ x ∈ X, improved M x = newTrade ∨ ∃ i, improved M x = menu i := by
    intro x hx
    by_cases hT : x ∈ T
    · left; simp [improved, hT]
    · right; obtain ⟨i, hi⟩ := hM.mem x hx; exact ⟨i, by simp [improved, hT, hi]⟩
  have hc : ((1/3, 1/3) : ℝ × ℝ) ∈ X := by
    constructor <;> constructor <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem x hx with h | ⟨i, h⟩
    · rw [h]; simp [newTrade]
    · rw [h]; fin_cases i <;> simp [menu]
  · intro x hx
    rcases mem x hx with h | ⟨i, h⟩
    · rw [h]; simp [newTrade]
    · rw [h]; fin_cases i <;> simp [menu]
  · intro x hx y hy
    rcases mem y hy with h | ⟨i, h⟩
    · rw [h]; exact (key x hx).1
    · rw [h]; exact (key x hx).2 i
  · intro x hx
    exact (util_menu x _ (key x hx).2).1
  · apply le_antisymm _ (util_menu _ _ (key _ hc).2).1
    rcases mem _ hc with h | ⟨i, h⟩
    · rw [h]; norm_num [util, newTrade]
    · rw [h]; fin_cases i <;> simp [util, menu] <;> linarith
  · have hme : Measurable fun x => gain (improved M x) := by
      classical
      have : (fun x => gain (improved M x)) = T.piecewise (fun _ => gain newTrade) (fun x => gain (M x)) := by
        funext x; by_cases hT : x ∈ T <;> simp [improved, hT]
      rw [this]; exact Measurable.piecewise T_meas measurable_const hM.meas
    have hXm : MeasurableSet X := measurableSet_Icc.prod measurableSet_Icc
    have hXf : volume X ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
    apply Measure.integrableOn_of_bounded (M := 2) hXf hme.aestronglyMeasurable
    refine (ae_restrict_iff' hXm).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_le]
    rcases mem x hx with h | ⟨i, h⟩
    · rw [h]; norm_num [gain, newTrade]
    · rw [h]; fin_cases i <;> simp [gain, menu] <;> constructor <;> linarith

lemma table3_integrable {M : Mechanism} (hM : IsTable3 M) :
    IntegrableOn (fun x => gain (M x)) X := by
  have hp := p_bounds; have hg := g_bounds; have hs := s2
  have hXm : MeasurableSet X := measurableSet_Icc.prod measurableSet_Icc
  have hXf : volume X ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  apply Measure.integrableOn_of_bounded (M := 2) hXf hM.meas.aestronglyMeasurable
  refine (ae_restrict_iff' hXm).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨i, h⟩ := hM.mem x hx
  rw [h]; fin_cases i <;> simp [gain, menu] <;> constructor <;> linarith

/-- An upper bound for what the old menu earns from a type in `T`. -/
def old (x : ℝ × ℝ) : ℝ :=
  if x.1 < x.2 + p ∧ x.1 < g - x.2 then 0 else if x.2 < (g - p)/2 then p else g - 2/3

lemma old_bound {M : Mechanism} (hM : IsTable3 M) (x : ℝ × ℝ) (hT : x ∈ T) : gain (M x) ≤ old x := by
  have hp := p_bounds; have hg := g_bounds; have hs := s2
  have hx := T_sub_X hT
  have hb := util_menu x _ (hM.best x hx)
  obtain ⟨i, hi⟩ := hM.mem x hx
  rw [hi] at hb ⊢
  obtain ⟨h1, h2⟩ := hT
  simp only [mem_Ioc, mem_Ioo] at h1 h2
  obtain ⟨b0, b1, b2, b3, b4, b5, b6⟩ := hb
  unfold old
  fin_cases i <;> simp [util, menu, gain] at b0 b1 b2 b3 b4 b5 b6 ⊢ <;> split_ifs <;>
    linarith [h1.1, h1.2, h2.1, h2.2]

lemma old_meas : Measurable old := by
  unfold old
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_lt measurable_fst (measurable_snd.add_const p)).inter
      (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd))
  · exact measurableSet_lt measurable_snd measurable_const

lemma old_abs (x : ℝ × ℝ) : ‖old x‖ ≤ 2 := by
  have hp := p_bounds; have hg := g_bounds
  rw [Real.norm_eq_abs, abs_le]; unfold old; split_ifs <;> constructor <;> linarith

/-- For a fixed value `y` of good 2: what the new offer earns more than the old menu. -/
lemma inner (y : ℝ) (hy : y ∈ Ioo (4/5 - p) (g - 4/5)) :
    ∫ x in Ioc (4/5 : ℝ) 1, (7/15 - old (x, y)) =
      if y < (g - p)/2 then 7/75 - p * (1 - p - y) else 7/75 - (g - 2/3) * (1 - g + y) := by
  have hp := p_bounds; have hg := g_bounds
  simp only [mem_Ioo] at hy
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => 7/15 - old (x, y)) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    apply Measure.integrableOn_of_bounded (M := 3) (by simp)
    · exact (measurable_const.sub (old_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have := old_abs (x, y)
      rw [Real.norm_eq_abs, abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  split_ifs with c
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := y + p) (hint _ _) (hint _ _)]
    have e1 : ∫ x in (4/5:ℝ)..(y + p), (7/15 - old (x, y)) = ∫ x in (4/5:ℝ)..(y + p), (7/15:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have : ∀ᵐ x : ℝ, x ≠ y + p := by simp [ae_iff]
      filter_upwards [this] with x hx hm
      rw [uIoc_of_le (by linarith)] at hm
      have h1 : x < y + p := lt_of_le_of_ne hm.2 hx
      have h2 : x < g - y := by linarith
      simp [old, h1, h2]
    have e2 : ∫ x in (y + p)..(1:ℝ), (7/15 - old (x, y)) = ∫ x in (y + p)..(1:ℝ), (7/15 - p) := by
      apply intervalIntegral.integral_congr
      intro x hm
      rw [uIcc_of_le (by linarith)] at hm
      have h1 : ¬ x < y + p := not_lt.mpr hm.1
      simp [old, h1, c]
    rw [e1, e2]; simp; ring
  · have c' := not_lt.mp c
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := g - y) (hint _ _) (hint _ _)]
    have e1 : ∫ x in (4/5:ℝ)..(g - y), (7/15 - old (x, y)) = ∫ x in (4/5:ℝ)..(g - y), (7/15:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have : ∀ᵐ x : ℝ, x ≠ g - y := by simp [ae_iff]
      filter_upwards [this] with x hx hm
      rw [uIoc_of_le (by linarith)] at hm
      have h1 : x < g - y := lt_of_le_of_ne hm.2 hx
      have h2 : x < y + p := by linarith
      simp [old, h1, h2]
    have e2 : ∫ x in (g - y)..(1:ℝ), (7/15 - old (x, y)) = ∫ x in (g - y)..(1:ℝ), (7/15 - (g - 2/3)) := by
      apply intervalIntegral.integral_congr
      intro x hm
      rw [uIcc_of_le (by linarith)] at hm
      have h1 : ¬ x < g - y := not_lt.mpr hm.1
      simp [old, h1, c]
    rw [e1, e2]; simp; ring

lemma T_gain : 0 < ∫ x in T, (7/15 - old x) := by
  have hp := p_bounds; have hg := g_bounds
  have hI : Integrable (fun x : ℝ × ℝ => 7/15 - old x)
      ((volume.restrict (Ioc (4/5:ℝ) 1)).prod (volume.restrict (Ioo (4/5 - p) (g - 4/5)))) := by
    apply Integrable.of_bound (C := 3)
    · exact (measurable_const.sub old_meas).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      have := old_abs x
      rw [Real.norm_eq_abs, abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]
  have e : ∫ x in T, (7/15 - old x) =
      ∫ y in Ioo (4/5 - p) (g - 4/5), ∫ x in Ioc (4/5:ℝ) 1, (7/15 - old (x, y)) := by
    rw [T, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hI]
  rw [e, setIntegral_congr_fun measurableSet_Ioo (fun y hy => inner y hy),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have m1 : (4/5 - p) ≤ (g - p)/2 := by linarith
  have m2 : (g - p)/2 ≤ g - 4/5 := by linarith
  let F : ℝ → ℝ := fun y => if y < (g - p)/2 then 7/75 - p * (1 - p - y) else 7/75 - (g - 2/3) * (1 - g + y)
  have c1 : EqOn F (fun y => 7/75 - p * (1 - p - y)) (Ioo (4/5 - p) ((g - p)/2)) := by
    intro y hy; simp [F, hy.2]
  have c2 : EqOn F (fun y => 7/75 - (g - 2/3) * (1 - g + y)) (Icc ((g - p)/2) (g - 4/5)) := by
    intro y hy; simp [F, not_lt.mpr hy.1]
  have k1 : Continuous fun y : ℝ => 7/75 - p * (1 - p - y) := by fun_prop
  have k2 : Continuous fun y : ℝ => 7/75 - (g - 2/3) * (1 - g + y) := by fun_prop
  have i1 : IntervalIntegrable F volume (4/5 - p) ((g - p)/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le m1]
    exact ((k1.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun c1.symm measurableSet_Ioo
  have i2 : IntervalIntegrable F volume ((g - p)/2) (g - 4/5) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le m2]
    exact (k2.integrableOn_Icc).congr_fun c2.symm measurableSet_Icc
  have j1 : ∫ y in (4/5 - p)..((g - p)/2), F y = ∫ y in (4/5 - p)..((g - p)/2), (7/75 - p * (1 - p - y)) := by
    rw [intervalIntegral.integral_of_le m1, intervalIntegral.integral_of_le m1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo c1
  have j2 : ∫ y in ((g - p)/2)..(g - 4/5), F y = ∫ y in ((g - p)/2)..(g - 4/5), (7/75 - (g - 2/3) * (1 - g + y)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le m2]; exact c2
  have v1 : ∀ a b : ℝ, ∫ y in a..b, (7/75 - p * (1 - p - y)) =
      (7/75 - p * (1 - p)) * (b - a) + p * (b^2 - a^2)/2 := by
    intro a b
    have : (fun y : ℝ => 7/75 - p * (1 - p - y)) = fun y => (7/75 - p * (1 - p)) + p * y := by funext y; ring
    rw [this, intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have v2 : ∀ a b : ℝ, ∫ y in a..b, (7/75 - (g - 2/3) * (1 - g + y)) =
      (7/75 - (g - 2/3) * (1 - g)) * (b - a) - (g - 2/3) * (b^2 - a^2)/2 := by
    intro a b
    have : (fun y : ℝ => 7/75 - (g - 2/3) * (1 - g + y)) =
        fun y => (7/75 - (g - 2/3) * (1 - g)) + (-(g - 2/3)) * y := by funext y; ring
    rw [this, intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  change 0 < ∫ y in (4/5 - p)..(g - 4/5), F y
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, j1, j2, v1, v2]
  -- with m = (p+g)/2 the sum is (m - 4/5) * (14/75 - (m - 1/3) * (6/5 - m))
  have r : (7/75 - p * (1 - p)) * ((g - p)/2 - (4/5 - p)) + p * (((g - p)/2)^2 - (4/5 - p)^2)/2 +
      ((7/75 - (g - 2/3) * (1 - g)) * (g - 4/5 - (g - p)/2) - (g - 2/3) * ((g - 4/5)^2 - ((g - p)/2)^2)/2)
      = ((p + g)/2 - 4/5) * (14/75 - ((p + g)/2 - 1/3) * (6/5 - (p + g)/2)) := by ring
  rw [r]
  apply mul_pos (by linarith)
  have a1 : 0 < (p + g)/2 - 0.834 := by linarith
  have a2 : (p + g)/2 < 0.835 := by linarith
  nlinarith

/-- **The menu of Table 3 is not optimal**: with one more offer, one unit of good 1 at the price 4/5,
the market maker's expected profit is strictly larger, and all constraints still hold. -/
theorem table3_improved (M : Mechanism) (hM : IsTable3 M) :
    Feasible (improved M) ∧ profit M < profit (improved M) := by
  have hF := feasible_improved hM
  refine ⟨hF, ?_⟩
  have hI := table3_integrable hM
  have hXm : MeasurableSet X := measurableSet_Icc.prod measurableSet_Icc
  have hTf : volume T ≠ ⊤ :=
    ((measure_mono T_sub_X).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hd : profit (improved M) - profit M = ∫ x in T, (7/15 - gain (M x)) := by
    unfold profit
    rw [← integral_sub hF.integrable hI]
    have : (fun x => gain (improved M x) - gain (M x)) = T.indicator (fun x => 7/15 - gain (M x)) := by
      funext x
      by_cases hT : x ∈ T
      · simp [improved, hT, gain, newTrade]; ring
      · simp [improved, hT]
    rw [this, setIntegral_indicator T_meas, inter_eq_right.mpr T_sub_X]
  have hle : ∫ x in T, (7/15 - old x) ≤ ∫ x in T, (7/15 - gain (M x)) := by
    apply setIntegral_mono_on _ _ T_meas
    · intro x hx; linarith [old_bound hM x hx]
    · apply Integrable.sub (integrableOn_const hTf)
      exact Measure.integrableOn_of_bounded hTf old_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall old_abs)
    · exact (integrableOn_const hTf).sub (hI.mono_set T_sub_X)
  linarith [T_gain]

/-- The conjecture of Curry, Fan and Parkes for c = (1/3, 1/3) is false. -/
theorem not_optimal (M : Mechanism) (hM : IsTable3 M) : ¬ Optimal M := fun h =>
  absurd (h.2 _ (table3_improved M hM).1) (not_le.mpr (table3_improved M hM).2)

open Classical in
/-- One way to break ties: the first best trade in the order of the menu. -/
def pick : ℕ → Mechanism
  | 0 => fun _ => menu 0
  | n + 1 => fun x => if h : n < 7 then
      (if ∀ i, util (menu i) x ≤ util (menu ⟨n, h⟩) x then menu ⟨n, h⟩ else pick n x) else pick n x

lemma pick_meas (n : ℕ) : Measurable fun x => gain (pick n x) := by
  classical
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases h : n < 7
    · have hs : MeasurableSet {x : ℝ × ℝ | ∀ i, util (menu i) x ≤ util (menu ⟨n, h⟩) x} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun i => measurableSet_le ?_ ?_ <;> unfold util <;> fun_prop
      have : (fun x => gain (pick (n+1) x)) = fun x =>
          if x ∈ {x : ℝ × ℝ | ∀ i, util (menu i) x ≤ util (menu ⟨n, h⟩) x} then gain (menu ⟨n, h⟩) else gain (pick n x) := by
        funext x; simp only [pick, h, dite_true, Set.mem_ofPred_eq]; split_ifs <;> rfl
      rw [this]; exact Measurable.ite hs measurable_const ih
    · have : (fun x => gain (pick (n+1) x)) = fun x => gain (pick n x) := by funext x; simp [pick, h]
      rw [this]; exact ih

/-- The mechanism of Table 3 exists, so the theorems above speak of something. -/
theorem table3_exists : ∃ M, IsTable3 M := by
  classical
  refine ⟨pick 7, ?_, ?_, pick_meas 7⟩
  · intro x _
    have : ∀ n, ∃ i, pick n x = menu i := by
      intro n
      induction n with
      | zero => exact ⟨0, rfl⟩
      | succ n ih =>
        by_cases h : n < 7
        · by_cases c : ∀ i, util (menu i) x ≤ util (menu ⟨n, h⟩) x
          · exact ⟨⟨n, h⟩, by simp only [pick, h, dite_true]; rw [ite_eq_left c]⟩
          · obtain ⟨i, hi⟩ := ih
            exact ⟨i, by simp only [pick, h, dite_true]; rw [ite_eq_right c]; exact hi⟩
        · obtain ⟨i, hi⟩ := ih; exact ⟨i, by simp [pick, h, hi]⟩
    exact this 7
  · intro x _
    have : ∀ n ≤ 7, (∃ j : Fin 7, j.1 < n ∧ ∀ i, util (menu i) x ≤ util (menu j) x) →
        ∀ i, util (menu i) x ≤ util (pick n x) x := by
      intro n
      induction n with
      | zero => rintro _ ⟨j, hj, _⟩; omega
      | succ n ih =>
        rintro hn ⟨j, hj, hb⟩
        have h : n < 7 := by omega
        by_cases c : ∀ i, util (menu i) x ≤ util (menu ⟨n, h⟩) x
        · have : pick (n+1) x = menu ⟨n, h⟩ := by simp only [pick, h, dite_true]; rw [ite_eq_left c]
          rw [this]; exact c
        · have e : pick (n+1) x = pick n x := by simp only [pick, h, dite_true]; rw [ite_eq_right c]
          rw [e]
          apply ih (by omega)
          refine ⟨j, ?_, hb⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | h'
          · exact h'
          · exact absurd (by have : j = ⟨n, h⟩ := Fin.ext h'
                             rwa [this] at hb) c
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => util (menu i) x
    exact this 7 le_rfl ⟨j, j.2, hj⟩

end CurryFanParkes

#print axioms CurryFanParkes.table3_improved
#print axioms CurryFanParkes.not_optimal
#print axioms CurryFanParkes.table3_exists
