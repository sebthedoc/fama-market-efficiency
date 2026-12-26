import Mathlib

/-! Question (b), algebraic core of a candidate non-uniqueness example.

The paper assumes compact control sets, continuous time-independent payoffs,
and Isaacs' equality. This file records the separated payoffs on [0,1]. -/

noncomputable section

open MeasureTheory

def h (p : ℝ) : ℝ := p * (1 - p) * (2 * p - 1) ^ 2

def g (p : ℝ) : ℝ := -4 * p ^ 4 + 8 * p ^ 3 + p

def payoff0 (u v : ℝ) : ℝ := 5 * u ^ 2 + 12 * v ^ 4 - 16 * v ^ 3

def payoff1 (u v : ℝ) : ℝ :=
  5 * u ^ 2 - 10 * u + 12 * v ^ 4 - 32 * v ^ 3 + 24 * v ^ 2 + 1

def weightedPayoff (p u v : ℝ) : ℝ :=
  (1 - p) * payoff0 u v + p * payoff1 u v

def tangentG (p v : ℝ) : ℝ := g v + (-16 * v ^ 3 + 24 * v ^ 2 + 1) * (p - v)

theorem weighted_payoff_separates (p u v : ℝ) :
    weightedPayoff p u v = (5 * u ^ 2 - 10 * u * p) + tangentG p v := by
  simp [weightedPayoff, payoff0, payoff1, tangentG, g]
  ring

theorem u_component_min (p u : ℝ) :
    5 * u ^ 2 - 10 * u * p = -5 * p ^ 2 + 5 * (u - p) ^ 2 := by
  ring

theorem u_component_lower (p u : ℝ) : -5 * p ^ 2 ≤ 5 * u ^ 2 - 10 * u * p := by
  rw [u_component_min]
  nlinarith [sq_nonneg (u - p)]

theorem h_expanded (p : ℝ) : h p = -4 * p ^ 4 + 8 * p ^ 3 - 5 * p ^ 2 + p := by
  simp [h]
  ring

theorem h_nonnegative_on_unit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ h p := by
  unfold h
  positivity

theorem tangentG_remainder (p v : ℝ) :
    g p - tangentG p v =
      (p - v) ^ 2 * 4 *
        (2 * (1 - p) + 4 * (1 - v) - (1 - p) ^ 2 -
          2 * (1 - p) * (1 - v) - 3 * (1 - v) ^ 2) := by
  simp [tangentG, g]
  ring

theorem tangentG_le_on_unit (p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : tangentG p v ≤ g p := by
  have hx0 : 0 ≤ 1 - p := by linarith
  have hx1 : 1 - p ≤ 1 := by linarith
  have hy0 : 0 ≤ 1 - v := by linarith
  have hy1 : 1 - v ≤ 1 := by linarith
  have hxx : (1 - p) ^ 2 ≤ 1 - p := by
    have hprod := mul_nonneg hx0 hp0
    nlinarith
  have hyy : (1 - v) ^ 2 ≤ 1 - v := by
    have hprod := mul_nonneg hy0 hv0
    nlinarith
  have hxyx : (1 - p) * (1 - v) ≤ 1 - p := by
    have hprod := mul_nonneg hx0 hv0
    nlinarith
  have hxyy : (1 - p) * (1 - v) ≤ 1 - v := by
    have hprod := mul_nonneg hy0 hp0
    nlinarith
  have hbracket :
      0 ≤ 2 * (1 - p) + 4 * (1 - v) - (1 - p) ^ 2 -
        2 * (1 - p) * (1 - v) - 3 * (1 - v) ^ 2 := by
    nlinarith
  have hrem := tangentG_remainder p v
  have hnonneg : 0 ≤ g p - tangentG p v := by
    rw [hrem]
    positivity
  linarith

theorem tangentG_at_p (p : ℝ) : tangentG p p = g p := by
  simp [tangentG]

theorem h_zeros (p : ℝ) : h p = 0 ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  unfold h
  constructor
  · intro hh
    rcases mul_eq_zero.mp hh with hp | hh
    · rcases mul_eq_zero.mp hp with hp0 | hp1
      · left
        exact hp0
      · right
        right
        nlinarith
    · rcases sq_eq_zero_iff.mp hh with hh
      right
      left
      nlinarith
  · rintro (hp | hp | hp) <;> subst p <;> norm_num [h]

theorem game_value_formula_on_unit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (5 * p ^ 2 - 10 * p * p) + g p = h p := by
  rw [h_expanded]
  simp [g]
  ring

theorem saddle_certificate (p u v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    weightedPayoff p p v ≤ h p ∧ h p ≤ weightedPayoff p u p := by
  have hv := tangentG_le_on_unit p v hp0 hp1 hv0 hv1
  have hu := u_component_lower p u
  have hformula := game_value_formula_on_unit p hp0 hp1
  rw [weighted_payoff_separates]
  rw [weighted_payoff_separates]
  constructor
  · rw [u_component_min p p]
    simp
    linarith
  · rw [tangentG_at_p]
    linarith

/-! The example's two interior belief distributions have the same mean 1/4,
but different laws. They use states {0, 1/2, 1}; the weights are respectively
(1/2, 1/2, 0) and (3/4, 0, 1/4). -/

def lawAMean : ℝ := (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (1 / 2 : ℝ)
def lawBMean : ℝ := (3 / 4 : ℝ) * 0 + (1 / 4 : ℝ) * 1

theorem both_laws_have_prior_quarter : lawAMean = 1 / 4 ∧ lawBMean = 1 / 4 := by
  constructor <;> norm_num [lawAMean, lawBMean]

theorem laws_are_different_by_half_atom :
    (1 / 2 : ℝ) ≠ 0 ∧ (0 : ℝ) ≠ 1 / 4 := by
  norm_num

theorem all_example_states_have_zero_cost :
    h 0 = 0 ∧ h (1 / 2 : ℝ) = 0 ∧ h 1 = 0 := by
  norm_num [h]

/-! Finite outcome tables for the two laws on [0,1): law A has masses
1/2 at 0 and 1/2 at 1/2; law B has masses 3/4 at 0 and 1/4 at 1. -/

def weightA (ω : Fin 3) : ℝ := if ω = 0 then 1 / 2 else 1 / 4
def weightB (ω : Fin 3) : ℝ := if ω = 0 then 3 / 4 else if ω = 1 then 1 / 4 else 0
def middleA (ω : Fin 3) : ℝ := if ω = 0 then 0 else 1 / 2
def middleB (ω : Fin 3) : ℝ := if ω = 0 then 0 else 1
def terminalA (ω : Fin 3) : ℝ := if ω = 2 then 1 else 0
def terminalB (ω : Fin 3) : ℝ := if ω = 0 then 0 else 1

def stepTwo (a b c t : ℝ) : ℝ := if t < 0 then a else if t < 1 then b else c

def pathA (ω : Fin 3) (t : ℝ) : ℝ :=
  if t < 0 then 1 / 4 else if t < 1 then middleA ω else terminalA ω

def pathB (ω : Fin 3) (t : ℝ) : ℝ :=
  if t < 0 then 1 / 4 else if t < 1 then middleB ω else terminalB ω

def timeStage (t : ℝ) : Fin 3 := if t < 0 then 0 else if t < 1 then 1 else 2

def stageA (ω : Fin 3) (k : Fin 3) : ℝ :=
  if k = 0 then 1 / 4 else if k = 1 then middleA ω else terminalA ω

def stageB (ω : Fin 3) (k : Fin 3) : ℝ :=
  if k = 0 then 1 / 4 else if k = 1 then middleB ω else terminalB ω

theorem timeStage_mono {s t : ℝ} (hst : s ≤ t) : timeStage s ≤ timeStage t := by
  by_cases hs0 : s < 0 <;> by_cases ht0 : t < 0 <;>
    by_cases hs1 : s < 1 <;> by_cases ht1 : t < 1 <;>
      simp [timeStage, hs0, ht0, hs1, ht1] <;> norm_num <;> linarith

theorem pathA_eq_stage (ω : Fin 3) (t : ℝ) : pathA ω t = stageA ω (timeStage t) := by
  by_cases ht0 : t < 0
  · simp [pathA, stageA, timeStage, ht0]
  · by_cases ht1 : t < 1 <;> simp [pathA, stageA, timeStage, ht0, ht1]

theorem pathB_eq_stage (ω : Fin 3) (t : ℝ) : pathB ω t = stageB ω (timeStage t) := by
  by_cases ht0 : t < 0
  · simp [pathB, stageB, timeStage, ht0]
  · by_cases ht1 : t < 1 <;> simp [pathB, stageB, timeStage, ht0, ht1]

theorem stepTwo_is_cadlag (a b c : ℝ) : IsCadlag (stepTwo a b c) := by
  refine ⟨?_, ?_⟩
  · intro x
    by_cases hx0 : x < 0
    · let y : ℝ := x / 2
      have hxy : x < y := by dsimp [y]; linarith
      have hy0 : y < 0 := by dsimp [y]; linarith
      have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Ioi x)] fun _ => a := by
        filter_upwards [Icc_mem_nhdsGT hxy] with t ht
        have ht0 : t < 0 := lt_of_le_of_lt ht.2 hy0
        simp [stepTwo, ht0]
      have hx : stepTwo a b c x = a := by simp [stepTwo, hx0]
      exact (continuousWithinAt_const).congr_of_eventuallyEq heq hx
    · by_cases hx1 : x < 1
      · let y : ℝ := (x + 1) / 2
        have hxy : x < y := by dsimp [y]; linarith
        have hy1 : y < 1 := by dsimp [y]; linarith
        have hx0' : 0 ≤ x := le_of_not_gt hx0
        have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Ioi x)] fun _ => b := by
          filter_upwards [Icc_mem_nhdsGT hxy] with t ht
          have ht0 : 0 ≤ t := le_trans hx0' ht.1
          have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
          simp [stepTwo, not_lt_of_ge ht0, ht1]
        have hx : stepTwo a b c x = b := by simp [stepTwo, not_lt_of_ge (le_of_not_gt hx0), hx1]
        exact (continuousWithinAt_const).congr_of_eventuallyEq heq hx
      · let y : ℝ := x + 1
        have hxy : x < y := by dsimp [y]; linarith
        have hx1' : 1 ≤ x := le_of_not_gt hx1
        have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Ioi x)] fun _ => c := by
          filter_upwards [Icc_mem_nhdsGT hxy] with t ht
          have ht1 : 1 ≤ t := le_trans hx1' ht.1
          simp [stepTwo, not_lt_of_ge (le_trans (by norm_num : 0 ≤ (1 : ℝ)) ht1),
            not_lt_of_ge ht1]
        have hx : stepTwo a b c x = c := by simp [stepTwo, not_lt_of_ge (le_trans (by norm_num : 0 ≤ (1 : ℝ)) hx1'), not_lt_of_ge hx1']
        exact (continuousWithinAt_const).congr_of_eventuallyEq heq hx
  · intro x
    by_cases hx0 : x ≤ 0
    · let y : ℝ := x - 1
      have hxy : y < x := by dsimp [y]; linarith
      have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Iio x)] fun _ => a := by
        filter_upwards [Ico_mem_nhdsLT hxy] with t ht
        have ht0 : t < 0 := lt_of_lt_of_le ht.2 hx0
        simp [stepTwo, ht0]
      exact ⟨a, (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩
    · have hx0' : 0 < x := lt_of_not_ge hx0
      by_cases hx1 : x ≤ 1
      · let y : ℝ := x / 2
        have hxy : y < x := by dsimp [y]; linarith
        have hy0 : 0 < y := by dsimp [y]; linarith
        have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Iio x)] fun _ => b := by
          filter_upwards [Ico_mem_nhdsLT hxy] with t ht
          have ht0 : 0 ≤ t := le_trans (le_of_lt hy0) ht.1
          have ht1 : t < 1 := lt_of_lt_of_le ht.2 hx1
          simp [stepTwo, not_lt_of_ge ht0, ht1]
        exact ⟨b, (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩
      · let y : ℝ := (x + 1) / 2
        have hxy : y < x := by dsimp [y]; linarith
        have hy1 : 1 < y := by dsimp [y]; linarith
        have heq : stepTwo a b c =ᶠ[nhdsWithin x (Set.Iio x)] fun _ => c := by
          filter_upwards [Ico_mem_nhdsLT hxy] with t ht
          have ht1 : 1 ≤ t := le_trans (le_of_lt hy1) ht.1
          simp [stepTwo, not_lt_of_ge (le_trans (by norm_num : 0 ≤ (1 : ℝ)) ht1),
            not_lt_of_ge ht1]
        exact ⟨c, (Filter.tendsto_congr' heq).2 tendsto_const_nhds⟩

theorem pathA_is_cadlag (ω : Fin 3) : IsCadlag (pathA ω) := by
  change IsCadlag (stepTwo (1 / 4) (middleA ω) (terminalA ω))
  exact stepTwo_is_cadlag (1 / 4) (middleA ω) (terminalA ω)

theorem pathB_is_cadlag (ω : Fin 3) : IsCadlag (pathB ω) := by
  change IsCadlag (stepTwo (1 / 4) (middleB ω) (terminalB ω))
  exact stepTwo_is_cadlag (1 / 4) (middleB ω) (terminalB ω)

theorem lawA_is_probability : (∀ ω, 0 ≤ weightA ω) ∧ (∑ ω : Fin 3, weightA ω = 1) := by
  constructor
  · intro ω
    fin_cases ω <;> norm_num [weightA]
  · norm_num [Fin.sum_univ_succ, weightA]

theorem lawB_is_probability : (∀ ω, 0 ≤ weightB ω) ∧ (∑ ω : Fin 3, weightB ω = 1) := by
  constructor
  · intro ω
    fin_cases ω <;> norm_num [weightB]
  · norm_num [Fin.sum_univ_succ, weightB]

theorem lawA_middle_mean : (∑ ω : Fin 3, weightA ω * middleA ω) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightA, middleA]

theorem lawB_middle_mean : (∑ ω : Fin 3, weightB ω * middleB ω) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightB, middleB]

theorem lawA_terminal_mean : (∑ ω : Fin 3, weightA ω * terminalA ω) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightA, terminalA]

theorem lawB_terminal_mean : (∑ ω : Fin 3, weightB ω * terminalB ω) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightB, terminalB]

theorem middle_values_zero_cost_A : ∀ ω, h (middleA ω) = 0 := by
  intro ω
  fin_cases ω <;> norm_num [middleA, h]

theorem middle_values_zero_cost_B : ∀ ω, h (middleB ω) = 0 := by
  intro ω
  fin_cases ω <;> norm_num [middleB, h]

theorem terminal_values_zero_cost_A : ∀ ω, h (terminalA ω) = 0 := by
  intro ω
  fin_cases ω <;> norm_num [terminalA, h]

theorem terminal_values_zero_cost_B : ∀ ω, h (terminalB ω) = 0 := by
  intro ω
  fin_cases ω <;> norm_num [terminalB, h]

theorem middle_laws_differ_at_half_atom :
    (∑ ω : Fin 3, if middleA ω = 1 / 2 then weightA ω else 0) = 1 / 2 ∧
    (∑ ω : Fin 3, if middleB ω = 1 / 2 then weightB ω else 0) = 0 := by
  constructor <;> norm_num [Fin.sum_univ_succ, weightA, weightB, middleA, middleB]

theorem lawA_zero_branch_mass :
    (∑ ω : Fin 3, if middleA ω = 0 then weightA ω else 0) = 1 / 2 := by
  norm_num [Fin.sum_univ_succ, weightA, middleA]

theorem lawA_zero_branch_terminal_mean :
    (∑ ω : Fin 3, if middleA ω = 0 then weightA ω * terminalA ω else 0) = 0 := by
  norm_num [Fin.sum_univ_succ, weightA, middleA, terminalA]

theorem lawA_half_branch_mass :
    (∑ ω : Fin 3, if middleA ω = 1 / 2 then weightA ω else 0) = 1 / 2 := by
  norm_num [Fin.sum_univ_succ, weightA, middleA]

theorem lawA_half_branch_terminal_mean :
    (∑ ω : Fin 3, if middleA ω = 1 / 2 then weightA ω * terminalA ω else 0) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
  norm_num [Fin.sum_univ_succ, weightA, middleA, terminalA]

theorem lawB_zero_branch_mass :
    (∑ ω : Fin 3, if middleB ω = 0 then weightB ω else 0) = 3 / 4 := by
  norm_num [Fin.sum_univ_succ, weightB, middleB]

theorem lawB_zero_branch_terminal_mean :
    (∑ ω : Fin 3, if middleB ω = 0 then weightB ω * terminalB ω else 0) = 0 := by
  norm_num [Fin.sum_univ_succ, weightB, middleB, terminalB]

theorem lawB_one_branch_mass :
    (∑ ω : Fin 3, if middleB ω = 1 then weightB ω else 0) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightB, middleB]

theorem lawB_one_branch_terminal_mean :
    (∑ ω : Fin 3, if middleB ω = 1 then weightB ω * terminalB ω else 0) = 1 / 4 := by
  norm_num [Fin.sum_univ_succ, weightB, middleB, terminalB]

theorem pathA_expected_belief (t : ℝ) :
    (∑ ω : Fin 3, weightA ω * pathA ω t) = 1 / 4 := by
  by_cases ht0 : t < 0
  · norm_num [Fin.sum_univ_succ, pathA, ht0, weightA]
  · by_cases ht1 : t < 1
    · simp only [pathA, ht0, if_false, ht1, if_true]
      exact lawA_middle_mean
    · simp only [pathA, ht0, if_false, ht1, if_false]
      exact lawA_terminal_mean

theorem pathB_expected_belief (t : ℝ) :
    (∑ ω : Fin 3, weightB ω * pathB ω t) = 1 / 4 := by
  by_cases ht0 : t < 0
  · norm_num [Fin.sum_univ_succ, pathB, ht0, weightB]
  · by_cases ht1 : t < 1
    · simp only [pathB, ht0, if_false, ht1, if_true]
      exact lawB_middle_mean
    · simp only [pathB, ht0, if_false, ht1, if_false]
      exact lawB_terminal_mean

theorem pathA_zero_running_cost (ω : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    h (pathA ω t) = 0 := by
  by_cases ht : t < 1
  · simp [pathA, not_lt_of_ge ht0, ht, middle_values_zero_cost_A ω]
  · simp [pathA, not_lt_of_ge ht0, ht, terminal_values_zero_cost_A ω]

theorem pathB_zero_running_cost (ω : Fin 3) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    h (pathB ω t) = 0 := by
  by_cases ht : t < 1
  · simp [pathB, not_lt_of_ge ht0, ht, middle_values_zero_cost_B ω]
  · simp [pathB, not_lt_of_ge ht0, ht, terminal_values_zero_cost_B ω]

def FiniteStageMartingale (w : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j, i ≤ j → ∀ q,
    (∑ ω : Fin 3, if x ω i = q then w ω * x ω j else 0) =
      q * (∑ ω : Fin 3, if x ω i = q then w ω else 0)

theorem stageA_is_finite_martingale : FiniteStageMartingale weightA stageA := by
  intro i j hij q
  fin_cases i <;> fin_cases j <;>
    simp_all [FiniteStageMartingale, Fin.sum_univ_succ, stageA, weightA, middleA,
      terminalA, eq_comm] <;> norm_num <;>
      (by_cases h0 : q = 0 <;> by_cases hh : q = 1 / 2 <;> by_cases h1 : q = 1 <;>
        norm_num [h0, hh, h1, eq_comm])

theorem stageB_is_finite_martingale : FiniteStageMartingale weightB stageB := by
  intro i j hij q
  fin_cases i <;> fin_cases j <;>
    simp_all [FiniteStageMartingale, Fin.sum_univ_succ, stageB, weightB, middleB,
      terminalB, eq_comm] <;> norm_num <;>
      (by_cases h0 : q = 0 <;> by_cases h1 : q = 1 <;> norm_num [h0, h1, eq_comm])

theorem pathA_finite_time_martingale :
    ∀ s t, s ≤ t → ∀ q,
      (∑ ω : Fin 3, if pathA ω s = q then weightA ω * pathA ω t else 0) =
        q * (∑ ω : Fin 3, if pathA ω s = q then weightA ω else 0) := by
  intro s t hst q
  simpa only [pathA_eq_stage] using
    stageA_is_finite_martingale (timeStage s) (timeStage t) (timeStage_mono hst) q

theorem pathB_finite_time_martingale :
    ∀ s t, s ≤ t → ∀ q,
      (∑ ω : Fin 3, if pathB ω s = q then weightB ω * pathB ω t else 0) =
        q * (∑ ω : Fin 3, if pathB ω s = q then weightB ω else 0) := by
  intro s t hst q
  simpa only [pathB_eq_stage] using
    stageB_is_finite_martingale (timeStage s) (timeStage t) (timeStage_mono hst) q

theorem pathA_range_unit (ω : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pathA ω t ∧ pathA ω t ≤ 1 := by
  by_cases hmid : t < 1
  · have hzero : ¬ t < 0 := not_lt_of_ge ht.1
    rw [pathA, if_neg hzero, if_pos hmid]
    fin_cases ω <;> norm_num [middleA]
  · have htone : t = 1 := le_antisymm ht.2 (le_of_not_gt hmid)
    subst t
    fin_cases ω <;> norm_num [pathA, terminalA]

theorem pathB_range_unit (ω : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pathB ω t ∧ pathB ω t ≤ 1 := by
  by_cases hmid : t < 1
  · have hzero : ¬ t < 0 := not_lt_of_ge ht.1
    rw [pathB, if_neg hzero, if_pos hmid]
    fin_cases ω <;> norm_num [middleB]
  · have htone : t = 1 := le_antisymm ht.2 (le_of_not_gt hmid)
    subst t
    fin_cases ω <;> norm_num [pathB, terminalB]

theorem pathA_terminal_extreme (ω : Fin 3) : pathA ω 1 = 0 ∨ pathA ω 1 = 1 := by
  fin_cases ω <;> norm_num [pathA, terminalA]

theorem pathB_terminal_extreme (ω : Fin 3) : pathB ω 1 = 0 ∨ pathB ω 1 = 1 := by
  fin_cases ω <;> norm_num [pathB, terminalB]

theorem pathA_prior_before_zero (ω : Fin 3) {t : ℝ} (ht : t < 0) : pathA ω t = 1 / 4 := by
  simp [pathA, ht]

theorem pathB_prior_before_zero (ω : Fin 3) {t : ℝ} (ht : t < 0) : pathB ω t = 1 / 4 := by
  simp [pathB, ht]

structure FinitePathLawCertificate (w : Fin 3 → ℝ) (p : Fin 3 → ℝ → ℝ) : Prop where
  weights_nonnegative : ∀ ω, 0 ≤ w ω
  weights_sum_one : ∑ ω : Fin 3, w ω = 1
  paths_cadlag : ∀ ω, IsCadlag (p ω)
  beliefs_in_simplex : ∀ ω t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ p ω t ∧ p ω t ≤ 1
  prior_before_start : ∀ ω t, t < 0 → p ω t = 1 / 4
  terminal_is_extreme : ∀ ω, p ω 1 = 0 ∨ p ω 1 = 1
  natural_martingale_atoms : ∀ s t, s ≤ t → ∀ q,
    (∑ ω : Fin 3, if p ω s = q then w ω * p ω t else 0) =
      q * (∑ ω : Fin 3, if p ω s = q then w ω else 0)
  running_cost_zero : ∀ ω t, t ∈ Set.Icc (0 : ℝ) 1 → h (p ω t) = 0

theorem lawA_certificate : FinitePathLawCertificate weightA pathA where
  weights_nonnegative := fun ω => (lawA_is_probability.1 ω)
  weights_sum_one := lawA_is_probability.2
  paths_cadlag := pathA_is_cadlag
  beliefs_in_simplex := fun ω t ht => pathA_range_unit ω ht
  prior_before_start := fun ω t ht => pathA_prior_before_zero ω ht
  terminal_is_extreme := pathA_terminal_extreme
  natural_martingale_atoms := pathA_finite_time_martingale
  running_cost_zero := fun ω t ht => pathA_zero_running_cost ω t ht.1 ht.2

theorem lawB_certificate : FinitePathLawCertificate weightB pathB where
  weights_nonnegative := fun ω => (lawB_is_probability.1 ω)
  weights_sum_one := lawB_is_probability.2
  paths_cadlag := pathB_is_cadlag
  beliefs_in_simplex := fun ω t ht => pathB_range_unit ω ht
  prior_before_start := fun ω t ht => pathB_prior_before_zero ω ht
  terminal_is_extreme := pathB_terminal_extreme
  natural_martingale_atoms := pathB_finite_time_martingale
  running_cost_zero := fun ω t ht => pathB_zero_running_cost ω t ht.1 ht.2

/-! A model of the paper's admissible class for the example interval [0,1].
The lower-bound proof uses only that beliefs lie in the simplex and the
Hamiltonian is nonnegative; all the paper's path, filtration, martingale,
and terminal-extreme requirements are retained in the structure. -/

structure PaperMartingaleLaw (Ω : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  filtration : ℝ → MeasurableSpace Ω
  filtration_mono : ∀ s t, s ≤ t → filtration s ≤ filtration t
  belief : Ω → ℝ → ℝ
  adapted : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable[filtration t] (fun ω => belief ω t)
  cadlag : ∀ ω, IsCadlag (fun t : ℝ => belief ω t)
  range_unit : ∀ ω t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ belief ω t ∧ belief ω t ≤ 1
  prior_before_zero : ∀ ω t, t < 0 → belief ω t = 1 / 4
  terminal_extreme : ∀ ω, belief ω 1 = 0 ∨ belief ω 1 = 1
  belief_integrable : ∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω => belief ω t) μ
  martingale : ∀ s t, s ≤ t → t ≤ 1 → ∀ A,
    MeasurableSet[filtration s] A →
      (∫ ω in A, belief ω t ∂μ) = ∫ ω in A, belief ω s ∂μ
  path_integrable : ∀ ω, IntervalIntegrable (fun t => h (belief ω t)) volume 0 1
  expected_path_cost_integrable : Integrable
    (fun ω => ∫ t in (0 : ℝ)..1, h (belief ω t)) μ

def lawCost {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLaw Ω) : ℝ :=
  ∫ ω, (∫ t in (0 : ℝ)..1, h (P.belief ω t)) ∂P.μ

def IsOptimal {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLaw Ω) : Prop :=
  ∀ {Ω' : Type} [MeasurableSpace Ω'] (Q : PaperMartingaleLaw Ω'), lawCost P ≤ lawCost Q

theorem expected_belief_eq_prior {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLaw Ω) {t : ℝ} (ht : t ≤ 1) :
    (∫ ω, P.belief ω t ∂P.μ) = 1 / 4 := by
  haveI : IsProbabilityMeasure P.μ := P.probability
  let s : ℝ := min (-1) (t - 1)
  have hs0 : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hst : s ≤ t := le_trans (min_le_right _ _) (by linarith)
  have hmart := P.martingale s t hst ht Set.univ MeasurableSet.univ
  simp only [Measure.restrict_univ] at hmart
  rw [hmart]
  have heq : (fun ω => P.belief ω s) = fun _ => (1 / 4 : ℝ) := by
    funext ω
    exact P.prior_before_zero ω s hs0
  rw [heq]
  simp

theorem every_paper_law_has_nonnegative_cost {Ω : Type} [MeasurableSpace Ω]
    (P : PaperMartingaleLaw Ω) :
    0 ≤ lawCost P := by
  unfold lawCost
  apply integral_nonneg_of_ae
  filter_upwards with ω
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact h_nonnegative_on_unit (P.belief ω t)
    (P.range_unit ω t ht).1
    (P.range_unit ω t ht).2

/-! Natural filtration of a path. -/

def naturalFiltration {Ω : Type} (p : Ω → ℝ → ℝ) (s : ℝ) : MeasurableSpace Ω :=
  ⨆ (u : ℝ) (_ : u ≤ s), MeasurableSpace.comap (fun ω => p ω u) inferInstance

theorem naturalFiltration_mono {Ω : Type} (p : Ω → ℝ → ℝ) :
    ∀ s t, s ≤ t → naturalFiltration p s ≤ naturalFiltration p t := by
  intro s t hst
  exact iSup₂_le fun u hu => le_iSup₂_of_le u (le_trans hu hst) le_rfl

theorem naturalFiltration_adapted {Ω : Type} (p : Ω → ℝ → ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable[naturalFiltration p t] (fun ω => p ω t) := by
  intro t _
  have hle : MeasurableSpace.comap (fun ω => p ω t) inferInstance ≤ naturalFiltration p t :=
    le_iSup₂_of_le t le_rfl le_rfl
  exact (comap_measurable (fun ω => p ω t)).mono hle le_rfl

/-! Finite probability measures on `Fin 3` (all sets measurable). -/

def μA : Measure (Fin 3) := ∑ ω : Fin 3, ENNReal.ofReal (weightA ω) • Measure.dirac ω
def μB : Measure (Fin 3) := ∑ ω : Fin 3, ENNReal.ofReal (weightB ω) • Measure.dirac ω

theorem μA_apply (s : Set (Fin 3)) :
    μA s = ∑ ω : Fin 3, s.indicator (fun ω => ENNReal.ofReal (weightA ω)) ω := by
  rw [μA, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  congr 1; · congr 1; · by_cases hω : (0 : Fin 3) ∈ s <;> simp [Set.indicator, hω]
             · by_cases hω : (1 : Fin 3) ∈ s <;> simp [Set.indicator, hω]
  · by_cases hω : (2 : Fin 3) ∈ s <;> simp [Set.indicator, hω]

theorem μB_apply (s : Set (Fin 3)) :
    μB s = ∑ ω : Fin 3, s.indicator (fun ω => ENNReal.ofReal (weightB ω)) ω := by
  rw [μB, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  congr 1; · congr 1; · by_cases hω : (0 : Fin 3) ∈ s <;> simp [Set.indicator, hω]
             · by_cases hω : (1 : Fin 3) ∈ s <;> simp [Set.indicator, hω]
  · by_cases hω : (2 : Fin 3) ∈ s <;> simp [Set.indicator, hω]

theorem μA_isProbability : IsProbabilityMeasure μA := by
  refine ⟨?_⟩
  rw [μA_apply]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => lawA_is_probability.1 ω)]
  rw [lawA_is_probability.2]
  simp

theorem μB_isProbability : IsProbabilityMeasure μB := by
  refine ⟨?_⟩
  rw [μB_apply]
  simp only [Set.indicator_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => lawB_is_probability.1 ω)]
  rw [lawB_is_probability.2]
  simp

theorem integral_μA (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂μA = ∑ ω : Fin 3, weightA ω * f ω := by
  have : IsProbabilityMeasure μA := μA_isProbability
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.real, μA_apply]
  simp [Set.indicator_singleton, ENNReal.toReal_ofReal (lawA_is_probability.1 ω)]

theorem integral_μB (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂μB = ∑ ω : Fin 3, weightB ω * f ω := by
  have : IsProbabilityMeasure μB := μB_isProbability
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.real, μB_apply]
  simp [Set.indicator_singleton, ENNReal.toReal_ofReal (lawB_is_probability.1 ω)]

theorem setIntegral_μA (A : Set (Fin 3)) (f : Fin 3 → ℝ) :
    ∫ ω in A, f ω ∂μA = ∑ ω : Fin 3, A.indicator (fun ω => weightA ω * f ω) ω := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := A)), integral_μA]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]

theorem setIntegral_μB (A : Set (Fin 3)) (f : Fin 3 → ℝ) :
    ∫ ω in A, f ω ∂μB = ∑ ω : Fin 3, A.indicator (fun ω => weightB ω * f ω) ω := by
  rw [← integral_indicator (MeasurableSet.of_discrete (s := A)), integral_μB]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ A <;> simp [Set.indicator, hω]

/-! Characterizations of the natural filtrations of `pathA` and `pathB`. -/

private theorem comap_const_le_bot {Ω α : Type*} [MeasurableSpace α] (c : α) :
    MeasurableSpace.comap (fun _ : Ω => c) inferInstance ≤ ⊥ := by
  rintro s ⟨t, _, rfl⟩
  by_cases hc : c ∈ t
  · simp [Set.preimage, hc]
  · simp [Set.preimage, hc]

theorem naturalFiltration_pathA_le_bot {s : ℝ} (hs : s < 0) :
    naturalFiltration pathA s ≤ ⊥ := by
  refine iSup₂_le fun u hu => ?_
  have heq : (fun ω => pathA ω u) = fun _ => (1 / 4 : ℝ) := by
    funext ω
    exact pathA_prior_before_zero ω (lt_of_le_of_lt hu hs)
  rw [heq]
  exact comap_const_le_bot (1 / 4 : ℝ)

theorem naturalFiltration_pathB_le_bot {s : ℝ} (hs : s < 0) :
    naturalFiltration pathB s ≤ ⊥ := by
  refine iSup₂_le fun u hu => ?_
  have heq : (fun ω => pathB ω u) = fun _ => (1 / 4 : ℝ) := by
    funext ω
    exact pathB_prior_before_zero ω (lt_of_le_of_lt hu hs)
  rw [heq]
  exact comap_const_le_bot (1 / 4 : ℝ)

theorem naturalFiltration_pathA_le_middle {s : ℝ} (hs : s < 1) :
    naturalFiltration pathA s ≤ MeasurableSpace.comap middleA inferInstance := by
  refine iSup₂_le fun u hu => ?_
  by_cases hu0 : u < 0
  · have heq : (fun ω => pathA ω u) = fun _ => (1 / 4 : ℝ) := by
      funext ω
      exact pathA_prior_before_zero ω hu0
    rw [heq]
    exact le_trans (comap_const_le_bot (1 / 4 : ℝ)) bot_le
  · have hu1 : u < 1 := lt_of_le_of_lt hu hs
    have heq : (fun ω => pathA ω u) = middleA := by
      funext ω
      simp [pathA, hu0, hu1]
    rw [heq]

theorem naturalFiltration_pathB_le_middle {s : ℝ} (hs : s < 1) :
    naturalFiltration pathB s ≤ MeasurableSpace.comap middleB inferInstance := by
  refine iSup₂_le fun u hu => ?_
  by_cases hu0 : u < 0
  · have heq : (fun ω => pathB ω u) = fun _ => (1 / 4 : ℝ) := by
      funext ω
      exact pathB_prior_before_zero ω hu0
    rw [heq]
    exact le_trans (comap_const_le_bot (1 / 4 : ℝ)) bot_le
  · have hu1 : u < 1 := lt_of_le_of_lt hu hs
    have heq : (fun ω => pathB ω u) = middleB := by
      funext ω
      simp [pathB, hu0, hu1]
    rw [heq]

theorem pathA_natural_martingale :
    ∀ s t, s ≤ t → t ≤ 1 → ∀ A,
      MeasurableSet[naturalFiltration pathA s] A →
        (∫ ω in A, pathA ω t ∂μA) = ∫ ω in A, pathA ω s ∂μA := by
  intro s t hst _ A hA
  by_cases hs0 : s < 0
  · have hbot : MeasurableSet[⊥] A := naturalFiltration_pathA_le_bot hs0 A hA
    rcases (MeasurableSpace.measurableSet_bot_iff.mp hbot) with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, integral_μA, pathA_expected_belief]
  · by_cases hs1 : s < 1
    · have hmid : MeasurableSet[MeasurableSpace.comap middleA inferInstance] A :=
        naturalFiltration_pathA_le_middle hs1 A hA
      rcases hmid with ⟨S, _, rfl⟩
      rw [setIntegral_μA, setIntegral_μA]
      have h12 : middleA 1 = middleA 2 := by norm_num [middleA]
      by_cases ht1 : t < 1
      · refine Finset.sum_congr rfl fun ω _ => ?_
        simp [pathA, hs0, hs1, not_lt_of_ge (le_trans (le_of_not_gt hs0) hst), ht1]
      · have h0_mem : (0 : Fin 3) ∈ middleA ⁻¹' S ↔ middleA 0 ∈ S := Iff.rfl
        have h1_mem : (1 : Fin 3) ∈ middleA ⁻¹' S ↔ middleA 1 ∈ S := Iff.rfl
        have h2_mem : (2 : Fin 3) ∈ middleA ⁻¹' S ↔ middleA 1 ∈ S := by
          simp [Set.mem_preimage, h12]
        have ht0 : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
        by_cases h0 : middleA 0 ∈ S <;> by_cases h1 : middleA 1 ∈ S
        · simp only [Fin.sum_univ_three, Set.indicator_of_mem (h0_mem.mpr h0),
            Set.indicator_of_mem (h1_mem.mpr h1), Set.indicator_of_mem (h2_mem.mpr h1),
            pathA, hs0, hs1, ht0, ht1, ite_true, ite_false, weightA, middleA, terminalA]
          norm_num
        · simp only [Fin.sum_univ_three, Set.indicator_of_mem (h0_mem.mpr h0),
            Set.indicator_of_notMem (mt h1_mem.mp h1), Set.indicator_of_notMem (mt h2_mem.mp h1),
            pathA, hs0, hs1, ht0, ht1, ite_true, ite_false, weightA, middleA, terminalA]
          norm_num
        · simp only [Fin.sum_univ_three, Set.indicator_of_notMem (mt h0_mem.mp h0),
            Set.indicator_of_mem (h1_mem.mpr h1), Set.indicator_of_mem (h2_mem.mpr h1),
            pathA, hs0, hs1, ht0, ht1, ite_true, ite_false, weightA, middleA, terminalA]
          norm_num
        · simp only [Fin.sum_univ_three, Set.indicator_of_notMem (mt h0_mem.mp h0),
            Set.indicator_of_notMem (mt h1_mem.mp h1), Set.indicator_of_notMem (mt h2_mem.mp h1),
            pathA, hs0, hs1, ht0, ht1, ite_true, ite_false, weightA, middleA, terminalA]
    · have ht1 : ¬ t < 1 := not_lt_of_ge (le_trans (le_of_not_gt hs1) hst)
      have hs0' : ¬ s < 0 := hs0
      have ht0' : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
      have heq : (fun ω => pathA ω t) = fun ω => pathA ω s := by
        funext ω
        simp [pathA, hs0', hs1, ht0', ht1]
      rw [heq]

theorem pathB_natural_martingale :
    ∀ s t, s ≤ t → t ≤ 1 → ∀ A,
      MeasurableSet[naturalFiltration pathB s] A →
        (∫ ω in A, pathB ω t ∂μB) = ∫ ω in A, pathB ω s ∂μB := by
  intro s t hst _ A hA
  by_cases hs0 : s < 0
  · have hbot : MeasurableSet[⊥] A := naturalFiltration_pathB_le_bot hs0 A hA
    rcases (MeasurableSpace.measurableSet_bot_iff.mp hbot) with rfl | rfl
    · simp
    · simp only [Measure.restrict_univ, integral_μB, pathB_expected_belief]
  · by_cases hs1 : s < 1
    · have hmid : MeasurableSet[MeasurableSpace.comap middleB inferInstance] A :=
        naturalFiltration_pathB_le_middle hs1 A hA
      rcases hmid with ⟨S, _, rfl⟩
      rw [setIntegral_μB, setIntegral_μB]
      have h12 : middleB 1 = middleB 2 := by norm_num [middleB]
      by_cases ht1 : t < 1
      · refine Finset.sum_congr rfl fun ω _ => ?_
        simp [pathB, hs0, hs1, not_lt_of_ge (le_trans (le_of_not_gt hs0) hst), ht1]
      · have h0_mem : (0 : Fin 3) ∈ middleB ⁻¹' S ↔ middleB 0 ∈ S := Iff.rfl
        have h1_mem : (1 : Fin 3) ∈ middleB ⁻¹' S ↔ middleB 1 ∈ S := Iff.rfl
        have h2_mem : (2 : Fin 3) ∈ middleB ⁻¹' S ↔ middleB 1 ∈ S := by
          simp [Set.mem_preimage, h12]
        have ht0 : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
        by_cases h0 : middleB 0 ∈ S <;> by_cases h1 : middleB 1 ∈ S
        · simp only [Fin.sum_univ_three, Set.indicator_of_mem (h0_mem.mpr h0),
            Set.indicator_of_mem (h1_mem.mpr h1), Set.indicator_of_mem (h2_mem.mpr h1),
            pathB, hs0, hs1, ht0, ht1, ite_true, ite_false, weightB, middleB, terminalB]
        · simp only [Fin.sum_univ_three, Set.indicator_of_mem (h0_mem.mpr h0),
            Set.indicator_of_notMem (mt h1_mem.mp h1), Set.indicator_of_notMem (mt h2_mem.mp h1),
            pathB, hs0, hs1, ht0, ht1, ite_true, ite_false, weightB, middleB, terminalB]
        · simp only [Fin.sum_univ_three, Set.indicator_of_notMem (mt h0_mem.mp h0),
            Set.indicator_of_mem (h1_mem.mpr h1), Set.indicator_of_mem (h2_mem.mpr h1),
            pathB, hs0, hs1, ht0, ht1, ite_true, ite_false, weightB, middleB, terminalB]
        · simp only [Fin.sum_univ_three, Set.indicator_of_notMem (mt h0_mem.mp h0),
            Set.indicator_of_notMem (mt h1_mem.mp h1), Set.indicator_of_notMem (mt h2_mem.mp h1),
            pathB, hs0, hs1, ht0, ht1, ite_true, ite_false, weightB, middleB, terminalB]
    · have ht1 : ¬ t < 1 := not_lt_of_ge (le_trans (le_of_not_gt hs1) hst)
      have hs0' : ¬ s < 0 := hs0
      have ht0' : ¬ t < 0 := not_lt_of_ge (le_trans (le_of_not_gt hs0) hst)
      have heq : (fun ω => pathB ω t) = fun ω => pathB ω s := by
        funext ω
        simp [pathB, hs0', hs1, ht0', ht1]
      rw [heq]

/-! Both laws as instances of `PaperMartingaleLaw (Fin 3)`. -/

def lawA : PaperMartingaleLaw (Fin 3) where
  μ := μA
  probability := μA_isProbability
  filtration := naturalFiltration pathA
  filtration_mono := naturalFiltration_mono pathA
  belief := pathA
  adapted := naturalFiltration_adapted pathA
  cadlag := pathA_is_cadlag
  range_unit := fun ω t ht => pathA_range_unit ω ht
  prior_before_zero := fun ω t ht => pathA_prior_before_zero ω ht
  terminal_extreme := pathA_terminal_extreme
  belief_integrable := fun _ _ => by
    haveI : IsFiniteMeasure μA := by haveI := μA_isProbability; infer_instance
    exact Integrable.of_finite
  martingale := pathA_natural_martingale
  path_integrable := fun ω => by
    have heq : Set.EqOn (fun t => h (pathA ω t)) (fun _ => (0 : ℝ)) (Set.uIoc 0 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact pathA_zero_running_cost ω t (le_of_lt ht.1) ht.2
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr heq.symm
  expected_path_cost_integrable := by
    haveI : IsFiniteMeasure μA := by haveI := μA_isProbability; infer_instance
    exact Integrable.of_finite

def lawB : PaperMartingaleLaw (Fin 3) where
  μ := μB
  probability := μB_isProbability
  filtration := naturalFiltration pathB
  filtration_mono := naturalFiltration_mono pathB
  belief := pathB
  adapted := naturalFiltration_adapted pathB
  cadlag := pathB_is_cadlag
  range_unit := fun ω t ht => pathB_range_unit ω ht
  prior_before_zero := fun ω t ht => pathB_prior_before_zero ω ht
  terminal_extreme := pathB_terminal_extreme
  belief_integrable := fun _ _ => by
    haveI : IsFiniteMeasure μB := by haveI := μB_isProbability; infer_instance
    exact Integrable.of_finite
  martingale := pathB_natural_martingale
  path_integrable := fun ω => by
    have heq : Set.EqOn (fun t => h (pathB ω t)) (fun _ => (0 : ℝ)) (Set.uIoc 0 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact pathB_zero_running_cost ω t (le_of_lt ht.1) ht.2
    exact (intervalIntegrable_const (c := (0 : ℝ))).congr heq.symm
  expected_path_cost_integrable := by
    haveI : IsFiniteMeasure μB := by haveI := μB_isProbability; infer_instance
    exact Integrable.of_finite

/-! Zero cost and optimality of both laws. -/

theorem lawA_cost_zero : lawCost lawA = 0 := by
  unfold lawCost
  have heq : ∀ ω, (∫ t in (0 : ℝ)..1, h (lawA.belief ω t)) = 0 := by
    intro ω
    have hcongr : Set.EqOn (fun t => h (pathA ω t)) (fun _ => (0 : ℝ)) (Set.uIoc 0 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact pathA_zero_running_cost ω t (le_of_lt ht.1) ht.2
    change (∫ t in (0 : ℝ)..1, h (pathA ω t)) = 0
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => hcongr ht)]
    simp
  simp [heq]

theorem lawB_cost_zero : lawCost lawB = 0 := by
  unfold lawCost
  have heq : ∀ ω, (∫ t in (0 : ℝ)..1, h (lawB.belief ω t)) = 0 := by
    intro ω
    have hcongr : Set.EqOn (fun t => h (pathB ω t)) (fun _ => (0 : ℝ)) (Set.uIoc 0 1) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact pathB_zero_running_cost ω t (le_of_lt ht.1) ht.2
    change (∫ t in (0 : ℝ)..1, h (pathB ω t)) = 0
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => hcongr ht)]
    simp
  simp [heq]

theorem lawA_is_optimal : IsOptimal lawA := by
  intro Ω' _ Q
  rw [lawA_cost_zero]
  exact every_paper_law_has_nonnegative_cost Q

theorem lawB_is_optimal : IsOptimal lawB := by
  intro Ω' _ Q
  rw [lawB_cost_zero]
  exact every_paper_law_has_nonnegative_cost Q

/-! Distinct push-forward laws at time `1/2` and on path space. -/

theorem lawA_pushforward_half_atom :
    (Measure.map (fun ω => lawA.belief ω (1 / 2)) lawA.μ) {(1 / 2 : ℝ)} =
      ENNReal.ofReal (1 / 2) := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  change μA ((fun ω => pathA ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)}) = ENNReal.ofReal (1 / 2)
  rw [μA_apply]
  have h0 : (0 : Fin 3) ∉ (fun ω => pathA ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathA, middleA]; norm_num
  have h1 : (1 : Fin 3) ∈ (fun ω => pathA ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathA, middleA]; norm_num
  have h2 : (2 : Fin 3) ∈ (fun ω => pathA ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathA, middleA]; norm_num
  rw [Fin.sum_univ_three]
  simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2, zero_add]
  rw [← ENNReal.ofReal_add (by norm_num [weightA]) (by norm_num [weightA])]
  norm_num [weightA]

theorem lawB_pushforward_half_atom :
    (Measure.map (fun ω => lawB.belief ω (1 / 2)) lawB.μ) {(1 / 2 : ℝ)} = 0 := by
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  change μB ((fun ω => pathB ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)}) = 0
  rw [μB_apply]
  have h0 : (0 : Fin 3) ∉ (fun ω => pathB ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathB, middleB]; norm_num
  have h1 : (1 : Fin 3) ∉ (fun ω => pathB ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathB, middleB]; norm_num
  have h2 : (2 : Fin 3) ∉ (fun ω => pathB ω (1 / 2)) ⁻¹' {(1 / 2 : ℝ)} := by
    simp [pathB, middleB]; norm_num
  rw [Fin.sum_univ_three]
  simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
    add_zero]

theorem pushforward_half_laws_ne :
    Measure.map (fun ω => lawA.belief ω (1 / 2)) lawA.μ ≠
      Measure.map (fun ω => lawB.belief ω (1 / 2)) lawB.μ := by
  intro heq
  have h := congr_arg (fun ν : Measure ℝ => ν {(1 / 2 : ℝ)}) heq
  rw [lawA_pushforward_half_atom, lawB_pushforward_half_atom] at h
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact ne_of_gt hpos h

theorem pushforward_path_laws_ne :
    Measure.map lawA.belief lawA.μ ≠ Measure.map lawB.belief lawB.μ := by
  intro heq
  have heval : Measurable (fun f : ℝ → ℝ => f (1 / 2)) := measurable_pi_apply (1 / 2)
  have hmap := congr_arg (Measure.map (fun f : ℝ → ℝ => f (1 / 2))) heq
  rw [Measure.map_map heval Measurable.of_discrete,
    Measure.map_map heval Measurable.of_discrete] at hmap
  exact pushforward_half_laws_ne hmap

/-! Continuity and Isaacs' min-max equality for the game. -/

theorem payoff0_continuous : Continuous (fun q : ℝ × ℝ => payoff0 q.1 q.2) := by
  unfold payoff0
  fun_prop

theorem payoff1_continuous : Continuous (fun q : ℝ × ℝ => payoff1 q.1 q.2) := by
  unfold payoff1
  fun_prop

theorem saddle_implies_min_max {α β : Type*} {U : Set α} {V : Set β}
    {f : α → β → ℝ} {u₀ : α} {v₀ : β} {val : ℝ}
    (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∈ V)
    (hmin : ∀ u ∈ U, val ≤ f u v₀)
    (hmax : ∀ v ∈ V, f u₀ v ≤ val)
    (hbdd_above : ∀ u ∈ U, BddAbove (f u '' V))
    (hbdd_below : ∀ v ∈ V, BddBelow ((fun u => f u v) '' U)) :
    IsLeast ((fun u => sSup (f u '' V)) '' U) val ∧
      IsGreatest ((fun v => sInf ((fun u => f u v) '' U)) '' V) val := by
  have hval_eq : f u₀ v₀ = val := le_antisymm (hmax v₀ hv₀) (hmin u₀ hu₀)
  constructor
  · refine ⟨⟨u₀, hu₀, ?_⟩, ?_⟩
    · apply le_antisymm
      · exact csSup_le ⟨f u₀ v₀, v₀, hv₀, rfl⟩ fun _ ⟨v, hv, hfv⟩ => hfv ▸ hmax v hv
      · exact hval_eq ▸ le_csSup (hbdd_above u₀ hu₀) ⟨v₀, hv₀, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact le_trans (hmin u hu) (le_csSup (hbdd_above u hu) ⟨v₀, hv₀, rfl⟩)
  · refine ⟨⟨v₀, hv₀, ?_⟩, ?_⟩
    · apply le_antisymm
      · exact hval_eq ▸ csInf_le (hbdd_below v₀ hv₀) ⟨u₀, hu₀, rfl⟩
      · exact le_csInf ⟨f u₀ v₀, u₀, hu₀, rfl⟩ fun _ ⟨u, hu, hfu⟩ => hfu ▸ hmin u hu
    · rintro _ ⟨v, hv, rfl⟩
      exact le_trans (csInf_le (hbdd_below v hv) ⟨u₀, hu₀, rfl⟩) (hmax v hv)

theorem game_isaacs_equality (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsLeast
      ((fun u => sSup (weightedPayoff p u '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1) (h p) ∧
    IsGreatest
      ((fun v => sInf ((fun u => weightedPayoff p u v) '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1)
      (h p) := by
  apply saddle_implies_min_max hp hp
  · intro u hu
    exact (saddle_certificate p u p hp.1 hp.2 hu.1 hu.2 hp.1 hp.2).2
  · intro v hv
    exact (saddle_certificate p p v hp.1 hp.2 hp.1 hp.2 hv.1 hv.2).1
  · intro u _
    have hcont : Continuous (fun v : ℝ => weightedPayoff p u v) := by
      unfold weightedPayoff payoff0 payoff1
      fun_prop
    exact (isCompact_Icc.image hcont).bddAbove
  · intro v _
    have hcont : Continuous (fun u : ℝ => weightedPayoff p u v) := by
      unfold weightedPayoff payoff0 payoff1
      fun_prop
    exact (isCompact_Icc.image hcont).bddBelow

/-! `h` is affine on no interval of positive length in `[0, 1]`. -/

theorem h_not_affine_on_interval (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ ∃ m c : ℝ, ∀ p ∈ Set.Icc a b, h p = m * p + c := by
  rintro ⟨m, c, haff⟩
  let d : ℝ := (b - a) / 4
  have hd : 0 < d := by dsimp [d]; linarith
  have h0 : h a = m * a + c := haff a ⟨le_rfl, le_of_lt hab⟩
  have h1 : h (a + d) = m * (a + d) + c := haff (a + d) ⟨by linarith, by dsimp [d]; linarith⟩
  have h2 : h (a + 2 * d) = m * (a + 2 * d) + c :=
    haff (a + 2 * d) ⟨by linarith, by dsimp [d]; linarith⟩
  have h3 : h (a + 3 * d) = m * (a + 3 * d) + c :=
    haff (a + 3 * d) ⟨by linarith, by dsimp [d]; linarith⟩
  have h4 : h (a + 4 * d) = m * (a + 4 * d) + c :=
    haff (a + 4 * d) ⟨by linarith, by dsimp [d]; linarith⟩
  have hdiff_zero :
      h (a + 4 * d) - 4 * h (a + 3 * d) + 6 * h (a + 2 * d) - 4 * h (a + d) + h a = 0 := by
    rw [h0, h1, h2, h3, h4]
    ring
  have hdiff_val :
      h (a + 4 * d) - 4 * h (a + 3 * d) + 6 * h (a + 2 * d) - 4 * h (a + d) + h a =
        -96 * d ^ 4 := by
    simp [h]
    ring
  have hneg : -96 * d ^ 4 < 0 := by nlinarith [pow_pos hd 4]
  linarith

/-! Combined main theorem answering Cardaliaguet–Rainer (2009), question (b), in the negative. -/

theorem cardaliaguet_rainer_question_b :
    Continuous (fun q : ℝ × ℝ => payoff0 q.1 q.2) ∧
    Continuous (fun q : ℝ × ℝ => payoff1 q.1 q.2) ∧
    IsCompact (Set.Icc (0 : ℝ) 1) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      IsLeast
        ((fun u => sSup (weightedPayoff p u '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1) (h p) ∧
      IsGreatest
        ((fun v => sInf ((fun u => weightedPayoff p u v) '' Set.Icc (0 : ℝ) 1)) '' Set.Icc (0 : ℝ) 1)
        (h p)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h p) ∧
    (∀ p, h p = 0 ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1) ∧
    (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ¬ ∃ m c : ℝ, ∀ p ∈ Set.Icc a b, h p = m * p + c) ∧
    lawCost lawA = 0 ∧
    lawCost lawB = 0 ∧
    IsOptimal lawA ∧
    IsOptimal lawB ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : PaperMartingaleLaw Ω),
      (∀ t ≤ 1, (∫ ω, P.belief ω t ∂P.μ) = 1 / 4) ∧ 0 ≤ lawCost P) ∧
    (Measure.map (fun ω => lawA.belief ω (1 / 2)) lawA.μ) {(1 / 2 : ℝ)} =
      ENNReal.ofReal (1 / 2) ∧
    (Measure.map (fun ω => lawB.belief ω (1 / 2)) lawB.μ) {(1 / 2 : ℝ)} = 0 ∧
    Measure.map (fun ω => lawA.belief ω (1 / 2)) lawA.μ ≠
      Measure.map (fun ω => lawB.belief ω (1 / 2)) lawB.μ ∧
    Measure.map lawA.belief lawA.μ ≠ Measure.map lawB.belief lawB.μ :=
  ⟨payoff0_continuous,
   payoff1_continuous,
   isCompact_Icc,
   game_isaacs_equality,
   fun p hp => h_nonnegative_on_unit p hp.1 hp.2,
   h_zeros,
   h_not_affine_on_interval,
   lawA_cost_zero,
   lawB_cost_zero,
   lawA_is_optimal,
   lawB_is_optimal,
   fun P => ⟨fun _ ht => expected_belief_eq_prior P ht, every_paper_law_has_nonnegative_cost P⟩,
   lawA_pushforward_half_atom,
   lawB_pushforward_half_atom,
   pushforward_half_laws_ne,
   pushforward_path_laws_ne⟩

#print axioms cardaliaguet_rainer_question_b
