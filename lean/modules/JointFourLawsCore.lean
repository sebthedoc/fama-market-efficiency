/-
Universal superadditivity of the joint floor (Theorem C, C1–C5 algebra, of
the monograph), in units `V_I = 1`, so `V_IV = β`.

What is formalised is the *algebra of the closed form*: `y > 1` is the root of
`(y - 1/y)^3 = 4β` and `V_J = y(y²+3)/4`. The economic derivation of this closed form
(Theorem C1) is not formalised here.

Remark. The rounded bound `V_J ≤ 1.905 (1+β)` does not hold (`not_VJ_le_1905`). The sharp constant is
`ystar = 1.9051661…`, the root in `(1,∞)` of `y^3 = (y^2-1)^2`.
-/
import Mathlib

namespace JointFourLaws

open Set

/-- Joint floor in units of the information floor. -/
noncomputable def VJ (y : ℝ) : ℝ := y * (y ^ 2 + 3) / 4

/-- Capacity floor in units of the information floor. -/
noncomputable def betaOf (y : ℝ) : ℝ := (y - 1 / y) ^ 3 / 4

/-! ### The parametrisation `β ↔ y` -/

lemma sub_inv_pos {y : ℝ} (hy : 1 < y) : 0 < y - 1 / y := by
  have : 1 / y < 1 := by rw [div_lt_one (by linarith)]; exact hy
  linarith

lemma sub_inv_strictMonoOn : StrictMonoOn (fun y : ℝ => y - 1 / y) (Ioi 0) := by
  intro a ha b _ hab
  have := one_div_lt_one_div_of_lt ha hab
  simp only; linarith

lemma betaOf_strictMonoOn : StrictMonoOn betaOf (Ioi 0) := by
  intro a ha b hb hab
  have h := sub_inv_strictMonoOn ha hb hab
  have h3 : (a - 1 / a) ^ 3 < (b - 1 / b) ^ 3 := (Odd.strictMono_pow (by decide)) h
  unfold betaOf; linarith

lemma betaOf_pos {y : ℝ} (hy : 1 < y) : 0 < betaOf y := by
  have := pow_pos (sub_inv_pos hy) 3
  unfold betaOf; linarith

/-- For every `β > 0` there is exactly one `y > 1` with `(y - 1/y)^3 = 4β`. -/
theorem existsUnique_y {β : ℝ} (hβ : 0 < β) :
    ∃! y : ℝ, 1 < y ∧ (y - 1 / y) ^ 3 = 4 * β := by
  set z : ℝ := (4 * β) ^ ((3 : ℕ)⁻¹ : ℝ) with hz
  have hz0 : 0 < z := Real.rpow_pos_of_pos (by linarith) _
  have hz3 : z ^ 3 = 4 * β := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  set w : ℝ := Real.sqrt (z ^ 2 + 4) with hw
  have hw2 : w ^ 2 = z ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : 2 ≤ w := by nlinarith
  set y : ℝ := (z + w) / 2 with hy
  have hy1 : 1 < y := by rw [hy]; linarith
  have hyz : y - 1 / y = z := by
    have hy0 : y ≠ 0 := by positivity
    field_simp
    rw [hy]; linear_combination hw2 / 4
  refine ⟨y, ⟨hy1, by rw [hyz, hz3]⟩, ?_⟩
  rintro y' ⟨hy', h'⟩
  have e : betaOf y' = betaOf y := by unfold betaOf; rw [h', hyz, hz3]
  exact betaOf_strictMonoOn.injOn (show (0:ℝ) < y' by linarith)
    (show (0:ℝ) < y by linarith) e

/-! ### The sharp constant `ystar` -/

/-- `(y^2-1)^2 / y^3`, written as a product of two increasing positive factors. -/
noncomputable def h (y : ℝ) : ℝ := (y - 1 / y) * (1 - 1 / y ^ 2)

lemma h_eq {y : ℝ} (hy : y ≠ 0) : h y = (y ^ 2 - 1) ^ 2 / y ^ 3 := by
  unfold h; field_simp

lemma h_strictMonoOn : StrictMonoOn h (Ici 1) := by
  intro a ha b _ hab
  have ha1 : (1:ℝ) ≤ a := ha
  have ha0 : (0:ℝ) < a := by linarith
  have h1 : a - 1 / a < b - 1 / b :=
    sub_inv_strictMonoOn ha0 (show (0:ℝ) < b by linarith) hab
  have h2 : 1 - 1 / a ^ 2 < 1 - 1 / b ^ 2 := by
    have : 1 / b ^ 2 < 1 / a ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hab ha0.le two_ne_zero)
    linarith
  have h3 : 0 ≤ a - 1 / a := by
    have : 1 / a ≤ 1 := by rw [div_le_one ha0]; exact ha1
    linarith
  have h4 : 0 ≤ 1 - 1 / a ^ 2 := by
    have : 1 / a ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ ha1
    linarith
  exact mul_lt_mul'' h1 h2 h3 h4

lemma cubic_pos_iff {y : ℝ} (hy : 0 < y) : 0 < y ^ 3 - (y ^ 2 - 1) ^ 2 ↔ h y < 1 := by
  rw [h_eq hy.ne', div_lt_one (by positivity), sub_pos]

lemma ystar_exists :
    ∃ y ∈ Ioo (1.90516 : ℝ) 1.90517, y ^ 3 = (y ^ 2 - 1) ^ 2 := by
  have hc : ContinuousOn (fun y : ℝ => y ^ 3 - (y ^ 2 - 1) ^ 2) (Icc 1.90516 1.90517) := by
    fun_prop
  have := intermediate_value_Ioo' (by norm_num : (1.90516:ℝ) ≤ 1.90517) hc
  have h0 : (0:ℝ) ∈ Ioo ((1.90517:ℝ) ^ 3 - ((1.90517:ℝ) ^ 2 - 1) ^ 2)
      ((1.90516:ℝ) ^ 3 - ((1.90516:ℝ) ^ 2 - 1) ^ 2) := by
    constructor <;> norm_num
  obtain ⟨y, hy, e⟩ := this h0
  exact ⟨y, hy, sub_eq_zero.mp e⟩

/-- The root of `y^3 = (y^2-1)^2` in `(1,∞)`. -/
noncomputable def ystar : ℝ := Classical.choose ystar_exists

lemma ystar_mem : ystar ∈ Ioo (1.90516 : ℝ) 1.90517 := (Classical.choose_spec ystar_exists).1

lemma ystar_eq : ystar ^ 3 = (ystar ^ 2 - 1) ^ 2 := (Classical.choose_spec ystar_exists).2

lemma one_lt_ystar : 1 < ystar := lt_trans (by norm_num) ystar_mem.1

lemma h_ystar : h ystar = 1 := by
  have h0 : ystar ≠ 0 := (lt_trans one_pos one_lt_ystar).ne'
  rw [h_eq h0, ← ystar_eq, div_self (pow_ne_zero 3 h0)]

/-- `ystar` is the only root in `(1,∞)`. -/
theorem ystar_unique {y : ℝ} (hy : 1 < y) (e : y ^ 3 = (y ^ 2 - 1) ^ 2) : y = ystar := by
  have h0 : y ≠ 0 := by positivity
  have : h y = h ystar := by rw [h_ystar, h_eq h0, ← e, div_self (pow_ne_zero 3 h0)]
  exact h_strictMonoOn.injOn (le_of_lt hy) (le_of_lt one_lt_ystar) this

/-! ### The compounding ratio `V_J / (1 + β)` -/

noncomputable def ratio (y : ℝ) : ℝ :=
  y ^ 4 * (y ^ 2 + 3) / (4 * y ^ 3 + (y ^ 2 - 1) ^ 3)

lemma den_pos {y : ℝ} (hy : 1 ≤ y) : 0 < 4 * y ^ 3 + (y ^ 2 - 1) ^ 3 := by
  have h1 : 0 ≤ y ^ 2 - 1 := by nlinarith
  have : 0 < y := by linarith
  positivity

lemma ratio_eq {y : ℝ} (hy : 1 ≤ y) : VJ y / (1 + betaOf y) = ratio y := by
  have h0 : y ≠ 0 := by positivity
  have hd := (den_pos hy).ne'
  have e : 1 + betaOf y = (4 * y ^ 3 + (y ^ 2 - 1) ^ 3) / (4 * y ^ 3) := by
    unfold betaOf; field_simp
  rw [e]; unfold VJ ratio; field_simp

lemma ratio_hasDerivAt {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt ratio (12 * y ^ 3 * (y ^ 2 + 1) * (y ^ 3 - (y ^ 2 - 1) ^ 2)
      / (4 * y ^ 3 + (y ^ 2 - 1) ^ 3) ^ 2) y := by
  have hN := (hasDerivAt_pow 4 y).mul ((hasDerivAt_pow 2 y).add_const 3)
  have hD := ((hasDerivAt_pow 3 y).const_mul 4).add
    (((hasDerivAt_pow 2 y).sub_const 1).pow 3)
  have := hN.div hD (den_pos hy).ne'
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  congr 1
  push_cast
  ring

lemma ratio_continuousOn : ContinuousOn ratio (Ici 1) := fun _ hy =>
  (ratio_hasDerivAt hy).continuousAt.continuousWithinAt

lemma ratio_strictMonoOn : StrictMonoOn ratio (Icc 1 ystar) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (ratio_continuousOn.mono Icc_subset_Ici_self) fun y hy => ?_
  rw [interior_Icc] at hy
  have hy0 : 0 < y := by linarith [hy.1]
  rw [(ratio_hasDerivAt hy.1.le).deriv]
  have hlt : h y < 1 := h_ystar ▸ h_strictMonoOn hy.1.le one_lt_ystar.le hy.2
  have := (cubic_pos_iff hy0).mpr hlt
  have := pow_pos (den_pos hy.1.le) 2
  positivity

lemma ratio_strictAntiOn : StrictAntiOn ratio (Ici ystar) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (ratio_continuousOn.mono (Ici_subset_Ici.mpr one_lt_ystar.le)) fun y hy => ?_
  rw [interior_Ici] at hy
  have hy' : ystar < y := hy
  have hy1 : 1 ≤ y := (one_lt_ystar.trans hy').le
  have hy0 : 0 < y := by linarith
  rw [(ratio_hasDerivAt hy1).deriv]
  have hgt : 1 < h y := h_ystar ▸ h_strictMonoOn one_lt_ystar.le hy1 hy'
  have hneg : y ^ 3 - (y ^ 2 - 1) ^ 2 < 0 := by
    rw [h_eq hy0.ne', one_lt_div (by positivity)] at hgt
    linarith
  have := pow_pos (den_pos hy1) 2
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) this

lemma ratio_ystar : ratio ystar = ystar := by
  unfold ratio
  rw [div_eq_iff (den_pos one_lt_ystar.le).ne']
  linear_combination (ystar * (ystar ^ 2 - 1)) * ystar_eq

lemma ratio_le_ystar {y : ℝ} (hy : 1 ≤ y) : ratio y ≤ ystar := by
  rw [← ratio_ystar]
  rcases le_total y ystar with hle | hge
  · exact ratio_strictMonoOn.monotoneOn ⟨hy, hle⟩ ⟨one_lt_ystar.le, le_rfl⟩ hle
  · exact ratio_strictAntiOn.antitoneOn self_mem_Ici hge hge

lemma ratio_eq_ystar_iff {y : ℝ} (hy : 1 ≤ y) : ratio y = ystar ↔ y = ystar := by
  refine ⟨fun e => ?_, fun e => e ▸ ratio_ystar⟩
  rcases lt_trichotomy y ystar with hlt | heq | hgt
  · have := ratio_strictMonoOn ⟨hy, hlt.le⟩ ⟨one_lt_ystar.le, le_rfl⟩ hlt
    rw [ratio_ystar] at this; exact absurd e this.ne
  · exact heq
  · have := ratio_strictAntiOn self_mem_Ici hgt.le hgt
    rw [ratio_ystar] at this; exact absurd e this.ne

/-! ### Main results -/

/-- (C2) The superadditivity gap in closed form. -/
theorem gap_eq {y : ℝ} (hy : y ≠ 0) :
    VJ y - (1 + betaOf y) = (y - 1) * (6 * y ^ 3 + 2 * y ^ 2 - y - 1) / (4 * y ^ 3) := by
  unfold VJ betaOf; field_simp; ring

/-- Strict superadditivity: `1 + β < V_J`. -/
theorem one_add_beta_lt_VJ {y : ℝ} (hy : 1 < y) : 1 + betaOf y < VJ y := by
  have h0 : 0 < y := by linarith
  have h1 : 0 < 6 * y ^ 3 + 2 * y ^ 2 - y - 1 := by
    nlinarith [pow_pos h0 3, pow_lt_pow_left₀ hy zero_le_one (three_ne_zero),
      pow_lt_pow_left₀ hy zero_le_one (two_ne_zero)]
  have : 0 < VJ y - (1 + betaOf y) := by
    rw [gap_eq h0.ne']
    exact div_pos (mul_pos (by linarith) h1) (by positivity)
  linarith

/-- Sharp upper bound: `V_J ≤ ystar (1 + β)`. -/
theorem VJ_le_ystar {y : ℝ} (hy : 1 < y) : VJ y ≤ ystar * (1 + betaOf y) := by
  have hb : 0 < 1 + betaOf y := by linarith [betaOf_pos hy]
  rw [← div_le_iff₀ hb, ratio_eq hy.le]
  exact ratio_le_ystar hy.le

/-- Equality holds at `y = ystar` only. -/
theorem VJ_eq_ystar_iff {y : ℝ} (hy : 1 < y) :
    VJ y = ystar * (1 + betaOf y) ↔ y = ystar := by
  have hb : 0 < 1 + betaOf y := by linarith [betaOf_pos hy]
  rw [← div_eq_iff hb.ne', ratio_eq hy.le]
  exact ratio_eq_ystar_iff hy.le

/-- **Universal superadditivity theorem**: for every `β > 0` and the `y > 1` solving
`(y - 1/y)^3 = 4β`, `1 + β ≤ V_J ≤ ystar (1+β) < 1.90517 (1+β)`. -/
theorem universal_superadditivity {β y : ℝ} (hβ : 0 < β) (hy : 1 < y)
    (e : (y - 1 / y) ^ 3 = 4 * β) :
    1 + β ≤ VJ y ∧ VJ y ≤ ystar * (1 + β) ∧ VJ y < 1.90517 * (1 + β) := by
  have hb : betaOf y = β := by unfold betaOf; rw [e]; ring
  subst hb
  have h2 := VJ_le_ystar hy
  refine ⟨(one_add_beta_lt_VJ hy).le, h2, h2.trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right ystar_mem.2 (by linarith)

/-- The constant `1.905` is too small: an explicit counterexample at `y = 1.905`. -/
theorem not_VJ_le_1905 :
    ¬ ∀ β y : ℝ, 0 < β → 1 < y → (y - 1 / y) ^ 3 = 4 * β → VJ y ≤ 1.905 * (1 + β) := by
  intro H
  have := H (betaOf 1.905) 1.905 (betaOf_pos (by norm_num)) (by norm_num)
    (by unfold betaOf; ring)
  unfold VJ betaOf at this
  norm_num at this

/-- The bound is attained: `β⋆ = (ystar - 1/ystar)^3/4`. -/
theorem attained :
    0 < betaOf ystar ∧ VJ ystar = ystar * (1 + betaOf ystar) :=
  ⟨betaOf_pos one_lt_ystar, (VJ_eq_ystar_iff one_lt_ystar).mpr rfl⟩

/-! ### (C5) The crossover `β = 16/(5√5)` -/

lemma betaOf_sqrt_five : betaOf (Real.sqrt 5) = 16 / (5 * Real.sqrt 5) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 5 ≠ 0 := by positivity
  have e : Real.sqrt 5 - 1 / Real.sqrt 5 = 4 / Real.sqrt 5 := by
    field_simp; rw [h5]; norm_num
  unfold betaOf
  rw [e]; field_simp; rw [h5]; ring

lemma one_lt_sqrt_five : (1:ℝ) < Real.sqrt 5 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

/-- `y < √5` iff `β < 16/(5√5)`, and likewise for equality. -/
theorem crossover {y : ℝ} (hy : 1 < y) :
    (y < Real.sqrt 5 ↔ betaOf y < 16 / (5 * Real.sqrt 5)) ∧
    (y = Real.sqrt 5 ↔ betaOf y = 16 / (5 * Real.sqrt 5)) := by
  have hy0 : y ∈ Ioi (0:ℝ) := show (0:ℝ) < y by linarith
  have h50 : Real.sqrt 5 ∈ Ioi (0:ℝ) := show (0:ℝ) < Real.sqrt 5 by positivity
  rw [← betaOf_sqrt_five]
  exact ⟨(betaOf_strictMonoOn.lt_iff_lt hy0 h50).symm,
    (betaOf_strictMonoOn.injOn.eq_iff hy0 h50).symm⟩

/-- Economic reading: with `s_J = y` and `g_J = y(y²-1)/4`, information is the larger wedge
(`g_J < s_J`) iff `β < 16/(5√5)`. -/
theorem information_wedge_larger_iff {y : ℝ} (hy : 1 < y) :
    y * (y ^ 2 - 1) / 4 < y ↔ betaOf y < 16 / (5 * Real.sqrt 5) := by
  have h0 : 0 < y := by linarith
  rw [← (crossover hy).1, Real.lt_sqrt h0.le]
  constructor
  · intro H
    have : y * (y ^ 2 - 5) < 0 := by linarith
    have := neg_of_mul_neg_right this h0.le
    linarith
  · intro H
    have := mul_neg_of_pos_of_neg h0 (show y ^ 2 - 5 < 0 by linarith)
    linarith

/-- Consistency of the wedges: `s_J + g_J = V_J`. -/
theorem wedges_sum (y : ℝ) : y + y * (y ^ 2 - 1) / 4 = VJ y := by unfold VJ; ring

/-! ### Dimensional form -/

/-- With floors `V_I > 0`, `V_IV > 0`, `β = V_IV/V_I`, `V_J = V_I · y(y²+3)/4`. -/
theorem superadditivity_dimensional {VI VIV y : ℝ} (hI : 0 < VI) (hIV : 0 < VIV)
    (hy : 1 < y) (e : (y - 1 / y) ^ 3 = 4 * (VIV / VI)) :
    VI + VIV ≤ VI * VJ y ∧ VI * VJ y ≤ ystar * (VI + VIV) := by
  obtain ⟨h1, h2, _⟩ := universal_superadditivity (div_pos hIV hI) hy e
  have s : VI * (1 + VIV / VI) = VI + VIV := by field_simp
  refine ⟨s ▸ mul_le_mul_of_nonneg_left h1 hI.le, ?_⟩
  have := mul_le_mul_of_nonneg_left h2 hI.le
  rwa [mul_left_comm, s] at this

end JointFourLaws

#print axioms JointFourLaws.existsUnique_y
#print axioms JointFourLaws.ystar_unique
#print axioms JointFourLaws.gap_eq
#print axioms JointFourLaws.universal_superadditivity
#print axioms JointFourLaws.superadditivity_dimensional
#print axioms JointFourLaws.not_VJ_le_1905
#print axioms JointFourLaws.attained
#print axioms JointFourLaws.VJ_eq_ystar_iff
#print axioms JointFourLaws.crossover
#print axioms JointFourLaws.information_wedge_larger_iff
