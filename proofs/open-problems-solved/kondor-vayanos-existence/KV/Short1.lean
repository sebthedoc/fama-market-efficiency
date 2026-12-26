import KV.StatementU
import KV.Unique2

/-!
# Short-lived hedgers, part 1: `A > 0`, and the passage to `w`

UNIQUE.md, Sections 1, 2 and 6. Existence of a solution is Theorem 1 of Kondor and Vayanos; here only
uniqueness. The lemmas up to `y_anti` repeat those of `NotMono1` and `Unique1` for `IsShortSolution`.
-/

open Set Filter Topology

noncomputable section

namespace KV
namespace Short

/-- What is used of a solution with short-lived hedgers, in the variable `y`. -/
structure SS (p : Params) (w v a P : ℝ → ℝ) : Prop where
  dw : ∀ y, HasDerivAt w (v y) y
  dv : ∀ y, HasDerivAt v (a y) y
  v_neg : ∀ y, v y < 0
  w_top : Tendsto w atTop (𝓝 0)
  P_eq : ∀ y, P y = 1 / p.α - v y
  eqW : ∀ y, p.S / (2 * P y ^ 2) * (a y + v y) + (p.ρ - p.r) * v y - p.r * w y
    + Real.exp (-y / p.γ) = 0

section
variable {p : Params} {q : ℝ → ℝ} (hs : p.IsShortSolution q)
include hs

lemma dq {v : ℝ} (hv : 0 < v) : HasDerivAt q (deriv q v) v :=
  ((hs.q_smooth.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hv)).hasDerivAt

lemma dA {v : ℝ} (hv : 0 < v) : HasDerivAt (p.A q) (deriv (p.A q) v) v := by
  have h1 := (hasDerivAt_const v p.γ).div (hasDerivAt_id v) hv.ne'
  have h2 := (dd_of hs.q_smooth hv).div (dq hs hv) (hs.q_pos v hv).ne'
  exact (h1.sub h2).differentiableAt.hasDerivAt

lemma dy {v : ℝ} (hv : 0 < v) : HasDerivAt (yOf p q) (-p.A q v) v := by
  have h := ((dq hs hv).log (hs.q_pos v hv).ne').sub ((Real.hasDerivAt_log hv.ne').const_mul p.γ)
  refine h.congr_deriv ?_
  unfold Params.A; ring

lemma y_top : Tendsto (yOf p q) atTop atBot := by
  obtain ⟨b, hb, h⟩ := hs.q_top
  have h1 := (Real.continuousAt_log hb.ne').tendsto.comp h
  have h2 : Tendsto (fun v => -(p.γ * Real.log v)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop p.γ_pos)
  exact (h1.add_atBot h2).congr fun v => by simp only [Function.comp, yOf]; ring

lemma y_zero : Tendsto (yOf p q) (𝓝[>] 0) atTop := by
  obtain ⟨a, ha, h⟩ := hs.A_zero
  have h1 := h.eventually (lt_mem_nhds (half_lt_self ha))
  obtain ⟨v₀, hv₀, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have hv₀' : (0:ℝ) < v₀ := hv₀
  set v₁ := v₀ / 2 with hv₁
  have h10 : 0 < v₁ := by positivity
  have h11 : v₁ < v₀ := by linarith
  have key : ∀ v ∈ Ioo 0 v₁, yOf p q v₁ + a / 2 * Real.log v₁ - a / 2 * Real.log v ≤ yOf p q v := by
    intro v hv
    have hd : ∀ s, 0 < s → HasDerivAt (fun s => yOf p q s + a / 2 * Real.log s)
        (-p.A q s + a / 2 * s⁻¹) s := fun s h =>
      (dy hs h).add ((Real.hasDerivAt_log h.ne').const_mul _)
    obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope _ _ hv.2
      (fun s h => (hd s (hv.1.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun s h => hd s (hv.1.trans h.1))
    have hs0 : 0 < s := hv.1.trans hs1.1
    have h3 : a / 2 < p.A q s * s := h2 ⟨hs0, hs1.2.trans h11⟩
    have h4 : a / 2 * s⁻¹ < p.A q s := by rw [← div_eq_mul_inv, div_lt_iff₀ hs0]; exact h3
    have h5 : 0 < v₁ - v := by linarith [hv.2]
    have h6 : (yOf p q v₁ + a / 2 * Real.log v₁ - (yOf p q v + a / 2 * Real.log v)) / (v₁ - v) < 0 := by
      rw [← hse]; linarith
    rw [div_lt_iff₀ h5, zero_mul] at h6
    linarith
  have h7 : Tendsto (fun v => yOf p q v₁ + a / 2 * Real.log v₁ - a / 2 * Real.log v)
      (𝓝[>] 0) atTop := by
    have := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (half_pos ha))
    exact (tendsto_atTop_add_const_left _ (yOf p q v₁ + a / 2 * Real.log v₁)
      (tendsto_neg_atBot_atTop.comp this)).congr fun v => by simp only [Function.comp]; ring
  refine tendsto_atTop_mono' _ ?_ h7
  filter_upwards [Ioo_mem_nhdsGT h10] with v hv using key v hv

lemma y_surj (y : ℝ) : ∃ v, 0 < v ∧ yOf p q v = y := by
  obtain ⟨a, h1, ha⟩ := (((y_zero hs).eventually_ge_atTop y).and self_mem_nhdsWithin).exists
  obtain ⟨b, h2, hb⟩ := (((y_top hs).eventually_le_atBot y).and (eventually_ge_atTop a)).exists
  have ha' : (0:ℝ) < a := ha
  obtain ⟨v, hv, h3⟩ := intermediate_value_Icc' hb
    (fun s h => (dy hs (ha'.trans_le h.1)).continuousAt.continuousWithinAt) ⟨h2, h1⟩
  exact ⟨v, ha'.trans_le hv.1, h3⟩

/-- At a zero of `A`, `A' < 0`. -/
lemma dA_neg {v : ℝ} (hv : 0 < v) (h0 : p.A q v = 0) : deriv (p.A q) v < 0 := by
  have h := hs.eq26 v hv
  have hz : 0 < p.z := by
    have := p.α_pos; have := p.S_pos; have := sub_pos.mpr p.r_lt_ρ
    unfold Params.z; positivity
  unfold Params.Eq26 at h
  rw [h0, deriv_const] at h
  have h2 : 0 < (p.α + 0 - 0) ^ 2 := by have := p.α_pos; simp only [add_zero, sub_zero]; positivity
  have h3 : p.z * deriv (p.A q) v / (p.α + 0 - 0) ^ 2 = -1 := by
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_sub] at h ⊢
    linarith
  rw [div_eq_iff h2.ne'] at h3
  by_contra hc
  push Not at hc
  have := mul_nonneg hz.le hc
  linarith

/-- `A > 0` for every solution with short-lived hedgers. -/
theorem A_pos {v : ℝ} (hv : 0 < v) : 0 < p.A q v := by
  by_contra hc
  push Not at hc
  -- a point `a ≥ v` with `A a < 0`
  obtain ⟨a, ha, hneg⟩ : ∃ a, 0 < a ∧ p.A q a < 0 := by
    rcases lt_or_eq_of_le hc with h | h
    · exact ⟨v, hv, h⟩
    · have h1 := sign_of_deriv_pos (g := fun t => -p.A q t) (dA hs hv).neg
        (neg_pos.mpr (dA_neg hs hv h)) (by simp [h])
      obtain ⟨t, ht1, ht2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi v))).exists
      have ht2' : v < t := ht2
      exact ⟨t, hv.trans ht2', by linarith [ht1.1 ht2']⟩
  have hall := stay_pos (G := fun t => -p.A q t) (a := a)
    (fun t ht => ((dA hs (ha.trans_le ht)).continuousAt.neg).continuousWithinAt) (by linarith)
    (fun y hy h0 _ => ⟨_, neg_pos.mpr (dA_neg hs (ha.trans hy) (by linarith)),
      (dA hs (ha.trans hy)).neg⟩)
  obtain ⟨t, h1, h2⟩ := (((y_top hs).eventually_lt_atBot (yOf p q a)).and
    (eventually_gt_atTop a)).exists
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ h2
    (fun s h => (dy hs (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (ha.trans h.1))
  have h4 : (yOf p q t - yOf p q a) / (t - a) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← hse] at h4
  linarith [hall s hs1.1.le]

lemma y_anti : StrictAntiOn (yOf p q) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) < a := ha
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ hab
    (fun s h => (dy hs (ha'.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (ha'.trans h.1))
  have h3 := A_pos hs (ha'.trans hs1.1)
  have h5 : 0 < b - a := by linarith
  have h4 : (yOf p q b - yOf p q a) / (b - a) < 0 := by rw [← hse]; linarith
  rw [div_lt_iff₀ h5, zero_mul] at h4
  linarith

/-- The passage to `w(y)`. -/
theorem exists_SS : ∃ w v a P : ℝ → ℝ, SS p w v a P ∧ ∀ t, 0 < t → w (yOf p q t) = t := by
  have hα := p.α_pos
  choose w hw0 hwy using y_surj hs
  have hyw : ∀ v, 0 < v → w (yOf p q v) = v := fun v hv =>
    (y_anti hs).injOn (hw0 _) hv (hwy _)
  have wlt : ∀ {y v}, 0 < v → (w y < v ↔ yOf p q v < y) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti hs).lt_iff_gt hv (hw0 y)).symm
  have ltw : ∀ {y v}, 0 < v → (v < w y ↔ y < yOf p q v) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti hs).lt_iff_gt (hw0 y) hv).symm
  have wcont : ∀ y, ContinuousAt w y := by
    intro y
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hm : 0 < max (w y - ε) (w y / 2) := lt_max_of_lt_right (half_pos (hw0 y))
    have h1 : max (w y - ε) (w y / 2) < w y := max_lt (by linarith) (half_lt_self (hw0 y))
    have h2 := (ltw hm).mp h1
    have h3 := (wlt (by linarith [hw0 y] : 0 < w y + ε)).mp (by linarith : w y < w y + ε)
    filter_upwards [Ioo_mem_nhds h3 h2] with t ht
    have h4 := (ltw hm).mpr ht.2
    have h5 := (wlt (by linarith [hw0 y] : 0 < w y + ε)).mpr ht.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (w y - ε) (w y / 2)]
  have Apos : ∀ y, 0 < p.A q (w y) := fun y => A_pos hs (hw0 y)
  have dw : ∀ y, HasDerivAt w (-(1 / p.A q (w y))) y := fun y => by
    have h := HasDerivAt.of_local_left_inverse (wcont y) (dy hs (hw0 y))
      (neg_ne_zero.mpr (Apos y).ne') (Eventually.of_forall hwy)
    refine h.congr_deriv ?_
    rw [inv_neg, one_div]
  have du : ∀ y, HasDerivAt (fun y => 1 / p.A q (w y))
      (deriv (p.A q) (w y) / p.A q (w y) ^ 3) y := fun y => by
    have hn := (Apos y).ne'
    have h := (hasDerivAt_const y (1:ℝ)).div ((dA hs (hw0 y)).comp y (dw y)) hn
    refine h.congr_deriv ?_
    simp only [Function.comp]; field_simp; ring
  have hrp : ∀ y, (q (w y)) ^ (-1 / p.γ) = Real.exp (-y / p.γ) / w y := fun y => by
    have h1 : q (w y) = Real.exp y * w y ^ p.γ := by
      have h2 : Real.exp (yOf p q (w y)) = q (w y) / w y ^ p.γ := by
        unfold yOf
        rw [Real.exp_sub, Real.exp_log (hs.q_pos _ (hw0 y)), mul_comm p.γ,
          ← Real.rpow_def_of_pos (hw0 y)]
      rw [hwy] at h2
      rw [h2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hw0 y) _).ne']
    rw [h1]
    exact p.qOf_rpow (fun _ => y) (hw0 y)
  have hQ : ∀ y, (q (w y)) ^ (-1 / p.γ) * w y = Real.exp (-y / p.γ) := fun y => by
    rw [hrp, div_mul_cancel₀ _ (hw0 y).ne']
  have wtop : Tendsto w atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hw0⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (yOf p q ε)] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw0 y)]
    exact (wlt hε).mpr hy
  refine ⟨w, fun y => -(1 / p.A q (w y)), fun y => -(deriv (p.A q) (w y) / p.A q (w y) ^ 3),
    fun y => 1 / p.α - -(1 / p.A q (w y)),
    { dw := dw
      dv := fun y => (du y).neg
      v_neg := fun y => neg_neg_of_pos (one_div_pos.mpr (Apos y))
      w_top := wtop.mono_right nhdsWithin_le_nhds
      P_eq := fun _ => rfl
      eqW := fun y => ?_ }, hyw⟩
  have h := hs.eq26 (w y) (hw0 y)
  unfold Params.Eq26 at h
  rw [deriv_const] at h
  have hA := (Apos y).ne'
  have hP : 1 / p.α - -(1 / p.A q (w y)) ≠ 0 := by
    have := one_div_pos.mpr hα; have := one_div_pos.mpr (Apos y); linarith
  rw [← hQ y]
  exact alg26 p (w y) hA hP (by field_simp; ring) h

end
end Short
end KV
#print axioms KV.Short.exists_SS
