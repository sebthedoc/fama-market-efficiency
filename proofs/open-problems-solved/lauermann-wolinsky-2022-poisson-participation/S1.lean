import P0
open MeasureTheory Filter Set Topology
set_option linter.deprecated false
namespace LW
lemma jj_int (x : ℝ) : jj x = ∫ t in (0:ℝ)..1, Real.exp (-(x * t)) := by
  unfold jj; split_ifs with h
  · subst h; simp
  · have d : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => -Real.exp (-(x * t)) / x) (Real.exp (-(x * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => -(x * t)) (-x) t := by
        have h := (hasDerivAt_id t).const_mul (-x)
        simp only [id, mul_one, neg_mul] at h; exact h
      exact ((h1.exp.neg).div_const x).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; field_simp; ring
lemma jj_anti {x y : ℝ} (h : x ≤ y) : jj y ≤ jj x := by
  rw [jj_int, jj_int]
  refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right h ht.1; linarith
lemma jj_shift {x y : ℝ} (h : x ≤ y) : Real.exp x * jj x ≤ Real.exp y * jj y := by
  rw [jj_int, jj_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right h (sub_nonneg.2 ht.2); linarith
lemma jj_half {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : Real.exp (x/2) * jj x ≤ Real.exp (y/2) * jj y := by
  have e : ∀ x : ℝ, Real.exp (x/2) * jj x = ∫ t in (0:ℝ)..1, Real.cosh (x * (t - 1/2)) := by
    intro x
    have a : Real.exp (x/2) * jj x = ∫ t in (0:ℝ)..1, Real.exp (-(x * (t - 1/2))) := by
      rw [jj_int, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    have b : ∫ t in (0:ℝ)..1, Real.exp (-(x * (t - 1/2))) = ∫ t in (0:ℝ)..1, Real.exp (x * (t - 1/2)) := by
      have := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1) (fun t => Real.exp (x * (t - 1/2))) 1
      rw [sub_self, sub_zero] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun t _ => ?_
      congr 1; ring
    have c : ∫ t in (0:ℝ)..1, Real.cosh (x * (t - 1/2))
        = ((∫ t in (0:ℝ)..1, Real.exp (x * (t - 1/2))) + ∫ t in (0:ℝ)..1, Real.exp (-(x * (t - 1/2)))) / 2 := by
      rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr fun t _ => Real.cosh_eq _
    rw [c, ← b, a]; ring
  rw [e, e]
  refine intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  rw [Real.cosh_le_cosh, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]; exact h

lemma jj_mul (x : ℝ) : x * jj x = 1 - Real.exp (-x) := by
  unfold jj; split_ifs with h
  · subst h; simp
  · field_simp

/-- an atom wins less often, for its size, where it is larger -/
lemma atom_gap {l₁ ε : ℝ} (h1 : 1 < l₁) (e0 : 0 < ε) : ∃ η > 0, η < 1 ∧ ∀ l ≥ l₁, ∀ P ≥ ε,
    1 - Real.exp (-(l * P)) ≤ l * ((1 - η) * (1 - Real.exp (-P))) := by
  have l0 : 0 < l₁ := by linarith
  set u := Real.exp (-ε) with hu
  have u0 : 0 < u := Real.exp_pos _
  have u1 : u < 1 := by rw [hu, Real.exp_lt_one_iff]; linarith
  have b : 1 + l₁ * (u - 1) < u ^ l₁ := by
    have := one_add_mul_self_lt_rpow_one_add (s := u - 1) (by linarith) (by linarith) h1
    simpa using this
  have up : u ^ l₁ < 1 := Real.rpow_lt_one u0.le u1 l0
  set κ := (1 - u ^ l₁) / (1 - u) with hκ
  have k0 : 0 < κ := div_pos (by linarith) (by linarith)
  have k1 : κ < l₁ := by rw [hκ, div_lt_iff₀ (by linarith)]; linarith
  have main : ∀ P ≥ ε, 1 - Real.exp (-(l₁ * P)) ≤ κ * (1 - Real.exp (-P)) := by
    intro P hP
    set w := Real.exp (-P) with hw
    have w0 : 0 < w := Real.exp_pos _
    have wu : w ≤ u := Real.exp_le_exp.2 (by linarith)
    have e : Real.exp (-(l₁ * P)) = w ^ l₁ := by rw [hw, ← Real.exp_mul]; congr 1; ring
    rw [e]
    have cv := convexOn_rpow h1.le
    have := cv.secant_mono (a := 1) (x := w) (y := u) (by simp) (by exact w0.le) (by exact u0.le)
      (show w < 1 by linarith).ne u1.ne wu
    rw [Real.one_rpow] at this
    have q : (1 - w ^ l₁) / (1 - w) ≤ κ := by
      rw [hκ, ← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq (1 - u ^ l₁), neg_sub, neg_sub]; exact this
    rwa [div_le_iff₀ (by linarith)] at q
  refine ⟨1 - κ / l₁, by rw [gt_iff_lt, sub_pos, div_lt_one l0]; exact k1, by have := div_pos k0 l0; linarith, fun l hl P hP => ?_⟩
  have P0 : 0 < P := by linarith
  have lp : 0 < l := by linarith
  have h2 := jj_anti (mul_le_mul_of_nonneg_right hl P0.le)
  have h3 := jj_mul (l * P)
  have h4 := jj_mul (l₁ * P)
  have h5 := main P hP
  rw [← h4] at h5
  rw [← h3]
  have : l * P * jj (l * P) ≤ l * P * jj (l₁ * P) := mul_le_mul_of_nonneg_left h2 (by positivity)
  refine this.trans ?_
  have : l * P * jj (l₁ * P) = l / l₁ * (l₁ * P * jj (l₁ * P)) := by field_simp
  rw [this]
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans (le_of_eq ?_)
  field_simp; ring
end LW
