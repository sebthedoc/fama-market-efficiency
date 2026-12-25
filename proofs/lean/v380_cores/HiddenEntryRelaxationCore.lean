import Mathlib

/-!
# The unconditional hidden-entry floor (`hf:thm:floor`, Theorem A.37)

Relaxation core. Variables: `A = P(n ≥ 1)`, `U = 1 - V̄`, `m = E n ≥ A`,
`z = k / G_max`. The frontier with absence (`hf:prop:front`) together with entry
rationality (H3) gives `z m ≤ sqrt A · Φ(U / A)`, where
`Φ(u)² = inf_{c > -1} 2 I₀(c) (1 + c u)`. That probabilistic step is a hypothesis
here; it is not formalized. What is proved is that the relaxation forces the floor.

The bound is stated in dual form, one inequality for every multiplier
`c ∈ (-1, 0)`, so that no maximiser needs to be constructed:
`U ≤ H(c) / z²` with `H(c) = -I₀(c) / (2 c)`. At `c = c_*` this is the paper's
`H_*`. The branch `z ≤ e_*` is the second inequality, at the tangency multiplier.
-/

namespace FamaV380.HiddenFloor

open Set

noncomputable section

def I0 (c : ℝ) : ℝ := ∫ x in (0:ℝ)..1, x / (1 + c * x)

def PhiSq (u : ℝ) : ℝ := sInf ((fun c => 2 * I0 c * (1 + c * u)) '' Ioi (-1))

def H (c : ℝ) : ℝ := I0 c / (-2 * c)

lemma I0_nonneg {c : ℝ} (hc : -1 < c) : 0 ≤ I0 c := by
  refine intervalIntegral.integral_nonneg zero_le_one (fun x hx => ?_)
  refine div_nonneg hx.1 ?_
  nlinarith [hx.1, hx.2, mul_nonneg (by linarith : (0:ℝ) ≤ c + 1) hx.1]

lemma PhiSq_le {u c : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hc : -1 < c) :
    PhiSq u ≤ 2 * I0 c * (1 + c * u) := by
  refine csInf_le ⟨0, ?_⟩ ⟨c, hc, rfl⟩
  rintro _ ⟨d, hd, rfl⟩
  have hd' : -1 < d := hd
  have : 0 ≤ 1 + d * u := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d + 1) hu0]
  exact mul_nonneg (mul_nonneg zero_le_two (I0_nonneg hd')) this

/-- The relaxed constraint set of `hf:rem:sharp`:
`U ≤ A ≤ 1`, `m ≥ A`, `z m ≤ sqrt A · Φ(U / A)`. -/
structure Relaxed (z A U m : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  A_le_one : A ≤ 1
  U_nonneg : 0 ≤ U
  U_le : U ≤ A
  m_ge : A ≤ m
  entry : z * m ≤ Real.sqrt A * Real.sqrt (PhiSq (U / A))

/-- Every multiplier gives a quadratic constraint in `A`. -/
theorem quadratic_constraint {z A U m c : ℝ} (hz : 0 ≤ z) (h : Relaxed z A U m)
    (hc : -1 < c) : (z * A) ^ 2 ≤ 2 * I0 c * (A + c * U) := by
  rcases h.A_nonneg.eq_or_lt with hA | hA
  · have hU : U = 0 := le_antisymm (hA ▸ h.U_le) h.U_nonneg
    simp [← hA, hU]
  · have hu0 : 0 ≤ U / A := div_nonneg h.U_nonneg hA.le
    have hu1 : U / A ≤ 1 := (div_le_one hA).mpr h.U_le
    have h1 : z * A ≤ Real.sqrt A * Real.sqrt (PhiSq (U / A)) :=
      (mul_le_mul_of_nonneg_left h.m_ge hz).trans h.entry
    have h2 : Real.sqrt (PhiSq (U / A)) ≤ Real.sqrt (2 * I0 c * (1 + c * (U / A))) :=
      Real.sqrt_le_sqrt (PhiSq_le hu0 hu1 hc)
    have h3 : z * A ≤ Real.sqrt (A * (2 * I0 c * (1 + c * (U / A)))) := by
      rw [Real.sqrt_mul hA.le]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    have e : A * (2 * I0 c * (1 + c * (U / A))) = 2 * I0 c * (A + c * U) := by
      field_simp
    rw [e] at h3
    have h4 : 0 ≤ 2 * I0 c * (A + c * U) := by
      refine mul_nonneg (mul_nonneg zero_le_two (I0_nonneg hc)) ?_
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ c + 1) h.U_nonneg, h.U_le]
    exact (Real.le_sqrt (mul_nonneg hz hA.le) h4).mp h3

/-- Branch `z ≥ e_*`: `U ≤ H(c) / z²`. -/
theorem U_le_H_div {z A U m c : ℝ} (hz : 0 < z) (h : Relaxed z A U m)
    (hc : -1 < c) (hc0 : c < 0) : U ≤ H c / z ^ 2 := by
  have q := quadratic_constraint hz.le h hc
  have hI := I0_nonneg hc
  have hd : 0 < -2 * c := by linarith
  unfold H
  rw [div_div, le_div_iff₀ (mul_pos hd (pow_pos hz 2))]
  rcases hI.eq_or_lt with h0 | hpos
  · have hzA : (z * A) ^ 2 ≤ 0 := by rw [← h0] at q; simpa using q
    have : z * A = 0 := by
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm hzA (sq_nonneg _))
    have hA : A = 0 := (mul_eq_zero.mp this).resolve_left hz.ne'
    have hU : U = 0 := le_antisymm (hA ▸ h.U_le) h.U_nonneg
    rw [hU, ← h0, zero_mul]
  · refine le_of_mul_le_mul_left ?_ hpos
    nlinarith [sq_nonneg (z ^ 2 * A - I0 c),
      mul_le_mul_of_nonneg_left q (sq_nonneg z)]

/-- Branch `z ≤ e_*`: when `z² ≤ I₀(c)` the constraint binds at `A = 1`. -/
theorem U_le_of_small_cost {z A U m c : ℝ} (hz : 0 < z) (h : Relaxed z A U m)
    (hc : -1 < c) (hc0 : c < 0) (hsmall : z ^ 2 ≤ I0 c) :
    U ≤ (2 * I0 c - z ^ 2) / (2 * I0 c * -c) := by
  have q := quadratic_constraint hz.le h hc
  have hpos : 0 < I0 c := lt_of_lt_of_le (pow_pos hz 2) hsmall
  have hd : 0 < -c := by linarith
  rw [le_div_iff₀ (mul_pos (by linarith) hd)]
  have h1 : 0 ≤ (1 - A) * (2 * I0 c - z ^ 2 * (1 + A)) := by
    refine mul_nonneg (by linarith [h.A_le_one]) ?_
    nlinarith [mul_le_mul_of_nonneg_left h.A_le_one (sq_nonneg z)]
  nlinarith

/-- At the tangency multiplier `z² = 2 I₀(c) (1 + c u)` the bound is `U ≤ u`
(the paper's `U ≤ u_+(z)`). -/
theorem U_le_tangent {z A U m c u : ℝ} (hz : 0 < z) (h : Relaxed z A U m)
    (hc : -1 < c) (hc0 : c < 0) (htan : z ^ 2 = 2 * I0 c * (1 + c * u))
    (hsmall : z ^ 2 ≤ I0 c) : U ≤ u := by
  have hpos : 0 < I0 c := lt_of_lt_of_le (pow_pos hz 2) hsmall
  refine (U_le_of_small_cost hz h hc hc0 hsmall).trans_eq ?_
  have h1 : 2 * I0 c * -c ≠ 0 := (mul_pos (by linarith) (by linarith : 0 < -c)).ne'
  rw [div_eq_iff h1, htan]
  ring

/-- The floor on the price error `V̄ = 1 - U`, for every multiplier. -/
theorem price_error_floor {z A U m c : ℝ} (hz : 0 < z) (h : Relaxed z A U m)
    (hc : -1 < c) (hc0 : c < 0) : 1 - H c / z ^ 2 ≤ 1 - U := by
  linarith [U_le_H_div hz h hc hc0]

/-! ## Numerical instance: `H_* < 0.72790` and the one third threshold -/

lemma I0_closed {c : ℝ} (hc : -1 < c) (hc0 : c ≠ 0) :
    I0 c = 1 / c - Real.log (1 + c) / c ^ 2 := by
  have hpos : ∀ x ∈ uIcc (0:ℝ) 1, 0 < 1 + c * x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    nlinarith [hx.1, hx.2, mul_nonneg (by linarith : (0:ℝ) ≤ c + 1) hx.1]
  have hd : ∀ x ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun y => y / c - Real.log (1 + c * y) / c ^ 2) (x / (1 + c * x)) x := by
    intro x hx
    have hx' := (hpos x hx).ne'
    have h1 : HasDerivAt (fun y : ℝ => 1 + c * y) c x :=
      (((hasDerivAt_id x).const_mul c).const_add 1).congr_deriv (by ring)
    refine (((hasDerivAt_id x).div_const c).sub
      ((h1.log hx').div_const (c ^ 2))).congr_deriv ?_
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => x / (1 + c * x)) MeasureTheory.volume 0 1 :=
    (ContinuousOn.div continuousOn_id (by fun_prop)
      (fun x hx => (hpos x hx).ne')).intervalIntegrable
  unfold I0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

lemma log_bound : -(1035643 / 1000000 : ℝ) ≤ Real.log (71 / 200) := by
  rw [Real.le_log_iff_exp_le (by norm_num), Real.exp_neg]
  have h : (200 / 71 : ℝ) ≤ Real.exp (1035643 / 1000000) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 12)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have := inv_anti₀ (by norm_num) h
  simpa using this

theorem H_at_lt : H (-(129 / 200)) < 72790 / 100000 := by
  have hI : I0 (-(129 / 200)) < 72790 / 100000 * (129 / 100) := by
    rw [I0_closed (by norm_num) (by norm_num),
      show (1:ℝ) + -(129 / 200) = 71 / 200 by norm_num]
    have := log_bound
    have e : (1:ℝ) / -(129 / 200) - Real.log (71 / 200) / (-(129 / 200)) ^ 2
        = (-(129 / 200) - Real.log (71 / 200)) * (40000 / 16641) := by ring
    rw [e]
    linarith
  unfold H
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- `hf:cor:third`, in the slightly weaker numerical form `z ≥ 1.045`. -/
theorem price_error_ge_third {z A U m : ℝ} (hz : 1045 / 1000 ≤ z) (h : Relaxed z A U m) :
    1 / 3 ≤ 1 - U := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have h1 := U_le_H_div (c := -(129 / 200)) hz0 h (by norm_num) (by norm_num)
  have h2 : H (-(129 / 200)) / z ^ 2 ≤ 2 / 3 := by
    rw [div_le_iff₀ (pow_pos hz0 2)]
    have := pow_le_pow_left₀ (by norm_num) hz 2
    have := H_at_lt
    nlinarith
  linarith

end

end FamaV380.HiddenFloor
