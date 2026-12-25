import Mathlib

/-!
# Algebraic core of the hidden-entry profit-error frontier

Companion to the hidden-entry frontier and floor theorems of the monograph
(the function `Φ`, the profit-error frontier and the universal floors).

`Φ U = inf_{c > -1} √(2 I₀(c) (1 + c U))`, `I₀(c) = ∫₀¹ x / (1 + c x) dx`.

The economic inputs (the frontier `Π/G_max ≤ Φ(1-V)` itself, the absence floor
`e^{-μ} ≤ V`, the entry condition `μ z ≤ Π/G_max`) are NOT formalised here; where
they are needed they appear as explicit hypotheses.
-/

namespace HiddenEntry

open Set intervalIntegral

noncomputable def I0 (c : ℝ) : ℝ := ∫ x in (0:ℝ)..1, x / (1 + c * x)

/-- The quantity under the square root. -/
noncomputable def F (U c : ℝ) : ℝ := 2 * I0 c * (1 + c * U)

noncomputable def Φ (U : ℝ) : ℝ := ⨅ c : Ioi (-1 : ℝ), Real.sqrt (F U c)

/-- `U_max(z) = sup {U ∈ [0,1] : z U ≤ Φ U}`. -/
noncomputable def Umax (z : ℝ) : ℝ := sSup {U : ℝ | U ∈ Icc (0:ℝ) 1 ∧ z * U ≤ Φ U}

/-- The universal floor `V_min(z) = 1 - U_max(z)`. -/
noncomputable def Vmin (z : ℝ) : ℝ := 1 - Umax z

/-! ## Elementary facts about `I₀` -/

lemma den_pos {c x : ℝ} (hc : -1 < c) (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 < 1 + c * x := by
  rcases le_or_gt 0 c with h | h
  · have := mul_nonneg h h0; linarith
  · have := mul_le_mul_of_nonpos_left h1 h.le; linarith

lemma cont_inv {c : ℝ} (hc : -1 < c) :
    ContinuousOn (fun x : ℝ => (1 + c * x)⁻¹) (uIcc 0 1) := by
  have h : ContinuousOn (fun x : ℝ => 1 + c * x) (uIcc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ => 1 + c * x).continuousOn
  refine h.inv₀ fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  exact (den_pos hc hx.1 hx.2).ne'

lemma int_I0 {c : ℝ} (hc : -1 < c) :
    IntervalIntegrable (fun x : ℝ => x / (1 + c * x)) MeasureTheory.volume 0 1 := by
  simp only [div_eq_mul_inv]
  exact (continuousOn_id.mul (cont_inv hc)).intervalIntegrable

lemma I0_zero : I0 0 = 1 / 2 := by
  simp [I0]

lemma Φ_le {U c : ℝ} (hc : -1 < c) : Φ U ≤ Real.sqrt (F U c) := by
  have hb : BddBelow (range fun c : Ioi (-1 : ℝ) => Real.sqrt (F U c)) :=
    ⟨0, by rintro _ ⟨d, rfl⟩; exact Real.sqrt_nonneg _⟩
  exact ciInf_le hb ⟨c, hc⟩

lemma Φ_nonneg (U : ℝ) : 0 ≤ Φ U :=
  Real.iInf_nonneg fun _ => Real.sqrt_nonneg _

/-! ## The ceiling `Φ ≤ 1` -/

theorem Φ_le_one (U : ℝ) : Φ U ≤ 1 := by
  have h := Φ_le (U := U) (c := 0) (by norm_num)
  simpa [F, I0_zero] using h

/-! ## `Φ (2/3) = 1` (Jensen, via the tangent line of `1/(1+cx)` at `x = 2/3`) -/

lemma one_le_F_two_thirds {c : ℝ} (hc : -1 < c) : 1 ≤ F (2/3) c := by
  have hm : 0 < 1 + c * (2/3) := den_pos hc (by norm_num) (by norm_num)
  set m : ℝ := 1 + c * (2/3) with hmdef
  -- the tangent line lies below
  have key : ∀ x ∈ Icc (0:ℝ) 1,
      x * (1 / m - c * (x - 2/3) / m ^ 2) ≤ x / (1 + c * x) := by
    intro x hx
    have hd := den_pos hc hx.1 hx.2
    have hdiff : x / (1 + c * x) - x * (1 / m - c * (x - 2/3) / m ^ 2)
        = x * (c * (x - 2/3)) ^ 2 / (m ^ 2 * (1 + c * x)) := by
      have alg : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
          1 / a - (1 / b - (a - b) / b ^ 2) = (a - b) ^ 2 / (b ^ 2 * a) := by
        intro a b ha hb
        field_simp
        ring
      have h := alg _ _ hd.ne' hm.ne'
      have e : (1 + c * x) - m = c * (x - 2/3) := by rw [hmdef]; ring
      rw [e] at h
      calc x / (1 + c * x) - x * (1 / m - c * (x - 2/3) / m ^ 2)
          = x * (1 / (1 + c * x) - (1 / m - c * (x - 2/3) / m ^ 2)) := by ring
        _ = x * (c * (x - 2/3)) ^ 2 / (m ^ 2 * (1 + c * x)) := by rw [h, mul_div_assoc]
    have : 0 ≤ x * (c * (x - 2/3)) ^ 2 / (m ^ 2 * (1 + c * x)) :=
      div_nonneg (mul_nonneg hx.1 (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hd.le)
    linarith
  have hint : ∫ x in (0:ℝ)..1, x * (1 / m - c * (x - 2/3) / m ^ 2) = 1 / (2 * m) := by
    have e : (fun x : ℝ => x * (1 / m - c * (x - 2/3) / m ^ 2))
        = fun x => (1 / m + c * (2/3) / m ^ 2) * x - (c / m ^ 2) * x ^ 2 := by
      funext x; ring
    rw [e, integral_sub, integral_const_mul, integral_const_mul, integral_id, integral_pow]
    · ring_nf
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    · exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hle : 1 / (2 * m) ≤ I0 c := by
    rw [← hint]
    exact integral_mono_on zero_le_one
      ((by fun_prop : Continuous _).intervalIntegrable _ _) (int_I0 hc) key
  have h1 : 1 ≤ I0 c * (2 * m) := (div_le_iff₀ (by positivity)).1 hle
  unfold F
  rw [← hmdef]
  linarith

theorem Φ_two_thirds : Φ (2/3) = 1 := by
  refine le_antisymm (Φ_le_one _) ?_
  have : Nonempty (Ioi (-1 : ℝ)) := ⟨⟨0, by norm_num⟩⟩
  refine le_ciInf fun c => ?_
  have h := Real.sqrt_le_sqrt (one_le_F_two_thirds c.2)
  simpa using h

/-! ## Strictness: `Φ U < 1` away from `U = 2/3` -/

lemma two_I0_le {c : ℝ} (hc : |c| ≤ 1/2) : 2 * I0 c ≤ 1 - 2 * c / 3 + c ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.1 hc
  have hc1 : -1 < c := by linarith
  have key : ∀ x ∈ Icc (0:ℝ) 1,
      x / (1 + c * x) ≤ x - c * x ^ 2 + 2 * c ^ 2 * x ^ 3 := by
    intro x hx
    have hd := den_pos hc1 hx.1 hx.2
    have hhalf : 1/2 ≤ 1 + c * x := by
      have h1 := mul_le_mul_of_nonneg_right hl hx.1
      linarith [hx.2]
    rw [div_le_iff₀ hd]
    have : 0 ≤ c ^ 2 * x ^ 3 * (2 * (1 + c * x) - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hx.1 _)) (by linarith)
    nlinarith [this]
  have hint : ∫ x in (0:ℝ)..1, (x - c * x ^ 2 + 2 * c ^ 2 * x ^ 3)
      = 1/2 - c/3 + c ^ 2 / 2 := by
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul,
      integral_id, integral_pow, integral_pow]
    · ring
    all_goals exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hle : I0 c ≤ 1/2 - c/3 + c ^ 2 / 2 := by
    rw [← hint]
    exact integral_mono_on zero_le_one (int_I0 hc1)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) key
  linarith

theorem Φ_lt_one {U : ℝ} (hU : U ∈ Icc (0:ℝ) 1) (hne : U ≠ 2/3) : Φ U < 1 := by
  obtain ⟨h0, h1⟩ := hU
  set d : ℝ := U - 2/3 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  have hdl : -(2/3) ≤ d := by linarith
  have hdu : d ≤ 1/3 := by linarith
  set c : ℝ := -d/4 with hc
  have hcl : -(1/12) ≤ c := by rw [hc]; linarith
  have hcu : c ≤ 1/6 := by rw [hc]; linarith
  have hcabs : |c| ≤ 1/2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hc1 : -1 < c := by linarith
  have hpos : 0 ≤ 1 + c * U := (den_pos hc1 h0 h1).le
  have hF : F U c < 1 := by
    have hle : F U c ≤ (1 - 2 * c / 3 + c ^ 2) * (1 + c * U) :=
      mul_le_mul_of_nonneg_right (two_I0_le hcabs) hpos
    have hU' : U = 2/3 + d := by rw [hd]; ring
    have hdc : d = -4 * c := by rw [hc]; ring
    have hc0 : c ≠ 0 := by
      intro h; apply hd0; rw [hdc, h]; ring
    have hc2 : 0 < c ^ 2 := by positivity
    have expand : (1 - 2 * c / 3 + c ^ 2) * (1 + c * U)
        = 1 - c ^ 2 * (4 - (1 - 2 * U / 3) - c * U) := by
      rw [hU', hdc]; ring
    have hcU : c * U ≤ 1/6 := by
      have := mul_le_mul_of_nonneg_right hcu h0
      linarith
    have hbr : 0 < 4 - (1 - 2 * U / 3) - c * U := by linarith
    have := mul_pos hc2 hbr
    linarith
  refine lt_of_le_of_lt (Φ_le hc1) ?_
  rw [Real.sqrt_lt' one_pos]
  simpa using hF

theorem Φ_eq_one_iff {U : ℝ} (hU : U ∈ Icc (0:ℝ) 1) : Φ U = 1 ↔ U = 2/3 := by
  constructor
  · intro h
    by_contra hne
    exact (Φ_lt_one hU hne).ne h
  · rintro rfl
    exact Φ_two_thirds

/-- **Main result 1.** `Φ(1 - V) ≤ 1`, with equality iff `V = 1/3`. -/
theorem frontier_peak {V : ℝ} (hV : V ∈ Icc (0:ℝ) 1) :
    Φ (1 - V) ≤ 1 ∧ (Φ (1 - V) = 1 ↔ V = 1/3) := by
  refine ⟨Φ_le_one _, ?_⟩
  have hU : 1 - V ∈ Icc (0:ℝ) 1 := ⟨by linarith [hV.2], by linarith [hV.1]⟩
  rw [Φ_eq_one_iff hU]
  constructor <;> intro h <;> linarith

/-! ## Strict positivity of the universal floor -/

/-- `Φ` is small near `U = 1`: `Φ(U)² ≤ 16 s` when `1 - s² ≤ U ≤ 1`. -/
lemma Φ_near_one {s U : ℝ} (hs : 0 < s) (hs2 : s ≤ 1/2) (hU : 1 - s ^ 2 ≤ U) (hU1 : U ≤ 1) :
    Φ U ≤ Real.sqrt (16 * s) := by
  have hss : s ^ 2 ≤ 1/4 := by nlinarith
  have hss0 : 0 < s ^ 2 := by positivity
  set c : ℝ := -(1 - s ^ 2) with hc
  have hc1 : -1 < c := by rw [hc]; linarith
  have hcne : c ≠ 0 := by rw [hc]; intro h; linarith
  have h1c : 1 + c = s ^ 2 := by rw [hc]; ring
  -- I₀(c) ≤ ∫ 1/(1+cx) = log (1+c) / c
  have hint : ∫ x in (0:ℝ)..1, (1 + c * x)⁻¹ = c⁻¹ * Real.log (s ^ 2) := by
    rw [integral_comp_add_mul (f := fun y : ℝ => y⁻¹) hcne 1]
    rw [mul_zero, add_zero, mul_one, h1c, integral_inv_of_pos one_pos hss0]
    simp
  have hI : I0 c ≤ c⁻¹ * Real.log (s ^ 2) := by
    rw [← hint]
    have hcont := cont_inv hc1
    refine integral_mono_on zero_le_one (int_I0 hc1) hcont.intervalIntegrable ?_
    intro x hx
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 (den_pos hc1 hx.1 hx.2).le) hx.2
  have hlog : c⁻¹ * Real.log (s ^ 2) ≤ 4 / s := by
    have hl : -Real.log s ≤ 1 / s := by
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
      rw [Real.log_inv] at this
      rw [one_div]; linarith
    have hl0 : 0 ≤ -Real.log s := by
      have := Real.log_nonpos hs.le (by linarith : s ≤ 1)
      linarith
    have e : c⁻¹ * Real.log (s ^ 2) = 2 * (-Real.log s) / (1 - s ^ 2) := by
      rw [Real.log_pow, hc, inv_neg]; push_cast; ring
    rw [e, div_le_iff₀ (by linarith)]
    have h4 : 4 / s * (1 - s ^ 2) = 4 * (1 / s) * (1 - s ^ 2) := by ring
    rw [h4]
    have hinv : 0 ≤ 1 / s := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : (1/2 : ℝ) ≤ 1 - s ^ 2)
      (by linarith : (0:ℝ) ≤ 4 * (1 / s))
    linarith
  have hI' : I0 c ≤ 4 / s := hI.trans hlog
  have hfac0 : 0 ≤ 1 + c * U := (den_pos hc1 (by linarith) hU1).le
  have hfac : 1 + c * U ≤ 2 * s ^ 2 := by
    have hcU : c * U ≤ c * (1 - s ^ 2) :=
      mul_le_mul_of_nonpos_left hU (by rw [hc]; linarith)
    have : 1 + c * (1 - s ^ 2) ≤ 2 * s ^ 2 := by
      rw [hc]; nlinarith [sq_nonneg (s ^ 2)]
    linarith
  have hF : F U c ≤ 16 * s := by
    have h8 : 2 * I0 c ≤ 2 * (4 / s) := by linarith
    have := mul_le_mul h8 hfac hfac0 (by positivity)
    have e : 2 * (4 / s) * (2 * s ^ 2) = 16 * s := by
      field_simp; ring
    unfold F
    linarith
  exact (Φ_le hc1).trans (Real.sqrt_le_sqrt hF)

/-- Feasible error reductions stay uniformly away from one. -/
lemma exists_gap {z : ℝ} (hz : 0 < z) :
    ∃ ε > 0, ∀ U ∈ Icc (0:ℝ) 1, z * U ≤ Φ U → U ≤ 1 - ε := by
  set s : ℝ := min (1/2) (z ^ 2 / 128) with hsdef
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs2 : s ≤ 1/2 := min_le_left _ _
  have hsz : s ≤ z ^ 2 / 128 := min_le_right _ _
  refine ⟨s ^ 2, by positivity, fun U hU h => ?_⟩
  by_contra hcon
  push Not at hcon
  have hUhalf : 1/2 ≤ U := by nlinarith
  have hΦ := Φ_near_one hs hs2 hcon.le hU.2
  have hsqrt : Real.sqrt (16 * s) < z / 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [sq_pos_of_pos hz]
  have : z / 2 ≤ z * U := by
    have := mul_le_mul_of_nonneg_left hUhalf hz.le
    linarith
  linarith

lemma feasible_nonempty (z : ℝ) :
    {U : ℝ | U ∈ Icc (0:ℝ) 1 ∧ z * U ≤ Φ U}.Nonempty :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using Φ_nonneg 0⟩

/-- **Main result 2.** Strict positivity of the universal floor. -/
theorem Vmin_pos {z : ℝ} (hz : 0 < z) : 0 < Vmin z := by
  obtain ⟨ε, hε, h⟩ := exists_gap hz
  have : Umax z ≤ 1 - ε :=
    csSup_le (feasible_nonempty z) fun U hU => h U hU.1 hU.2
  unfold Vmin
  linarith

/-- Every error `V ∈ [0,1]` compatible with `z (1-V) ≤ Φ(1-V)` is at least `V_min(z)`. -/
theorem Vmin_le {z V : ℝ} (hV : V ∈ Icc (0:ℝ) 1) (h : z * (1 - V) ≤ Φ (1 - V)) :
    Vmin z ≤ V := by
  have hb : BddAbove {U : ℝ | U ∈ Icc (0:ℝ) 1 ∧ z * U ≤ Φ U} :=
    ⟨1, fun U hU => hU.1.2⟩
  have hmem : 1 - V ∈ {U : ℝ | U ∈ Icc (0:ℝ) 1 ∧ z * U ≤ Φ U} :=
    ⟨⟨by linarith [hV.2], by linarith [hV.1]⟩, h⟩
  have : 1 - V ≤ Umax z := le_csSup hb hmem
  unfold Vmin
  linarith

/-! ## Poisson threshold -/

/-- `e^{-1/z} > 1/3` exactly when `z > 1/log 3`. -/
theorem third_lt_exp_iff {z : ℝ} (hz : 0 < z) :
    1/3 < Real.exp (-1/z) ↔ 1 / Real.log 3 < z := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have e : (1/3 : ℝ) = Real.exp (-Real.log 3) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 3), one_div]
  rw [e, Real.exp_lt_exp, neg_div, neg_lt_neg_iff, div_lt_iff₀ hz, div_lt_iff₀ hl,
    mul_comm]

/-- **Main result 3.** Under the Poisson floor `exp(-Φ(1-V)/z) ≤ V`,
`z > 1/log 3` forces `V > 1/3`. -/
theorem poisson_threshold {z V : ℝ} (hz : 1 / Real.log 3 < z)
    (hfloor : Real.exp (-Φ (1 - V) / z) ≤ V) : 1/3 < V := by
  have hz0 : 0 < z := lt_trans (div_pos one_pos (Real.log_pos (by norm_num))) hz
  have h1 : Real.exp (-1/z) ≤ Real.exp (-Φ (1 - V) / z) := by
    apply Real.exp_le_exp.2
    exact div_le_div_of_nonneg_right (neg_le_neg (Φ_le_one _)) hz0.le
  exact lt_of_lt_of_le ((third_lt_exp_iff hz0).2 hz) (h1.trans hfloor)

/-- The threshold is sharp: the implicit Poisson inequality excludes all `V ≤ 1/3`
if and only if `z > 1/log 3`. -/
theorem poisson_threshold_iff {z : ℝ} (hz : 0 < z) :
    (∀ V ∈ Icc (0:ℝ) 1, Real.exp (-Φ (1 - V) / z) ≤ V → 1/3 < V)
      ↔ 1 / Real.log 3 < z := by
  constructor
  · intro h
    by_contra hcon
    have hexp : Real.exp (-1/z) ≤ 1/3 :=
      not_lt.1 fun hlt => hcon ((third_lt_exp_iff hz).1 hlt)
    have hΦ : Φ (1 - 1/3) = 1 := by
      rw [show (1:ℝ) - 1/3 = 2/3 by norm_num]; exact Φ_two_thirds
    have := h (1/3) ⟨by norm_num, by norm_num⟩ (by rw [hΦ]; exact hexp)
    exact lt_irrefl _ this
  · intro h V _ hfloor
    exact poisson_threshold h hfloor

/-- The floor from its two economic inputs: absence floor `e^{-μ} ≤ V` and
entry condition `μ z ≤ Φ(1-V)`. -/
theorem poisson_floor {z μ V : ℝ} (hz : 0 < z) (habs : Real.exp (-μ) ≤ V)
    (hentry : μ * z ≤ Φ (1 - V)) : Real.exp (-Φ (1 - V) / z) ≤ V := by
  refine le_trans (Real.exp_le_exp.2 ?_) habs
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hz]
  exact hentry

end HiddenEntry

#print axioms HiddenEntry.frontier_peak
#print axioms HiddenEntry.Φ_eq_one_iff
#print axioms HiddenEntry.Vmin_pos
#print axioms HiddenEntry.Vmin_le
#print axioms HiddenEntry.poisson_threshold
#print axioms HiddenEntry.poisson_threshold_iff
#print axioms HiddenEntry.poisson_floor
