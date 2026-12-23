import Mathlib

/-!
# Theorem DR6: the rational core

Machine-checked algebra behind Theorem DR6 (the unrestricted disclosure-reversal
supremum is 2/3) of the monograph, section "Theorem DR6".

Notation of the monograph.  `q = exp(-νΔ) ∈ (0,1)`; `t = √r₁(q)` is the monopoly
root, so `2 t² - 1 = q t³` (root equation for `n = 1`);
`f_n = (1-q)/(1-q r_n)`; `R_{i,j} = (b_i/b_{j+1})² f_j - f_i`.

What is proved here (Steps 2, 3 and the algebra of Step 4):

* Step 2: `q = qT t`, the two factorizations, `f₁ = phi1 t`, strict monotonicity
  of `qT` (increasing) and `phi1` (decreasing), `1/3 < phi1 < 1`.
* Step 3: the cutoff values `qT (13/16) = 1312/2197`, `phi1 (13/16) = 2360/3549`,
  both `< 2/3`; the three exhaustive case bounds; `R < 2/3` in every case.
* Step 4 (algebra only): `2/3` is the least upper bound of the exit-step values
  `1 - phi1 t`, and it is not attained.

What is taken as hypothesis (model inputs, not proved here): rent descent
(`b_i/b_{j+1} ≤ 1`, and `< 1/2` for `j = 0`, `i ≥ 2`), `f_j ≤ f₁`, `f_i > 1-q`,
and that the exit-step family is realized by equilibria of the entry game.
-/

namespace Fama.DR6

/-- Monopoly parametrization `q(t) = (2t²-1)/t³`. -/
noncomputable def qT (t : ℝ) : ℝ := (2 * t ^ 2 - 1) / t ^ 3

/-- Monopoly loss factor `f₁(t) = (1+t-t²)/(t²(1+2t))`. -/
noncomputable def phi1 (t : ℝ) : ℝ := (1 + t - t ^ 2) / (t ^ 2 * (1 + 2 * t))

/-- `f_n = (1-q)/(1-q r)` with `r = t²`. -/
noncomputable def fCoef (q t : ℝ) : ℝ := (1 - q) / (1 - q * t ^ 2)

/-! ## Step 2: rational parametrization -/

/-- The `n = 1` root equation `2t² - 1 = q t³` solved for `q`. -/
theorem q_eq_qT {q t : ℝ} (ht : 0 < t) (h : 2 * t ^ 2 - 1 = q * t ^ 3) : q = qT t := by
  unfold qT
  rw [eq_div_iff (by positivity)]
  linarith

theorem one_sub_qT {t : ℝ} (ht : 0 < t) :
    1 - qT t = (1 - t) * (1 + t - t ^ 2) / t ^ 3 := by
  unfold qT
  field_simp
  ring

theorem one_sub_qT_mul_sq {t : ℝ} (ht : 0 < t) :
    1 - qT t * t ^ 2 = (1 - t) * (1 + 2 * t) / t := by
  unfold qT
  field_simp
  ring

/-- Closed form of `f₁` along the monopoly root. -/
theorem fCoef_qT {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : fCoef (qT t) t = phi1 t := by
  unfold fCoef
  rw [one_sub_qT ht0, one_sub_qT_mul_sq ht0]
  unfold phi1
  have h1 : (1 - t) ≠ 0 := by linarith
  field_simp

/-- `q(t)` is strictly increasing on `(0,1]`. -/
theorem qT_strictMono {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) : qT a < qT b := by
  have hb0 : 0 < b := ha.trans hab
  unfold qT
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha1 : a < 1 := lt_of_lt_of_le hab hb
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have h1 : a ^ 2 * b ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr ha2)]
  have h2 : a ^ 2 * b ^ 2 < a ^ 2 + a * b := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hb2), mul_pos ha hb0]
  have key : 0 < (b - a) * (a ^ 2 + a * b + b ^ 2 - 2 * a ^ 2 * b ^ 2) :=
    mul_pos (by linarith) (by nlinarith)
  nlinarith [key]

/-- `f₁(t)` is strictly decreasing on `(0,1]`. -/
theorem phi1_strictAnti {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    phi1 b < phi1 a := by
  have hb0 : 0 < b := ha.trans hab
  have ha1 : a < 1 := lt_of_lt_of_le hab hb
  unfold phi1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hab0 : 0 < a * b := mul_pos ha hb0
  have hab1 : a * b ≤ 1 := by nlinarith
  have key : 0 < (b - a) *
      ((a + b) + a * b + 2 * (a ^ 2 + a * b + b ^ 2) + 2 * a * b * (a + b)
        - 2 * a ^ 2 * b ^ 2) :=
    mul_pos (by linarith) (by nlinarith [mul_pos ha ha, mul_pos hb0 hb0, mul_pos hab0 hab0])
  nlinarith [key]

/-- `f₁ > 1/3` on `(0,1)`; equivalently `3 + 3t - 4t² - 2t³ = (1-t)(2t²+6t+3) > 0`. -/
theorem phi1_gt_third {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 1 / 3 < phi1 t := by
  unfold phi1
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr ht1) (show (0 : ℝ) < 2 * t ^ 2 + 6 * t + 3 by positivity)]

/-- `f₁ < 1` when `2t² > 1`; equivalently `(t+1)(2t²-1) > 0`. -/
theorem phi1_lt_one {t : ℝ} (ht0 : 0 < t) (h2 : 1 < 2 * t ^ 2) : phi1 t < 1 := by
  unfold phi1
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos (show (0 : ℝ) < t + 1 by linarith) (sub_pos.mpr h2)]

theorem phi1_one : phi1 1 = 1 / 3 := by unfold phi1; norm_num

theorem qT_pos {t : ℝ} (ht0 : 0 < t) (h2 : 1 < 2 * t ^ 2) : 0 < qT t := by
  unfold qT; exact div_pos (by linarith) (by positivity)

theorem qT_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : qT t < 1 := by
  have h := one_sub_qT ht0
  have : 0 < (1 - t) * (1 + t - t ^ 2) / t ^ 3 :=
    div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  linarith

/-! ## Step 3: the exact rational cutoffs at `t₀ = 13/16` -/

theorem qT_cut : qT (13 / 16) = 1312 / 2197 := by unfold qT; norm_num

theorem phi1_cut : phi1 (13 / 16) = 2360 / 3549 := by unfold phi1; norm_num

theorem cut_q_lt : (1312 : ℝ) / 2197 < 2 / 3 := by norm_num

theorem cut_f_lt : (2360 : ℝ) / 3549 < 2 / 3 := by norm_num

/-- The integer inequalities quoted in the text. -/
theorem cut_nat : 3 * 1312 = 3936 ∧ 3936 < 2 * 2197 ∧ 3 * 2360 = 7080 ∧ 7080 < 2 * 3549 := by
  decide

/-- The cutoff lies in the monopoly range `(1/√2, 1)`. -/
theorem cut_in_range : (1 : ℝ) < 2 * (13 / 16) ^ 2 ∧ (13 / 16 : ℝ) < 1 := by norm_num

/-- Case 3 surrogate: `f₁(t) - (1 - q(t)) < 2/3` on the whole monopoly range. -/
theorem surrogate_lt {t : ℝ} (ht0 : 0 < t) (h2 : 1 < 2 * t ^ 2) (ht1 : t < 1) :
    phi1 t - (1 - qT t) < 2 / 3 := by
  rcases le_or_gt t (13 / 16) with hle | hgt
  · -- t ≤ t₀: f₁ < 1 and q(t) ≤ q(t₀)
    have hq : qT t ≤ qT (13 / 16) := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact (qT_strictMono ht0 h (by norm_num)).le
    have := phi1_lt_one ht0 h2
    rw [qT_cut] at hq
    linarith [cut_q_lt]
  · -- t > t₀: 1 - q > 0 and f₁(t) < f₁(t₀)
    have hf : phi1 t < phi1 (13 / 16) := phi1_strictAnti (by norm_num) hgt ht1.le
    have := qT_lt_one ht0 ht1
    rw [phi1_cut] at hf
    linarith [cut_f_lt]

/-- Case 1 (`i = 1`, `j = 0`): `R = 1 - f₁ < 2/3`. -/
theorem case1 {f1 : ℝ} (h : 1 / 3 < f1) : 1 - f1 < 2 / 3 := by linarith

/-- Case 2 (`i ≥ 2`, `j = 0`): `ρ = b_i/b₁ < 1/2`, `f_i > 0`. -/
theorem case2 {ρ fi : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hfi : 0 < fi) :
    ρ ^ 2 * 1 - fi < 2 / 3 := by nlinarith

/-- Case 3 (`j ≥ 1`, `i > j`): `ρ = b_i/b_{j+1} ≤ 1`, `0 ≤ f_j ≤ f₁`, `f_i > 1 - q`. -/
theorem case3 {t ρ fj fi : ℝ} (ht0 : 0 < t) (h2 : 1 < 2 * t ^ 2) (ht1 : t < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hfj0 : 0 ≤ fj) (hfj : fj ≤ phi1 t)
    (hfi : 1 - qT t < fi) : ρ ^ 2 * fj - fi < 2 / 3 := by
  have h1 : ρ ^ 2 * fj ≤ fj := by nlinarith [mul_nonneg hρ0 hfj0]
  linarith [surrogate_lt ht0 h2 ht1]

/-- Step 3 assembled in the monograph's own variables: `q ∈ (0,1)`, `t ∈ (0,1)` the
monopoly root, `f₁ = fCoef q t`.  Every step `R = ρ² f_j - f_i` is below `2/3`
under the model inputs of the corresponding case. -/
theorem R_lt_two_thirds {q t ρ fj fi : ℝ} (hq0 : 0 < q) (ht0 : 0 < t) (ht1 : t < 1)
    (hroot : 2 * t ^ 2 - 1 = q * t ^ 3) (hρ0 : 0 ≤ ρ) (hfi0 : 0 < fi)
    (hcases :
      (ρ = 1 ∧ fj = 1 ∧ fi = fCoef q t) ∨
      (ρ < 1 / 2 ∧ fj = 1) ∨
      (ρ ≤ 1 ∧ 0 ≤ fj ∧ fj ≤ fCoef q t ∧ 1 - q < fi)) :
    ρ ^ 2 * fj - fi < 2 / 3 := by
  have hq : q = qT t := q_eq_qT ht0 hroot
  have h2 : 1 < 2 * t ^ 2 := by nlinarith [mul_pos hq0 (pow_pos ht0 3)]
  have hf1 : fCoef q t = phi1 t := by rw [hq]; exact fCoef_qT ht0 ht1
  rcases hcases with ⟨h1, h2', h3⟩ | ⟨h1, h2'⟩ | ⟨h1, h2', h3, h4⟩
  · subst h1 h2'
    rw [h3, hf1]
    linarith [phi1_gt_third ht0 ht1]
  · subst h2'
    exact case2 hρ0 h1 hfi0
  · rw [hf1] at h3
    rw [hq] at h4
    exact case3 ht0 h2 ht1 hρ0 h1 h2' h3 h4

/-! ## Step 4 (algebra): supremum `2/3`, not attained -/

/-- Exit-step values `R_{1,0} = 1 - f₁(t)` over the monopoly range. -/
def exitSet : Set ℝ := {x | ∃ t : ℝ, 1 < 2 * t ^ 2 ∧ t < 1 ∧ 0 < t ∧ x = 1 - phi1 t}

/-- Quantitative approach rate: `f₁(t) - 1/3 < 3(1-t)` for `3/4 ≤ t < 1`. -/
theorem phi1_sub_third_lt {t : ℝ} (ht : 3 / 4 ≤ t) (ht1 : t < 1) :
    phi1 t - 1 / 3 < 3 * (1 - t) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < t ^ 2 * (1 + 2 * t) := by positivity
  unfold phi1
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]
  have h1 : 0 < 1 - t := by linarith
  have h2 : (9 : ℝ) / 16 ≤ t ^ 2 := by nlinarith
  have h3 : (45 : ℝ) / 32 ≤ t ^ 2 * (1 + 2 * t) := by nlinarith
  -- 3(1+t-t²) - t²(1+2t) = (1-t)(2t²+6t+3) ≤ 11 (1-t) < 9 (1-t) t²(1+2t)
  nlinarith [mul_pos h1 ht0, mul_nonneg h1.le (sub_nonneg.mpr ht),
    mul_nonneg h1.le (sub_nonneg.mpr h3)]

/-- `2/3` is the least upper bound of the exit-step values. -/
theorem exit_isLUB : IsLUB exitSet (2 / 3) := by
  constructor
  · rintro x ⟨t, _, ht1, ht0, rfl⟩
    linarith [phi1_gt_third ht0 ht1]
  · intro u hu
    by_contra hlt
    rw [not_le] at hlt
    set ε : ℝ := 2 / 3 - u with hε
    have hεpos : 0 < ε := by linarith
    set d : ℝ := min (ε / 3) (1 / 4) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 / 4 := min_le_right _ _
    have hd2 : d ≤ ε / 3 := min_le_left _ _
    have ht : (3 : ℝ) / 4 ≤ 1 - d := by linarith
    have hmem : 1 - phi1 (1 - d) ∈ exitSet :=
      ⟨1 - d, by nlinarith, by linarith, by linarith, rfl⟩
    have h1 := hu hmem
    have h2 := phi1_sub_third_lt ht (by linarith : 1 - d < 1)
    linarith

/-- The supremum is not attained. -/
theorem exit_not_attained : (2 / 3 : ℝ) ∉ exitSet := by
  rintro ⟨t, _, ht1, ht0, h⟩
  linarith [phi1_gt_third ht0 ht1]

/-- The approaching family of Step 4, `(1-δ)(1-ε) - f₁`, stays below `2/3` and
comes within any `η > 0` of it. -/
theorem family_lt {t δ ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hδ0 : 0 < δ)
    (hε0 : 0 < ε) (hε1 : ε < 1) : (1 - δ) * (1 - ε) - phi1 t < 2 / 3 := by
  have := phi1_gt_third ht0 ht1
  nlinarith [mul_pos hδ0 (sub_pos.mpr hε1)]

theorem family_approaches {η : ℝ} (hη : 0 < η) :
    ∃ t δ ε : ℝ, 1 < 2 * t ^ 2 ∧ t < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧ ε < 1 ∧
      2 / 3 - η < (1 - δ) * (1 - ε) - phi1 t := by
  set d : ℝ := min (η / 9) (1 / 4) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ 1 / 4 := min_le_right _ _
  have hd2 : d ≤ η / 9 := min_le_left _ _
  refine ⟨1 - d, d, d, by nlinarith, by linarith, hd0, by linarith, hd0, by linarith, ?_⟩
  have h2 := phi1_sub_third_lt (by linarith : (3 : ℝ) / 4 ≤ 1 - d) (by linarith : 1 - d < 1)
  nlinarith [mul_pos hd0 hd0]

end Fama.DR6

#print axioms Fama.DR6.R_lt_two_thirds
#print axioms Fama.DR6.surrogate_lt
#print axioms Fama.DR6.exit_isLUB
#print axioms Fama.DR6.exit_not_attained
#print axioms Fama.DR6.family_approaches
#print axioms Fama.DR6.family_lt
#print axioms Fama.DR6.qT_strictMono
#print axioms Fama.DR6.phi1_strictAnti
#print axioms Fama.DR6.qT_cut
#print axioms Fama.DR6.phi1_cut
#print axioms Fama.DR6.cut_nat
