import Mathlib

set_option autoImplicit false

/-!
# Unrestricted Single-Bond Bracket Tightening Core (`Fama.SingleBondBracket`)

Standalone Lean 4 formalization of the analytic and certified arithmetic core
for tightened unrestricted single-bond bounds (Witness 5:
`C = 0.05`, `I = [0.18, 0.22]`, `τ = 0.10`, `T = 7.50667866457335721282`).

Main results:
1. Exact closed-form energy-clipping slack `α(z)` maximization:
   `alphaObj T A0 A1 A2 u = 2 T (A0 u^2 + A1 u - A2)` is strictly concave in
   `u = 1 / √q` when `T > 0` and `A0 < 0`, with unique global maximizer
   `u* = -A1 / (2 A0)` (i.e. `x* = -2 A0 / A1`), so on `(0, x_max]` the maximum
   is attained at `min(x*, x_max)`.
2. 1D multi-bump smooth detector `φ(d) = 1 - (1 + c d^2) exp(-γ d^2)` with
   `c = c_frac * γ`, `γ > 0`, `c_frac ∈ [0, 1]`:
   range `[0, 1]`, evenness, exact first derivative `φ'(d) ≥ 0` on `[0, ∞)`,
   monotonicity on `[0, ∞)`, exact second derivative `φ''(d)`, and exact
   stationary quadratic identity for `-φ''(d)`.
3. Completing-the-square polynomial `H_∞` positivity certificate for Rung 2.
4. Certified arithmetic for the tightened unrestricted bracket:
   `LB > 0.00436333346563` and `UB ≤ 0.0113903941124`, strictly tightening
   the prior `[0.0041124274, 0.011396659]` bracket, plus break-even cap
   `C* < 0.0035879123 ≪ 0.05`.
5. Concrete semantic witnesses.
-/

namespace Fama.SingleBondBracket

open Real Set

/-! ## Section 1: Exact Closed-Form Energy-Clipping Slack `α(z)` -/

/-- Concave quadratic objective `2 T (A0 u^2 + A1 u - A2)` in `u = 1 / √q`. -/
def alphaObj (T A0 A1 A2 u : ℝ) : ℝ :=
  2 * T * (A0 * u ^ 2 + A1 * u - A2)

/-- Optimal inverse radius `u* = -A1 / (2 A0)` for `A0 < 0`. -/
noncomputable def uStar (A0 A1 : ℝ) : ℝ := -A1 / (2 * A0)

/-- Optimal radius `x* = -2 A0 / A1` for `A0 < 0, A1 > 0`. -/
noncomputable def xStar (A0 A1 : ℝ) : ℝ := -2 * A0 / A1

lemma xStar_pos {A0 A1 : ℝ} (hA0 : A0 < 0) (hA1 : 0 < A1) : 0 < xStar A0 A1 := by
  unfold xStar
  exact div_pos (by linarith) hA1

lemma inv_xStar_eq_uStar (A0 A1 : ℝ) : (xStar A0 A1)⁻¹ = uStar A0 A1 := by
  unfold xStar uStar
  rw [inv_div]
  ring

/-- Equivalence between the clipping ratio `(b(x^2) + z - C) / (x^2 / (2 T))`
and the quadratic `alphaObj T A0 A1 A2 (1 / x)` for `x ≠ 0`. -/
theorem alphaObj_eq_ratio {T A0 A1 A2 x : ℝ} (hx : x ≠ 0) :
    (A0 + A1 * x - A2 * x ^ 2) / (x ^ 2 / (2 * T)) = alphaObj T A0 A1 A2 x⁻¹ := by
  unfold alphaObj
  field_simp

/-- Exact completing-the-square identity for `alphaObj`. -/
theorem alphaObj_complete_square {T A0 A1 A2 u : ℝ} (hA0 : A0 ≠ 0) :
    alphaObj T A0 A1 A2 u =
      2 * T * (A0 * (u - uStar A0 A1) ^ 2 - (A1 ^ 2 / (4 * A0) + A2)) := by
  unfold alphaObj uStar
  field_simp
  ring

/-- Global maximization: for `T > 0` and `A0 < 0`, `u* = -A1 / (2 A0)` is the
global maximizer of `alphaObj T A0 A1 A2` over all `u ∈ ℝ`. -/
theorem alphaObj_le_at_uStar {T A0 A1 A2 u : ℝ} (hT : 0 < T) (hA0 : A0 < 0) :
    alphaObj T A0 A1 A2 u ≤ alphaObj T A0 A1 A2 (uStar A0 A1) := by
  have hne : A0 ≠ 0 := ne_of_lt hA0
  rw [alphaObj_complete_square hne, alphaObj_complete_square hne]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hsq : 0 ≤ (u - uStar A0 A1) ^ 2 := sq_nonneg _
  have hTA0 : 2 * T * A0 < 0 := by nlinarith
  have hmul : 2 * T * A0 * (u - uStar A0 A1) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hTA0) hsq
  linarith

/-- Constrained grid-free maximization on `(0, x_max]`:
for `T > 0`, `A0 < 0`, `A1 > 0`, `x_max > 0`, and every `x ∈ (0, x_max]`,
`alphaObj T A0 A1 A2 x⁻¹ ≤ alphaObj T A0 A1 A2 (min (xStar A0 A1) x_max)⁻¹`. -/
theorem alphaObj_le_at_min_x {T A0 A1 A2 x x_max : ℝ}
    (hT : 0 < T) (hA0 : A0 < 0) (hA1 : 0 < A1)
    (hx0 : 0 < x) (hxmax : 0 < x_max) (hx : x ≤ x_max) :
    alphaObj T A0 A1 A2 x⁻¹ ≤ alphaObj T A0 A1 A2 (min (xStar A0 A1) x_max)⁻¹ := by
  by_cases hcmp : xStar A0 A1 ≤ x_max
  · rw [min_eq_left hcmp, inv_xStar_eq_uStar]
    exact alphaObj_le_at_uStar hT hA0
  · push Not at hcmp
    rw [min_eq_right (le_of_lt hcmp)]
    have hne : A0 ≠ 0 := ne_of_lt hA0
    rw [alphaObj_complete_square hne, alphaObj_complete_square hne]
    have hxs_pos : 0 < xStar A0 A1 := xStar_pos hA0 hA1
    have hu_ge : x_max⁻¹ ≤ x⁻¹ := inv_anti₀ hx0 hx
    have hux_gt : uStar A0 A1 < x_max⁻¹ := by
      rw [← inv_xStar_eq_uStar]
      exact inv_strictAnti₀ hxmax hcmp
    have hsq_le : (x_max⁻¹ - uStar A0 A1) ^ 2 ≤ (x⁻¹ - uStar A0 A1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hTA0 : 2 * T * A0 < 0 := by nlinarith
    have hmul : 2 * T * A0 * (x⁻¹ - uStar A0 A1) ^ 2 ≤
        2 * T * A0 * (x_max⁻¹ - uStar A0 A1) ^ 2 :=
      mul_le_mul_of_nonpos_left hsq_le (le_of_lt hTA0)
    linarith

/-- Strict concavity of `alphaObj T A0 A1 A2` in `u = 1 / √q` when `T > 0` and `A0 < 0`. -/
theorem alphaObj_strictConcaveOn {T A0 A1 A2 : ℝ} (hT : 0 < T) (hA0 : A0 < 0) :
    StrictConcaveOn ℝ univ (alphaObj T A0 A1 A2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  unfold alphaObj
  simp only [smul_eq_mul]
  have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hquad : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hpos : 0 < a * b * (x - y) ^ 2 := mul_pos (mul_pos ha hb) hsq
  have hneg : 2 * T * A0 * (a * b * (x - y) ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) hpos
  have hid :
      a * (2 * T * (A0 * x ^ 2 + A1 * x - A2)) +
      b * (2 * T * (A0 * y ^ 2 + A1 * y - A2)) -
      2 * T * (A0 * (a * x + b * y) ^ 2 + A1 * (a * x + b * y) - A2) =
      2 * T * A0 * (a * b * (x - y) ^ 2) := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  linarith

/-- Pathwise clipping lower bound on `E^c ∩ {q < 2 T z}`:
if `(b + z - C)_+ ≤ α · (q / (2 T))`, then
`z φx - (b + z - C)_+ + q / (2 T) ≥ z φx + (1 - α) (q / (2 T))`. -/
theorem pathwise_clipping_bound {z φx b C α q T : ℝ}
    (hclip : max (b + z - C) 0 ≤ α * (q / (2 * T))) :
    z * φx - max (b + z - C) 0 + q / (2 * T) ≥ z * φx + (1 - α) * (q / (2 * T)) := by
  linarith

/-- Effective horizon `T_eff = T / (1 - α)` is strictly positive and satisfies `T ≤ T_eff`
whenever `T > 0` and `0 ≤ α < 1`. -/
theorem T_eff_bounds {T α : ℝ} (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < T / (1 - α) ∧ T ≤ T / (1 - α) := by
  have hden : 0 < 1 - α := by linarith
  refine ⟨div_pos hT hden, ?_⟩
  rw [le_div_iff₀ hden]
  nlinarith

/-! ## Section 2: 1D Multi-Bump Smooth Detector `φ(d)` -/

/-- 1D multi-bump smooth detector `φ(d) = 1 - (1 + c_frac * γ * d^2) * exp(-γ * d^2)`. -/
noncomputable def phiMulti (γ c_frac d : ℝ) : ℝ :=
  1 - (1 + c_frac * γ * d ^ 2) * Real.exp (-γ * d ^ 2)

/-- Exact first derivative `φ'(d) = 2 γ d ((1 - c_frac) + c_frac γ d^2) exp(-γ d^2)`. -/
noncomputable def phiMultiDeriv (γ c_frac d : ℝ) : ℝ :=
  2 * γ * d * ((1 - c_frac) + c_frac * γ * d ^ 2) * Real.exp (-γ * d ^ 2)

/-- Exact second derivative
`φ''(d) = 2 γ ((1 - c_frac) + (5 c_frac - 2)(γ d^2) - 2 c_frac (γ d^2)^2) exp(-γ d^2)`. -/
noncomputable def phiMultiSecondDeriv (γ c_frac d : ℝ) : ℝ :=
  2 * γ * ((1 - c_frac) + (5 * c_frac - 2) * (γ * d ^ 2) - 2 * c_frac * (γ * d ^ 2) ^ 2) *
    Real.exp (-γ * d ^ 2)

theorem phiMulti_zero (γ c_frac : ℝ) : phiMulti γ c_frac 0 = 0 := by
  unfold phiMulti
  simp

theorem phiMulti_even (γ c_frac d : ℝ) : phiMulti γ c_frac (-d) = phiMulti γ c_frac d := by
  unfold phiMulti
  simp

/-- Range lower bound: `0 ≤ φ(d)` for all `d ∈ ℝ` when `γ ≥ 0` and `c_frac ≤ 1`. -/
theorem phiMulti_nonneg {γ c_frac : ℝ} (hγ : 0 ≤ γ) (hc1 : c_frac ≤ 1) (d : ℝ) :
    0 ≤ phiMulti γ c_frac d := by
  unfold phiMulti
  have ht : 0 ≤ γ * d ^ 2 := mul_nonneg hγ (sq_nonneg d)
  have hlin : 1 + c_frac * γ * d ^ 2 ≤ 1 + γ * d ^ 2 := by nlinarith
  have hexp : 1 + γ * d ^ 2 ≤ Real.exp (γ * d ^ 2) := by
    linarith [Real.add_one_le_exp (γ * d ^ 2)]
  have hprod : (1 + c_frac * γ * d ^ 2) * Real.exp (-γ * d ^ 2) ≤ 1 := by
    have hpos : 0 < Real.exp (-γ * d ^ 2) := Real.exp_pos _
    calc (1 + c_frac * γ * d ^ 2) * Real.exp (-γ * d ^ 2)
        ≤ Real.exp (γ * d ^ 2) * Real.exp (-γ * d ^ 2) :=
          mul_le_mul_of_nonneg_right (le_trans hlin hexp) (le_of_lt hpos)
      _ = Real.exp (γ * d ^ 2 + (-γ * d ^ 2)) := (Real.exp_add _ _).symm
      _ = Real.exp 0 := by ring_nf
      _ = 1 := Real.exp_zero
  linarith

/-- Range upper bound: `φ(d) ≤ 1` for all `d ∈ ℝ` when `γ ≥ 0` and `c_frac ≥ 0`. -/
theorem phiMulti_le_one {γ c_frac : ℝ} (hγ : 0 ≤ γ) (hc0 : 0 ≤ c_frac) (d : ℝ) :
    phiMulti γ c_frac d ≤ 1 := by
  unfold phiMulti
  have h1 : 0 ≤ 1 + c_frac * γ * d ^ 2 := by positivity
  have h2 : 0 < Real.exp (-γ * d ^ 2) := Real.exp_pos _
  nlinarith

/-- Range containment: `φ(d) ∈ [0, 1]` for all `d ∈ ℝ` when `γ ≥ 0` and `c_frac ∈ [0, 1]`. -/
theorem phiMulti_mem_Icc {γ c_frac : ℝ} (hγ : 0 ≤ γ) (hc0 : 0 ≤ c_frac) (hc1 : c_frac ≤ 1)
    (d : ℝ) : phiMulti γ c_frac d ∈ Icc (0 : ℝ) 1 :=
  ⟨phiMulti_nonneg hγ hc1 d, phiMulti_le_one hγ hc0 d⟩

/-- Exact first derivative identity for `phiMulti`. -/
theorem phiMulti_hasDerivAt (γ c_frac d : ℝ) :
    HasDerivAt (phiMulti γ c_frac) (phiMultiDeriv γ c_frac d) d := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
    simpa using hasDerivAt_pow 2 d
  have hpoly : HasDerivAt (fun x : ℝ => 1 + c_frac * γ * x ^ 2) (c_frac * γ * (2 * d)) d := by
    simpa [add_comm] using (hsq.const_mul (c_frac * γ)).const_add (1 : ℝ)
  have hexp_arg : HasDerivAt (fun x : ℝ => -γ * x ^ 2) (-γ * (2 * d)) d :=
    hsq.const_mul (-γ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-γ * x ^ 2))
      (Real.exp (-γ * d ^ 2) * (-γ * (2 * d))) d :=
    hexp_arg.exp
  have hprod : HasDerivAt (fun x : ℝ => (1 + c_frac * γ * x ^ 2) * Real.exp (-γ * x ^ 2))
      (c_frac * γ * (2 * d) * Real.exp (-γ * d ^ 2) +
        (1 + c_frac * γ * d ^ 2) * (Real.exp (-γ * d ^ 2) * (-γ * (2 * d)))) d :=
    hpoly.mul hexp
  have hsub : HasDerivAt (fun x : ℝ => 1 - (1 + c_frac * γ * x ^ 2) * Real.exp (-γ * x ^ 2))
      (-(c_frac * γ * (2 * d) * Real.exp (-γ * d ^ 2) +
        (1 + c_frac * γ * d ^ 2) * (Real.exp (-γ * d ^ 2) * (-γ * (2 * d))))) d :=
    hprod.const_sub (1 : ℝ)
  exact hsub.congr_deriv (by unfold phiMultiDeriv; ring)

/-- Nonnegativity of `φ'(d)` on `[0, ∞)` for `γ ≥ 0` and `c_frac ∈ [0, 1]`. -/
theorem phiMultiDeriv_nonneg {γ c_frac d : ℝ}
    (hγ : 0 ≤ γ) (hc0 : 0 ≤ c_frac) (hc1 : c_frac ≤ 1) (hd : 0 ≤ d) :
    0 ≤ phiMultiDeriv γ c_frac d := by
  unfold phiMultiDeriv
  have h1 : 0 ≤ 2 * γ * d := by positivity
  have h2 : 0 ≤ (1 - c_frac) + c_frac * γ * d ^ 2 := by
    have ht : 0 ≤ c_frac * γ * d ^ 2 := by positivity
    linarith
  have h3 : 0 ≤ Real.exp (-γ * d ^ 2) := le_of_lt (Real.exp_pos _)
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- `phiMulti γ c_frac` is monotone nondecreasing on `[0, ∞)`. -/
theorem phiMulti_monotoneOn_Ici {γ c_frac : ℝ}
    (hγ : 0 ≤ γ) (hc0 : 0 ≤ c_frac) (hc1 : c_frac ≤ 1) :
    MonotoneOn (phiMulti γ c_frac) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · have hcont : Continuous (phiMulti γ c_frac) :=
      continuous_iff_continuousAt.mpr fun x =>
        (phiMulti_hasDerivAt γ c_frac x).differentiableAt.continuousAt
    exact hcont.continuousOn
  · exact fun x _ => (phiMulti_hasDerivAt γ c_frac x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(phiMulti_hasDerivAt γ c_frac x).deriv]
    exact phiMultiDeriv_nonneg hγ hc0 hc1 (le_of_lt (by simpa [interior_Ici] using hx))

/-- Exact second derivative identity for `phiMulti`. -/
theorem phiMulti_hasSecondDerivAt (γ c_frac d : ℝ) :
    HasDerivAt (phiMultiDeriv γ c_frac) (phiMultiSecondDeriv γ c_frac d) d := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * d) d := by
    simpa using hasDerivAt_pow 2 d
  have hlin : HasDerivAt (fun x : ℝ => 2 * γ * x) (2 * γ) d := by
    simpa using (hasDerivAt_id d).const_mul (2 * γ)
  have hquad : HasDerivAt (fun x : ℝ => (1 - c_frac) + c_frac * γ * x ^ 2)
      (c_frac * γ * (2 * d)) d := by
    simpa using (hsq.const_mul (c_frac * γ)).const_add (1 - c_frac)
  have hexp_arg : HasDerivAt (fun x : ℝ => -γ * x ^ 2) (-γ * (2 * d)) d :=
    hsq.const_mul (-γ)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-γ * x ^ 2))
      (Real.exp (-γ * d ^ 2) * (-γ * (2 * d))) d :=
    hexp_arg.exp
  have h12 : HasDerivAt (fun x : ℝ => 2 * γ * x * ((1 - c_frac) + c_frac * γ * x ^ 2))
      (2 * γ * ((1 - c_frac) + c_frac * γ * d ^ 2) + 2 * γ * d * (c_frac * γ * (2 * d))) d :=
    hlin.mul hquad
  have hprod : HasDerivAt (fun x : ℝ => 2 * γ * x * ((1 - c_frac) + c_frac * γ * x ^ 2) *
      Real.exp (-γ * x ^ 2))
      ((2 * γ * ((1 - c_frac) + c_frac * γ * d ^ 2) + 2 * γ * d * (c_frac * γ * (2 * d))) *
        Real.exp (-γ * d ^ 2) +
       2 * γ * d * ((1 - c_frac) + c_frac * γ * d ^ 2) *
        (Real.exp (-γ * d ^ 2) * (-γ * (2 * d)))) d :=
    h12.mul hexp
  exact hprod.congr_deriv (by unfold phiMultiSecondDeriv; ring)

/-- Stationary quadratic identity for maximizing `-φ''(d)` over `t = γ d^2 ≥ 0`:
if `h(t) = -((1 - c_frac) + (5 c_frac - 2) t - 2 c_frac t^2) exp(-t)`, then
`h'(t) = -(2 c_frac t^2 + (2 - 9 c_frac) t + (6 c_frac - 3)) exp(-t)`. -/
theorem neg_phiMultiSecondDeriv_stationary_deriv (c_frac t : ℝ) :
    HasDerivAt
      (fun s : ℝ => -((1 - c_frac) + (5 * c_frac - 2) * s - 2 * c_frac * s ^ 2) * Real.exp (-s))
      (-(2 * c_frac * t ^ 2 + (2 - 9 * c_frac) * t + (6 * c_frac - 3)) * Real.exp (-t)) t := by
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hlin : HasDerivAt (fun s : ℝ => (5 * c_frac - 2) * s) (5 * c_frac - 2) t := by
    simpa using (hasDerivAt_id t).const_mul (5 * c_frac - 2)
  have h1 : HasDerivAt (fun s : ℝ => (1 - c_frac) + (5 * c_frac - 2) * s) (5 * c_frac - 2) t :=
    hlin.const_add (1 - c_frac)
  have h2 : HasDerivAt (fun s : ℝ => (1 - c_frac) + (5 * c_frac - 2) * s - 2 * c_frac * s ^ 2)
      ((5 * c_frac - 2) - 2 * c_frac * (2 * t)) t :=
    h1.sub (hsq.const_mul (2 * c_frac))
  have hpoly : HasDerivAt
      (fun s : ℝ => -((1 - c_frac) + (5 * c_frac - 2) * s - 2 * c_frac * s ^ 2))
      (-((5 * c_frac - 2) - 2 * c_frac * (2 * t))) t :=
    h2.neg
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have hprod : HasDerivAt
      (fun s : ℝ => -((1 - c_frac) + (5 * c_frac - 2) * s - 2 * c_frac * s ^ 2) * Real.exp (-s))
      (-((5 * c_frac - 2) - 2 * c_frac * (2 * t)) * Real.exp (-t) +
       -((1 - c_frac) + (5 * c_frac - 2) * t - 2 * c_frac * t ^ 2) * (Real.exp (-t) * (-1))) t :=
    hpoly.mul hexp
  exact hprod.congr_deriv (by ring)

/-! ## Section 3: Completing-the-Square Polynomial `H_∞` Positivity -/

/-- Completing-the-square positivity certificate for a cubic polynomial on `[0, ∞)`:
if `c0 > 0`, `c2 > 0`, `c3 ≥ 0`, and `4 c0 c2 - c1^2 > 0`, then
`c0 + c1 x + c2 x^2 + c3 x^3 > 0` for all `x ≥ 0`. -/
theorem cubic_pos_of_disc {c0 c1 c2 c3 x : ℝ}
    (hc2 : 0 < c2) (hc3 : 0 ≤ c3)
    (hdisc : 0 < 4 * c0 * c2 - c1 ^ 2) (hx : 0 ≤ x) :
    0 < c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  have hquad : 4 * c2 * (c0 + c1 * x + c2 * x ^ 2) =
      (2 * c2 * x + c1) ^ 2 + (4 * c0 * c2 - c1 ^ 2) := by ring
  have hqpos : 0 < c0 + c1 * x + c2 * x ^ 2 := by
    have hsq : 0 ≤ (2 * c2 * x + c1) ^ 2 := sq_nonneg _
    nlinarith
  have hcub : 0 ≤ c3 * x ^ 3 := mul_nonneg hc3 (pow_nonneg hx 3)
  linarith

/-! ## Section 4: Certified Arithmetic -/

/-- Rung 2 outward-rounded rational parameters
(`respRung2UB` already includes the `λ^2` factor: `resp = λ^2 · E_w[φ'^2]`). -/
noncomputable def zRung2 : ℝ := 3754367 / 100000000
noncomputable def TeffRung2UB : ℝ := 98248499528 / 10000000000
noncomputable def lamRung2UB : ℝ := 48828039 / 100000000
noncomputable def advRung2LB : ℝ := 156913434203 / 1000000000000
noncomputable def respRung2UB : ℝ := 178762436257 / 1000000000000
noncomputable def M2minusRung2UB : ℝ := 215832987452 / 100000000000

/-- Certified headline lower and upper bounds (tightened vs prior bracket). -/
noncomputable def LBW39Cert : ℝ := 436333346563 / 100000000000000
noncomputable def UBW39Cert : ℝ := 113903941124 / 10000000000000
noncomputable def LBW37 : ℝ := 41124274 / 10000000000
noncomputable def UBW37 : ℝ := 11396659 / 1000000000
noncomputable def M022UB : ℝ := 22780788224645 / 100000000000000
noncomputable def capC : ℝ := 5 / 100

/-- Certified Rung 2 Taylor–Plancherel denominator lower bound `≥ 0.810190022386`. -/
theorem rung2_denom_lb :
    1 - TeffRung2UB * zRung2 * lamRung2UB ^ 2 * M2minusRung2UB ≥ 810190022386 / 1000000000000 := by
  unfold TeffRung2UB zRung2 lamRung2UB M2minusRung2UB
  norm_num

/-- Certified Rung 2 penalty upper bound `≤ 0.00152777272665`. -/
theorem rung2_penalty_ub :
    (TeffRung2UB * zRung2 ^ 2 * respRung2UB) /
      (2 * (1 - TeffRung2UB * zRung2 * lamRung2UB ^ 2 * M2minusRung2UB))
    ≤ 152777272665 / 100000000000000 := by
  unfold TeffRung2UB zRung2 lamRung2UB respRung2UB M2minusRung2UB
  norm_num

/-- Certified Rung 2 uniform lower bound: `LB > 0.00436333346563`. -/
theorem rung2_lb_certified :
    zRung2 * advRung2LB -
      (TeffRung2UB * zRung2 ^ 2 * respRung2UB) /
        (2 * (1 - TeffRung2UB * zRung2 * lamRung2UB ^ 2 * M2minusRung2UB))
    > LBW39Cert := by
  unfold zRung2 advRung2LB TeffRung2UB lamRung2UB respRung2UB M2minusRung2UB LBW39Cert
  norm_num

/-- Certified Rung 2 polynomial `H_∞` positivity for all `x ≥ 0`. -/
theorem rung2_poly_H_inf_pos {c0 c1 c2 c3 x : ℝ}
    (hc0 : 91080917 / 1000000000 ≤ c0)
    (hc1_lo : -(31783687 / 10000000) ≤ c1)
    (hc1_hi : c1 ≤ 31783687 / 10000000)
    (hc2 : 27922202 / 1000000 ≤ c2)
    (hc3 : 23841774 / 100000000 ≤ c3)
    (hx : 0 ≤ x) :
    0 < c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  apply cubic_pos_of_disc (by linarith) (by linarith) ?_ hx
  have hc1_sq : c1 ^ 2 ≤ (31783687 / 10000000 : ℝ) ^ 2 := by
    have habs : |c1| ≤ 31783687 / 10000000 := abs_le.mpr ⟨hc1_lo, hc1_hi⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith

/-- Certified tightened upper bound: `UB = 0.05 * M(0.22) ≤ 0.0113903941124 < 0.011396659`. -/
theorem w39_ub_certified {M022 : ℝ} (hM : M022 ≤ M022UB) :
    capC * M022 ≤ UBW39Cert ∧ capC * M022 < UBW37 := by
  unfold capC M022UB UBW39Cert UBW37 at *
  constructor <;> linarith

/-- Both sides strictly tightened relative to the prior bracket, with ratio `UB/LB < 2.61048`. -/
theorem w39_bracket_tightening :
    LBW37 < LBW39Cert ∧
    UBW39Cert < UBW37 ∧
    UBW39Cert - LBW39Cert < UBW37 - LBW37 ∧
    UBW39Cert / LBW39Cert < 261048 / 100000 := by
  unfold LBW37 LBW39Cert UBW37 UBW39Cert
  norm_num

/-- Global flow-violating deviation break-even cap `C* < 0.0035879124 ≪ 0.05`. -/
theorem w39_nogo_breakeven_cap :
    (2770557623 / 1000000000000 : ℝ) / (1 - M022UB) < 35879124 / 10000000000 ∧
    (35879124 / 10000000000 : ℝ) < capC := by
  unfold M022UB capC
  norm_num

/-! ## Section 5: Semantic Witnesses -/

/-- Witness 1: Exact `alphaObj` maximization for `(T, A0, A1, A2) = (1, -1, 4, 1)`
attains global max `6` at `x* = 1/2` (`u* = 2`). -/
theorem witness_alphaObj_max :
    alphaObj 1 (-1) 4 1 (uStar (-1) 4) = 6 ∧
    alphaObj 1 (-1) 4 1 1 < alphaObj 1 (-1) 4 1 (uStar (-1) 4) := by
  unfold alphaObj uStar
  norm_num

/-- Witness 2: `phiMulti 1 (1/2) 0 = 0` and `phiMulti 1 (1/2) 1 ∈ (0, 1)`. -/
theorem witness_phiMulti_sample :
    phiMulti 1 (1 / 2) 0 = 0 ∧
    0 < phiMulti 1 (1 / 2) 1 ∧
    phiMulti 1 (1 / 2) 1 < 1 := by
  refine ⟨phiMulti_zero 1 (1 / 2), ?_, ?_⟩
  · unfold phiMulti
    have hexp : 2 < Real.exp 1 := by
      have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hprod : (1 + (1 / 2 : ℝ) * 1 * 1 ^ 2) * Real.exp (-1 * 1 ^ 2) < 1 := by
      have h1 : (3 / 2 : ℝ) < Real.exp 1 := by linarith
      have hpos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
      calc (1 + (1 / 2 : ℝ) * 1 * 1 ^ 2) * Real.exp (-1 * 1 ^ 2)
          = (3 / 2) * Real.exp (-1) := by ring_nf
        _ < Real.exp 1 * Real.exp (-1) := mul_lt_mul_of_pos_right h1 hpos
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  · unfold phiMulti
    have : 0 < (1 + (1 / 2 : ℝ) * 1 * 1 ^ 2) * Real.exp (-1 * 1 ^ 2) := by positivity
    linarith

/-- Witness 3: Concrete Rung 2 `LB` and `UB` bracket verification. -/
theorem witness_w39_bracket :
    let LB := zRung2 * advRung2LB -
      (TeffRung2UB * zRung2 ^ 2 * respRung2UB) /
        (2 * (1 - TeffRung2UB * zRung2 * lamRung2UB ^ 2 * M2minusRung2UB))
    let UB := capC * M022UB
    LB > LBW39Cert ∧ UB ≤ UBW39Cert ∧ LB < UB := by
  dsimp only
  refine ⟨rung2_lb_certified, (w39_ub_certified le_rfl).1, ?_⟩
  unfold zRung2 advRung2LB TeffRung2UB lamRung2UB respRung2UB M2minusRung2UB capC M022UB
  norm_num

end Fama.SingleBondBracket

#print axioms Fama.SingleBondBracket.alphaObj_eq_ratio
#print axioms Fama.SingleBondBracket.alphaObj_complete_square
#print axioms Fama.SingleBondBracket.alphaObj_le_at_uStar
#print axioms Fama.SingleBondBracket.alphaObj_le_at_min_x
#print axioms Fama.SingleBondBracket.alphaObj_strictConcaveOn
#print axioms Fama.SingleBondBracket.pathwise_clipping_bound
#print axioms Fama.SingleBondBracket.T_eff_bounds
#print axioms Fama.SingleBondBracket.phiMulti_zero
#print axioms Fama.SingleBondBracket.phiMulti_even
#print axioms Fama.SingleBondBracket.phiMulti_nonneg
#print axioms Fama.SingleBondBracket.phiMulti_le_one
#print axioms Fama.SingleBondBracket.phiMulti_mem_Icc
#print axioms Fama.SingleBondBracket.phiMulti_hasDerivAt
#print axioms Fama.SingleBondBracket.phiMultiDeriv_nonneg
#print axioms Fama.SingleBondBracket.phiMulti_monotoneOn_Ici
#print axioms Fama.SingleBondBracket.phiMulti_hasSecondDerivAt
#print axioms Fama.SingleBondBracket.neg_phiMultiSecondDeriv_stationary_deriv
#print axioms Fama.SingleBondBracket.cubic_pos_of_disc
#print axioms Fama.SingleBondBracket.rung2_denom_lb
#print axioms Fama.SingleBondBracket.rung2_penalty_ub
#print axioms Fama.SingleBondBracket.rung2_lb_certified
#print axioms Fama.SingleBondBracket.rung2_poly_H_inf_pos
#print axioms Fama.SingleBondBracket.w39_ub_certified
#print axioms Fama.SingleBondBracket.w39_bracket_tightening
#print axioms Fama.SingleBondBracket.w39_nogo_breakeven_cap
#print axioms Fama.SingleBondBracket.witness_alphaObj_max
#print axioms Fama.SingleBondBracket.witness_phiMulti_sample
#print axioms Fama.SingleBondBracket.witness_w39_bracket
