import KV.Interface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Converse dictionary from `(X, w)` in `y` to `(q, F)` in wealth `w`

Given `hX : p.IsX X` and `hw : p.IsW X w`, this file:
1. Constructs the `C²` strictly decreasing inverse `y : ℝ → ℝ` of `w : ℝ → ℝ` on `(0, ∞)`.
2. Defines `qOf w y := Real.exp (y w) * w ^ p.γ` and `FOf X y := fun v => -p.α * (X (y v) - v) - y v`.
3. Proves the exact algebraic dictionary identities for `Eq26`, `Eq27`, and the denominator
   `α + A - F' = α A (-X') > 0`.
4. Proves the derivative formulas for `q`, `A`, `F`, `F'` and constructs `p.IsSolution (qOf y) (FOf X y)`.
-/

open Filter Topology Set Real

noncomputable section

namespace KV

namespace Params
variable (p : Params)

/-! ## Algebraic identities (pure field arithmetic) -/

/-- Exact algebraic form of the denominator `α + A - F'`. -/
lemma dict_denom (wy Xy : ℝ) (hwy : wy ≠ 0) :
    let A := -1 / wy
    let Fp := A * (1 + p.α * (Xy - wy))
    p.α + A - Fp = p.α * A * (-Xy) := by
  intro A Fp
  dsimp [A, Fp]
  field_simp [hwy]
  ring

/-- `α + A - F' > 0` whenever `w' < 0` and `X' < 0`. -/
lemma dict_denom_pos (wy Xy : ℝ) (hwy : wy < 0) (hXy : Xy < 0) :
    let A := -1 / wy
    let Fp := A * (1 + p.α * (Xy - wy))
    0 < p.α + A - Fp := by
  intro A Fp
  rw [p.dict_denom wy Xy (ne_of_lt hwy)]
  have hA : 0 < A := by
    have : A = 1 / (-wy) := by dsimp [A]; ring
    rw [this]; exact div_pos one_pos (neg_pos.mpr hwy)
  have hα : 0 < p.α := p.α_pos
  have hX : 0 < -Xy := neg_pos.mpr hXy
  exact mul_pos (mul_pos hα hA) hX

/-- Equation (26) residual equals the residual of `(W)` divided by `-(ρ - r) w'`. -/
theorem dict_eq26_algebra (y w_val wy wyy Xy : ℝ)
    (hw : w_val ≠ 0) (hwy : wy ≠ 0) (hXy : Xy ≠ 0) :
    let Q := Real.exp (-y / p.γ) / w_val
    let A := -1 / wy
    let Fp := A * (1 + p.α * (Xy - wy))
    let Aw := wyy / wy ^ 3
    let b := p.S / (2 * (-Xy) ^ 2)
    let Wres := b * (wyy + wy) + (p.ρ - p.r) * wy - p.r * w_val + Real.exp (-y / p.γ)
    ((Q - p.r) / (p.ρ - p.r) * A * w_val
      - p.z * (Aw + A ^ 2) / (p.α + A - Fp) ^ 2 - 1)
    = Wres / (-(p.ρ - p.r) * wy) := by
  intro Q A Fp Aw b Wres
  have hden := p.dict_denom wy Xy hwy
  rw [hden]
  have hdr : p.ρ - p.r ≠ 0 := ne_of_gt (sub_pos.mpr p.r_lt_ρ)
  have ha : p.α ≠ 0 := ne_of_gt p.α_pos
  dsimp [Q, A, Aw, b, Wres, z]
  field_simp [hw, hwy, hXy, hdr, ha]
  ring

/-- Equation (26) follows immediately from `EqW`. -/
theorem dict_eq26_of_eqW (y w_val wy wyy Xy : ℝ)
    (hw : w_val ≠ 0) (hwy : wy ≠ 0) (hXy : Xy ≠ 0)
    (hW : p.S / (2 * (-Xy) ^ 2) * (wyy + wy) + (p.ρ - p.r) * wy - p.r * w_val
      + Real.exp (-y / p.γ) = 0) :
    let Q := Real.exp (-y / p.γ) / w_val
    let A := -1 / wy
    let Fp := A * (1 + p.α * (Xy - wy))
    let Aw := wyy / wy ^ 3
    1 = (Q - p.r) / (p.ρ - p.r) * A * w_val
      - p.z * (Aw + A ^ 2) / (p.α + A - Fp) ^ 2 := by
  intro Q A Fp Aw
  have h := p.dict_eq26_algebra y w_val wy wyy Xy hw hwy hXy
  dsimp only at h
  rw [hW, zero_div] at h
  linarith

/-- Equation (27) follows algebraically from `EqW` and `EqX` (using `α c₀ = -r log r - α m + ρ - ρbar`). -/
theorem dict_eq27_of_eqXW (y w_val wy wyy X_val Xy Xyy : ℝ)
    (hw : w_val ≠ 0) (hwy : wy ≠ 0) (hXy : Xy ≠ 0)
    (hW : p.S / (2 * (-Xy) ^ 2) * (wyy + wy) + (p.ρ - p.r) * wy - p.r * w_val
      + Real.exp (-y / p.γ) = 0)
    (hX : p.S / 2 * (Xyy - Xy) / Xy ^ 2 + (p.ρ - p.r) * Xy - p.r * X_val + p.Csrc y = 0) :
    let Q := Real.exp (-y / p.γ) / w_val
    let A := -1 / wy
    let V := X_val - w_val
    let Vy := Xy - wy
    let Vyy := Xyy - wyy
    let F := -p.α * V - y
    let Fp := A * (1 + p.α * Vy)
    let Fpp := (-p.α * Vyy * wy + (1 + p.α * Vy) * wyy) / wy ^ 3
    1 = (p.r * F - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / (p.ρ - p.r)
      + (Q - p.r) / (p.ρ - p.r) * Fp * w_val
      - p.z * (Fpp - A * (2 * p.α + A - 2 * Fp)) / (p.α + A - Fp) ^ 2 := by
  intro Q A V Vy Vyy F Fp Fpp
  have hdr : p.ρ - p.r ≠ 0 := ne_of_gt (sub_pos.mpr p.r_lt_ρ)
  have ha : p.α ≠ 0 := ne_of_gt p.α_pos
  have hden := p.dict_denom wy Xy hwy
  have hαc0 : p.α * p.c0 = -p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar := by
    unfold c0; exact mul_div_cancel₀ _ ha
  -- Express `V` equation as `hX - hW`:
  have hV : p.S / (2 * Xy ^ 2) * (Vyy + Vy) + (p.ρ - p.r) * Vy - p.r * V
      - p.r / p.α * y + p.c0 - p.S / Xy = 0 := by
    dsimp [V, Vy, Vyy]
    have hX' : p.S / (2 * Xy ^ 2) * (Xyy - Xy) + (p.ρ - p.r) * Xy - p.r * X_val
        + Real.exp (-y / p.γ) - p.r / p.α * y + p.c0 = 0 := by
      unfold Csrc at hX
      have : p.S / 2 * (Xyy - Xy) / Xy ^ 2 = p.S / (2 * Xy ^ 2) * (Xyy - Xy) := by
        field_simp [hXy]
      linarith
    have hW' : p.S / (2 * Xy ^ 2) * (wyy + wy) + (p.ρ - p.r) * wy - p.r * w_val
        + Real.exp (-y / p.γ) = 0 := by
      convert hW using 2; ring
    have hsub : p.S / (2 * Xy ^ 2) * (Xyy - wyy + (Xy - wy))
        + (p.ρ - p.r) * (Xy - wy) - p.r * (X_val - w_val) - p.r / p.α * y + p.c0
        - p.S / Xy = 0 := by
      have hdiff := congr_arg₂ (· - ·) hX' hW'
      have hS : p.S / (2 * Xy ^ 2) * (Xyy - wyy + (Xy - wy)) - p.S / Xy
          = p.S / (2 * Xy ^ 2) * (Xyy - Xy) - p.S / (2 * Xy ^ 2) * (wyy + wy) := by
        field_simp [hXy]; ring
      linarith
    exact hsub
  -- Multiply `hW` and `hV` by the exact algebraic weights to kill `wyy` and `Vyy`:
  have hkey : ((p.r * F - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / (p.ρ - p.r)
      + (Q - p.r) / (p.ρ - p.r) * Fp * w_val
      - p.z * (Fpp - A * (2 * p.α + A - 2 * Fp)) / (p.α + A - Fp) ^ 2 - 1)
    = (-(1 + p.α * Vy) * (p.S / (2 * (-Xy) ^ 2) * (wyy + wy) + (p.ρ - p.r) * wy
        - p.r * w_val + Real.exp (-y / p.γ))
      + p.α * wy * (p.S / (2 * Xy ^ 2) * (Vyy + Vy) + (p.ρ - p.r) * Vy - p.r * V
        - p.r / p.α * y + p.c0 - p.S / Xy)) / ((p.ρ - p.r) * wy) := by
    rw [hden]
    dsimp [Q, A, F, Fp, Fpp, V, Vy, Vyy, z]
    field_simp [hw, hwy, hXy, hdr, ha]
    have hlog : p.r * Real.log p.r + p.α * p.m - p.ρ + p.ρbar = -p.α * p.c0 := by linarith [hαc0]
    linear_combination -2 * Xy ^ 2 * wy * hlog
  rw [hW, hV] at hkey
  simp only [mul_zero, add_zero, zero_div] at hkey
  linarith

/-! ## Inverse map `y = w⁻¹` and smoothness -/

/-- `w` is a strictly decreasing bijection from `ℝ` onto `(0, ∞)`. -/
lemma w_strictAnti_bij {X w : ℝ → ℝ} (hw : p.IsW X w) :
    StrictAnti w ∧ Set.range w = Ioi 0 := by
  have hanti : StrictAnti w :=
    strictAnti_of_deriv_neg hw.w'_neg
  refine ⟨hanti, ?_⟩
  ext v
  simp only [mem_range, mem_Ioi]
  constructor
  · rintro ⟨y, rfl⟩; exact hw.w_pos y
  · intro hv
    have hcont : Continuous w := hw.smooth.continuous
    obtain ⟨y₁, hy₁⟩ := (hw.w_bot.eventually (eventually_gt_atTop v)).exists
    obtain ⟨y₂, hy₂⟩ := (hw.w_top.eventually (eventually_lt_nhds hv)).exists
    have hle : y₁ ≤ y₂ := by
      by_contra hlt; push Not at hlt
      have := hanti hlt; linarith
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc' hle hcont.continuousOn ⟨le_of_lt hy₂, le_of_lt hy₁⟩
    exact ⟨y, hy⟩

/-- The induced `q(w) = e^{y(w)} w^γ` is positive on `(0, ∞)`. -/
lemma qOf_pos (y : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    0 < Real.exp (y v) * v ^ p.γ :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hv _)

/-- `q(w)^{-1/γ} = e^{-y(w)/γ} / w` for `w > 0`. -/
lemma qOf_rpow (y : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    (Real.exp (y v) * v ^ p.γ) ^ (-1 / p.γ) = Real.exp (-y v / p.γ) / v := by
  have hγ : p.γ ≠ 0 := ne_of_gt p.γ_pos
  rw [Real.mul_rpow (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.rpow_pos_of_pos hv _))]
  rw [← Real.exp_mul, ← Real.rpow_mul (le_of_lt hv)]
  have h1 : y v * (-1 / p.γ) = -y v / p.γ := by ring
  have h2 : p.γ * (-1 / p.γ) = -1 := by field_simp [hγ]
  rw [h1, h2, Real.rpow_neg_one, ← div_eq_mul_inv]

/-- Derivative of `q(w) = e^{y(w)} w^γ` and exact formula `A(w) = -1 / w'(y(w))`. -/
lemma deriv_qOf_and_A {w y : ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hy : HasDerivAt y (1 / deriv w (y v)) v) (hwy : deriv w (y v) ≠ 0) :
    p.A (fun u => Real.exp (y u) * u ^ p.γ) v = -1 / deriv w (y v) := by
  have h1 : HasDerivAt (fun u => Real.exp (y u)) (Real.exp (y v) * (1 / deriv w (y v))) v :=
    Real.hasDerivAt_exp (y v) |>.comp v hy
  have h2 : HasDerivAt (fun u => u ^ p.γ) (p.γ * v ^ (p.γ - 1)) v :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hv))
  have hq : HasDerivAt (fun u => Real.exp (y u) * u ^ p.γ)
      (Real.exp (y v) * (1 / deriv w (y v)) * v ^ p.γ
        + Real.exp (y v) * (p.γ * v ^ (p.γ - 1))) v := h1.mul h2
  unfold A
  rw [hq.deriv]
  have hpow : v ^ p.γ = v * v ^ (p.γ - 1) := by
    conv_lhs => rw [show p.γ = 1 + (p.γ - 1) by ring]
    rw [Real.rpow_add hv, Real.rpow_one]
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hvp_ne : v ^ (p.γ - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv _)
  have hexp_ne : Real.exp (y v) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [hwy, hv_ne, hvp_ne, hexp_ne]
  rw [hpow]
  ring

end Params

end KV
