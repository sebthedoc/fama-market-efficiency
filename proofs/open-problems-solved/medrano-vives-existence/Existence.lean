import Mathlib

/-!
# Medrano and Vives (2001): Non-Existence of Market-Order Linear Equilibrium for Some Parameters

Medrano & Vives (2001, p. 229) write:
> "We conjecture that the linear equilibrium exists and is unique for all parameter
> configurations."

The draft of Vives (2009, Ch. 9, p. 30) says "we may expect" the same. Both name as support
the cases `μ = 0`, `μ = 1`, and two rounds with `γ₁` close to zero. The last remark is not
contradicted here: it fixes the other parameters and then lets `γ₁` fall.

This file **refutes** the existence half of the conjecture (uniqueness is not touched) for the exact raw `LinearEquilibrium` structure of
Proposition 9.3 (Vives 2009, p. 29; MV2001 Prop. 1, p. 228), copied **word for word** from
`Main.lean` (no field changed, no hypothesis added):

```lean
theorem market_order_nonexistence :
    ¬ Nonempty (LinearEquilibrium 2 1 1 1 (1 / 100) (1 / 2) (1 / 100))
```
-/

namespace MedranoVivesExistence

/-- Exact copy of `LinearEquilibrium` from `Main.lean` (word for word, no field changed).
Exact raw equilibrium system of Medrano & Vives (2001, Prop. 1, p. 228) and
Vives (2009, Ch. 9, Prop. 9.3, p. 29) for **market orders**. -/
structure LinearEquilibrium (T : ℕ) (τθ τu τε ρ μ γ : ℝ) where
  hT : 1 ≤ T
  hτθ : 0 < τθ
  hτu : 0 < τu
  hτε : 0 < τε
  hρ : 0 < ρ
  hμ_pos : 0 < μ
  hμ_le : μ ≤ 1
  hγ_pos : 0 < γ
  hγ_lt : γ < 1
  τ : ℕ → ℝ
  lam : ℕ → ℝ
  a : ℕ → ℝ
  α : ℕ → ℝ
  A : ℕ → ℝ
  h : ℕ → ℝ
  hτ0 : τ 0 = τθ
  hA_eq : ∀ t, 1 ≤ t → t ≤ T → A t = μ * α t + (1 - μ) * a t
  hτ_rec : ∀ t, 1 ≤ t → t ≤ T → τ t = τ (t - 1) + τu * (A t) ^ 2
  hlameq : ∀ t, 1 ≤ t → t ≤ T → lam t = τu * A t / τ t
  ha_eq : ∀ t, 1 ≤ t → t ≤ T → a t = (ρ * (τε⁻¹ + (τ (t - 1))⁻¹ - (τ t)⁻¹))⁻¹
  hα_T : 2 * μ * α T * lam T = 1 - (1 - μ) * lam T * a T
  hα_lt : ∀ t, 1 ≤ t → t < T →
    α t = (1 - (1 - μ) * lam t * a t) / (2 * μ * lam t) *
      ((γ ^ (T - t) - 2 * (1 - γ ^ (T - t)) * μ * lam t * h t) /
       (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * lam t * h t))
  hh_T : h T = 0
  hh_rec : ∀ t, 2 ≤ t → t ≤ T →
    h (t - 1) = (1 - lam t * A t) *
      (γ ^ (T - t) * α t + (1 - γ ^ (T - t)) * h t * (1 - lam t * A t))
  hSOC : ∀ t, 1 ≤ t → t ≤ T →
    0 < lam t * μ * (γ ^ (T - t) - (1 - γ ^ (T - t)) * μ * lam t * h t)

/-- Pure algebraic impossibility for the reduced two-round variables `(x1, x2, c1, c2)`. -/
lemma market_order_no_pair {x1 x2 c1 c2 : ℝ}
    (hx1_0 : 0 < x1) (hx1_1 : x1 < 1)
    (hx2_0 : 0 < x2) (hx2_1 : x2 < 1)
    (hc1_0 : 0 < c1) (hc1_1 : c1 < 1)
    (hc2_0 : 0 < c2) (_hc2_1 : c2 < 1)
    (hden1 : 0 < 1 - 2 * x1 + c1)
    (hx2_eq : x2 = (1 + c2) / 2)
    (hc1_eq : c1 = 50 * Real.sqrt (x1 * (1 - x1)) / (1 + x1))
    (hc2_eq : c2 = 50 * Real.sqrt (x2 * (1 - x2) * (1 - x1)) / (1 + x2 * (1 - x1)))
    (hbal : Real.sqrt x1 * (1 - x1) / (1 - 2 * x1 + c1) =
      (1 / (99 * (1 - c2))) * Real.sqrt (x2 / (1 - x2))) : False := by
  have h1mx1 : 0 < 1 - x1 := by linarith
  have h1mx2 : 0 < 1 - x2 := by linarith
  have hquad1 : 0 < 2501 * x1 ^ 2 - 2498 * x1 + 1 := by
    have hlt : 50 * Real.sqrt (x1 * (1 - x1)) < 1 + x1 := by
      have := hc1_1; rw [hc1_eq, div_lt_one (by linarith)] at this; exact this
    have hsq : (50 * Real.sqrt (x1 * (1 - x1))) ^ 2 < (1 + x1) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hx1_0) (le_of_lt h1mx1))] at hsq
    nlinarith
  have hsplit : x1 < 1 / 2000 ∨ 998 / 1000 < x1 := by
    by_contra h
    push Not at h
    have h1 : 1 / 2000 ≤ x1 := h.1
    have h2 : x1 ≤ 998 / 1000 := h.2
    have hfac : (x1 - 1 / 2000) * (x1 - 998 / 1000) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  rcases hsplit with hx1_small | hx1_big
  · -- Case 1: x1 < 1/2000 ⇒ LHS < 1/36 < 4 < RHS
    have hlhs_lt : Real.sqrt x1 * (1 - x1) / (1 - 2 * x1 + c1) < 1 / 36 := by
      have hsx1 : Real.sqrt x1 < 1 / 40 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 40)]
        exact Real.sqrt_lt_sqrt (le_of_lt hx1_0) (by linarith)
      have hnum : Real.sqrt x1 * (1 - x1) < 1 / 40 := by nlinarith
      have hden : (9 : ℝ) / 10 < 1 - 2 * x1 + c1 := by linarith
      rw [div_lt_iff₀ hden1]
      nlinarith
    have hx2_big : 99 / 100 < x2 := by
      by_contra hle
      push Not at hle
      have h1mx1_ge : (1 : ℝ) / 2 < 1 - x1 := by linarith
      have h1mx2_ge : (1 : ℝ) / 100 ≤ 1 - x2 := by linarith
      have hx2_ge : (1 : ℝ) / 2 < x2 := by linarith
      have hprod_ge : (1 : ℝ) / 400 < x2 * (1 - x2) * (1 - x1) := by
        have h1 : (1 : ℝ) / 200 ≤ x2 * (1 - x2) := by nlinarith
        nlinarith
      have hsr_ge : (1 : ℝ) / 20 < Real.sqrt (x2 * (1 - x2) * (1 - x1)) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hden_le : 1 + x2 * (1 - x1) ≤ 2 := by nlinarith
      have hden_p : 0 < 1 + x2 * (1 - x1) := by positivity
      have hc2_gt : 1 < c2 := by
        rw [hc2_eq, lt_div_iff₀ hden_p]
        nlinarith
      linarith
    have hy2_gt : 9 < Real.sqrt (x2 / (1 - x2)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
      exact Real.sqrt_lt_sqrt (by norm_num) ((lt_div_iff₀ h1mx2).mpr (by linarith))
    have hfac_gt : (50 : ℝ) / 99 < 1 / (99 * (1 - c2)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hrhs_gt : 4 < (1 / (99 * (1 - c2))) * Real.sqrt (x2 / (1 - x2)) := by nlinarith
    linarith
  · -- Case 2: x1 > 998/1000 ⇒ LHS > 2/5 > 15/99 > RHS
    have hlhs_gt : 2 / 5 < Real.sqrt x1 * (1 - x1) / (1 - 2 * x1 + c1) := by
      have hden_lt : 1 - 2 * x1 + c1 < 2 * (1 - x1) := by linarith
      have hsx1_gt : (4 : ℝ) / 5 < Real.sqrt x1 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      rw [lt_div_iff₀ hden1]
      nlinarith
    have hx2_lt : x2 < 9 / 10 := by
      by_contra hge
      push Not at hge
      have h1mx1_lt : 1 - x1 < 1 / 500 := by linarith
      have h1mx2_le : 1 - x2 ≤ 1 / 10 := by linarith
      have hprod_lt : x2 * (1 - x2) * (1 - x1) < 1 / 5000 := by
        have h1 : x2 * (1 - x2) ≤ 1 / 10 := by nlinarith
        nlinarith
      have hsr_lt : Real.sqrt (x2 * (1 - x2) * (1 - x1)) < 1 / 70 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 70)]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      have hden_ge : 1 ≤ 1 + x2 * (1 - x1) := by nlinarith
      have hden_p : 0 < 1 + x2 * (1 - x1) := by linarith
      have hc2_lt : c2 < 5 / 7 := by
        rw [hc2_eq, div_lt_iff₀ hden_p]
        nlinarith
      linarith
    have hy2_lt : Real.sqrt (x2 / (1 - x2)) < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (div_nonneg (le_of_lt hx2_0) (le_of_lt h1mx2))
        ((div_lt_iff₀ h1mx2).mpr (by linarith))
    have hfac_lt : 1 / (99 * (1 - c2)) < 5 / 99 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hrhs_lt : (1 / (99 * (1 - c2))) * Real.sqrt (x2 / (1 - x2)) < 2 / 5 := by
      nlinarith [Real.sqrt_nonneg (x2 / (1 - x2))]
    linarith

set_option maxHeartbeats 400000 in
/-- **Disproof of universal existence for market orders:**
    For `T = 2`, `τθ = τu = τε = 1`, `ρ = 1/100`, `μ = 1/2`, `γ = 1/100`,
    **no** `LinearEquilibrium` exists satisfying Proposition 9.3 (p. 29) / MV2001 Prop. 1 (p. 228). -/
theorem market_order_nonexistence :
    ¬ Nonempty (LinearEquilibrium 2 1 1 1 (1 / 100) (1 / 2) (1 / 100)) := by
  rintro ⟨E⟩
  have hτ0 : E.τ 0 = 1 := E.hτ0
  have hτ0_pos : 0 < E.τ 0 := by linarith
  have hτ1_eq : E.τ 1 = E.τ 0 + (E.A 1) ^ 2 := by
    have := E.hτ_rec 1 (by norm_num) (by norm_num); norm_num at this; linarith
  have hτ2_eq : E.τ 2 = E.τ 1 + (E.A 2) ^ 2 := by
    have := E.hτ_rec 2 (by norm_num) (by norm_num); norm_num at this; linarith
  have hτ1_pos : 0 < E.τ 1 := by linarith [sq_nonneg (E.A 1)]
  have hτ2_pos : 0 < E.τ 2 := by linarith [sq_nonneg (E.A 2)]
  have hlam2_pos : 0 < E.lam 2 := by
    have := E.hSOC 2 (by norm_num) (by norm_num); norm_num at this; exact this
  have hlam2_eq : E.lam 2 = E.A 2 / E.τ 2 := by
    have := E.hlameq 2 (by norm_num) (by norm_num); norm_num at this; exact this
  have hA2_pos : 0 < E.A 2 := by
    rw [hlam2_eq, div_pos_iff_of_pos_right hτ2_pos] at hlam2_pos; exact hlam2_pos
  have hx2_pos : 0 < E.lam 2 * E.A 2 := mul_pos hlam2_pos hA2_pos
  have hx2_rat : E.lam 2 * E.A 2 = 1 - E.τ 1 / E.τ 2 := by
    rw [hlam2_eq]; field_simp [ne_of_gt hτ2_pos]; linarith
  have h1mx2_pos : 0 < 1 - E.lam 2 * E.A 2 := by
    rw [hx2_rat]
    have : 1 - (1 - E.τ 1 / E.τ 2) = E.τ 1 / E.τ 2 := by ring
    rw [this]; exact div_pos hτ1_pos hτ2_pos
  have hx2_lt1 : E.lam 2 * E.A 2 < 1 := by linarith
  have ha2_eq : E.a 2 = 100 / (1 + (E.lam 2 * E.A 2) / E.τ 1) := by
    have hraw := E.ha_eq 2 (by norm_num) (by norm_num)
    norm_num at hraw
    have hdiff : (E.τ 1)⁻¹ - (E.τ 2)⁻¹ = (E.lam 2 * E.A 2) / E.τ 1 := by
      have hrat : E.τ 1 / E.τ 2 = 1 - E.lam 2 * E.A 2 := by linarith
      field_simp [ne_of_gt hτ1_pos, ne_of_gt hτ2_pos] at hrat ⊢; linarith
    have h2 : E.a 2 = 100 * (1 + ((E.τ 1)⁻¹ - (E.τ 2)⁻¹))⁻¹ := by
      rw [hraw, show 1 + (E.τ 1)⁻¹ - (E.τ 2)⁻¹ = 1 + ((E.τ 1)⁻¹ - (E.τ 2)⁻¹) by ring, mul_comm]
    rw [h2, hdiff]
    field_simp [ne_of_gt (show 0 < 1 + (E.lam 2 * E.A 2) / E.τ 1 by positivity)]
  have ha2_pos : 0 < E.a 2 := by rw [ha2_eq]; positivity
  have hc2_pos : 0 < (1 / 2) * E.lam 2 * E.a 2 := by positivity
  have hA2_eq : E.A 2 = (1 / 2) * E.α 2 + (1 / 2) * E.a 2 := by
    have := E.hA_eq 2 (by norm_num) (by norm_num); norm_num at this; exact this
  have hα2_eq : E.α 2 * E.lam 2 = 1 - (1 / 2) * E.lam 2 * E.a 2 := by linarith [E.hα_T]
  have hx2_eq_c2 : E.lam 2 * E.A 2 = (1 + (1 / 2) * E.lam 2 * E.a 2) / 2 := by
    rw [hA2_eq]; linarith
  have hc2_lt1 : (1 / 2) * E.lam 2 * E.a 2 < 1 := by linarith
  have hh1_eq : (1 / 2) * E.h 1 =
      (1 - E.lam 2 * E.A 2) * (1 - (1 / 2) * E.lam 2 * E.a 2) / (2 * E.lam 2) := by
    have hh := E.hh_rec 2 (by norm_num) (by norm_num)
    rw [E.hh_T] at hh; norm_num at hh
    have hμa2 : (1 / 2) * E.α 2 = (1 - (1 / 2) * E.lam 2 * E.a 2) / (2 * E.lam 2) := by
      exact eq_div_of_mul_eq (by linarith) (by linarith)
    calc (1 / 2) * E.h 1 = (1 - E.lam 2 * E.A 2) * ((1 / 2) * E.α 2) := by rw [hh]; ring
      _ = _ := by rw [hμa2]; ring
  have hh1_pos : 0 < E.h 1 := by
    have : 0 < (1 / 2) * E.h 1 := by rw [hh1_eq]; positivity
    linarith
  have hsoc1 : 0 < E.lam 1 * (1 / 2) * (1 / 100 - (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1)) := by
    have := E.hSOC 1 (by norm_num) (by norm_num); norm_num at this
    convert this using 1; ring
  have hlam1_pos : 0 < E.lam 1 := by
    by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with hlt | heq
    · have : 0 < 1 / 100 - (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1) := by nlinarith
      nlinarith
    · rw [heq] at hsoc1; norm_num at hsoc1
  have hlam1_eq : E.lam 1 = E.A 1 / E.τ 1 := by
    have := E.hlameq 1 (by norm_num) (by norm_num); norm_num at this; exact this
  have hA1_pos : 0 < E.A 1 := by
    rw [hlam1_eq, div_pos_iff_of_pos_right hτ1_pos] at hlam1_pos; exact hlam1_pos
  have hx1_pos : 0 < E.lam 1 * E.A 1 := mul_pos hlam1_pos hA1_pos
  have hx1_rat : E.lam 1 * E.A 1 = 1 - 1 / E.τ 1 := by
    rw [hlam1_eq]; field_simp [ne_of_gt hτ1_pos]; linarith
  have h1mx1_pos : 0 < 1 - E.lam 1 * E.A 1 := by
    rw [hx1_rat]
    have : 1 - (1 - 1 / E.τ 1) = 1 / E.τ 1 := by ring
    rw [this]; exact div_pos one_pos hτ1_pos
  have hx1_lt1 : E.lam 1 * E.A 1 < 1 := by linarith
  have ha1_eq : E.a 1 = 100 / (1 + E.lam 1 * E.A 1) := by
    have hraw := E.ha_eq 1 (by norm_num) (by norm_num)
    norm_num at hraw
    have hdiff : (E.τ 0)⁻¹ - (E.τ 1)⁻¹ = E.lam 1 * E.A 1 := by
      rw [hτ0, inv_one, hx1_rat]; ring
    have h2 : E.a 1 = 100 * (1 + ((E.τ 0)⁻¹ - (E.τ 1)⁻¹))⁻¹ := by
      rw [hraw, show 1 + (E.τ 0)⁻¹ - (E.τ 1)⁻¹ = 1 + ((E.τ 0)⁻¹ - (E.τ 1)⁻¹) by ring, mul_comm]
    rw [h2, hdiff]
    field_simp [ne_of_gt (show 0 < 1 + E.lam 1 * E.A 1 by linarith)]
  have ha1_pos : 0 < E.a 1 := by rw [ha1_eq]; positivity
  have hc1_pos : 0 < (1 / 2) * E.lam 1 * E.a 1 := by positivity
  have hq1_pos : 0 < (1 / 2) * E.lam 1 * E.h 1 := by positivity
  have hD1_pos : 0 < 1 / 100 - (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1) := by nlinarith
  have hq1_rel : (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1) =
      (1 / 100) * (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) /
      (2 * (1 - E.lam 1 * E.A 1)) := by
    have hA1 := E.hA_eq 1 (by norm_num) (by norm_num); norm_num at hA1
    have hα1 := E.hα_lt 1 (by norm_num) (by norm_num); norm_num at hα1
    have hmul_raw : (E.lam 1 * E.A 1 - (1 / 2) * E.lam 1 * E.a 1) =
        (1 - (1 / 2) * E.lam 1 * E.a 1) / 2 *
        ((1 / 100 - 99 / 100 * E.lam 1 * E.h 1) /
         (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)) := by
      have h1 : E.lam 1 * E.A 1 - (1 / 2) * E.lam 1 * E.a 1 = (1 / 2) * E.lam 1 * E.α 1 := by
        rw [hA1]; ring
      rw [h1, hα1]
      have hlam_ne : E.lam 1 ≠ 0 := ne_of_gt hlam1_pos
      calc (1 / 2) * E.lam 1 *
            ((1 - (1 / 2) * E.lam 1 * E.a 1) / E.lam 1 *
              ((1 / 100 - 99 / 100 * E.lam 1 * E.h 1) /
               (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)))
          = ((1 / 2) * (1 - (1 / 2) * E.lam 1 * E.a 1) * (E.lam 1 / E.lam 1)) *
              ((1 / 100 - 99 / 100 * E.lam 1 * E.h 1) /
               (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)) := by ring
        _ = _ := by rw [div_self hlam_ne]; ring
    have hden_ne : (1 / 100 - 99 / 200 * E.lam 1 * E.h 1) ≠ 0 := by linarith
    have hcross : 2 * (E.lam 1 * E.A 1 - (1 / 2) * E.lam 1 * E.a 1) *
        (1 / 100 - 99 / 200 * E.lam 1 * E.h 1) =
        (1 - (1 / 2) * E.lam 1 * E.a 1) *
        (1 / 100 - 99 / 100 * E.lam 1 * E.h 1) := by
      have h := congr_arg (fun z => z * (2 * (1 / 100 - 99 / 200 * E.lam 1 * E.h 1))) hmul_raw
      have hsimp : (1 - (1 / 2) * E.lam 1 * E.a 1) / 2 *
          ((1 / 100 - 99 / 100 * E.lam 1 * E.h 1) / (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)) *
          (2 * (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)) =
          (1 - (1 / 2) * E.lam 1 * E.a 1) * (1 / 100 - 99 / 100 * E.lam 1 * E.h 1) := by
        calc _ = (1 - (1 / 2) * E.lam 1 * E.a 1) * (1 / 100 - 99 / 100 * E.lam 1 * E.h 1) *
              ((1 / 100 - 99 / 200 * E.lam 1 * E.h 1) / (1 / 100 - 99 / 200 * E.lam 1 * E.h 1)) := by ring
          _ = _ := by rw [div_self hden_ne, mul_one]
      rw [hsimp] at h
      linarith
    exact eq_div_of_mul_eq (by linarith) (by linarith)
  have hq1_mul : (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1) * (2 * (1 - E.lam 1 * E.A 1)) =
      (1 / 100) * (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) := by
    have hne : 2 * (1 - E.lam 1 * E.A 1) ≠ 0 := by linarith only [h1mx1_pos]
    exact (eq_div_iff hne).mp hq1_rel
  have hden1_pos : 0 < 1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1 := by
    have hpos : 0 < (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1) * (2 * (1 - E.lam 1 * E.A 1)) :=
      mul_pos (mul_pos (by norm_num) hq1_pos) (by linarith only [h1mx1_pos])
    linarith only [hq1_mul, hpos]
  have hc1_lt1 : (1 / 2) * E.lam 1 * E.a 1 < 1 := by
    have hpos : 0 < (1 / 100 - (99 / 100) * ((1 / 2) * E.lam 1 * E.h 1)) * (2 * (1 - E.lam 1 * E.A 1)) :=
      mul_pos hD1_pos (by linarith only [h1mx1_pos])
    linarith only [hq1_mul, hpos]
  have hlam1_sqrt : E.lam 1 = Real.sqrt (E.lam 1 * E.A 1 * (1 - E.lam 1 * E.A 1)) := by
    have hsq : (E.lam 1) ^ 2 = E.lam 1 * E.A 1 * (1 - E.lam 1 * E.A 1) := by
      have h1 : (E.lam 1) ^ 2 = E.lam 1 * E.A 1 / E.τ 1 := by
        calc (E.lam 1) ^ 2 = E.lam 1 * (E.A 1 / E.τ 1) := by rw [sq, ← hlam1_eq]
          _ = E.lam 1 * E.A 1 / E.τ 1 := by ring
      have h2 : 1 / E.τ 1 = 1 - E.lam 1 * E.A 1 := by linarith
      rw [h1, show E.lam 1 * E.A 1 / E.τ 1 = E.lam 1 * E.A 1 * (1 / E.τ 1) by ring, h2]
    rw [← hsq, Real.sqrt_sq (le_of_lt hlam1_pos)]
  have hlam2_sqrt : E.lam 2 =
      Real.sqrt (E.lam 2 * E.A 2 * (1 - E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1)) := by
    have hsq : (E.lam 2) ^ 2 =
        E.lam 2 * E.A 2 * (1 - E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1) := by
      have h1 : (E.lam 2) ^ 2 = E.lam 2 * E.A 2 / E.τ 2 := by
        calc (E.lam 2) ^ 2 = E.lam 2 * (E.A 2 / E.τ 2) := by rw [sq, ← hlam2_eq]
          _ = E.lam 2 * E.A 2 / E.τ 2 := by ring
      have h2 : E.τ 1 / E.τ 2 = 1 - E.lam 2 * E.A 2 := by linarith
      have h3 : 1 / E.τ 1 = 1 - E.lam 1 * E.A 1 := by linarith
      rw [h1]
      calc E.lam 2 * E.A 2 / E.τ 2 = E.lam 2 * E.A 2 * (E.τ 1 / E.τ 2) * (1 / E.τ 1) := by
            field_simp [ne_of_gt hτ1_pos, ne_of_gt hτ2_pos]
        _ = _ := by rw [h2, h3]
    rw [← hsq, Real.sqrt_sq (le_of_lt hlam2_pos)]
  have hc1_eq : (1 / 2) * E.lam 1 * E.a 1 =
      50 * Real.sqrt (E.lam 1 * E.A 1 * (1 - E.lam 1 * E.A 1)) / (1 + E.lam 1 * E.A 1) := by
    calc (1 / 2) * E.lam 1 * E.a 1 = (1 / 2) * E.lam 1 * (100 / (1 + E.lam 1 * E.A 1)) := by rw [ha1_eq]
      _ = 50 * E.lam 1 / (1 + E.lam 1 * E.A 1) := by ring
      _ = _ := by conv_lhs => arg 1; arg 2; rw [hlam1_sqrt]
  have hc2_eq : (1 / 2) * E.lam 2 * E.a 2 =
      50 * Real.sqrt (E.lam 2 * E.A 2 * (1 - E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1)) /
        (1 + (E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1)) := by
    have h2 : E.lam 2 * E.A 2 / E.τ 1 = (E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1) := by
      have : 1 / E.τ 1 = 1 - E.lam 1 * E.A 1 := by linarith only [hx1_rat]
      rw [show E.lam 2 * E.A 2 / E.τ 1 = E.lam 2 * E.A 2 * (1 / E.τ 1) by ring, this]
    calc (1 / 2) * E.lam 2 * E.a 2
        = (1 / 2) * E.lam 2 * (100 / (1 + (E.lam 2 * E.A 2) / E.τ 1)) := by rw [ha2_eq]
      _ = 50 * E.lam 2 / (1 + (E.lam 2 * E.A 2) * (1 - E.lam 1 * E.A 1)) := by rw [h2]; ring
      _ = _ := by conv_lhs => arg 1; arg 2; rw [hlam2_sqrt]
  have hbal : Real.sqrt (E.lam 1 * E.A 1) * (1 - E.lam 1 * E.A 1) /
      (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) =
      (1 / (99 * (1 - (1 / 2) * E.lam 2 * E.a 2))) *
        Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) := by
    have hq_rhs : (1 / 2) * E.lam 1 * E.h 1 =
        E.lam 1 * ((1 - E.lam 2 * E.A 2) * (1 - (1 / 2) * E.lam 2 * E.a 2) / (2 * E.lam 2)) := by
      calc (1 / 2) * E.lam 1 * E.h 1 = E.lam 1 * ((1 / 2) * E.h 1) := by ring
        _ = _ := by rw [hh1_eq]
    have hlam_rat : E.lam 1 / E.lam 2 =
        Real.sqrt (E.lam 1 * E.A 1) /
          (Real.sqrt (E.lam 2 * E.A 2) * Real.sqrt (1 - E.lam 2 * E.A 2)) := by
      conv_lhs => rw [hlam1_sqrt, hlam2_sqrt]
      rw [Real.sqrt_mul (le_of_lt hx1_pos),
          Real.sqrt_mul (mul_nonneg (le_of_lt hx2_pos) (le_of_lt h1mx2_pos)),
          Real.sqrt_mul (le_of_lt hx2_pos)]
      have hsr : Real.sqrt (1 - E.lam 1 * E.A 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mx1_pos)
      have hs2 : Real.sqrt (E.lam 2 * E.A 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx2_pos)
      have hsr2 : Real.sqrt (1 - E.lam 2 * E.A 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mx2_pos)
      field_simp [hsr, hs2, hsr2]
    have hq_eq : (1 / 100) * (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) /
        (2 * (1 - E.lam 1 * E.A 1)) =
        (99 / 100) * ((1 - E.lam 2 * E.A 2) * (1 - (1 / 2) * E.lam 2 * E.a 2) / 2) *
          (E.lam 1 / E.lam 2) := by
      rw [← hq1_rel, hq_rhs]; ring
    rw [hlam_rat] at hq_eq
    have hsr2_cancel : (1 - E.lam 2 * E.A 2) /
        (Real.sqrt (E.lam 2 * E.A 2) * Real.sqrt (1 - E.lam 2 * E.A 2)) =
        1 / Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) := by
      rw [Real.sqrt_div (le_of_lt hx2_pos)]
      have hs2 : Real.sqrt (E.lam 2 * E.A 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx2_pos)
      have hsr2 : Real.sqrt (1 - E.lam 2 * E.A 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mx2_pos)
      have hsq : Real.sqrt (1 - E.lam 2 * E.A 2) * Real.sqrt (1 - E.lam 2 * E.A 2) =
          1 - E.lam 2 * E.A 2 := Real.mul_self_sqrt (le_of_lt h1mx2_pos)
      field_simp [hs2, hsr2]; linarith only [hsq]
    have hsimp : (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) /
        (1 - E.lam 1 * E.A 1) =
        99 * (1 - (1 / 2) * E.lam 2 * E.a 2) *
          (Real.sqrt (E.lam 1 * E.A 1) / Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2))) := by
      have hrew : (99 / 100) * ((1 - E.lam 2 * E.A 2) * (1 - (1 / 2) * E.lam 2 * E.a 2) / 2) *
          (Real.sqrt (E.lam 1 * E.A 1) /
            (Real.sqrt (E.lam 2 * E.A 2) * Real.sqrt (1 - E.lam 2 * E.A 2))) =
          (99 / 100) * ((1 - (1 / 2) * E.lam 2 * E.a 2) / 2) * Real.sqrt (E.lam 1 * E.A 1) *
          ((1 - E.lam 2 * E.A 2) /
            (Real.sqrt (E.lam 2 * E.A 2) * Real.sqrt (1 - E.lam 2 * E.A 2))) := by ring
      rw [hrew, hsr2_cancel] at hq_eq
      have h200 := congr_arg (fun z => 200 * z) hq_eq
      have hl : 200 * ((1 / 100) * (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) /
          (2 * (1 - E.lam 1 * E.A 1))) =
          (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) / (1 - E.lam 1 * E.A 1) := by
        field_simp [ne_of_gt h1mx1_pos]; ring
      have hr : 200 * ((99 / 100) * ((1 - (1 / 2) * E.lam 2 * E.a 2) / 2) *
          Real.sqrt (E.lam 1 * E.A 1) * (1 / Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)))) =
          99 * (1 - (1 / 2) * E.lam 2 * E.a 2) *
          (Real.sqrt (E.lam 1 * E.A 1) / Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2))) := by ring
      rw [← hl, ← hr]
      exact h200
    have hsy2_pos : 0 < Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) :=
      Real.sqrt_pos.mpr (div_pos hx2_pos h1mx2_pos)
    have h1mc2_pos : 0 < 1 - (1 / 2) * E.lam 2 * E.a 2 := by linarith only [hc2_lt1]
    have hcross : (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) *
        Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) =
        99 * (1 - (1 / 2) * E.lam 2 * E.a 2) *
          Real.sqrt (E.lam 1 * E.A 1) * (1 - E.lam 1 * E.A 1) := by
      field_simp [ne_of_gt h1mx1_pos, ne_of_gt hsy2_pos] at hsimp
      linarith only [hsimp]
    rw [div_eq_iff (ne_of_gt hden1_pos)]
    have hne : 99 * (1 - (1 / 2) * E.lam 2 * E.a 2) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    calc Real.sqrt (E.lam 1 * E.A 1) * (1 - E.lam 1 * E.A 1) * (99 * (1 - (1 / 2) * E.lam 2 * E.a 2))
        = 99 * (1 - (1 / 2) * E.lam 2 * E.a 2) * Real.sqrt (E.lam 1 * E.A 1) * (1 - E.lam 1 * E.A 1) := by ring
      _ = (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) *
            Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) := hcross.symm
      _ = 1 / (99 * (1 - (1 / 2) * E.lam 2 * E.a 2)) *
            Real.sqrt (E.lam 2 * E.A 2 / (1 - E.lam 2 * E.A 2)) *
            (1 - 2 * (E.lam 1 * E.A 1) + (1 / 2) * E.lam 1 * E.a 1) *
            (99 * (1 - (1 / 2) * E.lam 2 * E.a 2)) := by
          field_simp [hne, show (2 : ℝ) - E.lam 2 * E.a 2 ≠ 0 by linarith only [hc2_lt1]]
  exact market_order_no_pair hx1_pos hx1_lt1 hx2_pos hx2_lt1 hc1_pos hc1_lt1 hc2_pos hc2_lt1
    hden1_pos hx2_eq_c2 hc1_eq hc2_eq hbal

#print axioms MedranoVivesExistence.market_order_no_pair
#print axioms MedranoVivesExistence.market_order_nonexistence

end MedranoVivesExistence
