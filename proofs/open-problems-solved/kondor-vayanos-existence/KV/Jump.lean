import Mathlib

/-!
# Lemma J of THRESHOLD.md, section 3b: the jump of `β = √b` is short
-/

open Filter Topology Set

namespace KV

/-- A lower bound on the derivative gives a lower bound on the increment. -/
lemma incr_ge {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (d : ∀ y, HasDerivAt f (f' y) y)
    (h : ∀ y, a ≤ y → y ≤ b → C ≤ f' y) : f a + C * (b - a) ≤ f b := by
  rcases eq_or_lt_of_le hab with e | hlt
  · subst e; simp
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  have h1 := h c hc.1.le hc.2.le
  rw [he, le_div_iff₀ (sub_pos.mpr hlt)] at h1
  linarith

lemma incr_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (d : ∀ y, HasDerivAt f (f' y) y)
    (h : ∀ y, a ≤ y → y ≤ b → f' y ≤ C) : f b ≤ f a + C * (b - a) := by
  have := incr_ge (f := fun y => -f y) (C := -C) hab (fun y => (d y).neg)
    (fun y h1 h2 => neg_le_neg (h y h1 h2))
  linarith

lemma exp_lt_three {x : ℝ} (h : x ≤ 1) : Real.exp x < 3 :=
  (Real.exp_le_exp.mpr h).trans_lt (Real.exp_one_lt_d9.trans (by norm_num))

/-- The data of Lemma J. -/
structure JData (k r d κ R : ℝ) (β β₁ : ℝ → ℝ) : Prop where
  pos : ∀ y, 0 < β y
  dβ : ∀ y, HasDerivAt β (β₁ y) y
  nn : ∀ y, 0 ≤ β₁ y
  dK : ∀ y, HasDerivAt (fun y => β₁ y + β y - d / β y)
    (r / R + κ * Real.exp (-k * y) - r / β y) y

variable {k r d κ R : ℝ} {β β₁ : ℝ → ℝ}

lemma JData.mono (h : JData k r d κ R β β₁) : Monotone β :=
  monotone_of_deriv_nonneg (fun y => (h.dβ y).differentiableAt)
    fun y => by rw [(h.dβ y).deriv]; exact h.nn y

lemma JData.dN (h : JData k r d κ R β β₁) (y : ℝ) : HasDerivAt (fun y => β₁ y + β y)
    (r / R + κ * Real.exp (-k * y) - r / β y - d * β₁ y / β y ^ 2) y := by
  have h1 := (h.dK y).add (((h.dβ y).inv (h.pos y).ne').const_mul d)
  have e : (fun y => β₁ y + β y) = (fun y => β₁ y + β y - d / β y) + fun y => d * (β y)⁻¹ := by
    funext y; simp only [Pi.add_apply]; ring
  rw [e]
  exact h1.congr_deriv (by ring)

lemma dexp (k y : ℝ) : HasDerivAt (fun y => Real.exp (-k * y)) (-k * Real.exp (-k * y)) y := by
  have := ((hasDerivAt_id y).const_mul (-k)).exp
  exact this.congr_deriv (by simp only [id]; ring)

/-- Step 1: where `β = e`, the source is large. -/
theorem source_large {e F : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 < r) (hd : 0 < d) (he : 0 < e)
    (hF : 0 < F) : ∃ R₀ > 0, ∀ R ≥ R₀, ∀ κ > 0, ∀ β β₁, JData k r d κ R β β₁ → ∀ y₀, β y₀ = e →
      F ≤ r / R + κ * Real.exp (-k * y₀) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * e + 3 * F / k := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨max (16 * C) (24 * F * r / (k ^ 2 * C ^ 2)), by positivity, ?_⟩
  intro R hR κ hκ β β₁ h y₀ hy₀
  have R1 := (le_max_left _ _).trans hR
  have R2 := (le_max_right _ _).trans hR
  have R0 : 0 < R := by linarith
  have rR : 0 < r / R := div_pos hr R0
  by_contra hn; push Not at hn
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope β β₁ (show y₀ - 1 < y₀ by linarith)
    (fun t _ => (h.dβ t).continuousAt.continuousWithinAt) (fun t _ => h.dβ t)
  have c1 : β₁ c ≤ e := by
    rw [hce, hy₀, sub_sub_cancel, div_one]; linarith [h.pos (y₀ - 1)]
  have c2 : β c ≤ e := hy₀ ▸ h.mono hc.2.le
  have c3 : κ * Real.exp (-k * c) ≤ 3 * F := by
    have e1 : Real.exp (-k * c) = Real.exp (-k * y₀) * Real.exp (k * (y₀ - c)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (k * (y₀ - c)) < 3 := exp_lt_three (by nlinarith [hc.1])
    have e3 : 0 < κ * Real.exp (-k * y₀) := by positivity
    rw [e1, ← mul_assoc]
    nlinarith
  -- `N ≤ C + (r/R)(y - c)`
  have hN : ∀ y, c ≤ y → β₁ y + β y ≤ C + r / R * (y - c) := by
    intro y hy
    have h1 := incr_le (C := 0) hy (fun y => ((h.dN y).sub ((hasDerivAt_id y).const_mul (r / R))).add
      ((dexp k y).const_mul (κ / k))) (fun t _ _ => by
        have a1 : 0 < r / β t := div_pos hr (h.pos t)
        have a2 : 0 ≤ d * β₁ t / β t ^ 2 :=
          div_nonneg (mul_nonneg hd.le (h.nn t)) (sq_nonneg _)
        have a3 : κ / k * (-k * Real.exp (-k * t)) = -(κ * Real.exp (-k * t)) := by field_simp
        rw [a3]; linarith)
    simp only [Pi.add_apply, Pi.sub_apply, id] at h1
    have a4 : 0 < κ / k * Real.exp (-k * y) := by positivity
    have a5 : κ / k * Real.exp (-k * c) ≤ 3 * F / k := by
      rw [div_mul_eq_mul_div]; gcongr
    rw [hC]; linarith
  obtain ⟨y₂, hy₂⟩ : ∃ y₂, y₂ = c + C * R / (2 * r) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = 8 * C ^ 2 / r := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have L0 : 0 < C * R / (2 * r) := by positivity
  have small : ∀ y, y₂ ≤ y → κ * Real.exp (-k * y) ≤ r / R := by
    intro y hy
    obtain ⟨x, hx⟩ : ∃ x, x = k * (C * R / (2 * r)) := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; positivity
    have e1 : Real.exp (-k * y) ≤ Real.exp (-k * c) * (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hy hk.le
      rw [hy₂, mul_add, ← hx] at this
      linarith
    have e2 : 3 * F * R / r ≤ Real.exp x := by
      have q := Real.quadratic_le_exp_of_nonneg x0.le
      have : 3 * F * R / r ≤ x ^ 2 / 2 := by
        rw [div_le_iff₀ (by positivity)] at R2
        have e3 : x ^ 2 / 2 - 3 * F * R / r
            = R / (8 * r ^ 2) * (R * (k ^ 2 * C ^ 2) - 24 * F * r) := by
          rw [hx]; field_simp; ring
        have : 0 ≤ R / (8 * r ^ 2) * (R * (k ^ 2 * C ^ 2) - 24 * F * r) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    calc κ * Real.exp (-k * y) ≤ κ * (Real.exp (-k * c) * (Real.exp x)⁻¹) := by gcongr
      _ = κ * Real.exp (-k * c) * (Real.exp x)⁻¹ := by ring
      _ ≤ 3 * F * (3 * F * R / r)⁻¹ := by gcongr
      _ = r / R := by field_simp
  have mid : ∀ y, y₂ ≤ y → y ≤ y₂ + T → β₁ y + β y ≤ 2 * C := by
    intro y h1 h2
    have a1 := hN y (by linarith)
    have a2 : r / R * (y - c) ≤ r / R * (C * R / (2 * r) + T) := by gcongr; linarith
    have a3 : r / R * (C * R / (2 * r) + T) = C / 2 + 8 * C ^ 2 / R := by
      rw [hT]; field_simp
    have a4 : 8 * C ^ 2 / R ≤ C / 2 := by
      rw [div_le_iff₀ R0]; nlinarith
    linarith
  have h1 := incr_le (C := -(r / (4 * C))) (show y₂ ≤ y₂ + T by linarith) h.dN (fun t t1 t2 => by
    have a1 := mid t t1 t2
    have a2 := small t t1
    have a3 : r / (2 * C) ≤ r / β t :=
      div_le_div_of_nonneg_left hr.le (h.pos t) (by linarith [h.nn t])
    have a4 : 0 ≤ d * β₁ t / β t ^ 2 := div_nonneg (mul_nonneg hd.le (h.nn t)) (sq_nonneg _)
    have a5 : r / R ≤ r / (16 * C) := div_le_div_of_nonneg_left hr.le (by positivity) R1
    have a6 : r / (2 * C) = 8 * (r / (16 * C)) := by field_simp; norm_num
    have a7 : r / (4 * C) = 4 * (r / (16 * C)) := by field_simp; norm_num
    have a8 : 0 < r / (16 * C) := by positivity
    rw [a7]; linarith)
  have h2 := mid y₂ le_rfl (by linarith)
  have h3 : r / (4 * C) * (y₂ + T - y₂) = 2 * C := by rw [hT]; field_simp; ring
  linarith [h.pos (y₂ + T), h.nn (y₂ + T)]

/-- Lemma J. -/
theorem jump {e m η : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 < r) (hd : 0 < d) (he : 0 < e)
    (hm : 0 < m) (hη : 0 < η) (hη1 : η ≤ 1) : ∃ R₀ > 0, ∀ R ≥ R₀, ∀ κ > 0, ∀ β β₁,
      JData k r d κ R β β₁ → ∀ y₀, β y₀ = e → m ≤ β (y₀ + η) := by
  obtain ⟨J, hJ⟩ : ∃ J, J = m + 2 * m / η := ⟨_, rfl⟩
  have J0 : 0 < J := by rw [hJ]; positivity
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * (d / e + J) / η := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; positivity
  obtain ⟨R₀, hR₀, hs⟩ := source_large (e := e) (F := 3 * (r / e + H)) hk hk1 hr hd he (by positivity)
  refine ⟨R₀, hR₀, fun R hR κ hκ β β₁ h y₀ hy₀ => ?_⟩
  have hF := hs R hR κ hκ β β₁ h y₀ hy₀
  have rR : 0 < r / R := div_pos hr (hR₀.trans_le hR)
  by_contra hn; push Not at hn
  have K0 : -(d / e) ≤ β₁ y₀ + β y₀ - d / β y₀ := by
    rw [hy₀]; linarith [h.nn y₀]
  have hK : ∀ y, y₀ + η / 2 ≤ y → y ≤ y₀ + η → J ≤ β₁ y + β y := by
    intro y h1 h2
    have a1 := incr_ge (C := H) (show y₀ ≤ y by linarith) h.dK (fun t t1 t2 => by
      have b1 : r / β t ≤ r / e := div_le_div_of_nonneg_left hr.le he (hy₀ ▸ h.mono t1)
      have b2 : Real.exp (-k * y₀) ≤ 3 * Real.exp (-k * t) := by
        have e1 : Real.exp (-k * y₀) = Real.exp (k * (t - y₀)) * Real.exp (-k * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e1]
        have := (exp_lt_three (show k * (t - y₀) ≤ 1 by nlinarith)).le
        gcongr
      have b3 : κ * Real.exp (-k * y₀) ≤ 3 * (κ * Real.exp (-k * t)) := by
        calc _ ≤ κ * (3 * Real.exp (-k * t)) := by gcongr
          _ = _ := by ring
      linarith)
    have a2 : H * (η / 2) ≤ H * (y - y₀) := by gcongr; linarith
    have a3 : H * (η / 2) = d / e + J := by rw [hH]; field_simp
    have a4 : 0 < d / β y := div_pos hd (h.pos y)
    linarith
  have h1 := incr_ge (C := 2 * m / η) (show y₀ + η / 2 ≤ y₀ + η by linarith) h.dβ (fun t t1 t2 => by
    have := hK t t1 t2
    have := h.mono t2
    linarith)
  have h2 : 2 * m / η * (y₀ + η - (y₀ + η / 2)) = m := by field_simp; ring
  linarith [h.pos (y₀ + η / 2)]

end KV
#print axioms KV.jump
