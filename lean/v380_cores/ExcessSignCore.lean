import Mathlib

/-!
# The sign of the excess (`ld:thm:sign`, Theorem 1.44)

Algebraic core. Notation: `b = ρ σ`, `C = C(θ)`, `h = (1 + b C)² / (1 - u C) - 1`,
`D = u + 2 ρ σ + ρ² σ² C`. The facts about the Riccati solution `C`
(`ld:lem:ko`: `sgn C = sgn (1 - γ)`, strict monotonicity in the horizon, and
`1 + b C > 0` when `ρ ≥ 0`) enter as hypotheses; the Riccati equation itself and
the expansions of part (iv) are not formalized here.
-/

namespace FamaV380.Sign

noncomputable section

def excess (u b C : ℝ) : ℝ := (1 + b * C) ^ 2 / (1 - u * C) - 1

def Dq (u b C : ℝ) : ℝ := u + 2 * b + b ^ 2 * C

theorem excess_eq {u b C : ℝ} (hd : 1 - u * C ≠ 0) :
    excess u b C = C * Dq u b C / (1 - u * C) := by
  unfold excess Dq
  rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
  ring

lemma excess_pos_iff {u b C : ℝ} (hd : 0 < 1 - u * C) :
    0 < excess u b C ↔ 0 < C * Dq u b C := by
  rw [excess_eq hd.ne', div_pos_iff_of_pos_right hd]

lemma excess_neg_iff {u b C : ℝ} (hd : 0 < 1 - u * C) :
    excess u b C < 0 ↔ C * Dq u b C < 0 := by
  rw [excess_eq hd.ne', div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact h
  · intro h; exact Or.inr ⟨h, hd⟩

/-- `sgn h = sgn (1 - γ) sgn D`. -/
theorem sign_excess {u b C γ : ℝ} (hd : 0 < 1 - u * C)
    (hC : SignType.sign C = SignType.sign (1 - γ)) :
    SignType.sign (excess u b C) = SignType.sign (1 - γ) * SignType.sign (Dq u b C) := by
  rw [excess_eq hd.ne', div_eq_mul_inv, sign_mul, sign_mul, hC,
    sign_pos (inv_pos.mpr hd), mul_one]

/-! ## Part (i): `γ > 1`, so `C < 0` -/

theorem gt_one_nonneg_corr {u b C : ℝ} (hu : 0 < u) (hC : C < 0) (hb : 0 ≤ b)
    (h1 : 0 < 1 + b * C) : excess u b C < 0 := by
  have hd : 0 < 1 - u * C := by nlinarith [mul_neg_of_pos_of_neg hu hC]
  rw [excess_neg_iff hd]
  apply mul_neg_of_neg_of_pos hC
  have e : Dq u b C = u + b * (1 + (1 + b * C)) := by unfold Dq; ring
  rw [e]
  have := mul_nonneg hb (by linarith : (0:ℝ) ≤ 1 + (1 + b * C))
  linarith

theorem gt_one_neg_corr_low {u b C : ℝ} (hu : 0 < u) (hC : C < 0) (hb : b < 0)
    (hlow : u ≤ 2 * |b|) : 0 < excess u b C := by
  have hd : 0 < 1 - u * C := by nlinarith [mul_neg_of_pos_of_neg hu hC]
  rw [excess_pos_iff hd]
  apply mul_pos_of_neg_of_neg hC
  rw [abs_of_neg hb] at hlow
  unfold Dq
  nlinarith [mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hb.ne) hC]

/-- `ρ < 0`, `u > 2 |ρ| σ`: `h < 0` below the threshold `b² |C| = u - 2 |b|`
and `h > 0` above it. -/
theorem gt_one_neg_corr_high {u b C : ℝ} (hu : 0 < u) (hC : C < 0) (hb : b < 0) :
    (excess u b C < 0 ↔ b ^ 2 * |C| < u - 2 * |b|) ∧
      (0 < excess u b C ↔ u - 2 * |b| < b ^ 2 * |C|) := by
  have hd : 0 < 1 - u * C := by nlinarith [mul_neg_of_pos_of_neg hu hC]
  have e : Dq u b C = (u - 2 * |b|) - b ^ 2 * |C| := by
    unfold Dq; rw [abs_of_neg hb, abs_of_neg hC]; ring
  rw [excess_neg_iff hd, excess_pos_iff hd, e]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := pos_of_mul_neg_right h hC.le; linarith
  · exact mul_neg_of_neg_of_pos hC (by linarith)
  · have := neg_of_mul_pos_right h hC.le; linarith
  · exact mul_pos_of_neg_of_neg hC (by linarith)

/-! ## Part (ii): `γ < 1`, so `C > 0`, before the explosion time (`u C < 1`) -/

theorem lt_one_nonneg_D {u b C : ℝ} (hu : 0 < u) (hC : 0 < C) (hd : 0 < 1 - u * C)
    (h : 0 ≤ b ∨ 2 * |b| ≤ u) : 0 < excess u b C := by
  rw [excess_pos_iff hd]
  apply mul_pos hC
  unfold Dq
  rcases h with hb | hb
  · nlinarith [mul_nonneg (sq_nonneg b) hC.le]
  · by_cases h0 : b = 0
    · subst h0; simpa using hu
    · have := neg_abs_le b
      nlinarith [mul_pos (pow_two_pos_of_ne_zero h0) hC]

theorem lt_one_neg_corr_low {u b C : ℝ} (hC : 0 < C) (hd : 0 < 1 - u * C) (hb : b < 0) :
    (excess u b C < 0 ↔ b ^ 2 * C < 2 * |b| - u) ∧
      (0 < excess u b C ↔ 2 * |b| - u < b ^ 2 * C) := by
  have e : Dq u b C = b ^ 2 * C - (2 * |b| - u) := by
    unfold Dq; rw [abs_of_neg hb]; ring
  rw [excess_neg_iff hd, excess_pos_iff hd, e]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := neg_of_mul_neg_right h hC.le; linarith
  · exact mul_neg_of_pos_of_neg hC (by linarith)
  · have := pos_of_mul_pos_right h hC.le; linarith
  · exact mul_pos hC (by linarith)

/-! ## At most one sign change -/

/-- If `C` is strictly monotone or antitone in the horizon and `ρ ≠ 0`, then `D`
vanishes at most once, so `h` changes sign at most once. -/
theorem Dq_zero_unique {u b : ℝ} (hb : b ≠ 0) {C : ℝ → ℝ} {S : Set ℝ}
    (hC : Set.InjOn C S) : Set.InjOn (fun θ => Dq u b (C θ)) S := by
  intro x hx y hy h
  apply hC hx hy
  unfold Dq at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hb) (by linarith)

/-! ## Part (iii): the stationary threshold -/

def stationaryVar (κ σ ρ : ℝ) : ℝ :=
  -(κ + ρ * σ) + Real.sqrt ((κ + ρ * σ) ^ 2 + σ ^ 2 * (1 - ρ ^ 2))

lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ
  linarith

theorem stationaryVar_spec {κ σ ρ : ℝ} (hσ : 0 < σ) (hρ : |ρ| < 1) :
    0 < stationaryVar κ σ ρ ∧
      stationaryVar κ σ ρ ^ 2 + 2 * (κ + ρ * σ) * stationaryVar κ σ ρ
        - σ ^ 2 * (1 - ρ ^ 2) = 0 := by
  have hp : 0 < σ ^ 2 * (1 - ρ ^ 2) := mul_pos (by positivity) (one_sub_sq_pos hρ)
  have hs := Real.sq_sqrt (show 0 ≤ (κ + ρ * σ) ^ 2 + σ ^ 2 * (1 - ρ ^ 2) by positivity)
  refine ⟨?_, ?_⟩
  · have h1 : |κ + ρ * σ| < Real.sqrt ((κ + ρ * σ) ^ 2 + σ ^ 2 * (1 - ρ ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    unfold stationaryVar
    linarith [le_abs_self (κ + ρ * σ)]
  · unfold stationaryVar
    linear_combination hs

/-- For `ρ < 0` and any positive stationary variance `v`:
`v < 2 |ρ| σ` if and only if `4 κ |ρ| > σ (1 - ρ²)`. -/
theorem stationary_threshold {κ σ ρ v : ℝ} (hσ : 0 < σ) (hρ : |ρ| < 1) (hρ0 : ρ < 0)
    (hv : 0 < v) (hroot : v ^ 2 + 2 * (κ + ρ * σ) * v - σ ^ 2 * (1 - ρ ^ 2) = 0) :
    v < 2 * |ρ| * σ ↔ σ * (1 - ρ ^ 2) < 4 * κ * |ρ| := by
  have hp : 0 < σ ^ 2 * (1 - ρ ^ 2) := mul_pos (by positivity) (one_sub_sq_pos hρ)
  rw [abs_of_neg hρ0]
  set x := 2 * -ρ * σ with hx
  have hx0 : 0 < x := by rw [hx]; exact mul_pos (by linarith) hσ
  have hfac : 0 < x + v + 2 * (κ + ρ * σ) := by
    have h1 : v * (v + 2 * (κ + ρ * σ)) = σ ^ 2 * (1 - ρ ^ 2) := by
      linear_combination hroot
    have h2 : 0 < v + 2 * (κ + ρ * σ) := pos_of_mul_pos_right (h1 ▸ hp) hv.le
    linarith
  have key : (x - v) * (x + v + 2 * (κ + ρ * σ))
      = σ * (4 * κ * -ρ - σ * (1 - ρ ^ 2)) := by
    rw [hx]; linear_combination -hroot
  constructor
  · intro h
    have := mul_pos (sub_pos.mpr h) hfac
    rw [key] at this
    have := pos_of_mul_pos_right this hσ.le
    linarith
  · intro h
    have : 0 < σ * (4 * κ * -ρ - σ * (1 - ρ ^ 2)) := mul_pos hσ (by linarith)
    rw [← key] at this
    have := pos_of_mul_pos_left this hfac.le
    linarith

/-! ## Part (v): the uniform bound for `γ > 1`, `ρ < 0` -/

theorem one_add_excess_le {u b C M : ℝ} (hu : 0 ≤ u) (hC : C ≤ 0) (hb : b ≤ 0)
    (hM : |C| ≤ M) : 1 + excess u b C ≤ (1 + |b| * M) ^ 2 := by
  have hd : 1 ≤ 1 - u * C := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hu hC]
  have hbC : b * C = |b| * |C| := by rw [abs_of_nonpos hb, abs_of_nonpos hC]; ring
  have h0 : 0 ≤ |b| * |C| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have h1 : |b| * |C| ≤ |b| * M := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
  have e : 1 + excess u b C = (1 + b * C) ^ 2 / (1 - u * C) := by unfold excess; ring
  rw [e, hbC]
  exact (div_le_self (sq_nonneg _) hd).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) 2)

end

end FamaV380.Sign
