import KV.Jump

/-!
# Lemma W of THRESHOLD.md, section 3b: no convex `w` across the jump of `b`
-/

open Filter Topology Set

namespace KV

/-- The last step: arithmetic. `μ = r/ρ`, `x = g₀/E(y₀)`. -/
lemma no_convex_arith {k r ρ K ℓ G D ε η M lam x ex : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hK : 0 < K) (hμ : k < r / ρ) (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ (r / ρ - k) / 4)
    (hG : G = (r / ρ - k) * ℓ / 2) (hD : D = 1 + 2 * (r / ρ) * ℓ)
    (hε : ε * (K * D + 3 * K / ℓ) = G / 4) (hε0 : 0 < ε) (hη0 : 0 < η) (hη : η * (r * K * D) ≤ G / 4)
    (hM : r / (k * M) * D = G / 4) (l1 : ℓ < lam) (l2 : lam < 2 * ℓ) (hx : x ≤ K)
    (h1 : 1 ≤ (ρ + ε + r * η) * x + r / (k * M)) (hex : ex ≤ 1 + k * lam + (k * lam) ^ 2)
    (h2 : (ρ + r * lam) * x ≤ ex + ε * (3 * K / ℓ)) : False := by
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = r / ρ := ⟨_, rfl⟩
  rw [← hμe] at hμ hℓ2 hG hD
  have hrμ : r = ρ * μ := by rw [hμe]; field_simp
  have μ0 : 0 < μ := hk.trans hμ
  have G0 : 0 < G := by rw [hG]; have := sub_pos.mpr hμ; positivity
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (ε + r * η) * K + r / (k * M) := ⟨_, rfl⟩
  have m0 : 0 < r / (k * M) := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc D0.le; linarith
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have a1 : 1 - τ ≤ ρ * x := by
    have : (ε + r * η) * x ≤ (ε + r * η) * K := by gcongr
    rw [hτ]; linarith
  have a2 : (1 + μ * lam) * (1 - τ) ≤ (ρ + r * lam) * x := by
    have e : (ρ + r * lam) * x = (1 + μ * lam) * (ρ * x) := by rw [hrμ]; ring
    rw [e]
    have : 0 < 1 + μ * lam := by have := hℓ.trans l1; positivity
    gcongr
  have a3 : (1 + μ * lam) * τ ≤ D * τ := by
    have : 1 + μ * lam ≤ D := by rw [hD]; nlinarith
    gcongr
  have a4 : D * τ + ε * (3 * K / ℓ) ≤ 3 * G / 4 := by
    have : D * τ + ε * (3 * K / ℓ)
        = ε * (K * D + 3 * K / ℓ) + η * (r * K * D) + r / (k * M) * D := by rw [hτ]; ring
    rw [this]; linarith
  have a5 : (k * lam) ^ 2 ≤ (μ - k) * lam / 2 := by
    have lp := hℓ.trans l1
    have k2 : k ^ 2 ≤ 1 := pow_le_one₀ hk.le hk1
    have : k ^ 2 * lam ≤ (μ - k) / 2 := by
      have := mul_le_mul_of_nonneg_right k2 lp.le
      linarith
    calc (k * lam) ^ 2 = k ^ 2 * lam * lam := by ring
      _ ≤ (μ - k) / 2 * lam := by gcongr
      _ = _ := by ring
  have a6 : G ≤ (μ - k) * lam / 2 := by
    rw [hG]; have := sub_pos.mpr hμ; gcongr
  linarith

/-- Lemma W. -/
theorem no_convex {k r d K : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hr : 0 < r) (hd : 0 < d) (hK : 0 < K)
    (hμ : k < r / (r + d)) : ∃ ε > 0, ∃ η > 0, ∃ M > 0, η ≤ 1 ∧
      ∀ (w g g₁ b : ℝ → ℝ) (y₀ : ℝ), (∀ y, HasDerivAt w (-g y) y) → (∀ y, HasDerivAt g (g₁ y) y) →
        (∀ y, g₁ y ≤ 0) → (∀ y, 0 < g y) → (∀ y, g y < w y) →
        (∀ y, w y ≤ K * Real.exp (-k * y)) → (∀ y, 0 < b y) →
        (∀ y, b y * (g₁ y + g y) = Real.exp (-k * y) - r * w y - d * g y) →
        (∀ y ≤ y₀, b y ≤ ε) → (∀ y ≥ y₀ + η, M ≤ b y) → False := by
  have hρ : 0 < r + d := by positivity
  have hm := sub_pos.mpr hμ
  obtain ⟨ℓ, hℓe⟩ : ∃ ℓ, ℓ = min (1 / 2) ((r / (r + d) - k) / 4) := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := by rw [hℓe]; positivity
  have hℓ1 : ℓ ≤ 1 / 2 := hℓe ▸ min_le_left _ _
  have hℓ2 : ℓ ≤ (r / (r + d) - k) / 4 := hℓe ▸ min_le_right _ _
  obtain ⟨G, hG⟩ : ∃ G, G = (r / (r + d) - k) * ℓ / 2 := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + 2 * (r / (r + d)) * ℓ := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨ε, hεe⟩ : ∃ ε, ε = G / 4 / (K * D + 3 * K / ℓ) := ⟨_, rfl⟩
  obtain ⟨η, hηe⟩ : ∃ η, η = min 1 (G / 4 / (r * K * D)) := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = 4 * r * D / (k * G) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hεe]; positivity
  have η0 : 0 < η := by rw [hηe]; positivity
  have M0 : 0 < M := by rw [hMe]; positivity
  refine ⟨ε, ε0, η, η0, M, M0, hηe ▸ min_le_left _ _, ?_⟩
  intro w g g₁ b y₀ dw dg hg1 hg hgw hwK hb eq hbl hbr
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = Real.exp (-k * y₀) := ⟨_, rfl⟩
  have e0 : 0 < e₀ := he₀ ▸ Real.exp_pos _
  have ganti : ∀ {a c : ℝ}, a ≤ c → g c ≤ g a := fun {a c} hac => by
    have := incr_le (C := 0) hac dg (fun t _ _ => hg1 t); linarith
  -- right of the jump
  have r1 : w (y₀ + η) - g (y₀ + η) - 1 / (k * M) * Real.exp (-k * (y₀ + η)) ≤ 0 := by
    have lE : Tendsto (fun y => Real.exp (-k * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hk)).mpr
        tendsto_id)
    have lw : Tendsto w atTop (𝓝 0) := by
      have := lE.const_mul K
      rw [mul_zero] at this
      exact squeeze_zero (fun y => ((hg y).trans (hgw y)).le) hwK this
    have lg : Tendsto g atTop (𝓝 0) := squeeze_zero (fun y => (hg y).le) (fun y => (hgw y).le) lw
    have l := (lw.sub lg).sub (lE.const_mul (1 / (k * M)))
    rw [mul_zero, sub_zero, sub_zero] at l
    refine ge_of_tendsto l ((eventually_ge_atTop (y₀ + η)).mono fun y hy => ?_)
    have := incr_ge (C := 0) hy
      (fun y => ((dw y).sub (dg y)).sub ((dexp k y).const_mul (1 / (k * M)))) (fun t t1 _ => by
        have a1 : 1 / (k * M) * (-k * Real.exp (-k * t)) = -(Real.exp (-k * t) / M) := by
          field_simp
        have a2 : g₁ t + g t ≤ Real.exp (-k * t) / M := by
          have e1 : g₁ t + g t = (Real.exp (-k * t) - r * w t - d * g t) / b t := by
            rw [← eq t]; field_simp [(hb t).ne']
          rw [e1]
          have h1 := mul_pos hr ((hg t).trans (hgw t))
          have h2 := mul_pos hd (hg t)
          calc _ ≤ Real.exp (-k * t) / b t := by
                have := hb t; gcongr; linarith
            _ ≤ _ := by gcongr; exact hbr t t1
        rw [a1]; linarith)
    simpa using this
  have r2 : w y₀ ≤ (1 + η) * g y₀ + 1 / (k * M) * e₀ := by
    have h1 := incr_ge (C := -g y₀) (show y₀ ≤ y₀ + η by linarith) dw
      (fun t t1 _ => neg_le_neg (ganti t1))
    have h2 := ganti (show y₀ ≤ y₀ + η by linarith)
    have h3 : 1 / (k * M) * Real.exp (-k * (y₀ + η)) ≤ 1 / (k * M) * e₀ := by
      rw [he₀]
      have : Real.exp (-k * (y₀ + η)) ≤ Real.exp (-k * y₀) :=
        Real.exp_le_exp.mpr (by nlinarith)
      gcongr
    linarith
  -- at `y₀`
  have m1 : e₀ ≤ r * w y₀ + (d + ε) * g y₀ := by
    have h1 := eq y₀
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hb y₀).le (hg1 y₀)
    have h3 := mul_le_mul_of_nonneg_right (hbl y₀ le_rfl) (hg y₀).le
    rw [← he₀] at h1
    linarith
  -- left of the jump
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g g₁
    (show y₀ - 2 * ℓ < y₀ - ℓ by linarith)
    (fun t _ => (dg t).continuousAt.continuousWithinAt) (fun t _ => dg t)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = y₀ - c := ⟨_, rfl⟩
  have l1 : ℓ < lam := by rw [hlam]; linarith [hc.2]
  have l2 : lam < 2 * ℓ := by rw [hlam]; linarith [hc.1]
  have g2 : g (y₀ - 2 * ℓ) ≤ 3 * K * e₀ := by
    have h1 := (hgw (y₀ - 2 * ℓ)).le.trans (hwK _)
    have h2 : Real.exp (-k * (y₀ - 2 * ℓ)) = e₀ * Real.exp (k * (2 * ℓ)) := by
      rw [he₀, ← Real.exp_add]; congr 1; ring
    have h3 := (exp_lt_three (show k * (2 * ℓ) ≤ 1 by nlinarith)).le
    rw [h2] at h1
    calc _ ≤ _ := h1
      _ ≤ K * (e₀ * 3) := by gcongr
      _ = _ := by ring
  have g3 : -g₁ c ≤ 3 * K * e₀ / ℓ := by
    rw [hce, show y₀ - ℓ - (y₀ - 2 * ℓ) = ℓ by ring, ← neg_div]
    gcongr
    linarith [hg (y₀ - ℓ)]
  have g4 : d * g c ≤ Real.exp (-k * c) - r * w c + ε * (3 * K * e₀ / ℓ) := by
    have h1 := eq c
    have h2 : b c * -g₁ c ≤ ε * (3 * K * e₀ / ℓ) := by
      have a1 := hbl c (by linarith [hc.2])
      have a2 : 0 ≤ -g₁ c := by linarith [hg1 c]
      gcongr
    have h3 := mul_pos (hb c) (hg c)
    linarith
  have hcy : c ≤ y₀ := by linarith [hc.2]
  have g5 : w y₀ + g y₀ * lam ≤ w c := by
    have := incr_le (C := -g y₀) hcy dw (fun t _ t2 => neg_le_neg (ganti t2))
    rw [hlam]; linarith
  have g6 := ganti hcy
  have eE : Real.exp (-k * c) = e₀ * Real.exp (k * lam) := by
    rw [he₀, hlam, ← Real.exp_add]; congr 1; ring
  have kl : k * lam ≤ 1 := by nlinarith
  have kl0 : 0 < k * lam := mul_pos hk (hℓ.trans l1)
  have hex : Real.exp (k * lam) ≤ 1 + k * lam + (k * lam) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (show |k * lam| ≤ 1 by rwa [abs_of_pos kl0])
    linarith [(abs_le.mp this).2]
  refine no_convex_arith (x := g y₀ / e₀) (M := M) hk hk1 hr hρ hK hμ hℓ hℓ2 hG hD
    (by rw [hεe]; field_simp) ε0 η0 ?_ (by rw [hMe]; field_simp) l1 l2 ?_ ?_ hex ?_
  · rw [← le_div_iff₀ (by positivity)]; exact hηe ▸ min_le_right _ _
  · rw [div_le_iff₀ e0, he₀]; exact (hgw y₀).le.trans (hwK y₀)
  · have h1 := mul_le_mul_of_nonneg_left r2 hr.le
    have : e₀ ≤ ((r + d + ε + r * η) * (g y₀ / e₀) + r / (k * M)) * e₀ := by
      have e : ((r + d + ε + r * η) * (g y₀ / e₀) + r / (k * M)) * e₀
          = r * ((1 + η) * g y₀ + 1 / (k * M) * e₀) + (d + ε) * g y₀ := by field_simp; ring
      rw [e]; linarith
    exact le_of_mul_le_mul_right (by linarith) e0
  · have h1 := mul_le_mul_of_nonneg_left g5 hr.le
    have h2 := mul_le_mul_of_nonneg_left g6 hd.le
    have h3 := mul_lt_mul_of_pos_left (hgw y₀) hr
    have e1 : (r + d + r * lam) * (g y₀ / e₀) * e₀ = (r + d + r * lam) * g y₀ := by field_simp
    have e2 : (Real.exp (k * lam) + ε * (3 * K / ℓ)) * e₀
        = e₀ * Real.exp (k * lam) + ε * (3 * K * e₀ / ℓ) := by ring
    refine le_of_mul_le_mul_right ?_ e0
    rw [e1, e2, ← eE]
    linarith

end KV
#print axioms KV.no_convex
