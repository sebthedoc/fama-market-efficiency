import KV.ExistWU

/-!
# The solution of (W) at `-∞`: `w - e^{-y/γ}/Q_∞ = O(e^{δ y})`, and the same limit for `w'`
-/

open Filter Topology Set

namespace KV

lemma exp_bot {m : ℝ} (hm : 0 < m) : Tendsto (fun y => Real.exp (m * y)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hm).mpr tendsto_id)

lemma exp_top {m : ℝ} (hm : 0 < m) : Tendsto (fun y => Real.exp (-m * y)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hm)).mpr tendsto_id)

/-- If `h` is bounded near `-∞` and `h'` must grow to the left wherever it is at least `ε`, then `h' → 0`. -/
lemma deriv_to_zero_bot {h h₁ h₂ : ℝ → ℝ} (d : ∀ y, HasDerivAt h (h₁ y) y)
    (d₁ : ∀ y, HasDerivAt h₁ (h₂ y) y) {M Y₀ : ℝ} (hM : ∀ y ≤ Y₀, |h y| ≤ M)
    (up : ∀ ε > 0, ∃ Y, ∀ y ≤ Y, ε ≤ h₁ y → h₂ y < 0)
    (lo : ∀ ε > 0, ∃ Y, ∀ y ≤ Y, h₁ y ≤ -ε → 0 < h₂ y) : Tendsto h₁ atBot (𝓝 0) := by
  have key : ∀ (g g₁ g₂ : ℝ → ℝ), (∀ y, HasDerivAt g (g₁ y) y) → (∀ y, HasDerivAt g₁ (g₂ y) y) →
      (∀ y ≤ Y₀, |g y| ≤ M) → (∀ ε > 0, ∃ Y, ∀ y ≤ Y, ε ≤ g₁ y → g₂ y < 0) →
      ∀ ε > 0, ∀ᶠ y in atBot, g₁ y < ε := by
    intro g g₁ g₂ e e₁ hg hu ε hε
    obtain ⟨Y, hY⟩ := hu (ε / 2) (by linarith)
    filter_upwards [eventually_le_atBot (min Y Y₀)] with y hy
    by_contra hn; push Not at hn
    have hyY := hy.trans (min_le_left _ _)
    have h1 := stay_pos_left (G := fun t => g₁ t - ε / 2) (a := y)
      (fun t _ => ((e₁ t).sub_const _).continuousAt.continuousWithinAt) (by linarith)
      (fun t ht h0 _ => ⟨g₂ t, hY t (ht.le.trans hyY) (by linarith), (e₁ t).sub_const _⟩)
    obtain ⟨t, ht, ht2⟩ := exists_lt_left (f := g) (f' := g₁) (a := y) (δ := ε / 2) (by linarith)
      (fun t _ => e t) (fun t ht => by linarith [h1 t ht]) (-M)
    have := abs_le.mp (hg t (ht.trans (hy.trans (min_le_right _ _))))
    linarith [this.1]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have k1 := key h h₁ h₂ d d₁ hM up ε hε
  have k2 := key (fun y => -h y) (fun y => -h₁ y) (fun y => -h₂ y) (fun y => (d y).neg)
    (fun y => (d₁ y).neg) (fun y hy => by rw [abs_neg]; exact hM y hy)
    (fun ε hε => (lo ε hε).imp fun Y hY y hy h => by linarith [hY y hy (by linarith)]) ε hε
  filter_upwards [k1, k2] with y h1 h2
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- Three exponentials, with two derivatives. -/
noncomputable def E3 (A m B n C l y : ℝ) : ℝ :=
  A * Real.exp (-m * y) + B * Real.exp (-n * y) + C * Real.exp (-l * y)

lemma dE3 (A m B n C l y : ℝ) :
    HasDerivAt (E3 A m B n C l) (E3 (-m * A) m (-n * B) n (-l * C) l y) y :=
  ((Params.hasDerivAt_ex' _ _ _).add (Params.hasDerivAt_ex' _ _ _)).add (Params.hasDerivAt_ex' _ _ _)

namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

/-- The characteristic function of (W) on `e^{-m y}` at `b`. -/
noncomputable def ch (p : Params) (b m : ℝ) : ℝ := b * (m ^ 2 - m) - (p.ρ - p.r) * m - p.r

lemma ch_gamma (b : ℝ) : p.ch b (1 / p.γ) = b * (1 - p.γ) / p.γ ^ 2 - p.QInf := by
  have := p.γ_pos.ne'; unfold ch QInf; field_simp; ring

lemma E3_op (A m B n C l y : ℝ) :
    p.bfun X y * (E3 (-m * (-m * A)) m (-n * (-n * B)) n (-l * (-l * C)) l y
        + E3 (-m * A) m (-n * B) n (-l * C) l y)
      + (p.ρ - p.r) * E3 (-m * A) m (-n * B) n (-l * C) l y - p.r * E3 A m B n C l y + p.Esrc y
    = A * Real.exp (-m * y) * p.ch (p.bfun X y) m + B * Real.exp (-n * y) * p.ch (p.bfun X y) n
      + C * Real.exp (-l * y) * p.ch (p.bfun X y) l + p.Esrc y := by
  unfold E3 ch; ring

section compare
variable (hX : p.IsX X) (H : p.LSol X p.Esrc w v) {A m B n C l a : ℝ}
include hX H

lemma le_E3_Iic (hs : ∀ y < a, A * Real.exp (-m * y) * p.ch (p.bfun X y) m
      + B * Real.exp (-n * y) * p.ch (p.bfun X y) n
      + C * Real.exp (-l * y) * p.ch (p.bfun X y) l + p.Esrc y ≤ 0)
    (h0 : w a ≤ E3 A m B n C l a) (he : EndNonneg (fun y => E3 A m B n C l y - w y) atBot) :
    ∀ y ≤ a, w y ≤ E3 A m B n C l y := fun y hy => sub_nonneg.mp <|
  nonneg_Iic (g := fun y => E3 A m B n C l y - w y) (fun y => (dE3 _ _ _ _ _ _ y).sub (H.dw y))
    (fun y => (dE3 _ _ _ _ _ _ y).sub (H.dv y))
    (fun y hy h0 h1 => Sup.op hX (by unfold Sup; rw [E3_op]; exact hs y hy) h0 h1)
    (sub_nonneg.mpr h0) he y hy

lemma E3_le_Iic (hs : ∀ y < a, 0 ≤ A * Real.exp (-m * y) * p.ch (p.bfun X y) m
      + B * Real.exp (-n * y) * p.ch (p.bfun X y) n
      + C * Real.exp (-l * y) * p.ch (p.bfun X y) l + p.Esrc y)
    (h0 : E3 A m B n C l a ≤ w a) (he : EndNonneg (fun y => w y - E3 A m B n C l y) atBot) :
    ∀ y ≤ a, E3 A m B n C l y ≤ w y := fun y hy => sub_nonneg.mp <|
  nonneg_Iic (g := fun y => w y - E3 A m B n C l y) (fun y => (H.dw y).sub (dE3 _ _ _ _ _ _ y))
    (fun y => (H.dv y).sub (dE3 _ _ _ _ _ _ y))
    (fun y hy h0 h1 => Sub.op hX (by unfold Sub; rw [E3_op]; exact hs y hy) h0 h1)
    (sub_nonneg.mpr h0) he y hy

lemma le_E3_Ici (hs : ∀ y > a, A * Real.exp (-m * y) * p.ch (p.bfun X y) m
      + B * Real.exp (-n * y) * p.ch (p.bfun X y) n
      + C * Real.exp (-l * y) * p.ch (p.bfun X y) l + p.Esrc y ≤ 0)
    (h0 : w a ≤ E3 A m B n C l a) (he : EndNonneg (fun y => E3 A m B n C l y - w y) atTop) :
    ∀ y ≥ a, w y ≤ E3 A m B n C l y := fun y hy => sub_nonneg.mp <|
  nonneg_Ici (g := fun y => E3 A m B n C l y - w y) (fun y => (dE3 _ _ _ _ _ _ y).sub (H.dw y))
    (fun y => (dE3 _ _ _ _ _ _ y).sub (H.dv y))
    (fun y hy h0 h1 => Sup.op hX (by unfold Sup; rw [E3_op]; exact hs y hy) h0 h1)
    (sub_nonneg.mpr h0) he y hy

lemma E3_le_Ici (hs : ∀ y > a, 0 ≤ A * Real.exp (-m * y) * p.ch (p.bfun X y) m
      + B * Real.exp (-n * y) * p.ch (p.bfun X y) n
      + C * Real.exp (-l * y) * p.ch (p.bfun X y) l + p.Esrc y)
    (h0 : E3 A m B n C l a ≤ w a) (he : EndNonneg (fun y => w y - E3 A m B n C l y) atTop) :
    ∀ y ≥ a, E3 A m B n C l y ≤ w y := fun y hy => sub_nonneg.mp <|
  nonneg_Ici (g := fun y => w y - E3 A m B n C l y) (fun y => (H.dw y).sub (dE3 _ _ _ _ _ _ y))
    (fun y => (H.dv y).sub (dE3 _ _ _ _ _ _ y))
    (fun y hy h0 h1 => Sub.op hX (by unfold Sub; rw [E3_op]; exact hs y hy) h0 h1)
    (sub_nonneg.mpr h0) he y hy
end compare

/-- A solution of (W) between 0 and an upper solution. -/
structure WSol (p : Params) (X w v : ℝ → ℝ) : Prop where
  sol : p.LSol X p.Esrc w v
  nonneg : ∀ y, 0 ≤ w y
  up : ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ y, w y ≤ p.Uf c₁ c₂ y

namespace WSol
variable (hX : p.IsX X) (h : p.WSol X w v)
include h

include hX in
lemma pos (y : ℝ) : 0 < w y := by
  refine lt_of_le_of_ne (h.nonneg y) fun h0 => ?_
  have hmin : IsLocalMin w y := Eventually.of_forall fun z => by rw [← h0]; exact h.nonneg z
  have h1 := hmin.hasDerivAt_eq_zero (h.sol.dw y)
  refine not_isLocalMin (Eventually.of_forall h.sol.dw) h1 (h.sol.dv y) ?_ hmin
  rw [h1, ← h0, mul_zero, mul_zero, sub_zero, zero_sub, neg_zero, zero_add]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (p.Esrc_pos y)) (hX.b_pos y)

lemma top : Tendsto w atTop (𝓝 0) := by
  obtain ⟨c₁, c₂, -, -, hU⟩ := h.up
  refine squeeze_zero h.nonneg hU ?_
  have h1 := ((exp_top (one_div_pos.mpr p.γ_pos)).const_mul c₁).add ((exp_top one_pos).const_mul c₂)
  rw [mul_zero, mul_zero, add_zero] at h1
  exact h1

/-- `w = o(e^{-(1/γ+1) y})` at `-∞`. -/
lemma small_bot {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in atBot, w y ≤ ε * Real.exp (-(1 / p.γ + 1) * y) := by
  obtain ⟨c₁, c₂, -, -, hU⟩ := h.up
  have h1 := ((exp_bot one_pos).const_mul c₁).add
    ((exp_bot (one_div_pos.mpr p.γ_pos)).const_mul c₂)
  rw [mul_zero, mul_zero, add_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with y hy
  refine (hU y).trans ?_
  have e : p.Uf c₁ c₂ y = (c₁ * Real.exp (1 * y) + c₂ * Real.exp (1 / p.γ * y))
      * Real.exp (-(1 / p.γ + 1) * y) := by
    unfold Uf
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 3 <;> ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hy.le (Real.exp_pos _).le

include hX in
/-- Rate at `-∞`, for every exponent `δ` below `1/γ` and `r/(ρ-r)`. -/
theorem rate {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / p.γ) (h2 : (p.ρ - p.r) * δ < p.r) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ y ≤ Y, |w y - p.Esrc y / p.QInf| ≤ C * Real.exp (δ * y) := by
  have hQ := p.QInf_pos'
  have hγ := p.γ_pos
  have hr := p.r_pos
  have hd : 0 < p.ρ - p.r := sub_pos.mpr p.r_lt_ρ
  obtain ⟨C₀, hC₀, hb⟩ := hX.b_rate
  set μ := 1 / p.γ + 1 with hμ
  have hμ0 : 0 < μ := by positivity
  have hμ1 : 0 < μ ^ 2 - μ := by
    have : μ ^ 2 - μ = μ * (1 / p.γ) := by rw [hμ]; ring
    rw [this]; positivity
  have hg : 0 < (p.r - (p.ρ - p.r) * δ) / 2 := by linarith
  set g := (p.r - (p.ρ - p.r) * δ) / 2 with hgdef
  set D := |(1 - p.γ) / p.γ ^ 2| / p.QInf * C₀ with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨Y, hY⟩ := eventually_atBot.mp (((hb.and (hX.b_bdd (c := g / (δ ^ 2 + δ)) (by positivity))).and
    (hX.b_bdd (c := p.r / (μ ^ 2 - μ)) (by positivity))).and (eventually_le_atBot 0))
  set C := D / g + |w Y - p.Esrc Y / p.QInf| * Real.exp (-δ * Y) with hC
  have hC0 : 0 ≤ C := by positivity
  have hCY : |w Y - p.Esrc Y / p.QInf| ≤ C * Real.exp (δ * Y) := by
    have e : |w Y - p.Esrc Y / p.QInf| * Real.exp (-δ * Y) * Real.exp (δ * Y)
        = |w Y - p.Esrc Y / p.QInf| := by
      rw [mul_assoc, ← Real.exp_add, show -δ * Y + δ * Y = 0 by ring, Real.exp_zero, mul_one]
    have : 0 ≤ D / g * Real.exp (δ * Y) := by positivity
    rw [hC, add_mul, e]; linarith
  -- the three terms of the operator
  have t1 : ∀ y ≤ Y, |1 / p.QInf * Real.exp (-(1 / p.γ) * y) * p.ch (p.bfun X y) (1 / p.γ)
      + p.Esrc y| ≤ D * Real.exp (δ * y) := by
    intro y hy
    obtain ⟨⟨⟨b1, -⟩, -⟩, y0⟩ := hY y hy
    have e : 1 / p.QInf * Real.exp (-(1 / p.γ) * y) * p.ch (p.bfun X y) (1 / p.γ) + p.Esrc y
        = ((1 - p.γ) / p.γ ^ 2) / p.QInf * (p.bfun X y * p.Esrc y) := by
      rw [ch_gamma, ← Esrc_eq]; field_simp; ring
    have e2 : p.bfun X y * p.Esrc y ≤ C₀ * Real.exp (δ * y) := by
      calc p.bfun X y * p.Esrc y ≤ C₀ * Real.exp (2 * y / p.γ) * p.Esrc y :=
            mul_le_mul_of_nonneg_right b1 (p.Esrc_pos y).le
        _ = C₀ * Real.exp (1 / p.γ * y) := by
            unfold Esrc; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by
            have : Real.exp (1 / p.γ * y) ≤ Real.exp (δ * y) := Real.exp_le_exp.mpr (by nlinarith)
            gcongr
    have e3 : 0 ≤ p.bfun X y * p.Esrc y := mul_nonneg (hX.b_pos y).le (p.Esrc_pos y).le
    rw [e, abs_mul, abs_of_nonneg e3, abs_div, abs_of_pos hQ, hD, mul_assoc _ C₀]
    gcongr
  have t2 : ∀ y ≤ Y, C * Real.exp (δ * y) * p.ch (p.bfun X y) (-δ) ≤ -(D * Real.exp (δ * y)) := by
    intro y hy
    obtain ⟨⟨⟨-, b2⟩, -⟩, -⟩ := hY y hy
    rw [lt_div_iff₀ (by positivity)] at b2
    have e : p.ch (p.bfun X y) (-δ) ≤ -g := by unfold ch; rw [hgdef] at b2 ⊢; nlinarith
    have e2 : D ≤ C * g := by
      have : D / g * g = D := by field_simp
      have h3 : 0 ≤ |w Y - p.Esrc Y / p.QInf| * Real.exp (-δ * Y) * g := by positivity
      rw [hC, add_mul, this]; linarith
    have e3 := Real.exp_pos (δ * y)
    calc _ ≤ C * Real.exp (δ * y) * (-g) := by gcongr
      _ = -(C * g * Real.exp (δ * y)) := by ring
      _ ≤ _ := neg_le_neg (by gcongr)
  have t3 : ∀ y ≤ Y, p.ch (p.bfun X y) μ ≤ 0 := by
    intro y hy
    obtain ⟨⟨-, b3⟩, -⟩ := hY y hy
    rw [lt_div_iff₀ hμ1] at b3
    unfold ch
    nlinarith
  have hA := abs_le.mp hCY
  refine ⟨C, Y, hC0, fun y hy => ?_⟩
  -- upper and lower bound with an extra `ε e^{-μ y}`
  have ub : ∀ ε > 0, w y ≤ E3 (1 / p.QInf) (1 / p.γ) C (-δ) ε μ y := by
    intro ε hε
    refine le_E3_Iic hX h.sol (a := Y) (fun z hz => ?_) ?_ ?_ y hy
    · have s1 := (abs_le.mp (t1 z hz.le)).2
      have s2 := t2 z hz.le
      have s3 := mul_nonpos_of_nonneg_of_nonpos (a := ε * Real.exp (-μ * z)) (by positivity) (t3 z hz.le)
      rw [neg_neg]; linarith
    · have := hA.2
      unfold E3; rw [neg_neg, ← Esrc_eq]
      have h5 : 0 < ε * Real.exp (-μ * Y) := by positivity
      have h6 : 1 / p.QInf * p.Esrc Y = p.Esrc Y / p.QInf := by ring
      linarith
    · refine EndNonneg.of_nonneg ((h.small_bot hε).mono fun z hz => ?_)
      unfold E3
      have h5 : 0 ≤ 1 / p.QInf * Real.exp (-(1 / p.γ) * z) := by positivity
      have h6 : 0 ≤ C * Real.exp (- -δ * z) := by positivity
      linarith
  have lb : ∀ ε > 0, E3 (1 / p.QInf) (1 / p.γ) (-C) (-δ) (-ε) μ y ≤ w y := by
    intro ε hε
    refine E3_le_Iic hX h.sol (a := Y) (fun z hz => ?_) ?_ ?_ y hy
    · have s1 := (abs_le.mp (t1 z hz.le)).1
      have s2 := t2 z hz.le
      have s3 := mul_nonpos_of_nonneg_of_nonpos (a := ε * Real.exp (-μ * z)) (by positivity) (t3 z hz.le)
      rw [neg_neg]; linarith
    · have := hA.1
      unfold E3; rw [neg_neg, ← Esrc_eq]
      have h5 : 0 < ε * Real.exp (-μ * Y) := by positivity
      have h6 : 1 / p.QInf * p.Esrc Y = p.Esrc Y / p.QInf := by ring
      linarith
    · have h7 := (exp_bot one_pos).eventually (gt_mem_nhds (show (0:ℝ) < ε * p.QInf by positivity))
      refine EndNonneg.of_nonneg (h7.mono fun z hz => ?_)
      unfold E3
      have h5 := h.nonneg z
      have h6 : 0 ≤ C * Real.exp (- -δ * z) := by positivity
      have h8 : 1 / p.QInf * Real.exp (-(1 / p.γ) * z) ≤ ε * Real.exp (-μ * z) := by
        have e : Real.exp (-(1 / p.γ) * z) = Real.exp (1 * z) * Real.exp (-μ * z) := by
          rw [← Real.exp_add]; congr 1; rw [hμ]; ring
        rw [e, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [one_div, inv_mul_le_iff₀ hQ, mul_comm p.QInf]; exact hz.le
      linarith
  rw [abs_le]
  have hμy := Real.exp_pos (-μ * y)
  constructor
  · refine neg_le_of_neg_le (le_of_forall_pos_le_add fun ε hε => ?_)
    have := lb (ε / Real.exp (-μ * y)) (by positivity)
    unfold E3 at this
    rw [neg_neg, ← Esrc_eq, neg_mul, neg_mul, div_mul_cancel₀ _ hμy.ne'] at this
    have h6 : 1 / p.QInf * p.Esrc y = p.Esrc y / p.QInf := by ring
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have := ub (ε / Real.exp (-μ * y)) (by positivity)
    unfold E3 at this
    rw [neg_neg, ← Esrc_eq, div_mul_cancel₀ _ hμy.ne'] at this
    have h6 : 1 / p.QInf * p.Esrc y = p.Esrc y / p.QInf := by ring
    linarith

end WSol
end Params
end KV
#print axioms KV.Params.WSol.rate
