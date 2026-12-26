/-
J. Tirole, "Asset Bubbles and Overlapping Generations", Econometrica 53(6), 1985, p. 1511:
"I conjecture that the properties derived below hold for more general utility functions."
An economy that meets the assumptions of Section 2, with a reserve requirement xi = 4/5 and
an equilibrium (Definition 4) whose interest rate alternates between 27 and 12 for ever.
-/
import Mathlib

open Real Filter Topology Set

namespace Tirole

/-! ## The model (Sections 2 and 4 of the paper) -/

/-- `s` is an optimal saving for wage `w` and gross return `R` (both consumptions positive). -/
def IsSaving (u : ℝ → ℝ → ℝ) (w R s : ℝ) : Prop :=
  s ∈ Ioo 0 w ∧ ∀ s' ∈ Ioo 0 w, u (w - s') (R * s') ≤ u (w - s) (R * s)

/-- Wage at capital per worker `k`. -/
noncomputable def wage (f f' : ℝ → ℝ) (k : ℝ) : ℝ := f k - k * f' k

/-- Gross return of a consumer who holds the share `ξ` of saving in gold (display after (24)):
`(1-ξ) r_{t+1} + ξ (g_{t+1}(1+n)/g_t - 1)`, plus one. When the requirement does not bind, gold pays the same as
capital, and this is again the return on capital. -/
noncomputable def gross (n ξ rate g g' : ℝ) : ℝ := (1 - ξ) * (1 + rate) + ξ * ((1 + n) * g' / g)

/-- Definition 4: perfect foresight equilibrium with reserve requirement `ξ`; `k` capital, `g` gold,
`d` other useless assets, all per head. The interest rate is `f' (k t)`. -/
structure IsEquilibrium (u : ℝ → ℝ → ℝ) (f f' : ℝ → ℝ) (n ξ : ℝ) (k g d : ℕ → ℝ) : Prop where
  k_pos : ∀ t, 0 < k t
  g_pos : ∀ t, 0 < g t
  d_nonneg : ∀ t, 0 ≤ d t
  /-- (25) with the consumer's problem: saving is capital plus gold plus other useless assets. -/
  saving : ∀ t, IsSaving u (wage f f' (k t)) (gross n ξ (f' (k (t+1))) (g t) (g (t+1)))
    ((1 + n) * k (t+1) + g t + d t)
  /-- (23) -/
  arb : ∀ t, d (t+1) = (1 + f' (k (t+1))) / (1 + n) * d t
  /-- (24) -/
  gold : ∀ t, g (t+1) ≤ (1 + f' (k (t+1))) / (1 + n) * g t
  /-- (26) -/
  reserve : ∀ t, ξ * ((1 + n) * k (t+1) + g t + d t) ≤ g t
  /-- complementary slackness -/
  slack : ∀ t, g (t+1) = (1 + f' (k (t+1))) / (1 + n) * g t ∨
    g t = ξ * ((1 + n) * k (t+1) + g t + d t)

/-- The assumptions of Section 2. `sav` is the saving function, `wmin` a wage from which on (6) defines
the interest rate as a function of `(w, a)`, rising in `a` and falling in `w`. -/
structure Section2 (u : ℝ → ℝ → ℝ) (f f' : ℝ → ℝ) (n : ℝ) (sav : ℝ → ℝ → ℝ) (wmin kbar : ℝ) : Prop where
  n_pos : 0 < n
  f_zero : f 0 = 0
  f_cont : Continuous f
  f_deriv : ∀ k, 0 < k → HasDerivAt f (f' k) k
  f'_pos : ∀ k, 0 < k → 0 < f' k
  f'_anti : StrictAntiOn f' (Ioi 0)
  f'_smooth : ContDiffOn ℝ 1 f' (Ioi 0)
  f'_zero : Tendsto f' (𝓝[>] 0) atTop
  u_mono_young : ∀ c, StrictMonoOn (fun x => u x c) (Ioi 0)
  u_mono_old : ∀ c, StrictMonoOn (fun x => u c x) (Ioi 0)
  u_concave : StrictConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun z : ℝ × ℝ => u z.1 z.2)
  sav_opt : ∀ w R, 0 < w → 0 < R → ∀ s, IsSaving u w R s ↔ s = sav w R
  normal_old : ∀ R, 0 < R → StrictMonoOn (fun w => sav w R) (Ioi 0)
  normal_young : ∀ R, 0 < R → StrictMonoOn (fun w => w - sav w R) (Ioi 0)
  /-- (7) -/
  psi : ∀ w, wmin ≤ w → StrictAntiOn (fun k => sav w (1 + f' k) - (1 + n) * k) (Ioi 0)
  /-- one Diamond steady state, crossed from above -/
  diamond_pos : 0 < kbar
  diamond_eq : (1 + n) * kbar = sav (wage f f' kbar) (1 + f' kbar)
  diamond_below : ∀ k, 0 < k → k < kbar → (1 + n) * k < sav (wage f f' k) (1 + f' k)
  diamond_above : ∀ k, kbar < k → sav (wage f f' k) (1 + f' k) < (1 + n) * k

/-! ## The example -/

noncomputable def f (k : ℝ) : ℝ := 81 * k ^ (1/3 : ℝ)
noncomputable def f' (k : ℝ) : ℝ := 27 * k ^ (-(2/3) : ℝ)

/-- `V'(c)`: like `log` below 415/4 and above 110, a shifted `log` between. -/
noncomputable def V1 (c : ℝ) : ℝ :=
  if c ≤ 415/4 then 575/3 / c else if c ≤ 110 then 1 / (c - 11869/115) else 1150/71 / c

noncomputable def V (c : ℝ) : ℝ :=
  if c ≤ 415/4 then 575/3 * (log c - log (415/4)) + log (249/460)
  else if c ≤ 110 then log (c - 11869/115)
  else 1150/71 * (log c - log 110) + log (781/115)

noncomputable def u (x c : ℝ) : ℝ := 115 * log x + V c

noncomputable def E (w R : ℝ) : ℝ := (w + 11869 / R) / 116
noncomputable def sav (w R : ℝ) : ℝ := min (5/8 * w) (max (E w R) (10/81 * w))

lemma log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log b ≤ log a + (b - a) / a := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have : (b - a) / a = b / a - 1 := by field_simp
  linarith

lemma log_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≠ a) :
    log b < log a + (b - a) / a := by
  have h1 : b / a ≠ 1 := by
    intro h2; exact h ((div_eq_one_iff_eq ha.ne').1 h2)
  have h := log_lt_sub_one_of_pos (div_pos hb ha) h1
  rw [log_div hb.ne' ha.ne'] at h
  have : (b - a) / a = b / a - 1 := by field_simp
  linarith

lemma V1_pos {c : ℝ} (hc : 0 < c) : 0 < V1 c := by
  unfold V1; split_ifs with h1 h2
  · positivity
  · apply div_pos one_pos; push Not at h1; linarith
  · positivity

lemma V1_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : V1 b ≤ V1 a := by
  have hb : 0 < b := by linarith
  unfold V1
  split_ifs with h1 h2 h3 h4 h5 h6 <;> (try push Not at *) <;> (try linarith)
  all_goals (rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)

lemma V_tangent_low {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ 415/4) (h2 : b ≤ 415/4) :
    V b ≤ V a + V1 a * (b - a) := by
  have h := log_tangent ha hb
  simp only [V, V1, h1, h2, ite_true]
  have : 575/3 / a * (b - a) = 575/3 * ((b - a)/a) := by ring
  rw [this]; linarith

lemma V_mid {c : ℝ} (h1 : 415/4 ≤ c) (h2 : c ≤ 110) : V c = log (c - 11869/115) := by
  unfold V; split_ifs with h
  · have : c = 415/4 := le_antisymm h h1
    subst this; norm_num
  · rfl

lemma V1_mid {c : ℝ} (h1 : 415/4 ≤ c) (h2 : c ≤ 110) : V1 c = 1 / (c - 11869/115) := by
  unfold V1; split_ifs with h
  · have : c = 415/4 := le_antisymm h h1
    subst this; norm_num
  · rfl

lemma V_high {c : ℝ} (h1 : 110 ≤ c) : V c = 1150/71 * (log c - log 110) + log (781/115) := by
  unfold V; split_ifs with h h2
  · linarith
  · have : c = 110 := le_antisymm h2 h1
    subst this; norm_num
  · rfl

lemma V1_high {c : ℝ} (h1 : 110 ≤ c) : V1 c = 1150/71 / c := by
  unfold V1; split_ifs with h h2
  · linarith
  · have : c = 110 := le_antisymm h2 h1
    subst this; norm_num
  · rfl

lemma V_tangent_mid {a b : ℝ} (ha : 415/4 ≤ a) (hb : 415/4 ≤ b) (h1 : a ≤ 110) (h2 : b ≤ 110) :
    V b ≤ V a + V1 a * (b - a) := by
  rw [V_mid ha h1, V_mid hb h2, V1_mid ha h1]
  have h := log_tangent (a := a - 11869/115) (b := b - 11869/115) (by linarith) (by linarith)
  have : 1 / (a - 11869/115) * (b - a) = (b - 11869/115 - (a - 11869/115)) / (a - 11869/115) := by ring
  rw [this]; exact h

lemma V_tangent_high {a b : ℝ} (ha : 110 ≤ a) (hb : 110 ≤ b) : V b ≤ V a + V1 a * (b - a) := by
  rw [V_high ha, V_high hb, V1_high ha]
  have h := log_tangent (a := a) (b := b) (by linarith) (by linarith)
  have : 1150/71 / a * (b - a) = 1150/71 * ((b - a)/a) := by ring
  rw [this]; linarith

/-- Tangent inequalities on both sides of `e` give the inequality across `e`. -/
lemma glue {a b e : ℝ} (ha : 0 < a) (he : 0 < e) (h : (a ≤ e ∧ e ≤ b) ∨ (b ≤ e ∧ e ≤ a))
    (h1 : V e ≤ V a + V1 a * (e - a)) (h2 : V b ≤ V e + V1 e * (b - e)) :
    V b ≤ V a + V1 a * (b - a) := by
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · nlinarith [V1_anti ha h3]
  · nlinarith [V1_anti he h4]

lemma V_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : V b ≤ V a + V1 a * (b - a) := by
  have hup : ∀ x y, 415/4 ≤ x → 415/4 ≤ y → V y ≤ V x + V1 x * (y - x) := by
    intro x y hx hy
    rcases le_total x 110 with h1 | h1 <;> rcases le_total y 110 with h2 | h2
    · exact V_tangent_mid hx hy h1 h2
    · exact glue (e := 110) (by linarith) (by norm_num) (Or.inl ⟨h1, h2⟩)
        (V_tangent_mid hx (by norm_num) h1 le_rfl) (V_tangent_high le_rfl h2)
    · exact glue (e := 110) (by linarith) (by norm_num) (Or.inr ⟨h2, h1⟩)
        (V_tangent_high h1 le_rfl) (V_tangent_mid (by norm_num) hy le_rfl h2)
    · exact V_tangent_high h1 h2
  rcases le_total a (415/4) with h1 | h1 <;> rcases le_total b (415/4) with h2 | h2
  · exact V_tangent_low ha hb h1 h2
  · exact glue (e := 415/4) ha (by norm_num) (Or.inl ⟨h1, h2⟩)
      (V_tangent_low ha (by norm_num) h1 le_rfl) (hup _ _ le_rfl h2)
  · exact glue (e := 415/4) ha (by norm_num) (Or.inr ⟨h2, h1⟩)
      (hup _ _ h1 le_rfl) (V_tangent_low (by norm_num) hb le_rfl h2)
  · exact hup _ _ h1 h2

lemma V1_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) : V1 b < V1 a := by
  have hb : 0 < b := by linarith
  unfold V1
  split_ifs with h1 h2 h3 h4 h5 h6 <;> (try push Not at *) <;> (try linarith)
  all_goals (rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith)

lemma V_tangent_strict {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≠ a) :
    V b < V a + V1 a * (b - a) := by
  have hm : 0 < (a + b)/2 := by linarith
  have h1 := V_tangent ha hm
  have h2 := V_tangent hm hb
  rcases lt_or_gt_of_ne h with h3 | h3
  · have := V1_strict hm (show (a+b)/2 < a by linarith); nlinarith
  · have := V1_strict ha (show a < (a+b)/2 by linarith); nlinarith

lemma E_cases {w R : ℝ} (hw : 0 < w) (hR : 0 < R) :
    (R * w ≤ 166 ∧ sav w R = 5/8 * w) ∨ (166 ≤ R * w ∧ R * w ≤ 891 ∧ sav w R = E w R) ∨
    (891 ≤ R * w ∧ sav w R = 10/81 * w) := by
  have hE : E w R * (116 * R) = R * w + 11869 := by unfold E; field_simp
  rcases le_total (R * w) 166 with h | h
  · left; refine ⟨h, ?_⟩
    have : 5/8 * w ≤ E w R := by
      by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc (show 0 < 116 * R by positivity)]
    unfold sav; rw [min_eq_left]; exact le_trans this (le_max_left _ _)
  · rcases le_total (R * w) 891 with h2 | h2
    · right; left; refine ⟨h, h2, ?_⟩
      have h3 : E w R ≤ 5/8 * w := by
        by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc (show 0 < 116 * R by positivity)]
      have h4 : 10/81 * w ≤ E w R := by
        by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc (show 0 < 116 * R by positivity)]
      unfold sav; rw [max_eq_left h4, min_eq_right h3]
    · right; right; refine ⟨h2, ?_⟩
      have h4 : E w R ≤ 10/81 * w := by
        by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc (show 0 < 116 * R by positivity)]
      unfold sav; rw [max_eq_right h4, min_eq_right (by linarith)]

lemma sav_mem {w R : ℝ} (hw : 0 < w) : sav w R ∈ Ioo 0 w := by
  unfold sav
  constructor
  · apply lt_min (by linarith) (lt_max_of_lt_right (by linarith))
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

lemma foc {w R : ℝ} (hw : 0 < w) (hR : 0 < R) :
    115 / (w - sav w R) = R * V1 (R * sav w R) := by
  rcases E_cases hw hR with ⟨h, hs⟩ | ⟨h1, h2, hs⟩ | ⟨h, hs⟩
  · rw [hs]
    have : R * (5/8 * w) ≤ 415/4 := by nlinarith
    unfold V1; rw [ite_eq_left this]
    have : w - 5/8 * w = 3/8 * w := by ring
    rw [this]; field_simp; norm_num
  · rw [hs]
    have hE : R * E w R = (R * w + 11869)/116 := by unfold E; field_simp
    rw [hE, V1_mid (by linarith) (by linarith)]
    have h3 : w - E w R = (115 * (R*w) - 11869) / (116 * R) := by unfold E; field_simp; ring
    have h4 : (R * w + 11869)/116 - 11869/115 = (115 * (R*w) - 11869) / (116 * 115) := by ring
    have h5 : 0 < 115 * (R*w) - 11869 := by linarith
    rw [h3, h4]; field_simp
  · rw [hs]
    have : 110 ≤ R * (10/81 * w) := by nlinarith
    rw [V1_high this]
    have : w - 10/81 * w = 71/81 * w := by ring
    rw [this]; field_simp; norm_num

lemma sav_opt {w R : ℝ} (hw : 0 < w) (hR : 0 < R) (s : ℝ) : IsSaving u w R s ↔ s = sav w R := by
  have hm := sav_mem (R := R) hw
  have key : ∀ s' ∈ Ioo 0 w, s' ≠ sav w R → u (w - s') (R * s') < u (w - sav w R) (R * sav w R) := by
    intro s' hs' hne
    have h1 := log_tangent_strict (a := w - sav w R) (b := w - s') (by linarith [hm.2]) (by linarith [hs'.2])
      (by intro h; apply hne; linarith)
    have h2 := V_tangent (a := R * sav w R) (b := R * s') (mul_pos hR hm.1) (mul_pos hR hs'.1)
    have h3 := foc hw hR
    have h4 : 115 * ((w - s' - (w - sav w R)) / (w - sav w R)) = 115 / (w - sav w R) * (sav w R - s') := by ring
    rw [h3] at h4
    unfold u; nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    exact absurd (h2 _ hm) (not_le.2 (key s h1 hne))
  · rintro rfl
    refine ⟨hm, fun s' hs' => ?_⟩
    by_cases h : s' = sav w R
    · rw [h]
    · exact (key s' hs' h).le

/-! ### Production, with `z` the cube root of `k` -/

lemma f_cube {z : ℝ} (hz : 0 < z) : f (z^3) = 81 * z := by
  unfold f; rw [← rpow_natCast, ← rpow_mul hz.le]; norm_num
lemma f'_cube {z : ℝ} (hz : 0 < z) : f' (z^3) = 27 / z^2 := by
  unfold f'; rw [← rpow_natCast, ← rpow_mul hz.le]
  have : ((3:ℕ):ℝ) * (-(2/3)) = -((2:ℕ):ℝ) := by norm_num
  rw [this, rpow_neg hz.le, rpow_natCast]; rfl
lemma wage_cube {z : ℝ} (hz : 0 < z) : wage f f' (z^3) = 54 * z := by
  unfold wage; rw [f_cube hz, f'_cube hz]; field_simp; ring
lemma exists_cube {k : ℝ} (hk : 0 < k) : ∃ z, 0 < z ∧ z^3 = k :=
  ⟨k ^ (1/3:ℝ), by positivity, by rw [← rpow_natCast, ← rpow_mul hk.le]; norm_num⟩
lemma cube_lt {a b : ℝ} (hb : 0 < b) (h : a^3 < b^3) : a < b := lt_of_pow_lt_pow_left₀ 3 hb.le h

lemma f'_pos {k : ℝ} (hk : 0 < k) : 0 < f' k := by unfold f'; positivity

lemma f'_anti : StrictAntiOn f' (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := exists_cube ha
  obtain ⟨y, hy, rfl⟩ := exists_cube hb
  rw [f'_cube hx, f'_cube hy]
  have := cube_lt hy hab
  apply div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)

/-! ### Comparative statics of saving -/

lemma sav_mono_w {R a b : ℝ} (hab : a < b) : sav a R < sav b R := by
  have hE : E a R < E b R := by unfold E; gcongr
  unfold sav
  exact min_lt_min (by linarith) (max_lt_max hE (by linarith))

lemma young_mono_w {R a b : ℝ} (hab : a < b) : a - sav a R < b - sav b R := by
  have hE : E b R = E a R + (b - a)/116 := by unfold E; ring
  have h2 : max (E b R) (10/81*b) ≤ max (E a R) (10/81*a) + 5/8 * (b - a) := by
    apply max_le
    · rw [hE]; linarith [le_max_left (E a R) (10/81*a)]
    · linarith [le_max_right (E a R) (10/81*a)]
  have h : sav b R ≤ sav a R + 5/8 * (b - a) := by
    unfold sav
    rcases min_cases (5/8*a) (max (E a R) (10/81*a)) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
    · linarith [min_le_left (5/8*b) (max (E b R) (10/81*b))]
    · linarith [min_le_right (5/8*b) (max (E b R) (10/81*b))]
  linarith

lemma E_z {w z : ℝ} (hz : 0 < z) : E w (1 + 27/z^2) = (w + 11869 * (z^2/(z^2+27)))/116 := by
  unfold E; congr 2; field_simp

/-- (7): the right side of (6) defines capital, for every wage from 54 on. -/
lemma psi {w : ℝ} (hw : 54 ≤ w) :
    StrictAntiOn (fun k => sav w (1 + f' k) - (1 + 1) * k) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := exists_cube ha
  obtain ⟨y, hy, rfl⟩ := exists_cube hb
  have hxy := cube_lt hy hab
  simp only [f'_cube hx, f'_cube hy]
  -- the band starts above z = 13/10
  have band : ∀ z, 0 < z → z ≤ 13/10 → E w (1 + 27/z^2) ≤ 10/81 * w := by
    intro z hz h
    rw [E_z hz]
    have : z^2/(z^2+27) ≤ 169/2869 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have steep : ∀ p q, 13/10 ≤ p → p < q →
      E w (1 + 27/q^2) - E w (1 + 27/p^2) < 2 * (q^3 - p^3) := by
    intro p q hp hpq
    rw [E_z (by linarith), E_z (by linarith)]
    have h0 : (w + 11869 * (q^2/(q^2+27)))/116 - (w + 11869 * (p^2/(p^2+27)))/116
        = (11869*27/116 * (q+p) / ((q^2+27)*(p^2+27))) * (q - p) := by field_simp; ring
    have h1 : 11869*27/116 * (q+p) / ((q^2+27)*(p^2+27)) < 2 * (q^2 + q*p + p^2) := by
      rw [div_lt_iff₀ (by positivity)]
      have a1 : (2869/100)*(2869/100) ≤ (q^2+27)*(p^2+27) := by
        apply mul_le_mul <;> nlinarith
      have a2 : 39/20 * (q+p) ≤ q^2+q*p+p^2 := by nlinarith [sq_nonneg (q-p)]
      have a3 : 39/20 * (q+p) * ((2869/100)*(2869/100)) ≤ (q^2+q*p+p^2) * ((q^2+27)*(p^2+27)) :=
        mul_le_mul a2 a1 (by norm_num) (by nlinarith)
      nlinarith
    rw [h0]
    have h2 : 2 * (q^3 - p^3) = 2 * (q^2 + q*p + p^2) * (q - p) := by ring
    rw [h2]; exact mul_lt_mul_of_pos_right h1 (by linarith)
  have hmono : ∀ A B : ℝ, A ≤ B → min (5/8*w) (max B (10/81*w)) - min (5/8*w) (max A (10/81*w))
      ≤ max B (10/81*w) - max A (10/81*w) := by
    intro A B h
    have := max_le_max_right (10/81*w) h
    rcases min_cases (5/8*w) (max A (10/81*w)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · linarith [min_le_left (5/8*w) (max B (10/81*w))]
    · linarith [min_le_right (5/8*w) (max B (10/81*w))]
  have hEm : E w (1 + 27/x^2) ≤ E w (1 + 27/y^2) := by
    unfold E; gcongr
  have hm := hmono _ _ hEm
  suffices h : max (E w (1 + 27/y^2)) (10/81*w) - max (E w (1 + 27/x^2)) (10/81*w) < 2 * (y^3 - x^3) by
    unfold sav; linarith
  have hr := le_max_right (E w (1 + 27/x^2)) (10/81*w)
  have hl := le_max_left (E w (1 + 27/x^2)) (10/81*w)
  rcases max_cases (E w (1 + 27/y^2)) (10/81*w) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
  · rcases le_total (13/10) x with h3 | h3
    · linarith [steep x y h3 hxy]
    · rcases le_or_gt y (13/10) with h4 | h4
      · linarith [band y hy h4]
      · have := steep _ y le_rfl h4
        have h5 := band (13/10) (by norm_num) le_rfl
        have h6 : x^3 ≤ (13/10:ℝ)^3 := pow_le_pow_left₀ hx.le h3 3
        linarith
  · linarith

/-- Saving per unit of capital falls strictly along the wage `54 z`, `k = z^3`. -/
lemma ratio {x y Rx Ry c : ℝ} (hx : 0 < x) (hxy : x < y) (h : x^3 / Ry ≤ y^3 / Rx)
    (hy : c * y^3 ≤ sav (54*y) Ry) : c * x^3 < sav (54*x) Rx := by
  have hy0 : 0 < y := hx.trans hxy
  have hx3 : 0 < x^3 := by positivity
  have hy3 : 0 < y^3 := by positivity
  have k1 : x^3 * y < y^3 * x := by
    have : 0 < x*y*(y-x)*(y+x) := by
      have := sub_pos.2 hxy; positivity
    nlinarith
  have hE : x^3 * E (54*y) Ry < y^3 * E (54*x) Rx := by
    unfold E
    have e1 : x^3 * ((54*y + 11869/Ry)/116) = (54*(x^3*y) + 11869*(x^3/Ry))/116 := by ring
    have e2 : y^3 * ((54*x + 11869/Rx)/116) = (54*(y^3*x) + 11869*(y^3/Rx))/116 := by ring
    rw [e1, e2]; linarith
  have hs : x^3 * sav (54*y) Ry < y^3 * sav (54*x) Rx := by
    unfold sav
    rw [mul_min_of_nonneg _ _ hx3.le, mul_min_of_nonneg _ _ hy3.le,
      mul_max_of_nonneg _ _ hx3.le, mul_max_of_nonneg _ _ hy3.le]
    exact min_lt_min (by nlinarith) (max_lt_max hE (by nlinarith))
  have h3 := mul_le_mul_of_nonneg_left hy hx3.le
  have h4 : y^3 * (c * x^3) < y^3 * sav (54*x) Rx := by linarith
  exact lt_of_mul_lt_mul_left h4 hy3.le

/-- `z^3 / R` comparison for returns `R = α (1 + 27/z^2) + β`. -/
lemma cross {x y α β : ℝ} (hx : 0 < x) (hxy : x < y) (hα : 0 < α) (hβ : 0 ≤ β) :
    x^3 / (α * (1 + 27/y^2) + β) ≤ y^3 / (α * (1 + 27/x^2) + β) := by
  have hy : 0 < y := hx.trans hxy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : ∀ z : ℝ, 0 < z → z^3 * (α * (1 + 27/z^2) + β) = α * (z^3 + 27*z) + β * z^3 := by
    intro z hz; field_simp
  rw [e x hx, e y hy]
  have : x^3 ≤ y^3 := pow_le_pow_left₀ hx.le hxy.le 3
  gcongr

lemma cross1 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : x^3 / (1 + 27/y^2) ≤ y^3 / (1 + 27/x^2) := by
  have := cross (α := 1) (β := 0) hx hxy one_pos le_rfl
  simpa using this

noncomputable def zbar : ℝ := √(10/3)
lemma zbar_pos : 0 < zbar := by unfold zbar; positivity
lemma zbar_sq : zbar^2 = 10/3 := by unfold zbar; rw [sq_sqrt (by norm_num)]

lemma zbar_eq : 2 * zbar^3 = sav (54*zbar) (1 + 27/zbar^2) := by
  have h0 := zbar_pos
  have h := zbar_sq
  have h1 : (182/100:ℝ) < zbar := by nlinarith
  have h2 : 891 ≤ (1 + 27/zbar^2) * (54*zbar) := by rw [h]; norm_num; linarith
  have : (0:ℝ) < 1 + 27/zbar^2 := by positivity
  rcases E_cases (w := 54*zbar) (by positivity) this with ⟨h3, _⟩ | ⟨_, h3, h4⟩ | ⟨_, h3⟩
  · linarith
  · have h5 : (1 + 27/zbar^2) * (54*zbar) = 891 := le_antisymm h3 h2
    rw [h] at h5; nlinarith
  · rw [h3]; have : zbar^3 = zbar^2 * zbar := by ring
    rw [this, h]; ring

lemma V_strictMono : StrictMonoOn V (Ioi 0) := by
  intro a ha b hb hab
  have h1 := V_tangent (a := b) (b := a) hb ha
  have h2 := V1_pos (c := b) hb
  nlinarith [mul_pos h2 (sub_pos.2 hab)]

lemma u_concave : StrictConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun z : ℝ × ℝ => u z.1 z.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨x1, c1⟩ ⟨hx1, hc1⟩ ⟨x2, c2⟩ ⟨hx2, hc2⟩ hne a b ha hb hab
  simp only [mem_Ioi] at hx1 hc1 hx2 hc2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, u]
  have hm : 0 < a*x1 + b*x2 := by positivity
  have hn : 0 < a*c1 + b*c2 := by positivity
  set m := a*x1 + b*x2 with hmdef
  set c := a*c1 + b*c2 with hcdef
  have l1 := log_tangent hm hx1
  have l2 := log_tangent hm hx2
  have v1 := V_tangent hn hc1
  have v2 := V_tangent hn hc2
  have s1 : a * ((x1 - m)/m) + b * ((x2 - m)/m) = 0 := by
    have : a * (x1 - m) + b * (x2 - m) = 0 := by
      have : a * (x1 - m) + b * (x2 - m) = (a*x1 + b*x2) - (a+b)*m := by ring
      rw [this, hab]; ring
    have h2 : a * ((x1 - m)/m) + b * ((x2 - m)/m) = (a * (x1 - m) + b * (x2 - m))/m := by ring
    rw [h2, this, zero_div]
  have s2 : a * (V1 c * (c1 - c)) + b * (V1 c * (c2 - c)) = 0 := by
    have : a * (V1 c * (c1 - c)) + b * (V1 c * (c2 - c)) = V1 c * ((a*c1 + b*c2) - (a+b)*c) := by ring
    rw [this, hab]; ring
  have t : a * log m + b * log m = log m := by rw [← add_mul, hab, one_mul]
  have t2 : a * V c + b * V c = V c := by rw [← add_mul, hab, one_mul]
  by_cases hx : x1 = x2
  · have hc : c1 ≠ c2 := by rintro rfl; exact hne (by rw [hx])
    have : c1 ≠ c := by
      intro h
      have : b * (c1 - c2) = 0 := by
        have : c = c1 - b * (c1 - c2) := by rw [hcdef, show a = 1 - b by linarith]; ring
        linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact hc (by linarith)
    have v1' := V_tangent_strict hn hc1 this
    have := mul_lt_mul_of_pos_left v1' ha
    have := mul_le_mul_of_nonneg_left v2 hb.le
    have := mul_le_mul_of_nonneg_left l1 ha.le
    have := mul_le_mul_of_nonneg_left l2 hb.le
    linarith
  · have : x1 ≠ m := by
      intro h
      have : b * (x1 - x2) = 0 := by
        have : m = x1 - b * (x1 - x2) := by rw [hmdef, show a = 1 - b by linarith]; ring
        linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact hx (by linarith)
    have l1' := log_tangent_strict hm hx1 this
    have := mul_lt_mul_of_pos_left l1' ha
    have := mul_le_mul_of_nonneg_left l2 hb.le
    have := mul_le_mul_of_nonneg_left v1 ha.le
    have := mul_le_mul_of_nonneg_left v2 hb.le
    linarith

/-- The example meets every assumption of Section 2, with n = 1. -/
theorem section2 : Section2 u f f' 1 sav 54 (zbar^3) where
  n_pos := one_pos
  f_zero := by unfold f; rw [zero_rpow (by norm_num)]; ring
  f_cont := continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))
  f_deriv := by
    intro k hk
    have := (hasDerivAt_rpow_const (x := k) (p := (1/3:ℝ)) (Or.inl hk.ne')).const_mul 81
    have e : f' k = 81 * (1/3 * k ^ ((1/3:ℝ) - 1)) := by
      unfold f'; rw [show ((1/3:ℝ) - 1) = -(2/3) by norm_num]; ring
    rw [e]; exact this
  f'_pos := fun k hk => f'_pos hk
  f'_anti := f'_anti
  f'_smooth := by
    intro k hk
    exact (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne (ne_of_gt hk))).contDiffWithinAt
  f'_zero := (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop (by norm_num)
  u_mono_young := by
    intro c a ha b hb hab
    have := log_lt_log ha hab
    simp only [u]; linarith
  u_mono_old := by
    intro c a ha b hb hab
    have := V_strictMono ha hb hab
    simp only [u]; linarith
  u_concave := u_concave
  sav_opt := fun w R hw hR s => sav_opt hw hR s
  normal_old := fun R _ a _ b _ hab => sav_mono_w hab
  normal_young := fun R _ a _ b _ hab => young_mono_w hab
  psi := fun w hw => psi hw
  diamond_pos := pow_pos zbar_pos 3
  diamond_eq := by rw [wage_cube zbar_pos, f'_cube zbar_pos, ← zbar_eq]; ring
  diamond_below := by
    intro k hk hlt
    obtain ⟨z, hz, rfl⟩ := exists_cube hk
    have h := cube_lt zbar_pos hlt
    rw [wage_cube hz, f'_cube hz]
    have := ratio (c := 2) hz h (cross1 hz h) zbar_eq.le
    linarith
  diamond_above := by
    intro k hlt
    have hk : 0 < k := lt_trans (pow_pos zbar_pos 3) hlt
    obtain ⟨z, hz, rfl⟩ := exists_cube hk
    have h := cube_lt hz hlt
    rw [wage_cube hz, f'_cube hz]
    by_contra hc
    push Not at hc
    have := ratio (c := 2) zbar_pos h (cross1 zbar_pos h) (by linarith)
    linarith [zbar_eq]

/-- The steady state with a binding requirement `4/5` (gold per head constant): exactly one, with interest rate above `n`.
This is the `r*(ξ)` of Proposition 4 (b). -/
theorem binding_steady_state :
    ∃ k, 0 < k ∧ 1 < f' k ∧ ∀ j, 0 < j →
      ((1 + 1) * j = (1 - 4/5) * sav (wage f f' j) (gross 1 (4/5) (f' j) 1 1) ↔ j = k) := by
  have hg : ∀ z : ℝ, 0 < z → gross 1 (4/5) (f' (z^3)) 1 1 = 1/5 * (1 + 27/z^2) + 8/5 := by
    intro z hz; unfold gross; rw [f'_cube hz]; ring
  have hcont : ContinuousOn (fun z : ℝ => sav (54*z) (1/5 * (1 + 27/z^2) + 8/5) - 10*z^3) (Icc 1 2) := by
    have h1 : ∀ z ∈ Icc (1:ℝ) 2, z^2 ≠ 0 := fun z hz => by
      have := hz.1; have : 0 < z := by linarith
      positivity
    have h2 : ∀ z ∈ Icc (1:ℝ) 2, 1/5 * (1 + 27/z^2) + 8/5 ≠ 0 := fun z _ => by positivity
    have h0 : ContinuousOn (fun z : ℝ => 27/z^2) (Icc 1 2) :=
      continuousOn_const.div (continuous_pow 2).continuousOn h1
    have h3 : ContinuousOn (fun z : ℝ => 1/5 * (1 + 27/z^2) + 8/5) (Icc 1 2) :=
      (continuousOn_const.mul (continuousOn_const.add h0)).add continuousOn_const
    have h4 : ContinuousOn (fun z : ℝ => 11869/(1/5 * (1 + 27/z^2) + 8/5)) (Icc 1 2) :=
      continuousOn_const.div h3 h2
    have hw : ContinuousOn (fun z : ℝ => 54*z) (Icc 1 2) := (continuous_const.mul continuous_id).continuousOn
    have hE : ContinuousOn (fun z : ℝ => E (54*z) (1/5 * (1 + 27/z^2) + 8/5)) (Icc 1 2) :=
      (hw.add h4).div_const _
    have hs : ContinuousOn (fun z : ℝ => sav (54*z) (1/5 * (1 + 27/z^2) + 8/5)) (Icc 1 2) :=
      ContinuousOn.inf (continuousOn_const.mul hw) (ContinuousOn.sup hE (continuousOn_const.mul hw))
    exact hs.sub (continuous_const.mul (continuous_pow 3)).continuousOn
  have h1 : 0 ≤ sav (54*1) (1/5 * (1 + 27/(1:ℝ)^2) + 8/5) - 10*1^3 := by
    unfold sav E
    have : (10:ℝ) ≤ min (5/8*(54*1)) (max ((54*1 + 11869/(1/5 * (1 + 27/(1:ℝ)^2) + 8/5))/116) (10/81*(54*1))) :=
      le_min (by norm_num) (le_max_of_le_left (by norm_num))
    linarith
  have h2 : sav (54*2) (1/5 * (1 + 27/(2:ℝ)^2) + 8/5) - 10*2^3 ≤ 0 := by
    have : sav (54*2) (1/5 * (1 + 27/(2:ℝ)^2) + 8/5) ≤ 5/8*(54*2) := min_le_left _ _
    linarith
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2) hcont ⟨h2, h1⟩
  have hz0 : 0 < z := by linarith
  simp only at hz
  refine ⟨z^3, by positivity, ?_, ?_⟩
  · rw [f'_cube hz0, lt_div_iff₀ (by positivity)]; nlinarith
  · intro j hj
    obtain ⟨y, hy, rfl⟩ := exists_cube hj
    rw [hg y hy, wage_cube hy]
    constructor
    · intro h
      rcases lt_trichotomy y z with hl | he | hl
      · have := ratio (c := 10) hy hl (cross (α := 1/5) (β := 8/5) hy hl (by norm_num) (by norm_num)) (by linarith)
        linarith
      · rw [he]
      · have := ratio (c := 10) hz0 hl (cross (α := 1/5) (β := 8/5) hz0 hl (by norm_num) (by norm_num)) (by linarith)
        linarith
    · intro h
      have : y = z := by
        rcases lt_trichotomy y z with hl | he | hl
        · exact absurd h (pow_lt_pow_left₀ hl hy.le (by norm_num)).ne
        · exact he
        · exact absurd h (pow_lt_pow_left₀ hl hz0.le (by norm_num)).ne'
      rw [this]; linarith

/-! ### The equilibrium -/

noncomputable def K (t : ℕ) : ℝ := if Even t then 27/8 else 1
noncomputable def G (t : ℕ) : ℝ := if Even t then 8 else 27

lemma f'_one : f' 1 = 27 := by
  have := f'_cube (z := 1) one_pos; norm_num at this; exact this
lemma f'_x : f' (27/8) = 12 := by
  have := f'_cube (z := 3/2) (by norm_num); norm_num at this; exact this
lemma wage_one : wage f f' 1 = 54 := by
  have := wage_cube (z := 1) one_pos; norm_num at this; exact this
lemma wage_x : wage f f' (27/8) = 81 := by
  have := wage_cube (z := 3/2) (by norm_num); norm_num at this; exact this
lemma sav_x : sav 81 11 = 10 := by unfold sav E; norm_num
lemma sav_one : sav 54 (83/27) = 135/4 := by unfold sav E; norm_num

theorem equilibrium : IsEquilibrium u f f' 1 (4/5) K G (fun _ => 0) where
  k_pos := by intro t; unfold K; split_ifs <;> norm_num
  g_pos := by intro t; unfold G; split_ifs <;> norm_num
  d_nonneg := fun _ => le_rfl
  saving := by
    intro t
    by_cases h : Even t
    · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_one, wage_x, gross]
      norm_num
      exact (sav_opt (by norm_num) (by norm_num) _).2 sav_x.symm
    · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_x, wage_one, gross]
      norm_num
      exact (sav_opt (by norm_num) (by norm_num) _).2 sav_one.symm
  arb := by intro t; simp
  gold := by
    intro t
    by_cases h : Even t
    · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_one]; norm_num
    · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_x]; norm_num
  reserve := by
    intro t
    by_cases h : Even t
    · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false]; norm_num
    · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false]; norm_num
  slack := by
    intro t; right
    by_cases h : Even t
    · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false]; norm_num
    · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false]; norm_num

lemma not_tendsto_alt {a : ℕ → ℝ} {x y : ℝ} (hxy : x ≠ y) (he : ∀ m, a (2*m) = x) (ho : ∀ m, a (2*m+1) = y)
    (l : ℝ) : ¬ Tendsto a atTop (𝓝 l) := by
  intro h
  have h1 := h.comp (tendsto_atTop_mono (fun m => by omega : ∀ m, m ≤ 2*m) tendsto_id)
  have h2 := h.comp (tendsto_atTop_mono (fun m => by omega : ∀ m, m ≤ 2*m+1) tendsto_id)
  have e1 : (a ∘ fun m => 2*m) = fun _ => x := funext he
  have e2 : (a ∘ fun m => 2*m+1) = fun _ => y := funext ho
  rw [e1] at h1; rw [e2] at h2
  exact hxy ((tendsto_const_nhds_iff.1 h1).trans (tendsto_const_nhds_iff.1 h2).symm)

/-- **The conjecture fails.** There is an economy that meets the assumptions of Section 2, whose Diamond interest rate is above `n`
(so that the critical requirement is 0 and case (b) of Proposition 4 applies), whose steady state with a binding requirement is unique
with a rate above `n`, and which has an equilibrium with reserve requirement `ξ < 1` where neither the interest rate nor
the bubble on gold converges. Gold crashes in every period and wages never fall below the `wmin` of (7). -/
theorem conjecture_fails :
    ∃ (u : ℝ → ℝ → ℝ) (f f' : ℝ → ℝ) (sav : ℝ → ℝ → ℝ) (n ξ wmin kbar : ℝ),
      Section2 u f f' n sav wmin kbar ∧ n < f' kbar ∧ 0 < ξ ∧ ξ < 1 ∧
      (∃ k, 0 < k ∧ n < f' k ∧ ∀ j, 0 < j →
        ((1 + n) * j = (1 - ξ) * sav (wage f f' j) (gross n ξ (f' j) 1 1) ↔ j = k)) ∧
      ∃ k g d : ℕ → ℝ, IsEquilibrium u f f' n ξ k g d ∧
        (∀ t, wmin ≤ wage f f' (k t)) ∧
        (∀ t, g (t+1) < (1 + f' (k (t+1))) / (1 + n) * g t) ∧
        (∀ l, ¬ Tendsto (fun t => f' (k t)) atTop (𝓝 l)) ∧
        (∀ l, ¬ Tendsto g atTop (𝓝 l)) := by
  have ev : ∀ m : ℕ, Even (2*m) := fun m => even_two_mul m
  have od : ∀ m : ℕ, ¬ Even (2*m+1) := fun m => by simp [Nat.even_add_one]
  refine ⟨u, f, f', sav, 1, 4/5, 54, zbar^3, section2, ?_, by norm_num, by norm_num, binding_steady_state,
    K, G, fun _ => 0, equilibrium, ?_, ?_, ?_, ?_⟩
  · rw [f'_cube zbar_pos, zbar_sq]; norm_num
  · intro t; unfold K; split_ifs
    · rw [wage_x]; norm_num
    · rw [wage_one]
  · intro t
    by_cases h : Even t
    · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_one]; norm_num
    · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
      simp only [K, G, h, h', ite_true, ite_false, f'_x]; norm_num
  · apply not_tendsto_alt (x := 12) (y := 27) (by norm_num)
    · intro m; simp only [K, ev m, ite_true, f'_x]
    · intro m; simp only [K, od m, ite_false, f'_one]
  · apply not_tendsto_alt (x := 8) (y := 27) (by norm_num)
    · intro m; simp only [G, ev m, ite_true]
    · intro m; simp only [G, od m, ite_false]

/-! ## Further checks: smoothness and curvature of `u`, markets, firms, the choice between gold and capital -/

/-- Curvature bounded away from zero: `c V'(c)` never rises, that is `-c V''/V' ≥ 1`. -/
theorem curvature_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : V1 b * b ≤ V1 a * a := by
  have hb : 0 < b := by linarith
  have e : ∀ x c : ℝ, 0 < x → c / x * x = c := fun x c hx => by field_simp
  have e2 : ∀ x : ℝ, 1 / (x - 11869/115) * x = x / (x - 11869/115) := fun x => by ring
  unfold V1
  split_ifs with h1 h2 h3 h4 h5 h6 <;> (try push Not at *) <;> (try linarith)
  · rw [e _ _ ha, e _ _ hb]
  · rw [e _ _ ha, e2, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · rw [e2, e2, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [e _ _ ha, e _ _ hb]; norm_num
  · rw [e _ _ hb, e2, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  · rw [e _ _ ha, e _ _ hb]

/-- Curvature bounded above: `c^192 V'(c)` never falls, that is `-c V''/V' ≤ 192`. -/
theorem curvature_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : V1 a * a^192 ≤ V1 b * b^192 := by
  have pw : ∀ c x : ℝ, 0 < x → c / x * x^192 = c * x^191 := fun c x hx => by field_simp
  have mid : ∀ x y : ℝ, 415/4 ≤ x → x ≤ y → y ≤ 110 → V1 x * x^192 ≤ V1 y * y^192 := by
    intro x y hx hxy hy
    have hx0 : 0 < x := by linarith
    rw [V1_mid hx (by linarith), V1_mid (by linarith) hy, one_div, one_div, inv_mul_eq_div, inv_mul_eq_div,
      div_le_div_iff₀ (by linarith) (by linarith)]
    have hq : -2 ≤ (y - x)/x := by
      have : 0 ≤ (y-x)/x := div_nonneg (by linarith) hx0.le
      linarith
    have hB := one_add_mul_le_pow hq 192
    have h1 : 1 + (y-x)/x = y/x := by field_simp; ring
    rw [h1, div_pow, le_div_iff₀ (by positivity)] at hB
    have h2 : y - 11869/115 ≤ (1 + ((192:ℕ):ℝ) * ((y-x)/x)) * (x - 11869/115) := by
      have h3 : (1 + ((192:ℕ):ℝ) * ((y-x)/x)) * (x - 11869/115)
          = (x - 11869/115) + (y - x) * (192 * (x - 11869/115) / x) := by push_cast; field_simp
      have h4 : 1 ≤ 192 * (x - 11869/115) / x := by rw [le_div_iff₀ hx0]; linarith
      rw [h3]; nlinarith
    have hp : (0:ℝ) ≤ x^192 := by positivity
    calc x^192 * (y - 11869/115) ≤ x^192 * ((1 + ((192:ℕ):ℝ) * ((y-x)/x)) * (x - 11869/115)) :=
          mul_le_mul_of_nonneg_left h2 hp
      _ = ((1 + ((192:ℕ):ℝ) * ((y-x)/x)) * x^192) * (x - 11869/115) := by ring
      _ ≤ y^192 * (x - 11869/115) := mul_le_mul_of_nonneg_right hB (by linarith)
  have low : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 415/4 → V1 x * x^192 ≤ V1 y * y^192 := by
    intro x y hx hxy hy
    unfold V1
    rw [ite_eq_left (hxy.trans hy), ite_eq_left hy, pw _ _ hx, pw _ _ (by linarith)]
    gcongr
  have high : ∀ x y : ℝ, 110 ≤ x → x ≤ y → V1 x * x^192 ≤ V1 y * y^192 := by
    intro x y hx hxy
    rw [V1_high hx, V1_high (hx.trans hxy), pw _ _ (by linarith), pw _ _ (by linarith)]
    gcongr
  have up : ∀ x y : ℝ, 415/4 ≤ x → x ≤ y → V1 x * x^192 ≤ V1 y * y^192 := by
    intro x y hx hxy
    rcases le_total y 110 with h | h
    · exact mid x y hx hxy h
    · rcases le_total x 110 with h' | h'
      · exact (mid x 110 hx h' le_rfl).trans (high 110 y le_rfl h)
      · exact high x y h' hxy
  rcases le_total b (415/4) with h | h
  · exact low a b ha hab h
  · rcases le_total a (415/4) with h' | h'
    · exact (low a _ ha h' le_rfl).trans (up _ b le_rfl h)
    · exact up a b h' hab

theorem V1_continuousOn : ContinuousOn V1 (Ioi 0) := by
  intro c hc
  have hc : 0 < c := hc
  -- squeeze between the two curvature bounds
  have hq : ∀ n : ℕ, ContinuousAt (fun x : ℝ => V1 c * c^n / x^n) c := fun n =>
    continuousAt_const.div (continuousAt_id.pow n) (pow_ne_zero n hc.ne')
  have hlo : ContinuousAt (fun x => min (V1 c * c / x) (V1 c * c^192 / x^192)) c :=
    ContinuousAt.inf (continuousAt_const.div continuousAt_id hc.ne')
      (hq 192)
  have hhi : ContinuousAt (fun x => max (V1 c * c / x) (V1 c * c^192 / x^192)) c :=
    ContinuousAt.sup (continuousAt_const.div continuousAt_id hc.ne')
      (hq 192)
  have e1 : V1 c * c / c = V1 c := by field_simp
  have e2 : V1 c * c^192 / c^192 = V1 c := by field_simp
  unfold ContinuousAt at hlo hhi
  simp only [e1, e2, min_self, max_self] at hlo hhi
  apply ContinuousAt.continuousWithinAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioi_mem_nhds hc] with x hx
    have hx : 0 < x := hx
    rcases le_total c x with h | h
    · refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (by positivity)]; exact curvature_upper hc h
    · refine (min_le_left _ _).trans ?_
      rw [div_le_iff₀ hx]; exact curvature_lower hx h
  · filter_upwards [Ioi_mem_nhds hc] with x hx
    have hx : 0 < x := hx
    rcases le_total c x with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [le_div_iff₀ hx]; exact curvature_lower hc h
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ (by positivity)]; exact curvature_upper hx h

/-- `V` is differentiable with derivative `V1`, which is continuous. -/
theorem V_hasDerivAt {c : ℝ} (hc : 0 < c) : HasDerivAt V (V1 c) c := by
  have hcont : Tendsto V1 (𝓝 c) (𝓝 (V1 c)) := (V1_continuousOn c hc).continuousAt (Ioi_mem_nhds hc)
  rw [hasDerivAt_iff_tendsto_slope]
  have hc' : Tendsto V1 (𝓝[≠] c) (𝓝 (V1 c)) := hcont.mono_left nhdsWithin_le_nhds
  have hk : Tendsto (fun _ : ℝ => V1 c) (𝓝[≠] c) (𝓝 (V1 c)) := tendsto_const_nhds
  have hl := hc'.min hk
  have hh := hc'.max hk
  rw [min_self] at hl; rw [max_self] at hh
  have hpos : ∀ᶠ x in 𝓝[≠] c, 0 < x := nhdsWithin_le_nhds (Ioi_mem_nhds hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    have t1 := V_tangent hc hx
    have t2 := V_tangent hx hc
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show x ≠ c from hne) with h | h
    · refine (min_le_right _ _).trans ?_
      rw [le_div_iff_of_neg (by linarith)]; linarith
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by linarith)]; linarith
  · filter_upwards [hpos, self_mem_nhdsWithin] with x hx hne
    have t1 := V_tangent hc hx
    have t2 := V_tangent hx hc
    rw [slope_def_field]
    rcases lt_or_gt_of_ne (show x ≠ c from hne) with h | h
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff_of_neg (by linarith)]; linarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ (by linarith)]; linarith

/-- Firms: at the interest rate `f'(k)` and the wage of the model, no capital per worker earns a positive profit. -/
theorem firms {k j : ℝ} (hk : 0 < k) (hj : 0 < j) : f j - f' k * j ≤ wage f f' k := by
  obtain ⟨z, hz, rfl⟩ := exists_cube hk
  obtain ⟨y, hy, rfl⟩ := exists_cube hj
  rw [f_cube hy, f'_cube hz, wage_cube hz]
  have h1 : 81 * y - 27 / z^2 * y^3 - 54 * z = -(27 * ((y - z)^2 * (y + 2*z)) / z^2) := by field_simp; ring
  have h2 : 0 ≤ 27 * ((y - z)^2 * (y + 2*z)) / z^2 := by positivity
  linarith

/-- Any equilibrium of Definition 4 in this economy: the consumer's choice is also the best portfolio, when `h` is put in capital
(return `1+r`) and `m` in gold (return of gold), subject to the requirement `m ≥ ξ (h+m)`. -/
theorem portfolio {k g d : ℕ → ℝ} {ξ : ℝ} (h : IsEquilibrium u f f' 1 ξ k g d) (t : ℕ)
    {x m : ℝ} (hx : 0 ≤ x) (h0 : 0 < x + m) (hw : x + m < wage f f' (k t)) (hr : ξ * (x + m) ≤ m) :
    let s := (1 + 1) * k (t+1) + g t + d t
    u (wage f f' (k t) - (x + m)) ((1 + f' (k (t+1))) * x + (1 + 1) * g (t+1) / g t * m)
      ≤ u (wage f f' (k t) - s) (gross 1 ξ (f' (k (t+1))) (g t) (g (t+1)) * s) := by
  intro s
  have hg := h.g_pos t
  have hg' := h.g_pos (t+1)
  have hf := f'_pos (h.k_pos (t+1))
  set Rk := 1 + f' (k (t+1)) with hRk
  set Rg := (1 + 1) * g (t+1) / g t with hRg
  have hRg0 : 0 < Rg := by positivity
  have hle : Rg ≤ Rk := by
    rw [hRg, div_le_iff₀ hg]
    have := h.gold t
    rw [← hRk] at this; linarith
  have hgr : gross 1 ξ (f' (k (t+1))) (g t) (g (t+1)) = (1 - ξ) * Rk + ξ * Rg := rfl
  have h1 := (h.saving t).2 (x + m) ⟨h0, hw⟩
  refine le_trans ?_ h1
  rw [hgr]
  have hpos : 0 < Rk * x + Rg * m := by
    have : Rg * (x + m) ≤ Rk * x + Rg * m := by nlinarith
    nlinarith [mul_pos hRg0 h0]
  have hc : Rk * x + Rg * m ≤ ((1 - ξ) * Rk + ξ * Rg) * (x + m) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hr)]
  have := V_strictMono.monotoneOn (show Rk * x + Rg * m ∈ Ioi (0:ℝ) from hpos) (lt_of_lt_of_le hpos hc) hc
  unfold u; linarith

/-- Goods market, per worker: consumption of the young, consumption of the old, and next period's capital use up output and
the old capital (which does not wear out in the paper: the gross return is `1 + r`). -/
theorem goods_market {k g d : ℕ → ℝ} {ξ : ℝ} (h : IsEquilibrium u f f' 1 ξ k g d)
    (hbind : ∀ t, g t = ξ * ((1 + 1) * k (t+1) + g t + d t)) (t : ℕ) :
    (wage f f' (k (t+1)) - ((1 + 1) * k (t+2) + g (t+1) + d (t+1)))
      + gross 1 ξ (f' (k (t+1))) (g t) (g (t+1)) * ((1 + 1) * k (t+1) + g t + d t) / (1 + 1)
      + (1 + 1) * k (t+2) = f (k (t+1)) + k (t+1) := by
  have hg := (h.g_pos t).ne'
  have hd := h.arb t
  have hb := hbind t
  set s := (1 + 1) * k (t+1) + g t + d t with hs
  have h1 : ξ * ((1 + 1) * g (t+1) / g t) * s = (1 + 1) * g (t+1) := by
    have : ξ * ((1 + 1) * g (t+1) / g t) * s = (1 + 1) * g (t+1) / g t * (ξ * s) := by ring
    rw [this, ← hb]; field_simp
  have h2 : gross 1 ξ (f' (k (t+1))) (g t) (g (t+1)) * s = (1 + f' (k (t+1))) * (s - ξ * s) + (1 + 1) * g (t+1) := by
    unfold gross; rw [add_mul, h1]; ring
  have h3 : s - ξ * s = (1 + 1) * k (t+1) + d t := by rw [← hb]; linarith
  rw [h2, h3, hd]; unfold wage; ring

/-- The requirement binds in every period of the example. -/
theorem binding (t : ℕ) : G t = 4/5 * ((1 + 1) * K (t+1) + G t + 0) := by
  by_cases h : Even t
  · have h' : ¬ Even (t+1) := by simpa [Nat.even_add_one] using h
    simp only [K, G, h, h', ite_true, ite_false]; norm_num
  · have h' : Even (t+1) := by simpa [Nat.even_add_one] using h
    simp only [K, G, h, h', ite_true, ite_false]; norm_num

theorem goods_market_example (t : ℕ) :
    (wage f f' (K (t+1)) - ((1 + 1) * K (t+2) + G (t+1) + 0))
      + gross 1 (4/5) (f' (K (t+1))) (G t) (G (t+1)) * ((1 + 1) * K (t+1) + G t + 0) / (1 + 1)
      + (1 + 1) * K (t+2) = f (K (t+1)) + K (t+1) :=
  goods_market equilibrium binding t

end Tirole

#print axioms Tirole.conjecture_fails
#print axioms Tirole.curvature_lower
#print axioms Tirole.curvature_upper
#print axioms Tirole.V_hasDerivAt
#print axioms Tirole.V1_continuousOn
#print axioms Tirole.firms
#print axioms Tirole.portfolio
#print axioms Tirole.goods_market_example
