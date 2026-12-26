import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The two-point lemma, with all end cases

`f` is compared with a strictly decreasing level function `g`: at an interior minimum `g ≤ f`, at an
interior maximum `f ≤ g`. If neither end lets `f` rise, then `f` is nonincreasing (`deriv_nonpos_of_level`).
The ends enter through two conditions, so that a finite limit and an infinite limit are treated alike.
Used with `f = Q = e^{-y/γ}/w, g = κ` and with `f = e^y w, g = S/ρ` for `γ < 1`, with the signs of both
changed for `γ > 1`, and with `f = N`. Writing `Q` and not `T = 1/Q` removes the case `κ ≤ 0`.
-/

open Filter Topology Set

namespace KV

/-- `f' ≤ 0` everywhere. `hL`: if `f` stays below `f y₀` to the left of `y₀`, then `g < f y₀` everywhere.
`hR`: if `f` stays above `f y₀` to the right of `y₀`, then `f y₀ < g` everywhere. -/
theorem deriv_nonpos_of_level {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : StrictAnti g)
    (hmin : ∀ y, IsLocalMin f y → g y ≤ f y) (hmax : ∀ y, IsLocalMax f y → f y ≤ g y)
    (hL : ∀ y₀, (∀ y < y₀, f y < f y₀) → ∀ y, g y < f y₀)
    (hR : ∀ y₀, (∀ y > y₀, f y₀ < f y) → ∀ y, f y₀ < g y) (y₀ : ℝ) : deriv f y₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd := (hf y₀).hasDerivAt
  -- values just left and just right of `y₀`
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (eventually_gt_nhds hpos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  have hleft : ∀ y, y₀ - ε < y → y < y₀ → f y < f y₀ := by
    intro y h1 h2
    have hm : 0 < slope f y₀ y := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, ne_of_lt h2⟩
    rw [slope_def_field] at hm
    rcases div_pos_iff.mp hm with h | h <;> linarith [h.1, h.2]
  have hright : ∀ y, y₀ < y → y < y₀ + ε → f y₀ < f y := by
    intro y h1 h2
    have hm : 0 < slope f y₀ y := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, ne_of_gt h1⟩
    rw [slope_def_field] at hm
    rcases div_pos_iff.mp hm with h | h <;> linarith [h.1, h.2]
  -- left: a minimum below `f y₀`, or `g < f y₀` everywhere
  have left : (∃ y₁ < y₀, f y₁ < f y₀ ∧ g y₁ ≤ f y₁) ∨ ∀ y, g y < f y₀ := by
    by_cases h : ∀ y < y₀, f y < f y₀
    · exact Or.inr (hL y₀ h)
    · push Not at h
      obtain ⟨a, ha, hfa⟩ := h
      obtain ⟨c, hc, hcmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha.le)
        hf.continuous.continuousOn
      have hlow : f c < f y₀ := by
        have h1 : max a (y₀ - ε / 2) < y₀ := max_lt ha (by linarith)
        have h2 : y₀ - ε < max a (y₀ - ε / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        exact lt_of_le_of_lt (hcmin ⟨le_max_left _ _, h1.le⟩) (hleft _ h2 h1)
      have hca : a < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
      have hcb : c < y₀ := lt_of_le_of_ne hc.2 (by rintro rfl; exact lt_irrefl _ hlow)
      exact Or.inl ⟨c, hcb, hlow, hmin c (hcmin.isLocalMin (Icc_mem_nhds hca hcb))⟩
  have right : (∃ y₂ > y₀, f y₀ < f y₂ ∧ f y₂ ≤ g y₂) ∨ ∀ y, f y₀ < g y := by
    by_cases h : ∀ y > y₀, f y₀ < f y
    · exact Or.inr (hR y₀ h)
    · push Not at h
      obtain ⟨a, ha, hfa⟩ := h
      obtain ⟨c, hc, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_of_lt ha))
        hf.continuous.continuousOn
      have hhigh : f y₀ < f c := by
        have h1 : y₀ < min a (y₀ + ε / 2) := lt_min ha (by linarith)
        have h2 : min a (y₀ + ε / 2) < y₀ + ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        exact lt_of_lt_of_le (hright _ h1 h2) (hcmax ⟨h1.le, min_le_left _ _⟩)
      have hca : c < a := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
      have hcb : y₀ < c := lt_of_le_of_ne hc.1 (by rintro rfl; exact lt_irrefl _ hhigh)
      exact Or.inl ⟨c, hcb, hhigh, hmax c (hcmax.isLocalMax (Icc_mem_nhds hcb hca))⟩
  rcases left with ⟨y₁, h1, h2, h3⟩ | hl <;> rcases right with ⟨y₂, k1, k2, k3⟩ | hr
  · have := hg (h1.trans k1); linarith
  · have := hr y₁; linarith
  · have := hl y₂; linarith
  · have := hl y₀; have := hr y₀; linarith

/-- No tangent point: if `f' ≤ 0` everywhere, then `f' = 0` and `f'' = 0` exclude `f''' > 0`. -/
theorem no_tangent {f : ℝ → ℝ} (hf : ∀ y, deriv f y ≤ 0) {y₀ : ℝ} (h1 : deriv f y₀ = 0)
    (h2 : deriv (deriv f) y₀ = 0) (hc : ContinuousAt (deriv f) y₀)
    (h3 : 0 < deriv (deriv (deriv f)) y₀) : False := by
  have hmin : IsLocalMin (deriv f) y₀ := isLocalMin_of_deriv_deriv_pos h3 h2 hc
  have heq : deriv f =ᶠ[𝓝 y₀] fun _ => (0 : ℝ) := by
    filter_upwards [hmin] with y hy
    exact le_antisymm (hf y) (h1 ▸ hy)
  have h4 : deriv (deriv (deriv f)) y₀ = 0 := by
    have e := heq.deriv.deriv.eq_of_nhds
    simpa using e
  linarith

/-- The left condition, from a limit `L` with `g < L`. -/
theorem left_of_tendsto {f g : ℝ → ℝ} {L : ℝ} (h : Tendsto f atBot (𝓝 L)) (hg : ∀ y, g y < L)
    (y₀ : ℝ) (hy : ∀ y < y₀, f y < f y₀) (y : ℝ) : g y < f y₀ :=
  lt_of_lt_of_le (hg y) (le_of_tendsto h ((eventually_lt_atBot y₀).mono fun z hz => (hy z hz).le))

/-- The left condition, from `f → +∞`. -/
theorem left_of_atTop {f g : ℝ → ℝ} (h : Tendsto f atBot atTop)
    (y₀ : ℝ) (hy : ∀ y < y₀, f y < f y₀) (y : ℝ) : g y < f y₀ := by
  obtain ⟨z, h1, h2⟩ := ((h.eventually_gt_atTop (f y₀)).and (eventually_lt_atBot y₀)).exists
  exact absurd (hy z h2) (not_lt.mpr h1.le)

/-- The right condition, from a limit `L` with `L < g`. -/
theorem right_of_tendsto {f g : ℝ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) (hg : ∀ y, L < g y)
    (y₀ : ℝ) (hy : ∀ y > y₀, f y₀ < f y) (y : ℝ) : f y₀ < g y :=
  lt_of_le_of_lt (ge_of_tendsto h ((eventually_gt_atTop y₀).mono fun z hz => (hy z hz).le)) (hg y)

/-- The right condition, from a limit `L` that `f` stays above. -/
theorem right_of_lt {f g : ℝ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) (hL : ∀ y, L < f y)
    (y₀ : ℝ) (hy : ∀ y > y₀, f y₀ < f y) (y : ℝ) : f y₀ < g y :=
  absurd (ge_of_tendsto h ((eventually_gt_atTop y₀).mono fun z hz => (hy z hz).le))
    (not_le.mpr (hL y₀))

end KV

#print axioms KV.deriv_nonpos_of_level
#print axioms KV.no_tangent
