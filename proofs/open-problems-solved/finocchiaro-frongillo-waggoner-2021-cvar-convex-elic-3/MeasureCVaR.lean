import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Measure-theoretic disproof of `elic_cvx(CVaR_α) ≥ 3` on lower-bounded intervals

Addresses `READER_NOTES.md` §1 (Reader of statements 5, 26 December 2026):
Instead of an abstract `ExpOp` on all functions `ℝ → ℝ`, we use a genuine
`MeasureTheory.Measure ℝ` with `[IsProbabilityMeasure μ]`, `Integrable id μ`,
`μ {y : ℝ | y < a} = 0`, and real Bochner integrals `∫ y, · ∂μ`.

Main results (for `0 < α < 1` and `a : ℝ`):
1. `pinballAlpha_integrable` & `cvarLossQuad_integrable`: both functions are Bochner integrable
   whenever `Integrable id μ`.
2. `exists_pinballAlpha_minimizer`: the infimum `cvarAlpha α μ = sInf (Set.range (fun r => ∫ y, pinballAlpha α r y ∂μ))`
   is **attained** (proved from Lipschitz continuity and coercivity on a compact interval `[-M, M]`).
3. `cvarLossQuad_elicitation_measure` (headline theorem): for the single finite real-valued loss
   `cvarLossQuad α a u₁ u₂ y = max u₁ ((1 - 1/α) * u₁ - u₂ * (y - a) + u₂^2 / 2)`
   and single link `linkQuad a u₁ u₂ = -u₂ - a`:
   - `cvarLossQuad α a · · y` is jointly convex on ALL of `ℝ × ℝ` for every `y : ℝ`;
   - `cvarLossQuad α a u₁ u₂ ·` is Bochner integrable w.r.t. `μ` for every `(u₁, u₂) ∈ ℝ × ℝ`;
   - the set of global minimizers of `(u₁, u₂) ↦ ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ` on `ℝ × ℝ` is nonempty;
   - every global minimizer `(u₁, u₂) ∈ ℝ × ℝ` satisfies `linkQuad a u₁ u₂ = cvarAlpha α μ`.
4. `uniform01_instance` (anti-vacuity): concrete continuous Lebesgue density `Uniform(0, 1)`
   given by `volume.restrict (Set.Icc (0 : ℝ) 1)` with `α = 1/2`, `a = 0`, verifying ALL hypotheses
   of `cvarLossQuad_elicitation_measure` (with `cvarAlpha (1/2) μ ≤ -1/4 < 0`).
-/

open MeasureTheory Set

noncomputable section

namespace MeasureCVaR

/-- Transformed pinball loss `L_α(r, y) = (1/α) * max (r - y) 0 - r` (Eq. (4), arXiv:2102.08218v1, p. 12). -/
def pinballAlpha (α r y : ℝ) : ℝ :=
  (1 / α) * max (r - y) 0 - r

/-- `CVaR_α(μ) = inf_{r ∈ ℝ} ∫ pinballAlpha α r y dμ`. -/
def cvarAlpha (α : ℝ) (μ : Measure ℝ) : ℝ :=
  sInf (Set.range (fun r : ℝ => ∫ y, pinballAlpha α r y ∂μ))

/-- Finite real-valued 2D surrogate loss on ALL of `ℝ² × ℝ`:
`L_a(u₁, u₂, y) = max(u₁, (1 - 1/α) * u₁ - u₂ * (y - a) + u₂^2 / 2)`. -/
def cvarLossQuad (α a u₁ u₂ y : ℝ) : ℝ :=
  max u₁ ((1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2)

/-- Link function `ψ_a(u₁, u₂) = -u₂ - a`. -/
def linkQuad (a _u₁ u₂ : ℝ) : ℝ :=
  -u₂ - a

/-- Joint convexity of `cvarLossQuad α a · · y` on ALL of `ℝ × ℝ` for every `y : ℝ`. -/
theorem cvarLossQuad_convex (α a y u₁ v₁ u₂ v₂ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cvarLossQuad α a (t * u₁ + (1 - t) * v₁) (t * u₂ + (1 - t) * v₂) y ≤
      t * cvarLossQuad α a u₁ u₂ y + (1 - t) * cvarLossQuad α a v₁ v₂ y := by
  unfold cvarLossQuad
  apply max_le
  · have h1 : u₁ ≤ max u₁ ((1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2) := le_max_left _ _
    have h2 : v₁ ≤ max v₁ ((1 - 1 / α) * v₁ - v₂ * (y - a) + v₂ ^ 2 / 2) := le_max_left _ _
    nlinarith
  · have h1 : (1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2 ≤
        max u₁ ((1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2) := le_max_right _ _
    have h2 : (1 - 1 / α) * v₁ - v₂ * (y - a) + v₂ ^ 2 / 2 ≤
        max v₁ ((1 - 1 / α) * v₁ - v₂ * (y - a) + v₂ ^ 2 / 2) := le_max_right _ _
    have hsq : (t * u₂ + (1 - t) * v₂) ^ 2 ≤ t * u₂ ^ 2 + (1 - t) * v₂ ^ 2 := by
      have hid : t * u₂ ^ 2 + (1 - t) * v₂ ^ 2 - (t * u₂ + (1 - t) * v₂) ^ 2 =
          t * (1 - t) * (u₂ - v₂) ^ 2 := by ring
      have hpos : 0 ≤ t * (1 - t) * (u₂ - v₂) ^ 2 := by positivity
      linarith
    nlinarith

/-- Pointwise identity for `u₂ > 0`:
`cvarLossQuad α a u₁ u₂ y = α * (u₂^2 / 2) + α * u₂ * (pinballAlpha α (t + a) y + a)`
where `t = (u₂^2 / 2 - u₁ / α) / u₂`. -/
lemma cvarLossQuad_eq_pinball_pos (α a u₁ u₂ y : ℝ) (hα : α ≠ 0) (hu₂ : 0 < u₂) :
    let t := (u₂ ^ 2 / 2 - u₁ / α) / u₂
    cvarLossQuad α a u₁ u₂ y = α * (u₂ ^ 2 / 2) + α * u₂ * (pinballAlpha α (t + a) y + a) := by
  intro t
  unfold cvarLossQuad pinballAlpha
  have hu₁ : u₁ = α * (u₂ ^ 2 / 2) - α * u₂ * t := by
    dsimp [t]
    field_simp [hα, ne_of_gt hu₂]
    ring
  have hbranch : (1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2 = u₁ + u₂ * (t + a - y) := by
    dsimp [t]
    field_simp [hα, ne_of_gt hu₂]
    ring
  rw [hbranch]
  have hmax : max u₁ (u₁ + u₂ * (t + a - y)) = u₁ + u₂ * max (t + a - y) 0 := by
    by_cases hty : 0 ≤ t + a - y
    · rw [max_eq_left hty, max_eq_right (by nlinarith)]
    · push Not at hty
      rw [max_eq_right (le_of_lt hty), max_eq_left (by nlinarith)]
      ring
  rw [hmax, hu₁]
  field_simp [hα]
  ring

/-- Pointwise identity for `u₂ = -v < 0`:
`cvarLossQuad α a u₁ (-v) y = α * (v^2 / 2) + v * (α * (t - a) + max (y - t) 0)`
where `t = (u₁ / α - v^2 / 2) / v + a`. -/
lemma cvarLossQuad_eq_upper_neg (α a u₁ v y : ℝ) (hα : α ≠ 0) (hv : 0 < v) :
    let t := (u₁ / α - v ^ 2 / 2) / v + a
    cvarLossQuad α a u₁ (-v) y = α * (v ^ 2 / 2) + v * (α * (t - a) + max (y - t) 0) := by
  intro t
  unfold cvarLossQuad
  have hu₁ : u₁ = α * (v ^ 2 / 2) + α * v * (t - a) := by
    dsimp [t]
    field_simp [hα, ne_of_gt hv]
    ring
  have hbranch : (1 - 1 / α) * u₁ - (-v) * (y - a) + (-v) ^ 2 / 2 = u₁ + v * (y - t) := by
    dsimp [t]
    field_simp [hα, ne_of_gt hv]
    ring
  rw [hbranch]
  have hmax : max u₁ (u₁ + v * (y - t)) = u₁ + v * max (y - t) 0 := by
    by_cases hyt : 0 ≤ y - t
    · rw [max_eq_left hyt, max_eq_right (by nlinarith)]
    · push Not at hyt
      rw [max_eq_right (le_of_lt hyt), max_eq_left (by nlinarith)]
      ring
  rw [hmax, hu₁]
  ring

/-- Pointwise nonnegativity of `α * (t - a) + max (y - t) 0` for `y ≥ a` and `0 < α < 1`. -/
lemma upper_pinball_nonneg (α a t y : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hy : a ≤ y) :
    0 ≤ α * (t - a) + max (y - t) 0 := by
  by_cases ht : a ≤ t
  · have h1 : 0 ≤ α * (t - a) := by nlinarith
    have h2 : 0 ≤ max (y - t) 0 := le_max_right _ _
    linarith
  · push Not at ht
    have h1 : y - t ≤ max (y - t) 0 := le_max_left _ _
    nlinarith

/-- Pointwise nonnegativity of `cvarLossQuad α a u₁ 0 y` for `0 < α < 1`. -/
lemma cvarLossQuad_zero_nonneg (α a u₁ y : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ cvarLossQuad α a u₁ 0 y := by
  unfold cvarLossQuad
  by_cases hu₁ : 0 ≤ u₁
  · exact le_trans hu₁ (le_max_left _ _)
  · push Not at hu₁
    have hcoef : 1 - 1 / α < 0 := by
      rw [sub_neg, one_lt_div hα0]
      exact hα1
    have h2 : 0 ≤ (1 - 1 / α) * u₁ := by nlinarith
    have heq0 : (1 - 1 / α) * u₁ - 0 * (y - a) + 0 ^ 2 / 2 = (1 - 1 / α) * u₁ := by ring
    rw [heq0]
    exact le_trans h2 (le_max_right _ _)

/-- Integrability of `pinballAlpha α r` for any probability measure with `Integrable id μ`. -/
lemma pinballAlpha_integrable (α r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) :
    Integrable (pinballAlpha α r) μ := by
  unfold pinballAlpha
  have hsub : Integrable (fun y : ℝ => r - y) μ := (integrable_const r).sub hInt
  have hmax : Integrable (fun y : ℝ => max (r - y) 0) μ := hsub.sup (integrable_const 0)
  exact (hmax.const_mul (1 / α)).sub (integrable_const r)

/-- Integrability of `cvarLossQuad α a u₁ u₂` for any probability measure with `Integrable id μ`. -/
lemma cvarLossQuad_integrable (α a u₁ u₂ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt : Integrable id μ) :
    Integrable (cvarLossQuad α a u₁ u₂) μ := by
  unfold cvarLossQuad
  have h2 : Integrable (fun y : ℝ => (1 - 1 / α) * u₁ - u₂ * (y - a) + u₂ ^ 2 / 2) μ := by
    have hy : Integrable (fun y : ℝ => y - a) μ := hInt.sub (integrable_const a)
    exact ((integrable_const ((1 - 1 / α) * u₁)).sub (hy.const_mul u₂)).add (integrable_const (u₂ ^ 2 / 2))
  exact (integrable_const u₁).sup h2

/-- Lipschitz bound on `pinballAlpha α · y`. -/
lemma pinballAlpha_lipschitz (α r₁ r₂ y : ℝ) (hα0 : 0 < α) :
    |pinballAlpha α r₁ y - pinballAlpha α r₂ y| ≤ (1 / α + 1) * |r₁ - r₂| := by
  unfold pinballAlpha
  have hmax : |max (r₁ - y) 0 - max (r₂ - y) 0| ≤ |r₁ - r₂| := by
    have h1 : max (r₁ - y) 0 - max (r₂ - y) 0 ≤ |r₁ - r₂| := by
      have : r₁ - y ≤ r₂ - y + |r₁ - r₂| := by linarith [le_abs_self (r₁ - r₂)]
      have hle : max (r₁ - y) 0 ≤ max (r₂ - y) 0 + |r₁ - r₂| := by
        apply max_le
        · linarith [le_max_left (r₂ - y) 0]
        · linarith [le_max_right (r₂ - y) 0, abs_nonneg (r₁ - r₂)]
      linarith
    have h2 : max (r₂ - y) 0 - max (r₁ - y) 0 ≤ |r₁ - r₂| := by
      have : r₂ - y ≤ r₁ - y + |r₁ - r₂| := by linarith [neg_le_abs (r₁ - r₂)]
      have hle : max (r₂ - y) 0 ≤ max (r₁ - y) 0 + |r₁ - r₂| := by
        apply max_le
        · linarith [le_max_left (r₁ - y) 0]
        · linarith [le_max_right (r₁ - y) 0, abs_nonneg (r₁ - r₂)]
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hrew : ((1 / α) * max (r₁ - y) 0 - r₁) - ((1 / α) * max (r₂ - y) 0 - r₂) =
      (1 / α) * (max (r₁ - y) 0 - max (r₂ - y) 0) - (r₁ - r₂) := by ring
  rw [hrew]
  calc |(1 / α) * (max (r₁ - y) 0 - max (r₂ - y) 0) - (r₁ - r₂)|
      ≤ |(1 / α) * (max (r₁ - y) 0 - max (r₂ - y) 0)| + |r₁ - r₂| := abs_sub _ _
    _ = (1 / α) * |max (r₁ - y) 0 - max (r₂ - y) 0| + |r₁ - r₂| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hα0)]
    _ ≤ (1 / α) * |r₁ - r₂| + |r₁ - r₂| := by
        have := mul_le_mul_of_nonneg_left hmax (le_of_lt (one_div_pos.mpr hα0))
        linarith
    _ = (1 / α + 1) * |r₁ - r₂| := by ring

/-- Continuity of `r ↦ ∫ y, pinballAlpha α r y ∂μ`. -/
lemma continuous_integral_pinballAlpha (α : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hα0 : 0 < α) (hInt : Integrable id μ) :
    Continuous (fun r : ℝ => ∫ y, pinballAlpha α r y ∂μ) := by
  have hlip : LipschitzWith (Real.toNNReal (1 / α + 1)) (fun r : ℝ => ∫ y, pinballAlpha α r y ∂μ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro r₁ r₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal (1 / α + 1) (by positivity)]
    have hI1 := pinballAlpha_integrable α r₁ μ hInt
    have hI2 := pinballAlpha_integrable α r₂ μ hInt
    rw [← integral_sub hI1 hI2]
    calc |∫ y, (pinballAlpha α r₁ y - pinballAlpha α r₂ y) ∂μ|
        ≤ ∫ y, |pinballAlpha α r₁ y - pinballAlpha α r₂ y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, (1 / α + 1) * |r₁ - r₂| ∂μ := by
          apply integral_mono (hI1.sub hI2).abs (integrable_const _)
          intro y
          exact pinballAlpha_lipschitz α r₁ r₂ y hα0
      _ = (1 / α + 1) * |r₁ - r₂| := by simp
  exact hlip.continuous

/-- The infimum `cvarAlpha α μ` is attained by some `qStar ∈ ℝ` and equals `∫ pinballAlpha α qStar ∂μ`. -/
theorem exists_pinballAlpha_minimizer (α : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hα0 : 0 < α) (hα1 : α < 1) (hInt : Integrable id μ) :
    ∃ qStar : ℝ,
      (∀ r : ℝ, ∫ y, pinballAlpha α qStar y ∂μ ≤ ∫ y, pinballAlpha α r y ∂μ) ∧
      ∫ y, pinballAlpha α qStar y ∂μ = cvarAlpha α μ := by
  set g : ℝ → ℝ := fun r => ∫ y, pinballAlpha α r y ∂μ with hg_def
  set m : ℝ := ∫ y, y ∂μ with hm_def
  have hcont : Continuous g := continuous_integral_pinballAlpha α μ hα0 hInt
  -- Lower bounds: g(r) ≥ -r and g(r) ≥ (1/α - 1)*r - (1/α)*m
  have hlb_neg : ∀ r : ℝ, -r ≤ g r := by
    intro r
    have h1 : ∫ _y, (-r) ∂μ ≤ g r := by
      apply integral_mono (integrable_const (-r)) (pinballAlpha_integrable α r μ hInt)
      intro y
      unfold pinballAlpha
      have : 0 ≤ (1 / α) * max (r - y) 0 := mul_nonneg (le_of_lt (one_div_pos.mpr hα0)) (le_max_right _ _)
      linarith
    simpa using h1
  have hlb_pos : ∀ r : ℝ, (1 / α - 1) * r - (1 / α) * m ≤ g r := by
    intro r
    have hI : Integrable (fun y : ℝ => (1 / α) * (r - y) - r) μ :=
      (((integrable_const r).sub hInt).const_mul (1 / α)).sub (integrable_const r)
    have h1 : ∫ y, ((1 / α) * (r - y) - r) ∂μ ≤ g r := by
      apply integral_mono hI (pinballAlpha_integrable α r μ hInt)
      intro y
      unfold pinballAlpha
      have hmax : r - y ≤ max (r - y) 0 := le_max_left _ _
      have := mul_le_mul_of_nonneg_left hmax (le_of_lt (one_div_pos.mpr hα0))
      linarith
    have heq : ∫ y, ((1 / α) * (r - y) - r) ∂μ = (1 / α - 1) * r - (1 / α) * m := by
      have hfun : (fun y : ℝ => (1 / α) * (r - y) - r) = fun y => (1 / α - 1) * r - (1 / α) * y := by
        funext y; ring
      have hId : Integrable (fun y : ℝ => y) μ := hInt
      rw [hfun, integral_sub (integrable_const ((1 / α - 1) * r)) (hId.const_mul (1 / α))]
      rw [integral_const, integral_const_mul]
      simp [hm_def]
    linarith
  have hcoef : 0 < 1 / α - 1 := by
    rw [sub_pos, one_lt_div hα0]
    exact hα1
  set M : ℝ := max 0 (max (g 0) ((g 0 + (1 / α) * m) / (1 / α - 1))) with hM_def
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMg0 : g 0 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMpos : (g 0 + (1 / α) * m) / (1 / α - 1) ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hne : (Set.Icc (-M) M).Nonempty := ⟨0, ⟨by linarith, hM0⟩⟩
  obtain ⟨qStar, hqmem, hqmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hq0 : g qStar ≤ g 0 := hqmin ⟨by linarith, hM0⟩
  have hglobal : ∀ r : ℝ, g qStar ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Icc (-M) M
    · exact hqmin hr
    · rcases not_and_or.mp hr with hlt | hgt
      · push Not at hlt
        have h1 := hlb_neg r
        linarith
      · push Not at hgt
        have h1 := hlb_pos r
        have h2 : g 0 + (1 / α) * m ≤ (1 / α - 1) * M := by
          linarith [(div_le_iff₀ hcoef).mp hMpos]
        have h3 : (1 / α - 1) * M < (1 / α - 1) * r := mul_lt_mul_of_pos_left hgt hcoef
        linarith
  have hcvar_eq : g qStar = cvarAlpha α μ := by
    unfold cvarAlpha
    apply le_antisymm
    · apply le_csInf (Set.range_nonempty g)
      rintro _ ⟨r, rfl⟩
      exact hglobal r
    · apply csInf_le ⟨g qStar, by rintro _ ⟨r, rfl⟩; exact hglobal r⟩
      exact ⟨qStar, rfl⟩
  exact ⟨qStar, hglobal, hcvar_eq⟩

/-- **Headline Theorem**: For every `α ∈ (0, 1)`, every `a : ℝ`, and every probability measure
`μ : Measure ℝ` with `Integrable id μ`, `μ {y | y < a} = 0`, and `cvarAlpha α μ < -a`:
1. `cvarLossQuad α a · · y` is finite real-valued and jointly convex on ALL of `ℝ × ℝ` for every `y : ℝ`;
2. `cvarLossQuad α a u₁ u₂ ·` is Bochner integrable w.r.t. `μ` for every `(u₁, u₂) ∈ ℝ × ℝ`;
3. there exists a global minimizer `(u₁*, u₂*) ∈ ℝ × ℝ` of `(u₁, u₂) ↦ ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ`;
4. every global minimizer `(u₁, u₂) ∈ ℝ × ℝ` satisfies `linkQuad a u₁ u₂ = cvarAlpha α μ`. -/
theorem cvarLossQuad_elicitation_measure (α a : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hα0 : 0 < α) (hα1 : α < 1)
    (hInt : Integrable id μ)
    (hsupp : μ {y : ℝ | y < a} = 0)
    (hc_lt : cvarAlpha α μ < -a) :
    (∀ y u₁ v₁ u₂ v₂ t : ℝ, 0 ≤ t → t ≤ 1 →
      cvarLossQuad α a (t * u₁ + (1 - t) * v₁) (t * u₂ + (1 - t) * v₂) y ≤
        t * cvarLossQuad α a u₁ u₂ y + (1 - t) * cvarLossQuad α a v₁ v₂ y) ∧
    (∀ u₁ u₂ : ℝ, Integrable (cvarLossQuad α a u₁ u₂) μ) ∧
    (∃ u₁Star u₂Star : ℝ, ∀ u₁ u₂ : ℝ,
      ∫ y, cvarLossQuad α a u₁Star u₂Star y ∂μ ≤ ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ) ∧
    (∀ u₁ u₂ : ℝ,
      (∀ v₁ v₂ : ℝ, ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ ≤ ∫ y, cvarLossQuad α a v₁ v₂ y ∂μ) →
      linkQuad a u₁ u₂ = cvarAlpha α μ) := by
  have hαne : α ≠ 0 := ne_of_gt hα0
  have hae_ge : ∀ᵐ y ∂μ, a ≤ y := by
    rw [ae_iff]
    simpa [not_le] using hsupp
  obtain ⟨qStar, hqmin, hc_att⟩ := exists_pinballAlpha_minimizer α μ hα0 hα1 hInt
  set c := cvarAlpha α μ with hc_def
  have hc_min : ∀ r : ℝ, c ≤ ∫ y, pinballAlpha α r y ∂μ := fun r => by rw [← hc_att]; exact hqmin r
  set u₂Star := -c - a with hu₂_def
  set u₁Star := α * (u₂Star ^ 2 / 2 - u₂Star * (qStar - a)) with hu₁_def
  have hu₂pos : 0 < u₂Star := by linarith
  -- Exact expectation for u₂ > 0
  have hint_pos : ∀ u₁ u₂ : ℝ, 0 < u₂ →
      let t := (u₂ ^ 2 / 2 - u₁ / α) / u₂
      ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ =
        α * (u₂ ^ 2 / 2) + α * u₂ * ((∫ y, pinballAlpha α (t + a) y ∂μ) + a) := by
    intro u₁ u₂ hu₂ t
    have heq : cvarLossQuad α a u₁ u₂ =
        fun y => α * (u₂ ^ 2 / 2) + α * u₂ * (pinballAlpha α (t + a) y + a) := by
      funext y
      exact cvarLossQuad_eq_pinball_pos α a u₁ u₂ y hαne hu₂
    rw [heq]
    dsimp only
    have hI := pinballAlpha_integrable α (t + a) μ hInt
    have hIa : Integrable (fun y : ℝ => pinballAlpha α (t + a) y + a) μ := hI.add (integrable_const a)
    have hI2 : Integrable (fun y : ℝ => α * u₂ * (pinballAlpha α (t + a) y + a)) μ := hIa.const_mul (α * u₂)
    rw [integral_add (integrable_const (α * (u₂ ^ 2 / 2))) hI2]
    rw [integral_const, integral_const_mul, integral_add hI (integrable_const a)]
    simp
  -- Optimal risk value -(α / 2) * u₂Star^2 < 0
  have hopt : ∫ y, cvarLossQuad α a u₁Star u₂Star y ∂μ = -(α / 2) * u₂Star ^ 2 := by
    have h1 := hint_pos u₁Star u₂Star hu₂pos
    dsimp at h1
    have ht_eq : (u₂Star ^ 2 / 2 - u₁Star / α) / u₂Star = qStar - a := by
      dsimp [u₁Star]
      field_simp [hαne, ne_of_gt hu₂pos]
      ring
    rw [h1, ht_eq]
    have : qStar - a + a = qStar := by ring
    rw [this, hc_att]
    dsimp [u₂Star]
    ring
  have hopt_neg : -(α / 2) * u₂Star ^ 2 < 0 := by nlinarith [sq_pos_of_pos hu₂pos]
  -- Nonnegativity of upper-pinball expectation for u₂ = -v < 0
  have hint_neg_lower : ∀ u₁ v : ℝ, 0 < v →
      α * (v ^ 2 / 2) ≤ ∫ y, cvarLossQuad α a u₁ (-v) y ∂μ := by
    intro u₁ v hv
    set t := (u₁ / α - v ^ 2 / 2) / v + a
    have heq : cvarLossQuad α a u₁ (-v) =
        fun y => α * (v ^ 2 / 2) + v * (α * (t - a) + max (y - t) 0) := by
      funext y
      exact cvarLossQuad_eq_upper_neg α a u₁ v y hαne hv
    rw [heq]
    have hle_ae : ∀ᵐ y ∂μ, α * (v ^ 2 / 2) ≤ α * (v ^ 2 / 2) + v * (α * (t - a) + max (y - t) 0) := by
      filter_upwards [hae_ge] with y hy
      have hu := upper_pinball_nonneg α a t y hα0 hα1 hy
      nlinarith
    have hI : Integrable (fun y => α * (v ^ 2 / 2) + v * (α * (t - a) + max (y - t) 0)) μ := by
      rw [← heq]
      exact cvarLossQuad_integrable α a u₁ (-v) μ hInt
    have := integral_mono_ae (integrable_const (α * (v ^ 2 / 2))) hI hle_ae
    simpa using this
  -- Global lower bound on all of ℝ²
  have hlower : ∀ u₁ u₂ : ℝ, -(α / 2) * u₂Star ^ 2 ≤ ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ := by
    intro u₁ u₂
    rcases lt_trichotomy u₂ 0 with hneg | hzero | hpos
    · set v := -u₂
      have hv : 0 < v := by linarith
      have hu₂eq : u₂ = -v := by linarith
      rw [hu₂eq]
      have hl := hint_neg_lower u₁ v hv
      nlinarith [sq_pos_of_pos hv]
    · subst hzero
      have hge0 : 0 ≤ ∫ y, cvarLossQuad α a u₁ 0 y ∂μ := by
        have := integral_mono (integrable_const (0 : ℝ)) (cvarLossQuad_integrable α a u₁ 0 μ hInt)
          (cvarLossQuad_zero_nonneg α a u₁ · hα0 hα1)
        simpa using this
      linarith
    · have h1 := hint_pos u₁ u₂ hpos
      dsimp at h1
      rw [h1]
      set t := (u₂ ^ 2 / 2 - u₁ / α) / u₂
      have hm := hc_min (t + a)
      have hmu : α * u₂ * (c + a) ≤ α * u₂ * ((∫ y, pinballAlpha α (t + a) y ∂μ) + a) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp [u₂Star]
      nlinarith [sq_nonneg (u₂ - (-c - a))]
  refine ⟨cvarLossQuad_convex α a, fun u₁ u₂ => cvarLossQuad_integrable α a u₁ u₂ μ hInt,
    ⟨u₁Star, u₂Star, fun u₁ u₂ => by rw [hopt]; exact hlower u₁ u₂⟩, ?_⟩
  -- Uniqueness of u₂ for every global minimizer
  intro u₁ u₂ hmin
  have hle : ∫ y, cvarLossQuad α a u₁ u₂ y ∂μ ≤ -(α / 2) * u₂Star ^ 2 := by
    rw [← hopt]
    exact hmin u₁Star u₂Star
  rcases lt_trichotomy u₂ 0 with hneg | hzero | hpos
  · exfalso
    set v := -u₂
    have hv : 0 < v := by linarith
    have hu₂eq : u₂ = -v := by linarith
    rw [hu₂eq] at hle
    have hl := hint_neg_lower u₁ v hv
    nlinarith [sq_pos_of_pos hv]
  · exfalso
    subst hzero
    have hge0 : 0 ≤ ∫ y, cvarLossQuad α a u₁ 0 y ∂μ := by
      have := integral_mono (integrable_const (0 : ℝ)) (cvarLossQuad_integrable α a u₁ 0 μ hInt)
        (cvarLossQuad_zero_nonneg α a u₁ · hα0 hα1)
      simpa using this
    linarith
  · have h1 := hint_pos u₁ u₂ hpos
    dsimp at h1
    rw [h1] at hle
    set t := (u₂ ^ 2 / 2 - u₁ / α) / u₂
    have hm := hc_min (t + a)
    have hmu : α * u₂ * (c + a) ≤ α * u₂ * ((∫ y, pinballAlpha α (t + a) y ∂μ) + a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : (u₂ - u₂Star) ^ 2 ≤ 0 := by
      dsimp [u₂Star] at hle ⊢
      nlinarith
    have hsub : u₂ - u₂Star = 0 := by nlinarith
    unfold linkQuad
    dsimp [u₂Star] at hsub
    linarith

/-- **Anti-vacuity instance (continuous Lebesgue density `Uniform(0, 1)`)**:
`μ = volume.restrict (Set.Icc (0 : ℝ) 1)`, `α = 1/2`, `a = 0` satisfies ALL hypotheses of
`cvarLossQuad_elicitation_measure`. -/
theorem uniform01_instance :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    (∀ y u₁ v₁ u₂ v₂ t : ℝ, 0 ≤ t → t ≤ 1 →
      cvarLossQuad (1 / 2) 0 (t * u₁ + (1 - t) * v₁) (t * u₂ + (1 - t) * v₂) y ≤
        t * cvarLossQuad (1 / 2) 0 u₁ u₂ y + (1 - t) * cvarLossQuad (1 / 2) 0 v₁ v₂ y) ∧
    (∀ u₁ u₂ : ℝ, Integrable (cvarLossQuad (1 / 2) 0 u₁ u₂) μ) ∧
    (∃ u₁Star u₂Star : ℝ, ∀ u₁ u₂ : ℝ,
      ∫ y, cvarLossQuad (1 / 2) 0 u₁Star u₂Star y ∂μ ≤ ∫ y, cvarLossQuad (1 / 2) 0 u₁ u₂ y ∂μ) ∧
    (∀ u₁ u₂ : ℝ,
      (∀ v₁ v₂ : ℝ, ∫ y, cvarLossQuad (1 / 2) 0 u₁ u₂ y ∂μ ≤ ∫ y, cvarLossQuad (1 / 2) 0 v₁ v₂ y ∂μ) →
      linkQuad 0 u₁ u₂ = cvarAlpha (1 / 2) μ) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hInt : Integrable id μ :=
    continuous_id.continuousOn.integrableOn_Icc
  have hsupp : μ {y : ℝ | y < 0} = 0 := by
    show (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iio 0) = 0
    rw [Measure.restrict_apply measurableSet_Iio]
    have hempty : Set.Iio (0 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro hlt h0 _
      linarith
    rw [hempty, measure_empty]
  have hc_lt : cvarAlpha (1 / 2) μ < -0 := by
    obtain ⟨qStar, hqmin, hc_att⟩ := exists_pinballAlpha_minimizer (1 / 2) μ (by norm_num) (by norm_num) hInt
    have hle : cvarAlpha (1 / 2) μ ≤ ∫ y, pinballAlpha (1 / 2) (1 / 2) y ∂μ := by
      rw [← hc_att]
      exact hqmin (1 / 2)
    have hval : ∫ y, pinballAlpha (1 / 2) (1 / 2) y ∂μ = -1 / 4 := by
      unfold pinballAlpha
      have hI1 : Integrable (fun y : ℝ => max ((1 / 2 : ℝ) - y) 0) μ :=
        ((integrable_const (1 / 2 : ℝ)).sub hInt).sup (integrable_const 0)
      rw [integral_sub (hI1.const_mul (1 / (1 / 2 : ℝ))) (integrable_const (1 / 2 : ℝ))]
      rw [integral_const_mul]
      have hconst : ∫ _y, (1 / 2 : ℝ) ∂μ = 1 / 2 := by simp
      rw [hconst]
      have hmax_int : ∫ y, max ((1 / 2 : ℝ) - y) 0 ∂μ = 1 / 8 := by
        rw [show μ = volume.restrict (Set.Icc (0 : ℝ) 1) from rfl]
        rw [integral_Icc_eq_integral_Ioc]
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := (1 : ℝ))]
        · have h1 : ∫ y in (0 : ℝ)..(1 / 2 : ℝ), max ((1 / 2 : ℝ) - y) 0 = 1 / 8 := by
            have heq : Set.EqOn (fun y : ℝ => max ((1 / 2 : ℝ) - y) 0) (fun y : ℝ => (1 / 2 : ℝ) - y)
                (Set.uIcc 0 (1 / 2)) := by
              intro y hy
              rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
              exact max_eq_left (by linarith [hy.2])
            rw [intervalIntegral.integral_congr heq]
            have hlin := intervalIntegral.integral_sub (μ := volume) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
              (f := fun _ => (1 / 2 : ℝ)) (g := fun x => x)
              intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
            rw [hlin]
            simp [integral_id]
            norm_num
          have h2 : ∫ y in (1 / 2 : ℝ)..(1 : ℝ), max ((1 / 2 : ℝ) - y) 0 = 0 := by
            have heq : Set.EqOn (fun y : ℝ => max ((1 / 2 : ℝ) - y) 0) (fun _ : ℝ => (0 : ℝ))
                (Set.uIcc (1 / 2) 1) := by
              intro y hy
              rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hy
              exact max_eq_right (by linarith [hy.1])
            rw [intervalIntegral.integral_congr heq]
            simp
          rw [h1, h2]; norm_num
        · exact ((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable _ _
        · exact ((continuous_const.sub continuous_id).max continuous_const).intervalIntegrable _ _
      rw [hmax_int]
      norm_num
    linarith
  exact cvarLossQuad_elicitation_measure (1 / 2) 0 μ (by norm_num) (by norm_num) hInt hsupp hc_lt

/-- One finite real-valued loss and one link for ALL laws on `[a, ∞)` with a finite mean
(no assumption on `cvarAlpha`; uses the shift `a - 1`). Contributed by Reader of statements 5. -/
theorem all_laws_bounded_below (α a : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (L : ℝ × ℝ → ℝ → ℝ) (ψ : ℝ × ℝ → ℝ), (∀ y, ConvexOn ℝ univ (fun u => L u y)) ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable id μ → μ {y : ℝ | y < a} = 0 →
        (∀ u, Integrable (L u) μ) ∧
        (∃ u, ∀ v, ∫ y, L u y ∂μ ≤ ∫ y, L v y ∂μ) ∧
        (∀ u, (∀ v, ∫ y, L u y ∂μ ≤ ∫ y, L v y ∂μ) → ψ u = cvarAlpha α μ) := by
  refine ⟨fun u y => cvarLossQuad α (a - 1) u.1 u.2 y, fun u => linkQuad (a - 1) u.1 u.2, ?_, ?_⟩
  · intro y
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ s t hs ht hst
    have h := cvarLossQuad_convex α (a - 1) y u.1 v.1 u.2 v.2 s hs (by linarith)
    have e : 1 - s = t := by linarith
    rw [e] at h
    simpa using h
  · intro μ _ hInt hs
    have hs' : μ {y : ℝ | y < a - 1} = 0 :=
      measure_mono_null (fun y (hy : y < a - 1) => show y < a by linarith) hs
    have hae : ∀ᵐ y ∂μ, a ≤ y := by
      rw [ae_iff]; simpa [not_le] using hs
    obtain ⟨q, hq, hc⟩ := exists_pinballAlpha_minimizer α μ hα0 hα1 hInt
    have hle : ∫ y, pinballAlpha α a y ∂μ = -a := by
      have h : ∫ y, pinballAlpha α a y ∂μ = ∫ _y, (-a) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with y hy
        unfold pinballAlpha
        rw [max_eq_right (by linarith)]; ring
      rw [h]; simp
    have hlt : cvarAlpha α μ < -(a - 1) := by
      rw [← hc]; linarith [hq a]
    obtain ⟨-, h2, ⟨x, z, h3⟩, h4⟩ :=
      cvarLossQuad_elicitation_measure α (a - 1) μ hα0 hα1 hInt hs' hlt
    exact ⟨fun u => h2 u.1 u.2, ⟨(x, z), fun v => h3 v.1 v.2⟩,
      fun u hu => h4 u.1 u.2 fun v w => hu (v, w)⟩

#print axioms all_laws_bounded_below
#print axioms cvarLossQuad_convex
#print axioms exists_pinballAlpha_minimizer
#print axioms cvarLossQuad_elicitation_measure
#print axioms uniform01_instance

end MeasureCVaR
