import Mathlib

/-!
# Counterexample to Virág (2010, TE), p. 253, Footnote 11

Source: Gábor Virág, "Competing auctions: Finite markets and convergence",
*Theoretical Economics* 5(2) (2010), 241–274 (DOI `10.3982/TE538`), p. 253, footnote 11:
  "One can show that there is no symmetric pure strategy equilibrium where r > a holds.
   Moreover, our conjecture is that a pure strategy equilibrium with asymmetric reserve
   prices does not exist, but a proof is unavailable."

This file formalizes the exact `k = 2` sellers, `n = 2` buyers, `a = 0` game from
Section 2 (pp. 243–246) of Virág (2010) and proves that there exists a continuous,
bounded, strictly positive density `f0` on `[0, 1]` and an asymmetric pure-strategy
Nash equilibrium `(r₁*, r₂*)` with `0 < r₁* < r₂* < 1` (globally optimal against all
deviations in `[0, 1]`).

No `sorry`, no new axioms, no `native_decide`.
-/

noncomputable section

open Set MeasureTheory intervalIntegral

namespace Virag2010Counterexample

/-! ## 1. The competing-auctions model (`k = 2, n = 2, a = 0`) from Virág (2010), Section 2 -/

/-- Admissible valuation density on `[0, 1]` (Virág 2010, p. 243):
continuous, bounded (automatic from continuity on compact `[0, 1]`), strictly positive
on `[0, 1]`, and integrating to `1`. -/
def ValidDensity (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧
  (∀ x ∈ Icc 0 1, 0 < f x) ∧
  (∫ x in (0 : ℝ)..1, f x) = 1

/-- Cumulative distribution function `F(x) = ∫₀ˣ f(z) dz`. -/
def cdf (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, f z

/-- Helper integral `∫_x^y z f(z) dz`. -/
def intZf (f : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ z in x..y, z * f z

/-- Helper integral `∫_x^y z (1 - F(z)) f(z) dz`. -/
def intZ1mFf (f : ℝ → ℝ) (x y : ℝ) : ℝ := ∫ z in x..y, z * (1 - cdf f z) * f z

/-- Buyer indifference function `g(t) = u₂(t) - u₁(t)` for `0 ≤ r₁ ≤ r₂ ≤ t ≤ 1`.
For `n = 2, k = 2, a = 0`, type `t` has winning probability `1 - p/2` at both sellers
(where `p = 1 - F(t)`), paying `r₂` at seller 2 and `r₁` (if alone) or the other buyer's
type `z ∈ [r₁, t)` at seller 1. Thus `g(t) = (F(r₁) + p/2) r₁ + ∫_{r₁}^t z f(z) dz - (1 - p/2) r₂`. -/
def indiff (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  let p := 1 - cdf f t
  (cdf f r₁ + p / 2) * r₁ + intZf f r₁ t - (1 - p / 2) * r₂

/-- Buyer-stage unique symmetric equilibrium cutoff (Virág 2010, Lemma 1, p. 244)
for ordered reserve prices `0 ≤ r₁ ≤ r₂ ≤ 1` (`k = 2, n = 2, a = 0`):
- if `r₁ = r₂`, then `t = r₁` (both sellers share `[r₁, 1]` equally);
- if `r₂ = 1`, then `t = 1` (seller 2 receives no visits);
- if `r₁ < r₂ < 1`, either `t ∈ (r₂, 1)` satisfies `indiff f r₁ r₂ t = 0`, or
  `t = 1` and `indiff f r₁ r₂ 1 ≤ 0` (no buyer visits seller 2). -/
def IsCutoff (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : Prop :=
  if r₁ = r₂ then t = r₁
  else if r₂ = 1 then t = 1
  else (t ∈ Ioo r₂ 1 ∧ indiff f r₁ r₂ t = 0) ∨ (t = 1 ∧ indiff f r₁ r₂ 1 ≤ 0)

/-- Expected revenue of the lower-reserve seller (`r₁ ≤ r₂`, cutoff `t`),
from Virág (2010), eq. (2), p. 245, specialized to `n = 2, k = 2, a = 0`. -/
def R₁Ord (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  let p := 1 - cdf f t
  let F₀ := cdf f r₁
  let It := (1 / 2 : ℝ) * intZ1mFf f t 1
  if r₁ = r₂ then
    (1 / 2 : ℝ) * (1 - F₀ * F₀) * r₁ + (1 / 2 : ℝ) * intZ1mFf f r₁ 1
  else
    2 * (1 - F₀ - p / 2) * (F₀ + p / 2) * r₁ +
      2 * (∫ z in r₁..t, z * (1 - p / 2 - cdf f z) * f z) + It

/-- Expected revenue of the higher-reserve seller (`r₁ ≤ r₂`, cutoff `t`),
from Virág (2010), eq. (2), p. 245, specialized to `n = 2, k = 2, a = 0`. -/
def R₂Ord (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  let p := 1 - cdf f t
  let F₀ := cdf f r₁
  if r₁ = r₂ then
    (1 / 2 : ℝ) * (1 - F₀ * F₀) * r₁ + (1 / 2 : ℝ) * intZ1mFf f r₁ 1
  else
    p * (1 - p / 2) * r₂ + (1 / 2 : ℝ) * intZ1mFf f t 1

/-- Seller 1's expected revenue for any `(r₁, r₂) ∈ [0, 1]²` and corresponding cutoff `t`. -/
def rev₁ (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  if r₁ ≤ r₂ then R₁Ord f r₁ r₂ t else R₂Ord f r₂ r₁ t

/-- Seller 2's expected revenue for any `(r₁, r₂) ∈ [0, 1]²` and corresponding cutoff `t`. -/
def rev₂ (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  if r₁ ≤ r₂ then R₂Ord f r₁ r₂ t else R₁Ord f r₂ r₁ t

/-- Asymmetric pure-strategy Nash equilibrium in reserve prices (reduced-form game
of Virág 2010, Section 2, p. 246), where buyers play the unique symmetric equilibrium
cutoff in every subgame. -/
def IsAsymPSNE (f : ℝ → ℝ) (r₁ r₂ : ℝ) : Prop :=
  0 ≤ r₁ ∧ r₁ < r₂ ∧ r₂ ≤ 1 ∧
  ∃ t, IsCutoff f r₁ r₂ t ∧
    (∀ r₁' ∈ Icc (0 : ℝ) 1, ∀ t',
      IsCutoff f (min r₁' r₂) (max r₁' r₂) t' → rev₁ f r₁' r₂ t' ≤ rev₁ f r₁ r₂ t) ∧
    (∀ r₂' ∈ Icc (0 : ℝ) 1, ∀ t',
      IsCutoff f (min r₁ r₂') (max r₁ r₂') t' → rev₂ f r₁ r₂' t' ≤ rev₂ f r₁ r₂ t)

/-! ## 2. The continuous, strictly positive piecewise-linear density `f0` on `[0, 1]`

Knots: `0, 0.298, 0.300, 0.400, 0.402, 0.978, 0.980, 1`.
Unnormalized heights at knots: `1e-4, 1e-4, 0.41, 0.41, 1e-4, 1e-4, 50, 50`.
Exact total mass: `M = 10919077 / 10000000`.
-/

def M : ℝ := 10919077 / 10000000

def k₁ : ℝ := 298 / 1000
def k₂ : ℝ := 300 / 1000
def k₃ : ℝ := 400 / 1000
def k₄ : ℝ := 402 / 1000
def k₅ : ℝ := 978 / 1000
def k₆ : ℝ := 980 / 1000

def h₀ : ℝ := 1 / 10000
def h₁ : ℝ := 41 / 100
def h₂ : ℝ := 50

def s₁ : ℝ := (h₁ - h₀) / (k₂ - k₁)   -- = 1529 / 20
def s₃ : ℝ := (h₀ - h₁) / (k₄ - k₃)   -- = -1529 / 20
def s₅ : ℝ := (h₂ - h₀) / (k₆ - k₅)   -- = 499999 / 20

/-- Unnormalized continuous piecewise-linear density `g0` on `[0, 1]`. -/
def g0 (x : ℝ) : ℝ :=
  if x ≤ k₁ then h₀
  else if x ≤ k₂ then h₀ + s₁ * (x - k₁)
  else if x ≤ k₃ then h₁
  else if x ≤ k₄ then h₁ + s₃ * (x - k₃)
  else if x ≤ k₅ then h₀
  else if x ≤ k₆ then h₀ + s₅ * (x - k₅)
  else h₂

/-- Normalized continuous strictly positive density `f0(x) = g0(x) / M` on `[0, 1]`. -/
def f0 (x : ℝ) : ℝ := g0 x / M

lemma M_pos : (0 : ℝ) < M := by norm_num [M]

lemma g0_eq_seg0 {x : ℝ} (hx : x ≤ k₁) : g0 x = h₀ := by
  simp [g0, hx]

lemma g0_eq_seg1 {x : ℝ} (hlo : k₁ ≤ x) (hhi : x ≤ k₂) : g0 x = h₀ + s₁ * (x - k₁) := by
  unfold g0
  by_cases h : x ≤ k₁
  · have : x = k₁ := le_antisymm h hlo
    simp [this]
  · simp [h, hhi]

lemma g0_eq_seg2 {x : ℝ} (hlo : k₂ ≤ x) (hhi : x ≤ k₃) : g0 x = h₁ := by
  unfold g0
  have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₂] at *; linarith
  by_cases h2 : x ≤ k₂
  · have hx : x = k₂ := le_antisymm h2 hlo
    rw [ite_eq_right h1, ite_eq_left h2, hx]; norm_num [s₁, h₀, h₁, k₁, k₂]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hhi]

lemma g0_eq_seg3 {x : ℝ} (hlo : k₃ ≤ x) (hhi : x ≤ k₄) : g0 x = h₁ + s₃ * (x - k₃) := by
  unfold g0
  have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₃] at *; linarith
  have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₃] at *; linarith
  by_cases h3 : x ≤ k₃
  · have hx : x = k₃ := le_antisymm h3 hlo
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, hx]; ring
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hhi]

lemma g0_eq_seg4 {x : ℝ} (hlo : k₄ ≤ x) (hhi : x ≤ k₅) : g0 x = h₀ := by
  unfold g0
  have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₄] at *; linarith
  have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₄] at *; linarith
  have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₄] at *; linarith
  by_cases h4 : x ≤ k₄
  · have hx : x = k₄ := le_antisymm h4 hlo
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, hx]; norm_num [s₃, h₀, h₁, k₃, k₄]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hhi]

lemma g0_eq_seg5 {x : ℝ} (hlo : k₅ ≤ x) (hhi : x ≤ k₆) : g0 x = h₀ + s₅ * (x - k₅) := by
  unfold g0
  have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₅] at *; linarith
  have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₅] at *; linarith
  have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₅] at *; linarith
  have h4 : ¬ x ≤ k₄ := by norm_num [k₄, k₅] at *; linarith
  by_cases h5 : x ≤ k₅
  · have hx : x = k₅ := le_antisymm h5 hlo
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, hx]; ring
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hhi]

lemma g0_eq_seg6 {x : ℝ} (hlo : k₆ ≤ x) : g0 x = h₂ := by
  unfold g0
  have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₆] at *; linarith
  have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₆] at *; linarith
  have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₆] at *; linarith
  have h4 : ¬ x ≤ k₄ := by norm_num [k₄, k₆] at *; linarith
  have h5 : ¬ x ≤ k₅ := by norm_num [k₅, k₆] at *; linarith
  by_cases h6 : x ≤ k₆
  · have hx : x = k₆ := le_antisymm h6 hlo
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, hx]
    norm_num [s₅, h₀, h₂, k₅, k₆]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

/-- `g0` is continuous on all of `ℝ`. -/
lemma continuous_g0 : Continuous g0 := by
  have h56 : Continuous (fun x => if x ≤ k₆ then h₀ + s₅ * (x - k₅) else h₂) := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · fun_prop
    · fun_prop
    · intro x hx; subst hx; norm_num [s₅, h₀, h₂, k₅, k₆]
  have h45 : Continuous (fun x => if x ≤ k₅ then h₀ else if x ≤ k₆ then h₀ + s₅ * (x - k₅) else h₂) := by
    refine Continuous.if_le continuous_const h56 continuous_id continuous_const ?_
    intro x hx; subst hx
    have : k₅ ≤ k₆ := by norm_num [k₅, k₆]
    simp [this]
  have h34 : Continuous (fun x => if x ≤ k₄ then h₁ + s₃ * (x - k₃) else
      if x ≤ k₅ then h₀ else if x ≤ k₆ then h₀ + s₅ * (x - k₅) else h₂) := by
    refine Continuous.if_le ?_ h45 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx
      have : k₄ ≤ k₅ := by norm_num [k₄, k₅]
      simp [this]; norm_num [s₃, h₀, h₁, k₃, k₄]
  have h23 : Continuous (fun x => if x ≤ k₃ then h₁ else if x ≤ k₄ then h₁ + s₃ * (x - k₃) else
      if x ≤ k₅ then h₀ else if x ≤ k₆ then h₀ + s₅ * (x - k₅) else h₂) := by
    refine Continuous.if_le continuous_const h34 continuous_id continuous_const ?_
    intro x hx; subst hx
    have : k₃ ≤ k₄ := by norm_num [k₃, k₄]
    simp [this]
  have h12 : Continuous (fun x => if x ≤ k₂ then h₀ + s₁ * (x - k₁) else
      if x ≤ k₃ then h₁ else if x ≤ k₄ then h₁ + s₃ * (x - k₃) else
      if x ≤ k₅ then h₀ else if x ≤ k₆ then h₀ + s₅ * (x - k₅) else h₂) := by
    refine Continuous.if_le ?_ h23 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx
      have : k₂ ≤ k₃ := by norm_num [k₂, k₃]
      simp [this]; norm_num [s₁, h₀, h₁, k₁, k₂]
  refine Continuous.if_le continuous_const h12 continuous_id continuous_const ?_
  intro x hx; subst hx
  have : k₁ ≤ k₂ := by norm_num [k₁, k₂]
  simp [this]

lemma continuous_f0 : Continuous f0 := continuous_g0.div_const M

lemma g0_pos (x : ℝ) : 0 < g0 x := by
  by_cases h1 : x ≤ k₁
  · rw [g0_eq_seg0 h1]; norm_num [h₀]
  · push Not at h1
    by_cases h2 : x ≤ k₂
    · rw [g0_eq_seg1 h1.le h2]; norm_num [h₀, s₁, h₁, k₁, k₂] at *; linarith
    · push Not at h2
      by_cases h3 : x ≤ k₃
      · rw [g0_eq_seg2 h2.le h3]; norm_num [h₁]
      · push Not at h3
        by_cases h4 : x ≤ k₄
        · rw [g0_eq_seg3 h3.le h4]; norm_num [h₀, s₃, h₁, k₃, k₄] at *; linarith
        · push Not at h4
          by_cases h5 : x ≤ k₅
          · rw [g0_eq_seg4 h4.le h5]; norm_num [h₀]
          · push Not at h5
            by_cases h6 : x ≤ k₆
            · rw [g0_eq_seg5 h5.le h6]; norm_num [h₀, s₅, h₂, k₅, k₆] at *; linarith
            · push Not at h6
              rw [g0_eq_seg6 h6.le]; norm_num [h₂]

lemma f0_pos (x : ℝ) : 0 < f0 x := div_pos (g0_pos x) M_pos

/-! ### Exact antiderivative of `g0` (unnormalized CDF `G0`) -/

/-- Exact unnormalized CDF `G0(x) = ∫₀ˣ g0(z) dz` on `[0, 1]`. -/
def G0 (x : ℝ) : ℝ :=
  if x ≤ k₁ then h₀ * x
  else if x ≤ k₂ then 298 / 10000000 + h₀ * (x - k₁) + (s₁ / 2) * (x - k₁) ^ 2
  else if x ≤ k₃ then 4399 / 10000000 + h₁ * (x - k₂)
  else if x ≤ k₄ then 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2
  else if x ≤ k₅ then 418500 / 10000000 + h₀ * (x - k₄)
  else if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
  else 919077 / 10000000 + h₂ * (x - k₆)

lemma integral_g0_seg0 {a b : ℝ} (ha : a ≤ k₁) (hb : b ≤ k₁) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun _ => h₀) (uIcc a b) := by
    intro z hz
    have hzk : z ≤ k₁ := le_trans hz.2 (max_le ha hb)
    exact g0_eq_seg0 hzk
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
  simp only [G0, ha, hb, ↓reduceIte]; ring

lemma integral_g0_seg1 {a b : ℝ} (ha : a ∈ Icc k₁ k₂) (hb : b ∈ Icc k₁ k₂) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun z => h₀ + s₁ * (z - k₁)) (uIcc a b) := by
    intro z hz
    have hmem : z ∈ Icc k₁ k₂ := uIcc_subset_Icc ha hb hz
    exact g0_eq_seg1 hmem.1 hmem.2
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun z => 298 / 10000000 + h₀ * (z - k₁) + (s₁ / 2) * (z - k₁) ^ 2)
        (h₀ + s₁ * (x - k₁)) x := by
    intro x _
    have h : HasDerivAt (fun z => 298 / 10000000 + h₀ * (z - k₁) + (s₁ / 2) * (z - k₁) ^ 2)
        (0 + h₀ * 1 + (s₁ / 2) * (2 * (x - k₁) ^ 1 * 1)) x :=
      ((hasDerivAt_const x (298 / 10000000 : ℝ)).add
        (((hasDerivAt_id x).sub_const k₁).const_mul h₀)).add
        ((((hasDerivAt_id x).sub_const k₁).pow 2).const_mul (s₁ / 2))
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun z => h₀ + s₁ * (z - k₁)).intervalIntegrable a b)]
  have hG : ∀ x ∈ Icc k₁ k₂,
      G0 x = 298 / 10000000 + h₀ * (x - k₁) + (s₁ / 2) * (x - k₁) ^ 2 := by
    intro x hx; unfold G0
    by_cases h1 : x ≤ k₁
    · have : x = k₁ := le_antisymm h1 hx.1
      rw [ite_eq_left h1, this]; norm_num [h₀, k₁]
    · rw [ite_eq_right h1, ite_eq_left hx.2]
  rw [hG b hb, hG a ha]

lemma integral_g0_seg2 {a b : ℝ} (ha : a ∈ Icc k₂ k₃) (hb : b ∈ Icc k₂ k₃) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun _ => h₁) (uIcc a b) := by
    intro z hz; exact g0_eq_seg2 (uIcc_subset_Icc ha hb hz).1 (uIcc_subset_Icc ha hb hz).2
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
  have hG : ∀ x ∈ Icc k₂ k₃, G0 x = 4399 / 10000000 + h₁ * (x - k₂) := by
    intro x hx; unfold G0
    have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₂] at *; linarith [hx.1]
    by_cases h2 : x ≤ k₂
    · have : x = k₂ := le_antisymm h2 hx.1
      rw [ite_eq_right h1, ite_eq_left h2, this]; norm_num [h₀, h₁, s₁, k₁, k₂]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hx.2]
  rw [hG b hb, hG a ha]; ring

lemma integral_g0_seg3 {a b : ℝ} (ha : a ∈ Icc k₃ k₄) (hb : b ∈ Icc k₃ k₄) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun z => h₁ + s₃ * (z - k₃)) (uIcc a b) := by
    intro z hz; exact g0_eq_seg3 (uIcc_subset_Icc ha hb hz).1 (uIcc_subset_Icc ha hb hz).2
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun z => 414399 / 10000000 + h₁ * (z - k₃) + (s₃ / 2) * (z - k₃) ^ 2)
        (h₁ + s₃ * (x - k₃)) x := by
    intro x _
    have h : HasDerivAt (fun z => 414399 / 10000000 + h₁ * (z - k₃) + (s₃ / 2) * (z - k₃) ^ 2)
        (0 + h₁ * 1 + (s₃ / 2) * (2 * (x - k₃) ^ 1 * 1)) x :=
      ((hasDerivAt_const x (414399 / 10000000 : ℝ)).add
        (((hasDerivAt_id x).sub_const k₃).const_mul h₁)).add
        ((((hasDerivAt_id x).sub_const k₃).pow 2).const_mul (s₃ / 2))
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun z => h₁ + s₃ * (z - k₃)).intervalIntegrable a b)]
  have hG : ∀ x ∈ Icc k₃ k₄,
      G0 x = 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2 := by
    intro x hx; unfold G0
    have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₃] at *; linarith [hx.1]
    have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₃] at *; linarith [hx.1]
    by_cases h3 : x ≤ k₃
    · have : x = k₃ := le_antisymm h3 hx.1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, this]; norm_num [h₁, k₂, k₃]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hx.2]
  rw [hG b hb, hG a ha]

lemma integral_g0_seg4 {a b : ℝ} (ha : a ∈ Icc k₄ k₅) (hb : b ∈ Icc k₄ k₅) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun _ => h₀) (uIcc a b) := by
    intro z hz; exact g0_eq_seg4 (uIcc_subset_Icc ha hb hz).1 (uIcc_subset_Icc ha hb hz).2
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
  have hG : ∀ x ∈ Icc k₄ k₅, G0 x = 418500 / 10000000 + h₀ * (x - k₄) := by
    intro x hx; unfold G0
    have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₄] at *; linarith [hx.1]
    have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₄] at *; linarith [hx.1]
    have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₄] at *; linarith [hx.1]
    by_cases h4 : x ≤ k₄
    · have : x = k₄ := le_antisymm h4 hx.1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, this]; norm_num [h₀, h₁, s₃, k₃, k₄]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hx.2]
  rw [hG b hb, hG a ha]; ring

lemma integral_g0_seg5 {a b : ℝ} (ha : a ∈ Icc k₅ k₆) (hb : b ∈ Icc k₅ k₆) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun z => h₀ + s₅ * (z - k₅)) (uIcc a b) := by
    intro z hz; exact g0_eq_seg5 (uIcc_subset_Icc ha hb hz).1 (uIcc_subset_Icc ha hb hz).2
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun z => 419076 / 10000000 + h₀ * (z - k₅) + (s₅ / 2) * (z - k₅) ^ 2)
        (h₀ + s₅ * (x - k₅)) x := by
    intro x _
    have h : HasDerivAt (fun z => 419076 / 10000000 + h₀ * (z - k₅) + (s₅ / 2) * (z - k₅) ^ 2)
        (0 + h₀ * 1 + (s₅ / 2) * (2 * (x - k₅) ^ 1 * 1)) x :=
      ((hasDerivAt_const x (419076 / 10000000 : ℝ)).add
        (((hasDerivAt_id x).sub_const k₅).const_mul h₀)).add
        ((((hasDerivAt_id x).sub_const k₅).pow 2).const_mul (s₅ / 2))
    convert h using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun z => h₀ + s₅ * (z - k₅)).intervalIntegrable a b)]
  have hG : ∀ x ∈ Icc k₅ k₆,
      G0 x = 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2 := by
    intro x hx; unfold G0
    have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₅] at *; linarith [hx.1]
    have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₅] at *; linarith [hx.1]
    have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₅] at *; linarith [hx.1]
    have h4 : ¬ x ≤ k₄ := by norm_num [k₄, k₅] at *; linarith [hx.1]
    by_cases h5 : x ≤ k₅
    · have : x = k₅ := le_antisymm h5 hx.1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, this]; norm_num [h₀, k₄, k₅]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hx.2]
  rw [hG b hb, hG a ha]

lemma integral_g0_seg6 {a b : ℝ} (ha : k₆ ≤ a) (hb : k₆ ≤ b) :
    (∫ z in a..b, g0 z) = G0 b - G0 a := by
  have heq : EqOn g0 (fun _ => h₂) (uIcc a b) := by
    intro z hz
    have hzk : k₆ ≤ z := le_trans (le_min ha hb) (by exact hz.1)
    exact g0_eq_seg6 hzk
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul]
  have hG : ∀ x, k₆ ≤ x → G0 x = 919077 / 10000000 + h₂ * (x - k₆) := by
    intro x hx; unfold G0
    have h1 : ¬ x ≤ k₁ := by norm_num [k₁, k₆] at *; linarith
    have h2 : ¬ x ≤ k₂ := by norm_num [k₂, k₆] at *; linarith
    have h3 : ¬ x ≤ k₃ := by norm_num [k₃, k₆] at *; linarith
    have h4 : ¬ x ≤ k₄ := by norm_num [k₄, k₆] at *; linarith
    have h5 : ¬ x ≤ k₅ := by norm_num [k₅, k₆] at *; linarith
    by_cases h6 : x ≤ k₆
    · have : x = k₆ := le_antisymm h6 hx
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, this]
      norm_num [h₀, h₂, s₅, k₅, k₆]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
  rw [hG b hb, hG a ha]; ring

lemma integral_g0_zero_to (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..x, g0 z) = G0 x := by
  have h0 : G0 0 = 0 := by unfold G0; norm_num [k₁, h₀]
  have hi : ∀ a b, IntervalIntegrable g0 volume a b :=
    fun a b => continuous_g0.intervalIntegrable a b
  have s0 : (∫ z in (0 : ℝ)..k₁, g0 z) = G0 k₁ - G0 0 :=
    integral_g0_seg0 (by norm_num [k₁]) le_rfl
  have s1 : (∫ z in k₁..k₂, g0 z) = G0 k₂ - G0 k₁ :=
    integral_g0_seg1 ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨by norm_num [k₁, k₂], le_rfl⟩
  have s2 : (∫ z in k₂..k₃, g0 z) = G0 k₃ - G0 k₂ :=
    integral_g0_seg2 ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨by norm_num [k₂, k₃], le_rfl⟩
  have s3 : (∫ z in k₃..k₄, g0 z) = G0 k₄ - G0 k₃ :=
    integral_g0_seg3 ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨by norm_num [k₃, k₄], le_rfl⟩
  have s4 : (∫ z in k₄..k₅, g0 z) = G0 k₅ - G0 k₄ :=
    integral_g0_seg4 ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨by norm_num [k₄, k₅], le_rfl⟩
  have s5 : (∫ z in k₅..k₆, g0 z) = G0 k₆ - G0 k₅ :=
    integral_g0_seg5 ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨by norm_num [k₅, k₆], le_rfl⟩
  by_cases h1 : x ≤ k₁
  · have h := integral_g0_seg0 (a := 0) (b := x) (by norm_num [k₁]) h1
    linarith [h, h0]
  push Not at h1
  by_cases h2 : x ≤ k₂
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ x),
        s0, integral_g0_seg1 ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨h1.le, h2⟩, h0]; ring
  push Not at h2
  by_cases h3 : x ≤ k₃
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        s0, s1, integral_g0_seg2 ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨h2.le, h3⟩, h0]; ring
  push Not at h3
  by_cases h4 : x ≤ k₄
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        s0, s1, s2, integral_g0_seg3 ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨h3.le, h4⟩, h0]; ring
  push Not at h4
  by_cases h5 : x ≤ k₅
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        s0, s1, s2, s3, integral_g0_seg4 ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨h4.le, h5⟩, h0]; ring
  push Not at h5
  by_cases h6 : x ≤ k₆
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        s0, s1, s2, s3, s4, integral_g0_seg5 ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨h5.le, h6⟩, h0]; ring
  push Not at h6
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₆) (hi k₆ x),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ k₆),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
      s0, s1, s2, s3, s4, s5, integral_g0_seg6 le_rfl h6.le, h0]; ring

lemma cdf_f0 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : cdf f0 x = G0 x / M := by
  unfold cdf f0
  rw [intervalIntegral.integral_div, integral_g0_zero_to x hx]

/-- `f0` satisfies every assumption of Virág (2010), Section 2, p. 243:
continuous, bounded, strictly positive on `[0, 1]`, and integrating to `1`. -/
theorem validDensity_f0 : ValidDensity f0 := by
  refine ⟨continuous_f0.continuousOn, fun x _ => f0_pos x, ?_⟩
  show cdf f0 1 = 1
  rw [cdf_f0 1 ⟨by norm_num, le_rfl⟩]
  unfold G0 M
  norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅]

/-! ## 3. Buyer-stage cutoff uniqueness and existence (Virág 2010, Lemma 1, `k = 2, n = 2`) -/

/-- The buyer indifference function `t ↦ indiff f r₁ r₂ t` is strictly increasing on `[r₂, 1]`
whenever `0 ≤ r₁ < r₂ ≤ 1`, because its derivative is `f(t) * (t - (r₁ + r₂)/2) > 0`. -/
lemma indiff_strictMonoOn {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ ≤ 1) :
    StrictMonoOn (indiff f r₁ r₂) (Icc r₂ 1) := by
  intro a ha b hb hab
  unfold indiff intZf cdf
  have hcont : ContinuousOn f (Icc 0 1) := hf.1
  have hfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable f volume u v :=
    fun u v hu hv => (hcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hzfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable (fun z => z * f z) volume u v :=
    fun u v hu hv => ((continuous_id.continuousOn.mul hcont).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have ha0 : a ∈ Icc 0 1 := ⟨by linarith [ha.1], ha.2⟩
  have hb0 : b ∈ Icc 0 1 := ⟨by linarith [hb.1], hb.2⟩
  have hr10 : r₁ ∈ Icc 0 1 := ⟨hr1, by linarith⟩
  have hdiff_F : (∫ z in (0 : ℝ)..b, f z) - (∫ z in (0 : ℝ)..a, f z) = ∫ z in a..b, f z := by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hfi 0 a ⟨le_rfl, by norm_num⟩ ha0) (hfi a b ha0 hb0)
    linarith
  have hdiff_Z : (∫ z in r₁..b, z * f z) - (∫ z in r₁..a, z * f z) = ∫ z in a..b, z * f z := by
    have := intervalIntegral.integral_add_adjacent_intervals (hzfi r₁ a hr10 ha0) (hzfi a b ha0 hb0)
    linarith
  have hcomb :
      ((∫ z in (0 : ℝ)..b, f z) / 2 * (-r₁) + (∫ z in r₁..b, z * f z) - (∫ z in (0 : ℝ)..b, f z) / 2 * r₂) -
      ((∫ z in (0 : ℝ)..a, f z) / 2 * (-r₁) + (∫ z in r₁..a, z * f z) - (∫ z in (0 : ℝ)..a, f z) / 2 * r₂) =
      ∫ z in a..b, (z - (r₁ + r₂) / 2) * f z := by
    have heq : (fun z => (z - (r₁ + r₂) / 2) * f z) = (fun z => z * f z - ((r₁ + r₂) / 2) * f z) := by
      ext z; ring
    rw [heq, intervalIntegral.integral_sub (hzfi a b ha0 hb0) ((hfi a b ha0 hb0).const_mul _),
        intervalIntegral.integral_const_mul, ← hdiff_Z, ← hdiff_F]
    ring
  have hpos : 0 < ∫ z in a..b, (z - (r₁ + r₂) / 2) * f z := by
    refine intervalIntegral.integral_pos hab ?_ ?_ ?_
    · exact ((continuous_id.continuousOn.sub continuousOn_const).mul hcont).mono
        (Icc_subset_Icc ha0.1 hb0.2)
    · intro z hz
      have hfz : 0 < f z := hf.2.1 z ⟨by linarith [ha0.1, hz.1], by linarith [hb0.2, hz.2]⟩
      have hlin : 0 < z - (r₁ + r₂) / 2 := by linarith [ha.1, hz.1]
      exact (mul_pos hlin hfz).le
    · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hfz : 0 < f ((a + b) / 2) := hf.2.1 _ ⟨by linarith [ha0.1], by linarith [hb0.2]⟩
      have hlin : 0 < (a + b) / 2 - (r₁ + r₂) / 2 := by linarith [ha.1]
      exact mul_pos hlin hfz
  dsimp only
  linarith

/-- Uniqueness of the buyer-stage equilibrium cutoff (Virág 2010, Lemma 1, `k = 2, n = 2`). -/
theorem isCutoff_unique {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ t₁ t₂ : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1)
    (ht1 : IsCutoff f r₁ r₂ t₁) (ht2 : IsCutoff f r₁ r₂ t₂) : t₁ = t₂ := by
  unfold IsCutoff at ht1 ht2
  by_cases heq : r₁ = r₂
  · simp [heq] at ht1 ht2; exact ht1.trans ht2.symm
  · have hlt : r₁ < r₂ := lt_of_le_of_ne h12 heq
    simp [heq] at ht1 ht2
    by_cases htop : r₂ = 1
    · simp [htop] at ht1 ht2; exact ht1.trans ht2.symm
    · simp [htop] at ht1 ht2
      have hmono := indiff_strictMonoOn hf hr1 hlt hr2
      rcases ht1 with ⟨h1m, h1z⟩ | ⟨h1e, h1le⟩
      · rcases ht2 with ⟨h2m, h2z⟩ | ⟨h2e, h2le⟩
        · exact hmono.injOn ⟨h1m.1.le, h1m.2.le⟩ ⟨h2m.1.le, h2m.2.le⟩ (h1z.trans h2z.symm)
        · exfalso
          have := hmono ⟨h1m.1.le, h1m.2.le⟩ ⟨hr2, le_rfl⟩ h1m.2
          linarith
      · rcases ht2 with ⟨h2m, h2z⟩ | ⟨h2e, h2le⟩
        · exfalso
          have := hmono ⟨h2m.1.le, h2m.2.le⟩ ⟨hr2, le_rfl⟩ h2m.2
          linarith
        · exact h1e.trans h2e.symm

/-- Existence of the buyer-stage equilibrium cutoff (Virág 2010, Lemma 1, `k = 2, n = 2`)
for every `ValidDensity f` and every ordered pair `0 ≤ r₁ ≤ r₂ ≤ 1`. -/
theorem isCutoff_exists {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
    ∃ t, IsCutoff f r₁ r₂ t := by
  unfold IsCutoff
  by_cases heq : r₁ = r₂
  · exact ⟨r₁, by simp [heq]⟩
  · have hlt : r₁ < r₂ := lt_of_le_of_ne h12 heq
    by_cases htop : r₂ = 1
    · exact ⟨1, by rw [ite_eq_right heq, ite_eq_left htop]⟩
    · have hr2_lt : r₂ < 1 := lt_of_le_of_ne hr2 htop
      by_cases h1 : indiff f r₁ r₂ 1 ≤ 0
      · exact ⟨1, by rw [ite_eq_right heq, ite_eq_right htop]; exact Or.inr ⟨rfl, h1⟩⟩
      · push Not at h1
        have hcont : ContinuousOn f (Icc 0 1) := hf.1
        have hfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable f volume u v :=
          fun u v hu hv => (hcont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
        have hzfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable (fun z => z * f z) volume u v :=
          fun u v hu hv => ((continuous_id.continuousOn.mul hcont).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
        have hr10 : r₁ ∈ Icc 0 1 := ⟨hr1, by linarith⟩
        have hr20 : r₂ ∈ Icc 0 1 := ⟨by linarith, hr2⟩
        -- Show indiff f r₁ r₂ r₂ < 0
        have hlow : indiff f r₁ r₂ r₂ < 0 := by
          unfold indiff intZf cdf
          have hF_split : (∫ z in (0 : ℝ)..r₂, f z) - (∫ z in (0 : ℝ)..r₁, f z) = ∫ z in r₁..r₂, f z := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (hfi 0 r₁ ⟨le_rfl, by norm_num⟩ hr10) (hfi r₁ r₂ hr10 hr20)
            linarith
          have hZ_le : (∫ z in r₁..r₂, z * f z) ≤ r₂ * ∫ z in r₁..r₂, f z := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on hlt.le (hzfi r₁ r₂ hr10 hr20)
              ((hfi r₁ r₂ hr10 hr20).const_mul r₂) ?_
            intro z hz
            have hfz : 0 ≤ f z := (hf.2.1 z ⟨by linarith [hr1, hz.1], by linarith [hr2, hz.2]⟩).le
            exact mul_le_mul_of_nonneg_right hz.2 hfz
          have hF_lt_one : (∫ z in (0 : ℝ)..r₂, f z) < 1 := by
            have htot : (∫ z in (0 : ℝ)..r₂, f z) + (∫ z in r₂..1, f z) = 1 := by
              rw [intervalIntegral.integral_add_adjacent_intervals
                (hfi 0 r₂ ⟨le_rfl, by norm_num⟩ hr20) (hfi r₂ 1 hr20 ⟨by norm_num, le_rfl⟩)]
              exact hf.2.2
            have hpos : 0 < ∫ z in r₂..1, f z := by
              refine intervalIntegral.integral_pos hr2_lt (hcont.mono (Icc_subset_Icc hr20.1 le_rfl))
                (fun z hz => (hf.2.1 z ⟨by linarith [hr20.1, hz.1], hz.2⟩).le)
                ⟨(r₂ + 1) / 2, ⟨by linarith, by linarith⟩, hf.2.1 _ ⟨by linarith [hr20.1], by linarith⟩⟩
            linarith
          have hF_r1_nonneg : 0 ≤ ∫ z in (0 : ℝ)..r₁, f z :=
            intervalIntegral.integral_nonneg hr1 (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hr10.2, hz.2]⟩).le)
          dsimp only
          nlinarith
        -- Continuity of indiff f r₁ r₂ on [r₂, 1]
        have hcont_ind : ContinuousOn (indiff f r₁ r₂) (Icc r₂ 1) := by
          unfold indiff intZf cdf
          have hFc : ContinuousOn (fun t => ∫ z in (0 : ℝ)..t, f z) (Icc r₂ 1) :=
            (intervalIntegral.continuousOn_primitive_interval
              (hcont.integrableOn_Icc.mono_set (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))).mono
              (by intro x hx; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨by linarith [hr20.1, hx.1], hx.2⟩)
          have hZc : ContinuousOn (fun t => ∫ z in r₁..t, z * f z) (Icc r₂ 1) :=
            (intervalIntegral.continuousOn_primitive_interval
              (((continuous_id.continuousOn.mul hcont).integrableOn_Icc).mono_set
                (by rw [uIcc_of_le hr10.2]; exact Icc_subset_Icc hr1 le_rfl))).mono
              (by intro x hx; rw [uIcc_of_le hr10.2]; exact ⟨by linarith [hlt, hx.1], hx.2⟩)
          dsimp only
          exact (((continuousOn_const.add ((continuousOn_const.sub hFc).div_const 2)).mul continuousOn_const).add hZc).sub
            ((continuousOn_const.sub ((continuousOn_const.sub hFc).div_const 2)).mul continuousOn_const)
        obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hr2 hcont_ind ⟨hlow.le, h1.le⟩
        have ht_gt : r₂ < t := lt_of_le_of_ne ht_mem.1 (by rintro rfl; linarith)
        have ht_lt : t < 1 := lt_of_le_of_ne ht_mem.2 (by rintro rfl; linarith)
        exact ⟨t, by rw [ite_eq_right heq, ite_eq_right htop]; exact Or.inl ⟨⟨ht_gt, ht_lt⟩, ht_eq⟩⟩

/-! ## 4. Exact polynomial antiderivatives `Zf0` and `ZFf0` for `f0` -/

/-- Exact antiderivative `Zf0(x) = ∫₀ˣ z g0(z) dz` in shifted coordinates `u = x - k_i`. -/
def Zf0 (x : ℝ) : ℝ :=
  if x ≤ k₁ then (h₀ / 2) * x ^ 2
  else if x ≤ k₂ then
    let u := x - k₁
    22201 / 5000000000 + k₁ * h₀ * u + (k₁ * s₁ + h₀) / 2 * u ^ 2 + (s₁ / 3) * u ^ 3
  else if x ≤ k₃ then
    let u := x - k₂
    1907951 / 15000000000 + k₂ * h₁ * u + (h₁ / 2) * u ^ 2
  else if x ≤ k₄ then
    let u := x - k₃
    217157951 / 15000000000 + k₃ * h₁ * u + (k₃ * s₃ + h₁) / 2 * u ^ 2 + (s₃ / 3) * u ^ 3
  else if x ≤ k₅ then
    let u := x - k₄
    73207551 / 5000000000 + k₄ * h₀ * u + (h₀ / 2) * u ^ 2
  else if x ≤ k₆ then
    let u := x - k₅
    73406271 / 5000000000 + k₅ * h₀ * u + (k₅ * s₅ + h₀) / 2 * u ^ 2 + (s₅ / 3) * u ^ 3
  else
    let u := x - k₆
    954720281 / 15000000000 + k₆ * h₂ * u + (h₂ / 2) * u ^ 2

/-- Helper: derivative of the shifted linear-times-linear antiderivative. -/
private lemma hasDerivAt_lin_zf (Z0 x0 h0 s x : ℝ) :
    HasDerivAt (fun z => Z0 + x0 * h0 * (z - x0) + (x0 * s + h0) / 2 * (z - x0) ^ 2 + (s / 3) * (z - x0) ^ 3)
      (x * (h0 + s * (x - x0))) x := by
  have h : HasDerivAt
      (fun z => Z0 + x0 * h0 * (z - x0) + (x0 * s + h0) / 2 * (z - x0) ^ 2 + (s / 3) * (z - x0) ^ 3)
      (0 + x0 * h0 * 1 + (x0 * s + h0) / 2 * (2 * (x - x0) ^ 1 * 1) + (s / 3) * (3 * (x - x0) ^ 2 * 1)) x :=
    (((hasDerivAt_const x Z0).add (((hasDerivAt_id x).sub_const x0).const_mul (x0 * h0))).add
      ((((hasDerivAt_id x).sub_const x0).pow 2).const_mul ((x0 * s + h0) / 2))).add
      ((((hasDerivAt_id x).sub_const x0).pow 3).const_mul (s / 3))
  convert h using 1; ring

/-- Helper: derivative of the shifted quadratic-times-linear antiderivative `∫ z G(z) g(z) dz`. -/
private lemma hasDerivAt_quad_zFf (ZF0 x0 F0 h0 s x : ℝ) :
    let c0 := F0 * h0
    let c1 := F0 * s + h0 * h0
    let c2 := (3 / 2 : ℝ) * h0 * s
    let c3 := (1 / 2 : ℝ) * s * s
    HasDerivAt
      (fun z =>
        let u := z - x0
        ZF0 + x0 * c0 * u + (x0 * c1 + c0) / 2 * u ^ 2 + (x0 * c2 + c1) / 3 * u ^ 3 +
          (x0 * c3 + c2) / 4 * u ^ 4 + c3 / 5 * u ^ 5)
      (x * (F0 + h0 * (x - x0) + (s / 2) * (x - x0) ^ 2) * (h0 + s * (x - x0))) x := by
  intro c0 c1 c2 c3
  have hu : HasDerivAt (fun z => z - x0) 1 x := (hasDerivAt_id x).sub_const x0
  have h1 : HasDerivAt (fun z => ZF0 + x0 * c0 * (z - x0)) (0 + x0 * c0 * 1) x :=
    (hasDerivAt_const x ZF0).add (hu.const_mul (x0 * c0))
  have h2 : HasDerivAt (fun z => ZF0 + x0 * c0 * (z - x0) + (x0 * c1 + c0) / 2 * (z - x0) ^ 2)
      (0 + x0 * c0 * 1 + (x0 * c1 + c0) / 2 * (2 * (x - x0) ^ 1 * 1)) x :=
    h1.add ((hu.pow 2).const_mul ((x0 * c1 + c0) / 2))
  have h3 : HasDerivAt (fun z => ZF0 + x0 * c0 * (z - x0) + (x0 * c1 + c0) / 2 * (z - x0) ^ 2 + (x0 * c2 + c1) / 3 * (z - x0) ^ 3)
      (0 + x0 * c0 * 1 + (x0 * c1 + c0) / 2 * (2 * (x - x0) ^ 1 * 1) + (x0 * c2 + c1) / 3 * (3 * (x - x0) ^ 2 * 1)) x :=
    h2.add ((hu.pow 3).const_mul ((x0 * c2 + c1) / 3))
  have h4 : HasDerivAt (fun z => ZF0 + x0 * c0 * (z - x0) + (x0 * c1 + c0) / 2 * (z - x0) ^ 2 + (x0 * c2 + c1) / 3 * (z - x0) ^ 3 + (x0 * c3 + c2) / 4 * (z - x0) ^ 4)
      (0 + x0 * c0 * 1 + (x0 * c1 + c0) / 2 * (2 * (x - x0) ^ 1 * 1) + (x0 * c2 + c1) / 3 * (3 * (x - x0) ^ 2 * 1) + (x0 * c3 + c2) / 4 * (4 * (x - x0) ^ 3 * 1)) x :=
    h3.add ((hu.pow 4).const_mul ((x0 * c3 + c2) / 4))
  have h5 : HasDerivAt (fun z => ZF0 + x0 * c0 * (z - x0) + (x0 * c1 + c0) / 2 * (z - x0) ^ 2 + (x0 * c2 + c1) / 3 * (z - x0) ^ 3 + (x0 * c3 + c2) / 4 * (z - x0) ^ 4 + c3 / 5 * (z - x0) ^ 5)
      (0 + x0 * c0 * 1 + (x0 * c1 + c0) / 2 * (2 * (x - x0) ^ 1 * 1) + (x0 * c2 + c1) / 3 * (3 * (x - x0) ^ 2 * 1) + (x0 * c3 + c2) / 4 * (4 * (x - x0) ^ 3 * 1) + c3 / 5 * (5 * (x - x0) ^ 4 * 1)) x :=
    h4.add ((hu.pow 5).const_mul (c3 / 5))
  have heq : 0 + x0 * c0 * 1 + (x0 * c1 + c0) / 2 * (2 * (x - x0) ^ 1 * 1) +
      (x0 * c2 + c1) / 3 * (3 * (x - x0) ^ 2 * 1) + (x0 * c3 + c2) / 4 * (4 * (x - x0) ^ 3 * 1) +
      c3 / 5 * (5 * (x - x0) ^ 4 * 1) =
      x * (F0 + h0 * (x - x0) + (s / 2) * (x - x0) ^ 2) * (h0 + s * (x - x0)) := by
    simp only [c0, c1, c2, c3]; ring
  rw [← heq]
  exact h5

/-- `Zf0` integrates `z * g0 z` on every segment `[a, b]` inside `[0, 1]`. -/
lemma integral_zg0_zero_to (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..x, z * g0 z) = Zf0 x := by
  have hi : ∀ a b, IntervalIntegrable (fun z => z * g0 z) volume a b :=
    fun a b => (continuous_id.mul continuous_g0).intervalIntegrable a b
  have s0 : ∀ {a b : ℝ}, a ≤ k₁ → b ≤ k₁ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₀ + 0 * (z - 0))) (uIcc a b) := by
      intro z hz; dsimp only; rw [g0_eq_seg0 (le_trans hz.2 (max_le ha hb))]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 0 + 0 * h₀ * (w - 0) + (0 * 0 + h₀) / 2 * (w - 0) ^ 2 + (0 / 3) * (w - 0) ^ 3) (z * (h₀ + 0 * (z - 0))) z :=
      fun z _ => hasDerivAt_lin_zf 0 0 h₀ 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₀ + 0 * (z - 0))).intervalIntegrable a b)]
    simp only [Zf0, ha, hb, ↓reduceIte]; ring
  have s1 : ∀ {a b : ℝ}, a ∈ Icc k₁ k₂ → b ∈ Icc k₁ k₂ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₀ + s₁ * (z - k₁))) (uIcc a b) := by
      intro z hz; dsimp only; have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg1 hm.1 hm.2]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 22201 / 5000000000 + k₁ * h₀ * (w - k₁) + (k₁ * s₁ + h₀) / 2 * (w - k₁) ^ 2 + (s₁ / 3) * (w - k₁) ^ 3) (z * (h₀ + s₁ * (z - k₁))) z :=
      fun z _ => hasDerivAt_lin_zf (22201 / 5000000000) k₁ h₀ s₁ z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₀ + s₁ * (z - k₁))).intervalIntegrable a b)]
    have hZ : ∀ z ∈ Icc k₁ k₂, Zf0 z = 22201 / 5000000000 + k₁ * h₀ * (z - k₁) + (k₁ * s₁ + h₀) / 2 * (z - k₁) ^ 2 + (s₁ / 3) * (z - k₁) ^ 3 := by
      intro z hz; unfold Zf0
      by_cases h1 : z ≤ k₁
      · rw [ite_eq_left h1, le_antisymm h1 hz.1]; norm_num [h₀, k₁]
      · rw [ite_eq_right h1, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]
  have s2 : ∀ {a b : ℝ}, a ∈ Icc k₂ k₃ → b ∈ Icc k₂ k₃ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₁ + 0 * (z - k₂))) (uIcc a b) := by
      intro z hz; dsimp only; have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg2 hm.1 hm.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 1907951 / 15000000000 + k₂ * h₁ * (w - k₂) + (k₂ * 0 + h₁) / 2 * (w - k₂) ^ 2 + (0 / 3) * (w - k₂) ^ 3) (z * (h₁ + 0 * (z - k₂))) z :=
      fun z _ => hasDerivAt_lin_zf (1907951 / 15000000000) k₂ h₁ 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₁ + 0 * (z - k₂))).intervalIntegrable a b)]
    have hZ : ∀ z ∈ Icc k₂ k₃, Zf0 z = 1907951 / 15000000000 + k₂ * h₁ * (z - k₂) + (h₁ / 2) * (z - k₂) ^ 2 := by
      intro z hz; unfold Zf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₂] at *; linarith [hz.1]
      by_cases h2 : z ≤ k₂
      · rw [ite_eq_right h1, ite_eq_left h2, le_antisymm h2 hz.1]; norm_num [h₀, h₁, s₁, k₁, k₂]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; ring
  have s3 : ∀ {a b : ℝ}, a ∈ Icc k₃ k₄ → b ∈ Icc k₃ k₄ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₁ + s₃ * (z - k₃))) (uIcc a b) := by
      intro z hz; dsimp only; have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg3 hm.1 hm.2]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 217157951 / 15000000000 + k₃ * h₁ * (w - k₃) + (k₃ * s₃ + h₁) / 2 * (w - k₃) ^ 2 + (s₃ / 3) * (w - k₃) ^ 3) (z * (h₁ + s₃ * (z - k₃))) z :=
      fun z _ => hasDerivAt_lin_zf (217157951 / 15000000000) k₃ h₁ s₃ z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₁ + s₃ * (z - k₃))).intervalIntegrable a b)]
    have hZ : ∀ z ∈ Icc k₃ k₄, Zf0 z = 217157951 / 15000000000 + k₃ * h₁ * (z - k₃) + (k₃ * s₃ + h₁) / 2 * (z - k₃) ^ 2 + (s₃ / 3) * (z - k₃) ^ 3 := by
      intro z hz; unfold Zf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₃] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₃] at *; linarith [hz.1]
      by_cases h3 : z ≤ k₃
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, le_antisymm h3 hz.1]; norm_num [h₁, k₂, k₃]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]
  have s4 : ∀ {a b : ℝ}, a ∈ Icc k₄ k₅ → b ∈ Icc k₄ k₅ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₀ + 0 * (z - k₄))) (uIcc a b) := by
      intro z hz; dsimp only; have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg4 hm.1 hm.2]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 73207551 / 5000000000 + k₄ * h₀ * (w - k₄) + (k₄ * 0 + h₀) / 2 * (w - k₄) ^ 2 + (0 / 3) * (w - k₄) ^ 3) (z * (h₀ + 0 * (z - k₄))) z :=
      fun z _ => hasDerivAt_lin_zf (73207551 / 5000000000) k₄ h₀ 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₀ + 0 * (z - k₄))).intervalIntegrable a b)]
    have hZ : ∀ z ∈ Icc k₄ k₅, Zf0 z = 73207551 / 5000000000 + k₄ * h₀ * (z - k₄) + (h₀ / 2) * (z - k₄) ^ 2 := by
      intro z hz; unfold Zf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₄] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₄] at *; linarith [hz.1]
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₄] at *; linarith [hz.1]
      by_cases h4 : z ≤ k₄
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, le_antisymm h4 hz.1]; norm_num [h₀, h₁, s₃, k₃, k₄]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; ring
  have s5 : ∀ {a b : ℝ}, a ∈ Icc k₅ k₆ → b ∈ Icc k₅ k₆ → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₀ + s₅ * (z - k₅))) (uIcc a b) := by
      intro z hz; dsimp only; have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg5 hm.1 hm.2]
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 73406271 / 5000000000 + k₅ * h₀ * (w - k₅) + (k₅ * s₅ + h₀) / 2 * (w - k₅) ^ 2 + (s₅ / 3) * (w - k₅) ^ 3) (z * (h₀ + s₅ * (z - k₅))) z :=
      fun z _ => hasDerivAt_lin_zf (73406271 / 5000000000) k₅ h₀ s₅ z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₀ + s₅ * (z - k₅))).intervalIntegrable a b)]
    have hZ : ∀ z ∈ Icc k₅ k₆, Zf0 z = 73406271 / 5000000000 + k₅ * h₀ * (z - k₅) + (k₅ * s₅ + h₀) / 2 * (z - k₅) ^ 2 + (s₅ / 3) * (z - k₅) ^ 3 := by
      intro z hz; unfold Zf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₅] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₅] at *; linarith [hz.1]
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₅] at *; linarith [hz.1]
      have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₅] at *; linarith [hz.1]
      by_cases h5 : z ≤ k₅
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, le_antisymm h5 hz.1]; norm_num [h₀, k₄, k₅]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]
  have s6 : ∀ {a b : ℝ}, k₆ ≤ a → k₆ ≤ b → (∫ z in a..b, z * g0 z) = Zf0 b - Zf0 a := by
    intro a b ha hb
    have heq : EqOn (fun z => z * g0 z) (fun z => z * (h₂ + 0 * (z - k₆))) (uIcc a b) := by
      intro z hz; dsimp only; rw [g0_eq_seg6 (le_trans (le_min ha hb) hz.1)]; ring
    rw [intervalIntegral.integral_congr heq]
    have hd : ∀ z ∈ uIcc a b, HasDerivAt (fun w => 954720281 / 15000000000 + k₆ * h₂ * (w - k₆) + (k₆ * 0 + h₂) / 2 * (w - k₆) ^ 2 + (0 / 3) * (w - k₆) ^ 3) (z * (h₂ + 0 * (z - k₆))) z :=
      fun z _ => hasDerivAt_lin_zf (954720281 / 15000000000) k₆ h₂ 0 z
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun z => z * (h₂ + 0 * (z - k₆))).intervalIntegrable a b)]
    have hZ : ∀ z, k₆ ≤ z → Zf0 z = 954720281 / 15000000000 + k₆ * h₂ * (z - k₆) + (h₂ / 2) * (z - k₆) ^ 2 := by
      intro z hz; unfold Zf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₆] at *; linarith
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₆] at *; linarith
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₆] at *; linarith
      have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₆] at *; linarith
      have h5 : ¬ z ≤ k₅ := by norm_num [k₅, k₆] at *; linarith
      by_cases h6 : z ≤ k₆
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, le_antisymm h6 hz]; norm_num [h₀, h₂, s₅, k₅, k₆]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
    rw [hZ b hb, hZ a ha]; ring
  have h0 : Zf0 0 = 0 := by unfold Zf0; norm_num [k₁, h₀]
  have t0 := s0 (a := 0) (b := k₁) (by norm_num [k₁]) le_rfl
  have t1 := s1 (a := k₁) (b := k₂) ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨by norm_num [k₁, k₂], le_rfl⟩
  have t2 := s2 (a := k₂) (b := k₃) ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨by norm_num [k₂, k₃], le_rfl⟩
  have t3 := s3 (a := k₃) (b := k₄) ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨by norm_num [k₃, k₄], le_rfl⟩
  have t4 := s4 (a := k₄) (b := k₅) ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨by norm_num [k₄, k₅], le_rfl⟩
  have t5 := s5 (a := k₅) (b := k₆) ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨by norm_num [k₅, k₆], le_rfl⟩
  by_cases h1 : x ≤ k₁
  · linarith [s0 (a := 0) (b := x) (by norm_num [k₁]) h1, h0]
  push Not at h1
  by_cases h2 : x ≤ k₂
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ x), t0, s1 ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨h1.le, h2⟩, h0]; ring
  push Not at h2
  by_cases h3 : x ≤ k₃
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, s2 ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨h2.le, h3⟩, h0]; ring
  push Not at h3
  by_cases h4 : x ≤ k₄
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, s3 ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨h3.le, h4⟩, h0]; ring
  push Not at h4
  by_cases h5 : x ≤ k₅
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, t3, s4 ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨h4.le, h5⟩, h0]; ring
  push Not at h5
  by_cases h6 : x ≤ k₆
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, t3, t4, s5 ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨h5.le, h6⟩, h0]; ring
  push Not at h6
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₆) (hi k₆ x),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ k₆),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
      t0, t1, t2, t3, t4, t5, s6 le_rfl h6.le, h0]; ring

lemma intZf_f0 {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    intZf f0 x y = (Zf0 y - Zf0 x) / M := by
  unfold intZf f0
  have heq : (fun z => z * (g0 z / M)) = (fun z => (z * g0 z) / M) := by ext z; ring
  rw [heq, intervalIntegral.integral_div]
  have hi : ∀ a b, IntervalIntegrable (fun z => z * g0 z) volume a b :=
    fun a b => (continuous_id.mul continuous_g0).intervalIntegrable a b
  have := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
  rw [integral_zg0_zero_to x hx, integral_zg0_zero_to y hy] at this
  have hsub : (∫ z in x..y, z * g0 z) = Zf0 y - Zf0 x := by linarith
  rw [hsub]

/-- Helper formula for a shifted quadratic-times-linear antiderivative `∫ z G(z) g(z) dz`. -/
def zFfSeg (ZF0 x0 F0 h0 s x : ℝ) : ℝ :=
  let c0 := F0 * h0
  let c1 := F0 * s + h0 * h0
  let c2 := (3 / 2 : ℝ) * h0 * s
  let c3 := (1 / 2 : ℝ) * s * s
  let u := x - x0
  ZF0 + x0 * c0 * u + (x0 * c1 + c0) / 2 * u ^ 2 + (x0 * c2 + c1) / 3 * u ^ 3 +
    (x0 * c3 + c2) / 4 * u ^ 4 + c3 / 5 * u ^ 5

/-- Exact antiderivative `ZFf0(x) = ∫₀ˣ z G0(z) g0(z) dz` in shifted coordinates `u = x - k_i`. -/
def ZFf0 (x : ℝ) : ℝ :=
  if x ≤ k₁ then zFfSeg 0 0 0 h₀ 0 x
  else if x ≤ k₂ then zFfSeg (3307949 / 37500000000000000) k₁ (149 / 5000000) h₀ s₁ x
  else if x ≤ k₃ then zFfSeg (21705010171 / 750000000000000000) k₂ (4399 / 10000000) h₁ 0 x
  else if x ≤ k₄ then zFfSeg (235893628760171 / 750000000000000000) k₃ (414399 / 10000000) h₁ s₃ x
  else if x ≤ k₅ then zFfSeg (241025765160217 / 750000000000000000) k₄ (837 / 20000) h₀ 0 x
  else if x ≤ k₆ then zFfSeg (242274207869977 / 750000000000000000) k₅ (104769 / 2500000) h₀ s₅ x
  else zFfSeg (56244011805031 / 15625000000000000) k₆ (919077 / 10000000) h₂ 0 x

private lemma integral_zFfSeg {a b ZF0 x0 F0 h0 s : ℝ}
    (heq_g : EqOn g0 (fun z => h0 + s * (z - x0)) (uIcc a b))
    (heq_G : EqOn G0 (fun z => F0 + h0 * (z - x0) + (s / 2) * (z - x0) ^ 2) (uIcc a b)) :
    (∫ z in a..b, z * G0 z * g0 z) = zFfSeg ZF0 x0 F0 h0 s b - zFfSeg ZF0 x0 F0 h0 s a := by
  have heq : EqOn (fun z => z * G0 z * g0 z)
      (fun z => z * (F0 + h0 * (z - x0) + (s / 2) * (z - x0) ^ 2) * (h0 + s * (z - x0))) (uIcc a b) := by
    intro z hz; dsimp only; rw [heq_G hz, heq_g hz]
  rw [intervalIntegral.integral_congr heq]
  have hd : ∀ z ∈ uIcc a b, HasDerivAt (zFfSeg ZF0 x0 F0 h0 s)
      (z * (F0 + h0 * (z - x0) + (s / 2) * (z - x0) ^ 2) * (h0 + s * (z - x0))) z :=
    fun z _ => hasDerivAt_quad_zFf ZF0 x0 F0 h0 s z
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun z =>
      z * (F0 + h0 * (z - x0) + (s / 2) * (z - x0) ^ 2) * (h0 + s * (z - x0))).intervalIntegrable a b)

lemma continuous_G0 : Continuous G0 := by
  have h56 : Continuous (fun x => if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
      else 919077 / 10000000 + h₂ * (x - k₆)) := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · fun_prop
    · fun_prop
    · intro x hx; subst hx; norm_num [s₅, h₀, h₂, k₅, k₆]
  have h45 : Continuous (fun x => if x ≤ k₅ then 418500 / 10000000 + h₀ * (x - k₄) else
      if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
      else 919077 / 10000000 + h₂ * (x - k₆)) := by
    refine Continuous.if_le ?_ h56 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx; rw [ite_eq_left (by norm_num [k₅, k₆] : k₅ ≤ k₆)]; norm_num [h₀, k₄, k₅]
  have h34 : Continuous (fun x => if x ≤ k₄ then 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2 else
      if x ≤ k₅ then 418500 / 10000000 + h₀ * (x - k₄) else
      if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
      else 919077 / 10000000 + h₂ * (x - k₆)) := by
    refine Continuous.if_le ?_ h45 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx; rw [ite_eq_left (by norm_num [k₄, k₅] : k₄ ≤ k₅)]; norm_num [s₃, h₀, h₁, k₃, k₄]
  have h23 : Continuous (fun x => if x ≤ k₃ then 4399 / 10000000 + h₁ * (x - k₂) else
      if x ≤ k₄ then 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2 else
      if x ≤ k₅ then 418500 / 10000000 + h₀ * (x - k₄) else
      if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
      else 919077 / 10000000 + h₂ * (x - k₆)) := by
    refine Continuous.if_le ?_ h34 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx; rw [ite_eq_left (by norm_num [k₃, k₄] : k₃ ≤ k₄)]; norm_num [h₁, k₂, k₃]
  have h12 : Continuous (fun x => if x ≤ k₂ then 298 / 10000000 + h₀ * (x - k₁) + (s₁ / 2) * (x - k₁) ^ 2 else
      if x ≤ k₃ then 4399 / 10000000 + h₁ * (x - k₂) else
      if x ≤ k₄ then 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2 else
      if x ≤ k₅ then 418500 / 10000000 + h₀ * (x - k₄) else
      if x ≤ k₆ then 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2
      else 919077 / 10000000 + h₂ * (x - k₆)) := by
    refine Continuous.if_le ?_ h23 continuous_id continuous_const ?_
    · fun_prop
    · intro x hx; subst hx; rw [ite_eq_left (by norm_num [k₂, k₃] : k₂ ≤ k₃)]; norm_num [s₁, h₀, h₁, k₁, k₂]
  refine Continuous.if_le ?_ h12 continuous_id continuous_const ?_
  · fun_prop
  · intro x hx; subst hx; rw [ite_eq_left (by norm_num [k₁, k₂] : k₁ ≤ k₂)]; norm_num [h₀, k₁]

set_option maxHeartbeats 800000 in
lemma integral_zGg0_zero_to (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ z in (0 : ℝ)..x, z * G0 z * g0 z) = ZFf0 x := by
  have hi : ∀ a b, IntervalIntegrable (fun z => z * G0 z * g0 z) volume a b :=
    fun a b => ((continuous_id.mul continuous_G0).mul continuous_g0).intervalIntegrable a b
  have s0 : ∀ {a b : ℝ}, a ≤ k₁ → b ≤ k₁ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 0) (x0 := 0) (F0 := 0) (h0 := h₀) (s := 0)
      (fun z hz => by rw [g0_eq_seg0 (le_trans hz.2 (max_le ha hb))]; ring)
      (fun z hz => by unfold G0; rw [ite_eq_left (le_trans hz.2 (max_le ha hb))]; ring)
    simpa only [ZFf0, ha, hb, ↓reduceIte] using h
  have s1 : ∀ {a b : ℝ}, a ∈ Icc k₁ k₂ → b ∈ Icc k₁ k₂ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 3307949 / 37500000000000000) (x0 := k₁) (F0 := 149 / 5000000) (h0 := h₀) (s := s₁)
      (fun z hz => by have hm := uIcc_subset_Icc ha hb hz; exact g0_eq_seg1 hm.1 hm.2)
      (fun z hz => by
        have hm := uIcc_subset_Icc ha hb hz; unfold G0
        by_cases h1 : z ≤ k₁
        · rw [ite_eq_left h1, le_antisymm h1 hm.1]; norm_num [h₀, k₁]
        · rw [ite_eq_right h1, ite_eq_left hm.2]; norm_num)
    have hZ : ∀ z ∈ Icc k₁ k₂, ZFf0 z = zFfSeg (3307949 / 37500000000000000) k₁ (149 / 5000000) h₀ s₁ z := by
      intro z hz; unfold ZFf0
      by_cases h1 : z ≤ k₁
      · rw [ite_eq_left h1, le_antisymm h1 hz.1]; unfold zFfSeg; norm_num [h₀, k₁]
      · rw [ite_eq_right h1, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; exact h
  have s2 : ∀ {a b : ℝ}, a ∈ Icc k₂ k₃ → b ∈ Icc k₂ k₃ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 21705010171 / 750000000000000000) (x0 := k₂) (F0 := 4399 / 10000000) (h0 := h₁) (s := 0)
      (fun z hz => by have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg2 hm.1 hm.2]; ring)
      (fun z hz => by
        have hm := uIcc_subset_Icc ha hb hz; unfold G0
        have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₂] at *; linarith [hm.1]
        by_cases h2 : z ≤ k₂
        · rw [ite_eq_right h1, ite_eq_left h2, le_antisymm h2 hm.1]; norm_num [h₀, h₁, s₁, k₁, k₂]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hm.2]; ring)
    have hZ : ∀ z ∈ Icc k₂ k₃, ZFf0 z = zFfSeg (21705010171 / 750000000000000000) k₂ (4399 / 10000000) h₁ 0 z := by
      intro z hz; unfold ZFf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₂] at *; linarith [hz.1]
      by_cases h2 : z ≤ k₂
      · rw [ite_eq_right h1, ite_eq_left h2, le_antisymm h2 hz.1]; unfold zFfSeg; norm_num [h₀, h₁, s₁, k₁, k₂]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; exact h
  have s3 : ∀ {a b : ℝ}, a ∈ Icc k₃ k₄ → b ∈ Icc k₃ k₄ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 235893628760171 / 750000000000000000) (x0 := k₃) (F0 := 414399 / 10000000) (h0 := h₁) (s := s₃)
      (fun z hz => by have hm := uIcc_subset_Icc ha hb hz; exact g0_eq_seg3 hm.1 hm.2)
      (fun z hz => by
        have hm := uIcc_subset_Icc ha hb hz; unfold G0
        have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₃] at *; linarith [hm.1]
        have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₃] at *; linarith [hm.1]
        by_cases h3 : z ≤ k₃
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, le_antisymm h3 hm.1]; norm_num [h₁, k₂, k₃]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hm.2])
    have hZ : ∀ z ∈ Icc k₃ k₄, ZFf0 z = zFfSeg (235893628760171 / 750000000000000000) k₃ (414399 / 10000000) h₁ s₃ z := by
      intro z hz; unfold ZFf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₃] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₃] at *; linarith [hz.1]
      by_cases h3 : z ≤ k₃
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, le_antisymm h3 hz.1]; unfold zFfSeg; norm_num [h₁, k₂, k₃]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; exact h
  have s4 : ∀ {a b : ℝ}, a ∈ Icc k₄ k₅ → b ∈ Icc k₄ k₅ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 241025765160217 / 750000000000000000) (x0 := k₄) (F0 := 837 / 20000) (h0 := h₀) (s := 0)
      (fun z hz => by have hm := uIcc_subset_Icc ha hb hz; rw [g0_eq_seg4 hm.1 hm.2]; ring)
      (fun z hz => by
        have hm := uIcc_subset_Icc ha hb hz; unfold G0
        have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₄] at *; linarith [hm.1]
        have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₄] at *; linarith [hm.1]
        have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₄] at *; linarith [hm.1]
        by_cases h4 : z ≤ k₄
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, le_antisymm h4 hm.1]; norm_num [h₀, h₁, s₃, k₃, k₄]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hm.2]; norm_num)
    have hZ : ∀ z ∈ Icc k₄ k₅, ZFf0 z = zFfSeg (241025765160217 / 750000000000000000) k₄ (837 / 20000) h₀ 0 z := by
      intro z hz; unfold ZFf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₄] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₄] at *; linarith [hz.1]
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₄] at *; linarith [hz.1]
      by_cases h4 : z ≤ k₄
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, le_antisymm h4 hz.1]; unfold zFfSeg; norm_num [h₀, h₁, s₃, k₃, k₄]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; exact h
  have s5 : ∀ {a b : ℝ}, a ∈ Icc k₅ k₆ → b ∈ Icc k₅ k₆ → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 242274207869977 / 750000000000000000) (x0 := k₅) (F0 := 104769 / 2500000) (h0 := h₀) (s := s₅)
      (fun z hz => by have hm := uIcc_subset_Icc ha hb hz; exact g0_eq_seg5 hm.1 hm.2)
      (fun z hz => by
        have hm := uIcc_subset_Icc ha hb hz; unfold G0
        have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₅] at *; linarith [hm.1]
        have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₅] at *; linarith [hm.1]
        have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₅] at *; linarith [hm.1]
        have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₅] at *; linarith [hm.1]
        by_cases h5 : z ≤ k₅
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, le_antisymm h5 hm.1]; norm_num [h₀, k₄, k₅]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hm.2]; norm_num)
    have hZ : ∀ z ∈ Icc k₅ k₆, ZFf0 z = zFfSeg (242274207869977 / 750000000000000000) k₅ (104769 / 2500000) h₀ s₅ z := by
      intro z hz; unfold ZFf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₅] at *; linarith [hz.1]
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₅] at *; linarith [hz.1]
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₅] at *; linarith [hz.1]
      have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₅] at *; linarith [hz.1]
      by_cases h5 : z ≤ k₅
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left h5, le_antisymm h5 hz.1]; unfold zFfSeg; norm_num [h₀, k₄, k₅]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hz.2]
    rw [hZ b hb, hZ a ha]; exact h
  have s6 : ∀ {a b : ℝ}, k₆ ≤ a → k₆ ≤ b → (∫ z in a..b, z * G0 z * g0 z) = ZFf0 b - ZFf0 a := by
    intro a b ha hb
    have h := integral_zFfSeg (ZF0 := 56244011805031 / 15625000000000000) (x0 := k₆) (F0 := 919077 / 10000000) (h0 := h₂) (s := 0)
      (fun z hz => by rw [g0_eq_seg6 (le_trans (le_min ha hb) hz.1)]; ring)
      (fun z hz => by
        have hzk := le_trans (le_min ha hb) hz.1; unfold G0
        have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₆] at *; linarith
        have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₆] at *; linarith
        have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₆] at *; linarith
        have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₆] at *; linarith
        have h5 : ¬ z ≤ k₅ := by norm_num [k₅, k₆] at *; linarith
        by_cases h6 : z ≤ k₆
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, le_antisymm h6 hzk]; norm_num [h₀, h₂, s₅, k₅, k₆]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]; ring)
    have hZ : ∀ z, k₆ ≤ z → ZFf0 z = zFfSeg (56244011805031 / 15625000000000000) k₆ (919077 / 10000000) h₂ 0 z := by
      intro z hz; unfold ZFf0
      have h1 : ¬ z ≤ k₁ := by norm_num [k₁, k₆] at *; linarith
      have h2 : ¬ z ≤ k₂ := by norm_num [k₂, k₆] at *; linarith
      have h3 : ¬ z ≤ k₃ := by norm_num [k₃, k₆] at *; linarith
      have h4 : ¬ z ≤ k₄ := by norm_num [k₄, k₆] at *; linarith
      have h5 : ¬ z ≤ k₅ := by norm_num [k₅, k₆] at *; linarith
      by_cases h6 : z ≤ k₆
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left h6, le_antisymm h6 hz]; unfold zFfSeg; norm_num [h₀, h₂, s₅, k₅, k₆]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]
    rw [hZ b hb, hZ a ha]; exact h
  have h0 : ZFf0 0 = 0 := by unfold ZFf0 zFfSeg; norm_num [k₁, h₀]
  have t0 := s0 (a := 0) (b := k₁) (by norm_num [k₁]) le_rfl
  have t1 := s1 (a := k₁) (b := k₂) ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨by norm_num [k₁, k₂], le_rfl⟩
  have t2 := s2 (a := k₂) (b := k₃) ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨by norm_num [k₂, k₃], le_rfl⟩
  have t3 := s3 (a := k₃) (b := k₄) ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨by norm_num [k₃, k₄], le_rfl⟩
  have t4 := s4 (a := k₄) (b := k₅) ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨by norm_num [k₄, k₅], le_rfl⟩
  have t5 := s5 (a := k₅) (b := k₆) ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨by norm_num [k₅, k₆], le_rfl⟩
  by_cases h1 : x ≤ k₁
  · linarith [s0 (a := 0) (b := x) (by norm_num [k₁]) h1, h0]
  push Not at h1
  by_cases h2 : x ≤ k₂
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ x), t0, s1 ⟨le_rfl, by norm_num [k₁, k₂]⟩ ⟨h1.le, h2⟩, h0]; ring
  push Not at h2
  by_cases h3 : x ≤ k₃
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, s2 ⟨le_rfl, by norm_num [k₂, k₃]⟩ ⟨h2.le, h3⟩, h0]; ring
  push Not at h3
  by_cases h4 : x ≤ k₄
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, s3 ⟨le_rfl, by norm_num [k₃, k₄]⟩ ⟨h3.le, h4⟩, h0]; ring
  push Not at h4
  by_cases h5 : x ≤ k₅
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, t3, s4 ⟨le_rfl, by norm_num [k₄, k₅]⟩ ⟨h4.le, h5⟩, h0]; ring
  push Not at h5
  by_cases h6 : x ≤ k₆
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ x),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
        ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
        t0, t1, t2, t3, t4, s5 ⟨le_rfl, by norm_num [k₅, k₆]⟩ ⟨h5.le, h6⟩, h0]; ring
  push Not at h6
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₆) (hi k₆ x),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₅) (hi k₅ k₆),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₄) (hi k₄ k₅),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₃) (hi k₃ k₄),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₂) (hi k₂ k₃),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 k₁) (hi k₁ k₂),
      t0, t1, t2, t3, t4, t5, s6 le_rfl h6.le, h0]; ring

lemma intZ1mFf_f0 {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    intZ1mFf f0 x y = (Zf0 y - Zf0 x) / M - (ZFf0 y - ZFf0 x) / (M * M) := by
  unfold intZ1mFf
  have heq : EqOn (fun z => z * (1 - cdf f0 z) * f0 z)
      (fun z => (z * g0 z) / M - (z * G0 z * g0 z) / (M * M)) (uIcc x y) := by
    intro z hz; dsimp only
    rw [cdf_f0 z (uIcc_subset_Icc hx hy hz)]
    unfold f0; have hM : M ≠ 0 := M_pos.ne'; field_simp
  rw [intervalIntegral.integral_congr heq]
  have hi1 : IntervalIntegrable (fun z => (z * g0 z) / M) volume x y :=
    ((continuous_id.mul continuous_g0).div_const M).intervalIntegrable x y
  have hi2 : IntervalIntegrable (fun z => (z * G0 z * g0 z) / (M * M)) volume x y :=
    (((continuous_id.mul continuous_G0).mul continuous_g0).div_const (M * M)).intervalIntegrable x y
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div, intervalIntegral.integral_div]
  have hi_zg : ∀ a b, IntervalIntegrable (fun z => z * g0 z) volume a b :=
    fun a b => (continuous_id.mul continuous_g0).intervalIntegrable a b
  have hi_zGg : ∀ a b, IntervalIntegrable (fun z => z * G0 z * g0 z) volume a b :=
    fun a b => ((continuous_id.mul continuous_G0).mul continuous_g0).intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi_zg 0 x) (hi_zg x y)
  rw [integral_zg0_zero_to x hx, integral_zg0_zero_to y hy] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi_zGg 0 x) (hi_zGg x y)
  rw [integral_zGg0_zero_to x hx, integral_zGg0_zero_to y hy] at h2
  have hs1 : (∫ z in x..y, z * g0 z) = Zf0 y - Zf0 x := by linarith
  have hs2 : (∫ z in x..y, z * G0 z * g0 z) = ZFf0 y - ZFf0 x := by linarith
  rw [hs1, hs2]

/-! ## 5. Exact closed-form formulas and cutoff monotonicity -/

lemma indiff_f0 {r₁ r₂ t : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    indiff f0 r₁ r₂ t =
      (G0 r₁ / M + (1 - G0 t / M) / 2) * r₁ + (Zf0 t - Zf0 r₁) / M -
        (1 - (1 - G0 t / M) / 2) * r₂ := by
  unfold indiff
  rw [cdf_f0 r₁ hr1, cdf_f0 t ht, intZf_f0 hr1 ht]

lemma R₂Ord_f0_lt {r₁ r₂ t : ℝ} (h12 : r₁ < r₂) (ht : t ∈ Icc (0 : ℝ) 1) :
    R₂Ord f0 r₁ r₂ t =
      let p := 1 - G0 t / M
      p * (1 - p / 2) * r₂ +
        (1 / 2 : ℝ) * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) := by
  unfold R₂Ord
  rw [ite_eq_right h12.ne, cdf_f0 t ht, intZ1mFf_f0 ht ⟨by norm_num, le_rfl⟩]

lemma R₁Ord_f0_lt {r₁ r₂ t : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) 1) (h12 : r₁ < r₂) (ht : t ∈ Icc (0 : ℝ) 1) :
    R₁Ord f0 r₁ r₂ t =
      let p := 1 - G0 t / M
      let F₀ := G0 r₁ / M
      2 * (1 - F₀ - p / 2) * (F₀ + p / 2) * r₁ +
        2 * ((1 - p / 2) * ((Zf0 t - Zf0 r₁) / M) - (ZFf0 t - ZFf0 r₁) / (M * M)) +
        (1 / 2 : ℝ) * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) := by
  unfold R₁Ord
  rw [ite_eq_right h12.ne, cdf_f0 r₁ hr1, cdf_f0 t ht, intZ1mFf_f0 ht ⟨by norm_num, le_rfl⟩]
  have heq : EqOn (fun z => z * (1 - (1 - G0 t / M) / 2 - cdf f0 z) * f0 z)
      (fun z => (1 - (1 - G0 t / M) / 2) * ((z * g0 z) / M) - (z * G0 z * g0 z) / (M * M)) (uIcc r₁ t) := by
    intro z hz; dsimp only
    rw [cdf_f0 z (uIcc_subset_Icc hr1 ht hz)]
    unfold f0; have hM : M ≠ 0 := M_pos.ne'; field_simp
  rw [intervalIntegral.integral_congr heq]
  have hi1 : IntervalIntegrable (fun z => (1 - (1 - G0 t / M) / 2) * ((z * g0 z) / M)) volume r₁ t :=
    (((continuous_id.mul continuous_g0).div_const M).const_mul _).intervalIntegrable r₁ t
  have hi2 : IntervalIntegrable (fun z => (z * G0 z * g0 z) / (M * M)) volume r₁ t :=
    (((continuous_id.mul continuous_G0).mul continuous_g0).div_const (M * M)).intervalIntegrable r₁ t
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral.integral_div]
  have hi_zg : ∀ a b, IntervalIntegrable (fun z => z * g0 z) volume a b :=
    fun a b => (continuous_id.mul continuous_g0).intervalIntegrable a b
  have hi_zGg : ∀ a b, IntervalIntegrable (fun z => z * G0 z * g0 z) volume a b :=
    fun a b => ((continuous_id.mul continuous_G0).mul continuous_g0).intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi_zg 0 r₁) (hi_zg r₁ t)
  rw [integral_zg0_zero_to r₁ hr1, integral_zg0_zero_to t ht] at h1
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi_zGg 0 r₁) (hi_zGg r₁ t)
  rw [integral_zGg0_zero_to r₁ hr1, integral_zGg0_zero_to t ht] at h2
  have hs1 : (∫ z in r₁..t, z * g0 z) = Zf0 t - Zf0 r₁ := by linarith
  have hs2 : (∫ z in r₁..t, z * G0 z * g0 z) = ZFf0 t - ZFf0 r₁ := by linarith
  rw [hs1, hs2]

lemma R_tie_f0 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    R₁Ord f0 r r r =
      (1 / 2 : ℝ) * (1 - (G0 r / M) * (G0 r / M)) * r +
        (1 / 2 : ℝ) * ((Zf0 1 - Zf0 r) / M - (ZFf0 1 - ZFf0 r) / (M * M)) := by
  unfold R₁Ord
  rw [ite_eq_left rfl, cdf_f0 r hr, intZ1mFf_f0 hr ⟨by norm_num, le_rfl⟩]

lemma R₂_tie_f0 {r : ℝ} (_hr : r ∈ Icc (0 : ℝ) 1) :
    R₂Ord f0 r r r = R₁Ord f0 r r r := by
  unfold R₂Ord R₁Ord; rw [ite_eq_left rfl, ite_eq_left rfl]

/-- Cutoff monotonicity in `r₂`: raising the higher reserve price weakly raises the cutoff `t`. -/
lemma cutoff_mono_r2 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ r₂' t t' : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (h22 : r₂ < r₂') (hr2' : r₂' ≤ 1)
    (ht : IsCutoff f r₁ r₂ t) (ht' : IsCutoff f r₁ r₂' t') : t ≤ t' := by
  have hr2 : r₂ ≤ 1 := by linarith
  unfold IsCutoff at ht ht'
  rw [ite_eq_right h12.ne, ite_eq_right (by linarith : r₂ ≠ 1)] at ht
  rw [ite_eq_right (by linarith : r₁ ≠ r₂')] at ht'
  by_cases htop : r₂' = 1
  · rw [ite_eq_left htop] at ht'; rw [ht']
    rcases ht with ⟨hm, _⟩ | ⟨he, _⟩
    · exact hm.2.le
    · rw [he]
  · rw [ite_eq_right htop] at ht'
    rcases ht' with ⟨hm', hz'⟩ | ⟨he', _⟩
    · rcases ht with ⟨hm, hz⟩ | ⟨he, hle⟩
      · by_contra hcon; push Not at hcon
        have hF_le : cdf f t' ≤ 1 := by
          have htot : cdf f t' + ∫ z in t'..1, f z = 1 := by
            unfold cdf
            rw [intervalIntegral.integral_add_adjacent_intervals
              ((hf.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by linarith [hm'.1], hm'.2.le⟩)).intervalIntegrable)
              ((hf.1.mono (uIcc_subset_Icc ⟨by linarith [hm'.1], hm'.2.le⟩ ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
            exact hf.2.2
          have hnn : 0 ≤ ∫ z in t'..1, f z :=
            intervalIntegral.integral_nonneg hm'.2.le (fun z hz => (hf.2.1 z ⟨by linarith [hm'.1, hz.1], hz.2⟩).le)
          linarith
        have hF_nn : 0 ≤ cdf f t' :=
          intervalIntegral.integral_nonneg (by linarith [hm'.1] : 0 ≤ t')
            (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hm'.2, hz.2]⟩).le)
        have hlt_ind : indiff f r₁ r₂' t' < indiff f r₁ r₂ t' := by
          unfold indiff; dsimp only; nlinarith
        have hmono := indiff_strictMonoOn hf hr1 h12 hr2
        have hstep : indiff f r₁ r₂ t' < indiff f r₁ r₂ t := hmono ⟨by linarith [hm'.1], hm'.2.le⟩ ⟨hm.1.le, hm.2.le⟩ hcon
        linarith
      · exfalso
        have hF1 : cdf f 1 = 1 := hf.2.2
        have hlt_ind : indiff f r₁ r₂' 1 < indiff f r₁ r₂ 1 := by
          unfold indiff; dsimp only; rw [hF1]; nlinarith
        have hmono := indiff_strictMonoOn hf hr1 (by linarith : r₁ < r₂') hr2'
        have hstep := hmono ⟨hm'.1.le, hm'.2.le⟩ ⟨hr2', le_rfl⟩ hm'.2
        linarith
    · rw [he']
      rcases ht with ⟨hm, _⟩ | ⟨he, _⟩
      · exact hm.2.le
      · rw [he]

/-- Cutoff antitonicity in `r₁`: raising the lower reserve price weakly lowers the cutoff `t`. -/
lemma cutoff_anti_r1 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₁' r₂ t t' : ℝ} (hr1 : 0 ≤ r₁) (h11 : r₁ < r₁') (h12 : r₁' < r₂) (hr2 : r₂ ≤ 1)
    (ht : IsCutoff f r₁ r₂ t) (ht' : IsCutoff f r₁' r₂ t') : t' ≤ t := by
  unfold IsCutoff at ht ht'
  by_cases htop : r₂ = 1
  · rw [ite_eq_right (by linarith : r₁ ≠ r₂), ite_eq_left htop] at ht
    rw [ite_eq_right h12.ne, ite_eq_left htop] at ht'
    rw [ht, ht']
  · rw [ite_eq_right (by linarith : r₁ ≠ r₂), ite_eq_right htop] at ht
    rw [ite_eq_right h12.ne, ite_eq_right htop] at ht'
    rcases ht with ⟨hm, hz⟩ | ⟨he, _⟩
    · rcases ht' with ⟨hm', hz'⟩ | ⟨he', hle'⟩
      · by_contra hcon; push Not at hcon
        -- indiff f r₁ r₂ t < indiff f r₁' r₂ t
        have hinc : indiff f r₁ r₂ t < indiff f r₁' r₂ t := by
          unfold indiff intZf
          have hfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable f volume u v :=
            fun u v hu hv => (hf.1.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
          have hzfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable (fun z => z * f z) volume u v :=
            fun u v hu hv => ((continuous_id.continuousOn.mul hf.1).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
          have hr10 : r₁ ∈ Icc 0 1 := ⟨hr1, by linarith⟩
          have hr1'0 : r₁' ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
          have ht0 : t ∈ Icc 0 1 := ⟨by linarith [hm.1], hm.2.le⟩
          have hF_split : cdf f r₁' - cdf f r₁ = ∫ z in r₁..r₁', f z := by
            unfold cdf
            have := intervalIntegral.integral_add_adjacent_intervals
              (hfi 0 r₁ ⟨le_rfl, by norm_num⟩ hr10) (hfi r₁ r₁' hr10 hr1'0)
            linarith
          have hZ_split : (∫ z in r₁..t, z * f z) - (∫ z in r₁'..t, z * f z) = ∫ z in r₁..r₁', z * f z := by
            have := intervalIntegral.integral_add_adjacent_intervals (hzfi r₁ r₁' hr10 hr1'0) (hzfi r₁' t hr1'0 ht0)
            linarith
          have hZ_le : (∫ z in r₁..r₁', z * f z) ≤ r₁' * ∫ z in r₁..r₁', f z := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on h11.le (hzfi r₁ r₁' hr10 hr1'0)
              ((hfi r₁ r₁' hr10 hr1'0).const_mul r₁') ?_
            intro z hz
            exact mul_le_mul_of_nonneg_right hz.2 (hf.2.1 z ⟨by linarith [hr1, hz.1], by linarith [hr1'0.2, hz.2]⟩).le
          have hF_nn : 0 ≤ cdf f r₁ :=
            intervalIntegral.integral_nonneg hr1 (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hr10.2, hz.2]⟩).le)
          have hF_lt : cdf f t < 1 := by
            have htot : cdf f t + ∫ z in t..1, f z = 1 := by
              unfold cdf
              rw [intervalIntegral.integral_add_adjacent_intervals
                (hfi 0 t ⟨le_rfl, by norm_num⟩ ht0) (hfi t 1 ht0 ⟨by norm_num, le_rfl⟩)]
              exact hf.2.2
            have hpos : 0 < ∫ z in t..1, f z :=
              intervalIntegral.integral_pos hm.2 (hf.1.mono (Icc_subset_Icc ht0.1 le_rfl))
                (fun z hz => (hf.2.1 z ⟨by linarith [ht0.1, hz.1], hz.2⟩).le)
                ⟨(t + 1) / 2, ⟨by linarith [hm.2], by linarith [hm.2]⟩, hf.2.1 _ ⟨by linarith [ht0.1, hm.2], by linarith [hm.2]⟩⟩
            linarith
          dsimp only; nlinarith
        have hmono := indiff_strictMonoOn hf (by linarith : 0 ≤ r₁') h12 hr2
        have hstep := hmono ⟨hm.1.le, hm.2.le⟩ ⟨hm'.1.le, hm'.2.le⟩ hcon
        linarith
      · exfalso
        have hinc : indiff f r₁ r₂ t < indiff f r₁' r₂ t := by
          unfold indiff intZf
          have hfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable f volume u v :=
            fun u v hu hv => (hf.1.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
          have hzfi : ∀ u v, u ∈ Icc 0 1 → v ∈ Icc 0 1 → IntervalIntegrable (fun z => z * f z) volume u v :=
            fun u v hu hv => ((continuous_id.continuousOn.mul hf.1).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
          have hr10 : r₁ ∈ Icc 0 1 := ⟨hr1, by linarith⟩
          have hr1'0 : r₁' ∈ Icc 0 1 := ⟨by linarith, by linarith⟩
          have ht0 : t ∈ Icc 0 1 := ⟨by linarith [hm.1], hm.2.le⟩
          have hF_split : cdf f r₁' - cdf f r₁ = ∫ z in r₁..r₁', f z := by
            unfold cdf
            have := intervalIntegral.integral_add_adjacent_intervals
              (hfi 0 r₁ ⟨le_rfl, by norm_num⟩ hr10) (hfi r₁ r₁' hr10 hr1'0)
            linarith
          have hZ_split : (∫ z in r₁..t, z * f z) - (∫ z in r₁'..t, z * f z) = ∫ z in r₁..r₁', z * f z := by
            have := intervalIntegral.integral_add_adjacent_intervals (hzfi r₁ r₁' hr10 hr1'0) (hzfi r₁' t hr1'0 ht0)
            linarith
          have hZ_le : (∫ z in r₁..r₁', z * f z) ≤ r₁' * ∫ z in r₁..r₁', f z := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_mono_on h11.le (hzfi r₁ r₁' hr10 hr1'0)
              ((hfi r₁ r₁' hr10 hr1'0).const_mul r₁') ?_
            intro z hz
            exact mul_le_mul_of_nonneg_right hz.2 (hf.2.1 z ⟨by linarith [hr1, hz.1], by linarith [hr1'0.2, hz.2]⟩).le
          have hF_nn : 0 ≤ cdf f r₁ :=
            intervalIntegral.integral_nonneg hr1 (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hr10.2, hz.2]⟩).le)
          have hF_lt : cdf f t < 1 := by
            have htot : cdf f t + ∫ z in t..1, f z = 1 := by
              unfold cdf
              rw [intervalIntegral.integral_add_adjacent_intervals
                (hfi 0 t ⟨le_rfl, by norm_num⟩ ht0) (hfi t 1 ht0 ⟨by norm_num, le_rfl⟩)]
              exact hf.2.2
            have hpos : 0 < ∫ z in t..1, f z :=
              intervalIntegral.integral_pos hm.2 (hf.1.mono (Icc_subset_Icc ht0.1 le_rfl))
                (fun z hz => (hf.2.1 z ⟨by linarith [ht0.1, hz.1], hz.2⟩).le)
                ⟨(t + 1) / 2, ⟨by linarith [hm.2], by linarith [hm.2]⟩, hf.2.1 _ ⟨by linarith [ht0.1, hm.2], by linarith [hm.2]⟩⟩
            linarith
          dsimp only; nlinarith
        have hmono := indiff_strictMonoOn hf (by linarith : 0 ≤ r₁') h12 hr2
        have hstep := hmono ⟨hm.1.le, hm.2.le⟩ ⟨hr2, le_rfl⟩ hm.2
        linarith
    · rw [he]
      rcases ht' with ⟨hm', _⟩ | ⟨he', _⟩
      · exact hm'.2.le
      · rw [he']

/-! ## 6. Exact revenue derivatives (chain rule via `indiff = 0`) -/

/-- The cutoff `t(r)` is defined via `Classical.choose (isCutoff_exists hf ...)`. -/
def cutoffOf (f : ℝ → ℝ) (hf : ValidDensity f) (r₁ r₂ : ℝ)
    (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) : ℝ :=
  (isCutoff_exists hf hr1 h12 hr2).choose

lemma cutoffOf_spec {f : ℝ → ℝ} (hf : ValidDensity f) {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) :
    IsCutoff f r₁ r₂ (cutoffOf f hf r₁ r₂ hr1 h12 hr2) :=
  (isCutoff_exists hf hr1 h12 hr2).choose_spec

lemma cutoffOf_eq_of_isCutoff {f : ℝ → ℝ} (hf : ValidDensity f) {r₁ r₂ t : ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1) (ht : IsCutoff f r₁ r₂ t) :
    cutoffOf f hf r₁ r₂ hr1 h12 hr2 = t :=
  isCutoff_unique hf hr1 h12 hr2 (cutoffOf_spec hf hr1 h12 hr2) ht

/-- Seller 2's FOC numerator (same sign as `∂R₂/∂r₂` when `r₁ < r₂` and `t ∈ (r₂, 1)`). -/
def foc2Val (f : ℝ → ℝ) (r₁ t : ℝ) : ℝ :=
  let p := 1 - cdf f t
  (1 / 2 : ℝ) * p * t - (cdf f r₁ + p) * r₁ - intZf f r₁ t

/-- Seller 1's FOC numerator (same sign as `∂R₁/∂r₁` when `r₁ < r₂` and `t ∈ (r₂, 1)`). -/
def foc1Val (f : ℝ → ℝ) (r₁ r₂ t : ℝ) : ℝ :=
  let p := 1 - cdf f t
  let q₁ := cdf f r₁ + p / 2
  let D := t - (r₁ + r₂) / 2
  2 * (1 - q₁) * D - 2 * r₁ * f r₁ * D + (1 - 2 * q₁) * r₁ - (1 / 2 : ℝ) * p * t - intZf f r₁ t

/-- Clean helper: derivative of `u ↦ ∫_a^u g(z) dz` for `g` continuous on `[0, 1]` and `x ∈ (0, 1)`. -/
private lemma hasDerivAt_integral_Ioo {g : ℝ → ℝ} {a x : ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (ha : a ∈ Icc 0 1) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun u => ∫ z in a..u, g z) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (uIcc_subset_Icc ha ⟨hx.1.le, hx.2.le⟩)).intervalIntegrable)
    ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hg.continuousAt (Icc_mem_nhds hx.1 hx.2))

/-- Algebraic derivative of `R₂Ord f r₁ r₂ (t r₂)` given `HasDerivAt t t' r₂` and `indiff = 0`. -/
lemma hasDerivAt_R₂Ord {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ t' : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_mem : t r₂ ∈ Ioo r₂ 1)
    (ht_ind : ∀ᶠ r in nhds r₂, indiff f r₁ r (t r) = 0)
    (ht_diff : HasDerivAt t t' r₂) :
    let p := 1 - cdf f (t r₂)
    let D := t r₂ - (r₁ + r₂) / 2
    HasDerivAt (fun r => R₂Ord f r₁ r (t r))
      (((1 - p / 2) / D) * foc2Val f r₁ (t r₂)) r₂ := by
  intro p D
  have hcont : ContinuousOn f (Icc 0 1) := hf.1
  have ht_oo : t r₂ ∈ Ioo 0 1 := ⟨by linarith [ht_mem.1], ht_mem.2⟩
  have hr10 : r₁ ∈ Icc 0 1 := ⟨hr1, by linarith⟩
  have hD_pos : 0 < D := by dsimp only [D]; linarith [ht_mem.1]
  have hF_deriv : HasDerivAt (cdf f) (f (t r₂)) (t r₂) :=
    hasDerivAt_integral_Ioo hcont ⟨le_rfl, by norm_num⟩ ht_oo
  have hZ_deriv : HasDerivAt (intZf f r₁) (t r₂ * f (t r₂)) (t r₂) :=
    hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul hcont) hr10 ht_oo
  have hW_deriv : HasDerivAt (fun x => intZ1mFf f x 1) (-(t r₂ * p * f (t r₂))) (t r₂) := by
    have hwc : ContinuousOn (fun z => z * (1 - cdf f z) * f z) (Icc 0 1) := by
      have hFc : ContinuousOn (cdf f) (Icc 0 1) :=
        (intervalIntegral.continuousOn_primitive_interval
          (hcont.integrableOn_Icc.mono_set (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))).mono
          (by intro x hx; rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
      exact (continuous_id.continuousOn.mul (continuousOn_const.sub hFc)).mul hcont
    have hrew : (fun x => intZ1mFf f x 1) = (fun x => -∫ z in (1 : ℝ)..x, z * (1 - cdf f z) * f z) := by
      ext x; unfold intZ1mFf; exact intervalIntegral.integral_symm 1 x
    rw [hrew]
    exact (hasDerivAt_integral_Ioo hwc ⟨by norm_num, le_rfl⟩ ht_oo).neg
  have hFt_c : HasDerivAt (fun r => cdf f (t r)) (f (t r₂) * t') r₂ := hF_deriv.comp r₂ ht_diff
  have hZt_c : HasDerivAt (fun r => intZf f r₁ (t r)) (t r₂ * f (t r₂) * t') r₂ := hZ_deriv.comp r₂ ht_diff
  have hWt_c : HasDerivAt (fun r => intZ1mFf f (t r) 1) (-(t r₂ * p * f (t r₂)) * t') r₂ := hW_deriv.comp r₂ ht_diff
  have hp_c : HasDerivAt (fun r => 1 - cdf f (t r)) (-(f (t r₂) * t')) r₂ :=
    ((hasDerivAt_const r₂ (1 : ℝ)).sub hFt_c).congr_deriv (by ring)
  have hind_d : HasDerivAt (fun r => indiff f r₁ r (t r)) (f (t r₂) * D * t' - (1 - p / 2)) r₂ := by
    have hd : HasDerivAt
        (fun r => (cdf f r₁ + (1 - cdf f (t r)) / 2) * r₁ + intZf f r₁ (t r) -
          (1 - (1 - cdf f (t r)) / 2) * r)
        ((0 + -(f (t r₂) * t') / 2) * r₁ + t r₂ * f (t r₂) * t' -
          ((0 - -(f (t r₂) * t') / 2) * r₂ + (1 - p / 2) * 1)) r₂ :=
      ((((hasDerivAt_const r₂ (cdf f r₁)).add (hp_c.div_const 2)).mul_const r₁).add hZt_c).sub
        (((hasDerivAt_const r₂ (1 : ℝ)).sub (hp_c.div_const 2)).mul (hasDerivAt_id r₂))
    exact hd.congr_deriv (by dsimp only [p, D]; ring)
  have hzero_d : f (t r₂) * D * t' - (1 - p / 2) = 0 :=
    hind_d.unique ((hasDerivAt_const r₂ (0 : ℝ)).congr_of_eventuallyEq ht_ind)
  have ht'_eq : f (t r₂) * t' = (1 - p / 2) / D := by
    have : f (t r₂) * D * t' = 1 - p / 2 := by linarith
    field_simp [hD_pos.ne']; linarith
  have hind_val : (1 - p / 2) * r₂ = (cdf f r₁ + p / 2) * r₁ + intZf f r₁ (t r₂) := by
    have h0 : indiff f r₁ r₂ (t r₂) = 0 := ht_ind.self_of_nhds
    unfold indiff at h0; dsimp only [p]; linarith
  have hR_eq : (fun r => R₂Ord f r₁ r (t r)) =ᶠ[nhds r₂]
      (fun r => (1 - cdf f (t r)) * (1 - (1 - cdf f (t r)) / 2) * r + (1 / 2 : ℝ) * intZ1mFf f (t r) 1) := by
    filter_upwards [Ioi_mem_nhds h12] with r hr
    unfold R₂Ord; rw [ite_eq_right hr.ne]
  have hR_d : HasDerivAt
      (fun r => (1 - cdf f (t r)) * (1 - (1 - cdf f (t r)) / 2) * r + (1 / 2 : ℝ) * intZ1mFf f (t r) 1)
      (((1 - p / 2) / D) * foc2Val f r₁ (t r₂)) r₂ := by
    have hd : HasDerivAt
        (fun r => (1 - cdf f (t r)) * (1 - (1 - cdf f (t r)) / 2) * r + (1 / 2 : ℝ) * intZ1mFf f (t r) 1)
        (((-(f (t r₂) * t') * (1 - p / 2) + p * (0 - -(f (t r₂) * t') / 2)) * r₂ +
          p * (1 - p / 2) * 1) + (1 / 2 : ℝ) * (-(t r₂ * p * f (t r₂)) * t')) r₂ :=
      ((hp_c.mul ((hasDerivAt_const r₂ (1 : ℝ)).sub (hp_c.div_const 2))).mul (hasDerivAt_id r₂)).add
        (hWt_c.const_mul (1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    unfold foc2Val
    have hDne : D ≠ 0 := hD_pos.ne'
    have hft_eq : f (t r₂) * t' = (1 - p / 2) / D := by
      rw [eq_div_iff hDne]; linarith [hzero_d]
    dsimp only [p, D] at hft_eq hind_val hDne ⊢
    rw [show -(t r₂ * (1 - cdf f (t r₂)) * f (t r₂)) * t' = -(t r₂ * (1 - cdf f (t r₂)) * (f (t r₂) * t')) by ring, hft_eq]
    have h2Dne : 2 * t r₂ - (r₁ + r₂) ≠ 0 := by intro h; apply hDne; linarith
    field_simp [hDne, h2Dne]
    linear_combination -2 * (2 - (1 - cdf f (t r₂))) * hind_val
  exact hR_d.congr_of_eventuallyEq hR_eq

/-- Algebraic derivative of `R₁Ord f r r₂ (t r)` given `HasDerivAt t t' r₁` and `indiff = 0`. -/
lemma hasDerivAt_R₁Ord {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ t' : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_mem : t r₁ ∈ Ioo r₂ 1)
    (ht_ind : ∀ᶠ r in nhds r₁, indiff f r r₂ (t r) = 0)
    (ht_diff : HasDerivAt t t' r₁) :
    let p := 1 - cdf f (t r₁)
    let q₁ := cdf f r₁ + p / 2
    let D := t r₁ - (r₁ + r₂) / 2
    HasDerivAt (fun r => R₁Ord f r r₂ (t r))
      ((q₁ / D) * foc1Val f r₁ r₂ (t r₁)) r₁ := by
  intro p q₁ D
  have hcont : ContinuousOn f (Icc 0 1) := hf.1
  have hr1_oo : r₁ ∈ Ioo 0 1 := ⟨hr1, by linarith⟩
  have ht_oo : t r₁ ∈ Ioo 0 1 := ⟨by linarith [ht_mem.1], ht_mem.2⟩
  have hD_pos : 0 < D := by dsimp only [D]; linarith [ht_mem.1]
  have hFc : ContinuousOn (cdf f) (Icc 0 1) :=
    (intervalIntegral.continuousOn_primitive_interval
      (hcont.integrableOn_Icc.mono_set (by rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]))).mono
      (by intro x hx; rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])
  have hFr_deriv : HasDerivAt (cdf f) (f r₁) r₁ :=
    hasDerivAt_integral_Ioo hcont ⟨le_rfl, by norm_num⟩ hr1_oo
  have hFt_deriv : HasDerivAt (cdf f) (f (t r₁)) (t r₁) :=
    hasDerivAt_integral_Ioo hcont ⟨le_rfl, by norm_num⟩ ht_oo
  have hzc : ContinuousOn (fun z => z * f z) (Icc 0 1) := continuous_id.continuousOn.mul hcont
  have hzFc : ContinuousOn (fun z => z * cdf f z * f z) (Icc 0 1) :=
    (continuous_id.continuousOn.mul hFc).mul hcont
  have hwc : ContinuousOn (fun z => z * (1 - cdf f z) * f z) (Icc 0 1) :=
    (continuous_id.continuousOn.mul (continuousOn_const.sub hFc)).mul hcont
  have hZ0_d : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, z * f z) (u * f u) u :=
    fun u hu => hasDerivAt_integral_Ioo hzc ⟨le_rfl, by norm_num⟩ hu
  have hZF0_d : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x => ∫ z in (0 : ℝ)..x, z * cdf f z * f z) (u * cdf f u * f u) u :=
    fun u hu => hasDerivAt_integral_Ioo hzFc ⟨le_rfl, by norm_num⟩ hu
  have hW_d : HasDerivAt (fun x => intZ1mFf f x 1) (-(t r₁ * p * f (t r₁))) (t r₁) := by
    have hrew : (fun x => intZ1mFf f x 1) = (fun x => -∫ z in (1 : ℝ)..x, z * (1 - cdf f z) * f z) := by
      ext x; unfold intZ1mFf; exact intervalIntegral.integral_symm 1 x
    rw [hrew]
    exact (hasDerivAt_integral_Ioo hwc ⟨by norm_num, le_rfl⟩ ht_oo).neg
  have hFt_c : HasDerivAt (fun r => cdf f (t r)) (f (t r₁) * t') r₁ := hFt_deriv.comp r₁ ht_diff
  have hp_c : HasDerivAt (fun r => 1 - cdf f (t r)) (-(f (t r₁) * t')) r₁ :=
    ((hasDerivAt_const r₁ (1 : ℝ)).sub hFt_c).congr_deriv (by ring)
  have hq1_c : HasDerivAt (fun r => cdf f r + (1 - cdf f (t r)) / 2) (f r₁ - f (t r₁) * t' / 2) r₁ :=
    (hFr_deriv.add (hp_c.div_const 2)).congr_deriv (by ring)
  have ht_Ioo : ∀ᶠ r in nhds r₁, t r ∈ Ioo r₂ 1 :=
    ht_diff.continuousAt.eventually (isOpen_Ioo.mem_nhds ht_mem)
  have hI_ev : (fun r => intZf f r (t r)) =ᶠ[nhds r₁]
      (fun r => (∫ z in (0 : ℝ)..t r, z * f z) - ∫ z in (0 : ℝ)..r, z * f z) := by
    filter_upwards [Ioo_mem_nhds hr1 (by linarith : r₁ < 1), ht_Ioo] with r hr htr
    unfold intZf
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hzc.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable)
      ((hzc.mono (uIcc_subset_Icc ⟨hr.1.le, hr.2.le⟩ ⟨by linarith [htr.1], htr.2.le⟩)).intervalIntegrable)
    linarith
  have hIF_ev : (fun r => ∫ z in r..t r, z * cdf f z * f z) =ᶠ[nhds r₁]
      (fun r => (∫ z in (0 : ℝ)..t r, z * cdf f z * f z) - ∫ z in (0 : ℝ)..r, z * cdf f z * f z) := by
    filter_upwards [Ioo_mem_nhds hr1 (by linarith : r₁ < 1), ht_Ioo] with r hr htr
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hzFc.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable)
      ((hzFc.mono (uIcc_subset_Icc ⟨hr.1.le, hr.2.le⟩ ⟨by linarith [htr.1], htr.2.le⟩)).intervalIntegrable)
    linarith
  have hI_d : HasDerivAt (fun r => intZf f r (t r)) (t r₁ * f (t r₁) * t' - r₁ * f r₁) r₁ :=
    (((hZ0_d (t r₁) ht_oo).comp r₁ ht_diff).sub (hZ0_d r₁ hr1_oo)).congr_of_eventuallyEq hI_ev
  have hIF_d : HasDerivAt (fun r => ∫ z in r..t r, z * cdf f z * f z)
      (t r₁ * cdf f (t r₁) * f (t r₁) * t' - r₁ * cdf f r₁ * f r₁) r₁ :=
    (((hZF0_d (t r₁) ht_oo).comp r₁ ht_diff).sub (hZF0_d r₁ hr1_oo)).congr_of_eventuallyEq hIF_ev
  have hWt_c : HasDerivAt (fun r => intZ1mFf f (t r) 1) (-(t r₁ * p * f (t r₁)) * t') r₁ := hW_d.comp r₁ ht_diff
  have hind_d : HasDerivAt (fun r => indiff f r r₂ (t r)) (f (t r₁) * D * t' + q₁) r₁ := by
    have hd : HasDerivAt
        (fun r => (cdf f r + (1 - cdf f (t r)) / 2) * r + intZf f r (t r) -
          (1 - (1 - cdf f (t r)) / 2) * r₂)
        ((f r₁ - f (t r₁) * t' / 2) * r₁ + q₁ * 1 + (t r₁ * f (t r₁) * t' - r₁ * f r₁) -
          (0 - -(f (t r₁) * t') / 2) * r₂) r₁ :=
      ((hq1_c.mul (hasDerivAt_id r₁)).add hI_d).sub
        (((hasDerivAt_const r₁ (1 : ℝ)).sub (hp_c.div_const 2)).mul_const r₂)
    exact hd.congr_deriv (by dsimp only [p, q₁, D]; ring)
  have hzero_d : f (t r₁) * D * t' + q₁ = 0 :=
    hind_d.unique ((hasDerivAt_const r₁ (0 : ℝ)).congr_of_eventuallyEq ht_ind)
  have ht'_eq : f (t r₁) * t' = -q₁ / D := by
    have : f (t r₁) * D * t' = -q₁ := by linarith
    field_simp [hD_pos.ne']; linarith
  have hR_eq : (fun r => R₁Ord f r r₂ (t r)) =ᶠ[nhds r₁]
      (fun r => 2 * (1 - (cdf f r + (1 - cdf f (t r)) / 2)) * (cdf f r + (1 - cdf f (t r)) / 2) * r +
        2 * ((1 - (1 - cdf f (t r)) / 2) * intZf f r (t r) - ∫ z in r..t r, z * cdf f z * f z) +
        (1 / 2 : ℝ) * intZ1mFf f (t r) 1) := by
    filter_upwards [Ioo_mem_nhds hr1 h12, ht_Ioo] with r hr htr
    unfold R₁Ord; rw [ite_eq_right hr.2.ne]
    have hsplit : EqOn (fun z => z * (1 - (1 - cdf f (t r)) / 2 - cdf f z) * f z)
        (fun z => (1 - (1 - cdf f (t r)) / 2) * (z * f z) - z * cdf f z * f z) (uIcc r (t r)) := by
      intro z _; dsimp only; ring
    rw [intervalIntegral.integral_congr hsplit,
        intervalIntegral.integral_sub
          (((hzc.mono (uIcc_subset_Icc ⟨hr.1.le, by linarith [hr.2]⟩ ⟨by linarith [htr.1], htr.2.le⟩)).intervalIntegrable).const_mul _)
          ((hzFc.mono (uIcc_subset_Icc ⟨hr.1.le, by linarith [hr.2]⟩ ⟨by linarith [htr.1], htr.2.le⟩)).intervalIntegrable),
        intervalIntegral.integral_const_mul]
    unfold intZf; ring
  have hR_d : HasDerivAt
      (fun r => 2 * (1 - (cdf f r + (1 - cdf f (t r)) / 2)) * (cdf f r + (1 - cdf f (t r)) / 2) * r +
        2 * ((1 - (1 - cdf f (t r)) / 2) * intZf f r (t r) - ∫ z in r..t r, z * cdf f z * f z) +
        (1 / 2 : ℝ) * intZ1mFf f (t r) 1)
      ((q₁ / D) * foc1Val f r₁ r₂ (t r₁)) r₁ := by
    have hd := (((((hasDerivAt_const r₁ (1 : ℝ)).sub hq1_c).const_mul 2).mul hq1_c).mul (hasDerivAt_id r₁)).add
      (((((hasDerivAt_const r₁ (1 : ℝ)).sub (hp_c.div_const 2)).mul hI_d).sub hIF_d).const_mul 2) |>.add
      (hWt_c.const_mul (1 / 2 : ℝ))
    refine hd.congr_deriv ?_
    unfold foc1Val
    have hDne : D ≠ 0 := hD_pos.ne'
    have hft_eq : f (t r₁) * t' = -q₁ / D := by
      rw [eq_div_iff hDne]; linarith [hzero_d]
    have h_alg : ∀ (F1 Ft tv rv1 rv2 f1 I : ℝ), tv - (rv1 + rv2) / 2 ≠ 0 →
        let pv := 1 - Ft; let qv := F1 + pv / 2; let Dv := tv - (rv1 + rv2) / 2; let ftv := -qv / Dv
        (2 * (0 - (f1 - ftv / 2)) * qv + 2 * (1 - qv) * (f1 - ftv / 2)) * rv1 +
          2 * (1 - qv) * qv +
          2 * ((0 - -ftv / 2) * I + (1 - pv / 2) * (tv * ftv - rv1 * f1) - (tv * Ft * ftv - rv1 * F1 * f1)) +
          (1 / 2 : ℝ) * (-(tv * pv * ftv)) =
        (qv / Dv) * (2 * (1 - qv) * Dv - 2 * rv1 * f1 * Dv + (1 - 2 * qv) * rv1 - (1 / 2 : ℝ) * pv * tv - I) := by
      intro F1 Ft tv rv1 rv2 f1 I hDv pv qv Dv ftv
      have hDv2 : -rv1 + tv * 2 - rv2 ≠ 0 := by intro h; apply hDv; linarith
      have hDv3 : 2 * tv - rv1 - rv2 ≠ 0 := by intro h; apply hDv; linarith
      dsimp only [pv, qv, Dv, ftv]
      have hd_rew : tv - (rv1 + rv2) / 2 = (2 * tv - rv1 - rv2) / 2 := by ring
      rw [hd_rew]
      field_simp [hDv2, hDv3]
      ring
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
    rw [show (f r₁ - f (t r₁) * t' / 2) = f r₁ - (f (t r₁) * t') / 2 by ring,
        show -(f (t r₁) * t') / 2 = -((f (t r₁) * t') / 2) by ring,
        show t r₁ * f (t r₁) * t' = t r₁ * (f (t r₁) * t') by ring,
        show t r₁ * cdf f (t r₁) * f (t r₁) * t' = t r₁ * cdf f (t r₁) * (f (t r₁) * t') by ring,
        show -(t r₁ * p * f (t r₁)) * t' = -(t r₁ * p * (f (t r₁) * t')) by ring,
        hft_eq]
    simpa only [mul_one, p, q₁, D, neg_div] using h_alg (cdf f r₁) (cdf f (t r₁)) (t r₁) r₁ r₂ (f r₁) (intZf f r₁ (t r₁)) hDne
  exact hR_d.congr_of_eventuallyEq hR_eq

/-! ## 7. Continuity and differentiability of the buyer cutoff `t(r₁, r₂)` (elementary MVT) -/

/-- Partial derivative `∂(indiff f r₁ r₂ t)/∂t = f(t) * (t - (r₁ + r₂) / 2)`. -/
lemma hasDerivAt_indiff_t {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ t : ℝ} (hr1 : 0 ≤ r₁) (hr1_lt : r₁ ≤ 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (indiff f r₁ r₂) (f t * (t - (r₁ + r₂) / 2)) t := by
  have hF : HasDerivAt (cdf f) (f t) t := hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ ht
  have hZ : HasDerivAt (intZf f r₁) (t * f t) t :=
    hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul hf.1) ⟨hr1, hr1_lt⟩ ht
  have hp : HasDerivAt (fun u => 1 - cdf f u) (-f t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hF).congr_deriv (by ring)
  have hd := ((((hasDerivAt_const t (cdf f r₁)).add (hp.div_const 2)).mul_const r₁).add hZ).sub
    (((hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)).mul_const r₂)
  exact hd.congr_deriv (by ring)

/-- Continuity of `t(r₂)` at any interior point where `t(r₂) ∈ (r₂, 1)`. -/
lemma continuousAt_cutoff_r2 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_spec : ∀ᶠ r in nhds r₂, IsCutoff f r₁ r (t r))
    (ht_mem : t r₂ ∈ Ioo r₂ 1) :
    ContinuousAt t r₂ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmono := indiff_strictMonoOn hf hr1 h12 hr2.le
  have ht0_zero : indiff f r₁ r₂ (t r₂) = 0 := by
    have hs := ht_spec.self_of_nhds
    unfold IsCutoff at hs
    rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
    rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
    · exact hz
    · linarith [ht_mem.2]
  set η := min (min ε ((t r₂ - r₂) / 2)) ((1 - t r₂) / 2)
  have hη_pos : 0 < η := lt_min (lt_min hε (by linarith [ht_mem.1])) (by linarith [ht_mem.2])
  have hη_le_ε : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_le_l : η ≤ (t r₂ - r₂) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hlo_mem : t r₂ - η ∈ Icc r₂ 1 :=
    ⟨by linarith [hη_le_l, ht_mem.1], by linarith [ht_mem.2]⟩
  have hhi_mem : t r₂ + η ∈ Icc r₂ 1 :=
    ⟨by linarith [ht_mem.1],
     by linarith [min_le_right (min ε ((t r₂ - r₂) / 2)) ((1 - t r₂) / 2), ht_mem.2]⟩
  have hg_lo : indiff f r₁ r₂ (t r₂ - η) < 0 := by
    have := hmono hlo_mem ⟨ht_mem.1.le, ht_mem.2.le⟩ (by linarith); linarith
  have hg_hi : 0 < indiff f r₁ r₂ (t r₂ + η) := by
    have := hmono ⟨ht_mem.1.le, ht_mem.2.le⟩ hhi_mem (by linarith); linarith
  have hgap : ∀ r, r₁ < r → r < 1 →
      (t r₂ - η) ∈ Icc r 1 ∨ r > t r₂ - η := by
    intro r _ _; by_cases h : r ≤ t r₂ - η
    · left; exact ⟨h, hlo_mem.2⟩
    · right; linarith
  -- Choose δ small enough that r ∈ (r₂ - δ, r₂ + δ) forces indiff f r₁ r (t r₂ - η) < 0 < indiff f r₁ r (t r₂ + η)
  set δ := min (min ((r₂ - r₁) / 2) ((1 - r₂) / 2))
               (min (min (-indiff f r₁ r₂ (t r₂ - η) / 2) (indiff f r₁ r₂ (t r₂ + η) / 2))
                    ((t r₂ - η - r₂) / 2))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) ?_)
    have : η ≤ (t r₂ - r₂) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith [ht_mem.1]
  -- Extract neighborhood where ht_spec holds
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp ht_spec
  refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, ?_⟩
  intro r hr
  have hr_δ : |r - r₂| < δ := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hr (min_le_left _ _)
  have hr_spec : IsCutoff f r₁ r (t r) := hδ₀ (lt_of_lt_of_le hr (min_le_right _ _))
  have hδ1 : δ ≤ (r₂ - r₁) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ (1 - r₂) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ -indiff f r₁ r₂ (t r₂ - η) / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hδ4 : δ ≤ indiff f r₁ r₂ (t r₂ + η) / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hδ5 : δ ≤ (t r₂ - η - r₂) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_gt : r₁ < r := by linarith [(abs_lt.mp hr_δ).1]
  have hr_lt : r < 1 := by linarith [(abs_lt.mp hr_δ).2]
  have hmono_r := indiff_strictMonoOn hf hr1 hr_gt hr_lt.le
  have hcoef_bd : ∀ u ∈ Icc (0 : ℝ) 1, |1 - (1 - cdf f u) / 2| ≤ 1 := by
    intro u hu
    have hnn : 0 ≤ cdf f u :=
      intervalIntegral.integral_nonneg hu.1 (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hu.2, hz.2]⟩).le)
    have hle : cdf f u ≤ 1 := by
      have htot : cdf f u + ∫ z in u..1, f z = 1 := by
        unfold cdf
        rw [intervalIntegral.integral_add_adjacent_intervals
          ((hf.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hu)).intervalIntegrable)
          ((hf.1.mono (uIcc_subset_Icc hu ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
        exact hf.2.2
      have hnn' : 0 ≤ ∫ z in u..1, f z :=
        intervalIntegral.integral_nonneg hu.2 (fun z hz => (hf.2.1 z ⟨by linarith [hu.1, hz.1], hz.2⟩).le)
      linarith
    rw [abs_le]; constructor <;> linarith
  have hg_lo_r : indiff f r₁ r (t r₂ - η) < 0 := by
    have hdiff : indiff f r₁ r (t r₂ - η) - indiff f r₁ r₂ (t r₂ - η) =
        -(1 - (1 - cdf f (t r₂ - η)) / 2) * (r - r₂) := by unfold indiff; ring
    have hcb := hcoef_bd (t r₂ - η) ⟨by linarith [hlo_mem.1], hlo_mem.2⟩
    have hmul : |-(1 - (1 - cdf f (t r₂ - η)) / 2) * (r - r₂)| ≤ |r - r₂| := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (r - r₂)]
    linarith [(abs_le.mp hmul).2, abs_lt.mp hr_δ]
  have hg_hi_r : 0 < indiff f r₁ r (t r₂ + η) := by
    have hdiff : indiff f r₁ r (t r₂ + η) - indiff f r₁ r₂ (t r₂ + η) =
        -(1 - (1 - cdf f (t r₂ + η)) / 2) * (r - r₂) := by unfold indiff; ring
    have hcb := hcoef_bd (t r₂ + η) ⟨by linarith [hhi_mem.1], hhi_mem.2⟩
    have hmul : |-(1 - (1 - cdf f (t r₂ + η)) / 2) * (r - r₂)| ≤ |r - r₂| := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg (r - r₂)]
    linarith [(abs_le.mp hmul).1, abs_lt.mp hr_δ]
  have hlo_r : t r₂ - η ∈ Icc r 1 := ⟨by linarith [(abs_lt.mp hr_δ).2], hlo_mem.2⟩
  have hhi_r : t r₂ + η ∈ Icc r 1 := ⟨by linarith [(abs_lt.mp hr_δ).2], hhi_mem.2⟩
  unfold IsCutoff at hr_spec
  rw [ite_eq_right hr_gt.ne, ite_eq_right hr_lt.ne] at hr_spec
  rcases hr_spec with ⟨hrm, hrz⟩ | ⟨hre, hrle⟩
  · have htr_gt : t r₂ - η < t r := by
      by_contra hc; push Not at hc
      have := hmono_r.monotoneOn ⟨hrm.1.le, hrm.2.le⟩ hlo_r hc; linarith
    have htr_lt : t r < t r₂ + η := by
      by_contra hc; push Not at hc
      have := hmono_r.monotoneOn hhi_r ⟨hrm.1.le, hrm.2.le⟩ hc; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exfalso
    have := hmono_r hhi_r ⟨hr_lt.le, le_rfl⟩ (by linarith [hhi_mem.2, min_le_right (min ε ((t r₂ - r₂) / 2)) ((1 - t r₂) / 2), ht_mem.2])
    linarith

/-- Elementary MVT proof that `t(r₂)` is differentiable with `t'(r₂) = (1 - p/2) / (f(t(r₂)) * D)`. -/
lemma hasDerivAt_cutoff_r2 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_spec : ∀ᶠ r in nhds r₂, IsCutoff f r₁ r (t r))
    (ht_mem : t r₂ ∈ Ioo r₂ 1) :
    let p := 1 - cdf f (t r₂)
    let D := t r₂ - (r₁ + r₂) / 2
    HasDerivAt t ((1 - p / 2) / (f (t r₂) * D)) r₂ := by
  intro p D
  have hcont_t : ContinuousAt t r₂ := continuousAt_cutoff_r2 hf hr1 h12 hr2 ht_spec ht_mem
  have ht_Ioo : ∀ᶠ r in nhds r₂, t r ∈ Ioo r₂ 1 :=
    hcont_t.eventually (isOpen_Ioo.mem_nhds ht_mem)
  have ht0_zero : indiff f r₁ r₂ (t r₂) = 0 := by
    have hs := ht_spec.self_of_nhds
    unfold IsCutoff at hs
    rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
    rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
    · exact hz
    · linarith [ht_mem.2]
  have hD_pos : 0 < D := by dsimp only [D]; linarith [ht_mem.1]
  have hft_pos : 0 < f (t r₂) := hf.2.1 (t r₂) ⟨by linarith [ht_mem.1], ht_mem.2.le⟩
  have hden_pos : 0 < f (t r₂) * D := mul_pos hft_pos hD_pos
  -- Using MVT on u ↦ indiff f r₁ r₂ u, construct ξ(r) between t r₂ and t r with ξ(r) → t r₂
  rw [hasDerivAt_iff_tendsto_slope]
  have hnum_lim : Filter.Tendsto (fun r => 1 - (1 - cdf f (t r)) / 2) (nhdsWithin r₂ {r₂}ᶜ) (nhds (1 - p / 2)) := by
    have hFc : ContinuousAt (cdf f) (t r₂) :=
      (hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ ⟨by linarith [ht_mem.1], ht_mem.2⟩).continuousAt
    exact (continuousAt_const.sub ((continuousAt_const.sub (hFc.comp hcont_t)).div_const 2)).tendsto.mono_left nhdsWithin_le_nhds
  -- Define denominator function φ(r) = (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₂)) / (t r - t r₂)
  let φ : ℝ → ℝ := fun r =>
    if t r = t r₂ then f (t r₂) * D
    else (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₂)) / (t r - t r₂)
  have hφ_lim : Filter.Tendsto φ (nhdsWithin r₂ {r₂}ᶜ) (nhds (f (t r₂) * D)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd_cont : ContinuousAt (fun u => f u * (u - (r₁ + r₂) / 2)) (t r₂) :=
      (hf.1.continuousAt (Icc_mem_nhds (by linarith [ht_mem.1]) ht_mem.2)).mul
        (continuousAt_id.sub continuousAt_const)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd_cont ε hε
    have hball : ∀ᶠ r in nhdsWithin r₂ {r₂}ᶜ, |t r - t r₂| < δ ∧ t r ∈ Ioo r₂ 1 := by
      filter_upwards [(hcont_t.eventually (Metric.ball_mem_nhds (t r₂) hδ_pos)).filter_mono nhdsWithin_le_nhds,
                      ht_Ioo.filter_mono nhdsWithin_le_nhds] with r h1 h2
      exact ⟨by rwa [Real.dist_eq] at h1, h2⟩
    filter_upwards [hball] with r ⟨hdist, hrm⟩
    dsimp only [φ]
    by_cases heq : t r = t r₂
    · rw [ite_eq_left heq, dist_self]; exact hε
    · rw [ite_eq_right heq]
      have hderiv_on : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
        fun u hu => hasDerivAt_indiff_t hf hr1 (by linarith) hu
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcont_u : ContinuousOn (indiff f r₁ r₂) (Icc (t r) (t r₂)) :=
          fun u hu => (hderiv_on u ⟨by linarith [hrm.1, hu.1], by linarith [ht_mem.2, hu.2]⟩).continuousAt.continuousWithinAt
        have hdiff_u : ∀ u ∈ Ioo (t r) (t r₂), HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
          fun u hu => hderiv_on u ⟨by linarith [hrm.1, hu.1], by linarith [ht_mem.2, hu.2]⟩
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (indiff f r₁ r₂) (fun u => f u * (u - (r₁ + r₂) / 2)) hlt hcont_u hdiff_u
        have hξ_eq : (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₂)) / (t r - t r₂) = f ξ * (ξ - (r₁ + r₂) / 2) := by
          rw [hξe]; field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
        rw [hξ_eq]
        exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2])
      · have hcont_u : ContinuousOn (indiff f r₁ r₂) (Icc (t r₂) (t r)) :=
          fun u hu => (hderiv_on u ⟨by linarith [ht_mem.1, hu.1], by linarith [hrm.2, hu.2]⟩).continuousAt.continuousWithinAt
        have hdiff_u : ∀ u ∈ Ioo (t r₂) (t r), HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
          fun u hu => hderiv_on u ⟨by linarith [ht_mem.1, hu.1], by linarith [hrm.2, hu.2]⟩
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (indiff f r₁ r₂) (fun u => f u * (u - (r₁ + r₂) / 2)) hgt hcont_u hdiff_u
        rw [← hξe]
        exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2])
  have hquot_eq : slope t r₂ =ᶠ[nhdsWithin r₂ {r₂}ᶜ] (fun r => (1 - (1 - cdf f (t r)) / 2) / φ r) := by
    filter_upwards [ht_spec.filter_mono nhdsWithin_le_nhds,
                    ht_Ioo.filter_mono nhdsWithin_le_nhds,
                    nhdsWithin_le_nhds (Ioo_mem_nhds h12 hr2),
                    self_mem_nhdsWithin] with r hrs hrm ⟨hr_gt, hr_lt⟩ hne
    have htr_zero : indiff f r₁ r (t r) = 0 := by
      unfold IsCutoff at hrs
      rw [ite_eq_right hr_gt.ne, ite_eq_right hr_lt.ne] at hrs
      rcases hrs with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [hrm.2]
    have hdiff : indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₂) = (1 - (1 - cdf f (t r)) / 2) * (r - r₂) := by
      rw [ht0_zero]; unfold indiff at htr_zero ⊢; linarith
    have hnum_pos : 0 < 1 - (1 - cdf f (t r)) / 2 := by
      have hnn : 0 ≤ cdf f (t r) :=
        intervalIntegral.integral_nonneg (by linarith [hrm.1]) (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hrm.2, hz.2]⟩).le)
      linarith
    have htr_ne : t r ≠ t r₂ := by
      intro heq; rw [heq, sub_self] at hdiff
      have habs : (1 - (1 - cdf f (t r)) / 2) * |r - r₂| = 0 := by
        rw [← abs_of_pos hnum_pos, ← abs_mul, heq, ← hdiff, abs_zero]
      exact (mul_pos hnum_pos (abs_pos.mpr (sub_ne_zero.mpr hne))).ne' habs
    rw [slope_def_field]
    dsimp only [φ]
    rw [ite_eq_right htr_ne, hdiff]
    have hr_sub_ne : r - r₂ ≠ 0 := sub_ne_zero.mpr hne
    have ht_sub_ne : t r - t r₂ ≠ 0 := sub_ne_zero.mpr htr_ne
    have h2p_ne : 2 - (1 - cdf f (t r)) ≠ 0 := by linarith
    field_simp [hr_sub_ne, ht_sub_ne, hnum_pos.ne', h2p_ne]
  exact (hnum_lim.div hφ_lim hden_pos.ne').congr' hquot_eq.symm

/-- Partial derivative `∂(indiff f r₁ r₂ t)/∂r₁ = F(r₁) + (1 - F(t)) / 2`. -/
lemma hasDerivAt_indiff_r1 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ t : ℝ} (hr1 : r₁ ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun r => indiff f r r₂ t) (cdf f r₁ + (1 - cdf f t) / 2) r₁ := by
  have hF : HasDerivAt (cdf f) (f r₁) r₁ := hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ hr1
  have hZ0 : HasDerivAt (intZf f 0) (r₁ * f r₁) r₁ :=
    hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul hf.1) ⟨le_rfl, by norm_num⟩ hr1
  have hZ_eq : ∀ᶠ r in nhds r₁, intZf f r t = intZf f 0 t - intZf f 0 r := by
    filter_upwards [Ioo_mem_nhds hr1.1 hr1.2] with r hr
    unfold intZf
    have h1 : IntervalIntegrable (fun u => u * f u) MeasureTheory.volume 0 r :=
      ((continuous_id.continuousOn.mul hf.1).mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, hr.2.le⟩)).intervalIntegrable
    have h2 : IntervalIntegrable (fun u => u * f u) MeasureTheory.volume r t :=
      ((continuous_id.continuousOn.mul hf.1).mono (uIcc_subset_Icc ⟨hr.1.le, hr.2.le⟩ ht)).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hZ : HasDerivAt (fun r => intZf f r t) (-(r₁ * f r₁)) r₁ :=
    ((hasDerivAt_const r₁ (intZf f 0 t)).sub hZ0).congr_of_eventuallyEq hZ_eq |>.congr_deriv (by ring)
  have hd := (((hF.add (hasDerivAt_const r₁ ((1 - cdf f t) / 2))).mul (hasDerivAt_id r₁)).add hZ).sub
    (hasDerivAt_const r₁ ((1 - (1 - cdf f t) / 2) * r₂))
  exact hd.congr_deriv (by dsimp; ring)

/-- Continuity of `t(r₁)` at any interior point where `t(r₁) ∈ (r₂, 1)`. -/
lemma continuousAt_cutoff_r1 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_spec : ∀ᶠ r in nhds r₁, IsCutoff f r r₂ (t r))
    (ht_mem : t r₁ ∈ Ioo r₂ 1) :
    ContinuousAt t r₁ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hmono := indiff_strictMonoOn hf hr1.le h12 hr2.le
  have ht0_zero : indiff f r₁ r₂ (t r₁) = 0 := by
    have hs := ht_spec.self_of_nhds
    unfold IsCutoff at hs
    rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
    rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
    · exact hz
    · linarith [ht_mem.2]
  set η := min (min ε ((t r₁ - r₂) / 2)) ((1 - t r₁) / 2)
  have hη_pos : 0 < η := lt_min (lt_min hε (by linarith [ht_mem.1])) (by linarith [ht_mem.2])
  have hη_le_ε : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
  have hη_le_l : η ≤ (t r₁ - r₂) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hη_le_u : η ≤ (1 - t r₁) / 2 := min_le_right _ _
  have hlo_mem : t r₁ - η ∈ Icc r₂ 1 := ⟨by linarith [hη_le_l, ht_mem.1], by linarith [ht_mem.2]⟩
  have hhi_mem : t r₁ + η ∈ Icc r₂ 1 := ⟨by linarith [ht_mem.1], by linarith [hη_le_u, ht_mem.2]⟩
  have hg_lo : indiff f r₁ r₂ (t r₁ - η) < 0 := by
    have := hmono hlo_mem ⟨ht_mem.1.le, ht_mem.2.le⟩ (by linarith); linarith
  have hg_hi : 0 < indiff f r₁ r₂ (t r₁ + η) := by
    have := hmono ⟨ht_mem.1.le, ht_mem.2.le⟩ hhi_mem (by linarith); linarith
  -- Bound |indiff f r r₂ u - indiff f r₁ r₂ u| ≤ 2 * |r - r₁| by MVT
  have hlip_r1 : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      |indiff f r r₂ u - indiff f r₁ r₂ u| ≤ 2 * |r - r₁| := by
    intro r hr u hu
    have hbd : ∀ ξ ∈ Ioo (0 : ℝ) 1, |cdf f ξ + (1 - cdf f u) / 2| ≤ 2 := by
      intro ξ hξ
      have hFξ0 : 0 ≤ cdf f ξ :=
        intervalIntegral.integral_nonneg hξ.1.le (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hξ.2, hz.2]⟩).le)
      have hFξ1 : cdf f ξ ≤ 1 := by
        have htot : cdf f ξ + ∫ z in ξ..1, f z = 1 := by
          unfold cdf
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((hf.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hξ.1.le, hξ.2.le⟩)).intervalIntegrable)
            ((hf.1.mono (uIcc_subset_Icc ⟨hξ.1.le, hξ.2.le⟩ ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
          exact hf.2.2
        have hnn' : 0 ≤ ∫ z in ξ..1, f z :=
          intervalIntegral.integral_nonneg hξ.2.le (fun z hz => (hf.2.1 z ⟨by linarith [hξ.1, hz.1], hz.2⟩).le)
        linarith
      have hFu0 : 0 ≤ cdf f u :=
        intervalIntegral.integral_nonneg hu.1 (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hu.2, hz.2]⟩).le)
      have hFu1 : cdf f u ≤ 1 := by
        have htot : cdf f u + ∫ z in u..1, f z = 1 := by
          unfold cdf
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((hf.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hu)).intervalIntegrable)
            ((hf.1.mono (uIcc_subset_Icc hu ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
          exact hf.2.2
        have hnn' : 0 ≤ ∫ z in u..1, f z :=
          intervalIntegral.integral_nonneg hu.2 (fun z hz => (hf.2.1 z ⟨by linarith [hu.1, hz.1], hz.2⟩).le)
        linarith
      rw [abs_le]; constructor <;> linarith
    by_cases heq : r = r₁
    · subst heq; simp
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcont_v : ContinuousOn (fun v => indiff f v r₂ u) (Icc r r₁) :=
          fun v hv => (hasDerivAt_indiff_r1 hf ⟨by linarith [hr.1, hv.1], by linarith [h12, hr2, hv.2]⟩ hu).continuousAt.continuousWithinAt
        have hdiff_v : ∀ v ∈ Ioo r r₁, HasDerivAt (fun v => indiff f v r₂ u) (cdf f v + (1 - cdf f u) / 2) v :=
          fun v hv => hasDerivAt_indiff_r1 hf ⟨by linarith [hr.1, hv.1], by linarith [h12, hr2, hv.2]⟩ hu
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f v r₂ u) (fun v => cdf f v + (1 - cdf f u) / 2) hlt hcont_v hdiff_v
        have hsub : indiff f r r₂ u - indiff f r₁ r₂ u = (cdf f ξ + (1 - cdf f u) / 2) * (r - r₁) := by
          have := congrArg (· * (r₁ - r)) hξe
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd ξ ⟨by linarith [hr.1, hξm.1], by linarith [h12, hr2, hξm.2]⟩) (abs_nonneg _)
      · have hcont_v : ContinuousOn (fun v => indiff f v r₂ u) (Icc r₁ r) :=
          fun v hv => (hasDerivAt_indiff_r1 hf ⟨by linarith [hr1, hv.1], by linarith [hr.2, hv.2]⟩ hu).continuousAt.continuousWithinAt
        have hdiff_v : ∀ v ∈ Ioo r₁ r, HasDerivAt (fun v => indiff f v r₂ u) (cdf f v + (1 - cdf f u) / 2) v :=
          fun v hv => hasDerivAt_indiff_r1 hf ⟨by linarith [hr1, hv.1], by linarith [hr.2, hv.2]⟩ hu
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f v r₂ u) (fun v => cdf f v + (1 - cdf f u) / 2) hgt hcont_v hdiff_v
        have hsub : indiff f r r₂ u - indiff f r₁ r₂ u = (cdf f ξ + (1 - cdf f u) / 2) * (r - r₁) := by
          have := congrArg (· * (r - r₁)) hξe
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')] at this; linarith
        rw [hsub, abs_mul]
        exact mul_le_mul_of_nonneg_right (hbd ξ ⟨by linarith [hr1, hξm.1], by linarith [hr.2, hξm.2]⟩) (abs_nonneg _)
  set δ := min (min (r₁ / 2) ((r₂ - r₁) / 2))
               (min (-indiff f r₁ r₂ (t r₁ - η) / 4) (indiff f r₁ r₂ (t r₁ + η) / 4))
  have hδ_pos : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp ht_spec
  refine ⟨min δ δ₀, lt_min hδ_pos hδ₀_pos, ?_⟩
  intro r hr
  have hr_δ : |r - r₁| < δ := by rw [← Real.dist_eq]; exact lt_of_lt_of_le hr (min_le_left _ _)
  have hr_spec : IsCutoff f r r₂ (t r) := hδ₀ (lt_of_lt_of_le hr (min_le_right _ _))
  have hδ1 : δ ≤ r₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ2 : δ ≤ (r₂ - r₁) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ3 : δ ≤ -indiff f r₁ r₂ (t r₁ - η) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ4 : δ ≤ indiff f r₁ r₂ (t r₁ + η) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hr_pos : 0 < r := by linarith [(abs_lt.mp hr_δ).1]
  have hr_lt2 : r < r₂ := by linarith [(abs_lt.mp hr_δ).2]
  have hr_lt1 : r < 1 := by linarith
  have hmono_r := indiff_strictMonoOn hf hr_pos.le hr_lt2 hr2.le
  have hg_lo_r : indiff f r r₂ (t r₁ - η) < 0 := by
    have h1 := hlip_r1 r ⟨hr_pos, hr_lt1⟩ (t r₁ - η) ⟨by linarith [hlo_mem.1], hlo_mem.2⟩
    linarith [(abs_le.mp h1).2, abs_lt.mp hr_δ]
  have hg_hi_r : 0 < indiff f r r₂ (t r₁ + η) := by
    have h1 := hlip_r1 r ⟨hr_pos, hr_lt1⟩ (t r₁ + η) ⟨by linarith [hhi_mem.1], hhi_mem.2⟩
    linarith [(abs_le.mp h1).1, abs_lt.mp hr_δ]
  unfold IsCutoff at hr_spec
  rw [ite_eq_right hr_lt2.ne, ite_eq_right hr2.ne] at hr_spec
  rcases hr_spec with ⟨hrm, hrz⟩ | ⟨hre, hrle⟩
  · have htr_gt : t r₁ - η < t r := by
      by_contra hc; push Not at hc
      have := hmono_r.monotoneOn ⟨hrm.1.le, hrm.2.le⟩ hlo_mem hc; linarith
    have htr_lt : t r < t r₁ + η := by
      by_contra hc; push Not at hc
      have := hmono_r.monotoneOn hhi_mem ⟨hrm.1.le, hrm.2.le⟩ hc; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exfalso
    have := hmono_r hhi_mem ⟨hr2.le, le_rfl⟩ (by linarith [hhi_mem.2, hη_le_u, ht_mem.2])
    linarith

/-- Elementary MVT proof that `t(r₁)` is differentiable with `t'(r₁) = -q₁ / (f(t(r₁)) * D)`. -/
lemma hasDerivAt_cutoff_r1 {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ : ℝ} {t : ℝ → ℝ}
    (hr1 : 0 < r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ht_spec : ∀ᶠ r in nhds r₁, IsCutoff f r r₂ (t r))
    (ht_mem : t r₁ ∈ Ioo r₂ 1) :
    let q₁ := cdf f r₁ + (1 - cdf f (t r₁)) / 2
    let D := t r₁ - (r₁ + r₂) / 2
    HasDerivAt t (-q₁ / (f (t r₁) * D)) r₁ := by
  intro q₁ D
  have hcont_t : ContinuousAt t r₁ := continuousAt_cutoff_r1 hf hr1 h12 hr2 ht_spec ht_mem
  have ht_Ioo : ∀ᶠ r in nhds r₁, t r ∈ Ioo r₂ 1 :=
    hcont_t.eventually (isOpen_Ioo.mem_nhds ht_mem)
  have ht0_zero : indiff f r₁ r₂ (t r₁) = 0 := by
    have hs := ht_spec.self_of_nhds
    unfold IsCutoff at hs
    rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
    rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
    · exact hz
    · linarith [ht_mem.2]
  have hD_pos : 0 < D := by dsimp only [D]; linarith [ht_mem.1]
  have hft_pos : 0 < f (t r₁) := hf.2.1 (t r₁) ⟨by linarith [ht_mem.1], ht_mem.2.le⟩
  have hden_pos : 0 < f (t r₁) * D := mul_pos hft_pos hD_pos
  rw [hasDerivAt_iff_tendsto_slope]
  -- Define denominator function φ(r) = (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₁)) / (t r - t r₁)
  let φ : ℝ → ℝ := fun r =>
    if t r = t r₁ then f (t r₁) * D
    else (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₁)) / (t r - t r₁)
  -- Define numerator function ψ(r) = (indiff f r r₂ (t r) - indiff f r₁ r₂ (t r)) / (r - r₁)
  let ψ : ℝ → ℝ := fun r =>
    if r = r₁ then q₁
    else (indiff f r r₂ (t r) - indiff f r₁ r₂ (t r)) / (r - r₁)
  have hφ_lim : Filter.Tendsto φ (nhdsWithin r₁ {r₁}ᶜ) (nhds (f (t r₁) * D)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hd_cont : ContinuousAt (fun u => f u * (u - (r₁ + r₂) / 2)) (t r₁) :=
      (hf.1.continuousAt (Icc_mem_nhds (by linarith [ht_mem.1]) ht_mem.2)).mul
        (continuousAt_id.sub continuousAt_const)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hd_cont ε hε
    have hball : ∀ᶠ r in nhdsWithin r₁ {r₁}ᶜ, |t r - t r₁| < δ ∧ t r ∈ Ioo r₂ 1 := by
      filter_upwards [(hcont_t.eventually (Metric.ball_mem_nhds (t r₁) hδ_pos)).filter_mono nhdsWithin_le_nhds,
                      ht_Ioo.filter_mono nhdsWithin_le_nhds] with r h1 h2
      exact ⟨by rwa [Real.dist_eq] at h1, h2⟩
    filter_upwards [hball] with r ⟨hdist, hrm⟩
    dsimp only [φ]
    by_cases heq : t r = t r₁
    · rw [ite_eq_left heq, dist_self]; exact hε
    · rw [ite_eq_right heq]
      have hderiv_on : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
        fun u hu => hasDerivAt_indiff_t hf hr1.le (by linarith) hu
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hcont_u : ContinuousOn (indiff f r₁ r₂) (Icc (t r) (t r₁)) :=
          fun u hu => (hderiv_on u ⟨by linarith [hrm.1, hu.1], by linarith [ht_mem.2, hu.2]⟩).continuousAt.continuousWithinAt
        have hdiff_u : ∀ u ∈ Ioo (t r) (t r₁), HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
          fun u hu => hderiv_on u ⟨by linarith [hrm.1, hu.1], by linarith [ht_mem.2, hu.2]⟩
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (indiff f r₁ r₂) (fun u => f u * (u - (r₁ + r₂) / 2)) hlt hcont_u hdiff_u
        have hξ_eq : (indiff f r₁ r₂ (t r) - indiff f r₁ r₂ (t r₁)) / (t r - t r₁) = f ξ * (ξ - (r₁ + r₂) / 2) := by
          rw [hξe]; field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
        rw [hξ_eq]
        exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2])
      · have hcont_u : ContinuousOn (indiff f r₁ r₂) (Icc (t r₁) (t r)) :=
          fun u hu => (hderiv_on u ⟨by linarith [ht_mem.1, hu.1], by linarith [hrm.2, hu.2]⟩).continuousAt.continuousWithinAt
        have hdiff_u : ∀ u ∈ Ioo (t r₁) (t r), HasDerivAt (indiff f r₁ r₂) (f u * (u - (r₁ + r₂) / 2)) u :=
          fun u hu => hderiv_on u ⟨by linarith [ht_mem.1, hu.1], by linarith [hrm.2, hu.2]⟩
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (indiff f r₁ r₂) (fun u => f u * (u - (r₁ + r₂) / 2)) hgt hcont_u hdiff_u
        rw [← hξe]
        exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hdist).1, (abs_lt.mp hdist).2])
  have hψ_lim : Filter.Tendsto (fun r => -ψ r) (nhdsWithin r₁ {r₁}ᶜ) (nhds (-q₁)) := by
    apply Filter.Tendsto.neg
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hFr_cont : ContinuousAt (cdf f) r₁ :=
      (hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ ⟨hr1, by linarith⟩).continuousAt
    have hFt_cont : ContinuousAt (fun r => (1 - cdf f (t r)) / 2) r₁ :=
      (continuousAt_const.sub ((hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ ⟨by linarith [ht_mem.1], ht_mem.2⟩).continuousAt.comp hcont_t)).div_const 2
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hFr_cont (ε / 2) (by linarith)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hFt_cont (ε / 2) (by linarith)
    have hball : ∀ᶠ r in nhdsWithin r₁ {r₁}ᶜ,
        |r - r₁| < min (min δ₁ δ₂) (min r₁ (r₂ - r₁)) ∧ t r ∈ Ioo r₂ 1 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds r₁ (lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hr1 (sub_pos.mpr h12)))),
                      ht_Ioo.filter_mono nhdsWithin_le_nhds] with r h1 h2
      exact ⟨by rwa [Metric.mem_ball, Real.dist_eq] at h1, h2⟩
    filter_upwards [hball, self_mem_nhdsWithin] with r ⟨hdist, hrm⟩ hne
    dsimp only [ψ]
    rw [ite_eq_right (show r ≠ r₁ from hne)]
    have hr_pos : 0 < r := by
      have := le_trans (min_le_right (min δ₁ δ₂) (min r₁ (r₂ - r₁))) (min_le_left _ _)
      linarith [(abs_lt.mp hdist).1]
    have hr_lt2 : r < r₂ := by
      have := le_trans (min_le_right (min δ₁ δ₂) (min r₁ (r₂ - r₁))) (min_le_right _ _)
      linarith [(abs_lt.mp hdist).2]
    have hr_d1 : |r - r₁| < δ₁ := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
    have hr_d2 : |r - r₁| < δ₂ := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
    have hu_mem : t r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hrm.1], hrm.2.le⟩
    have hξ_bound : ∃ ξ, |ξ - r₁| < δ₁ ∧
        (indiff f r r₂ (t r) - indiff f r₁ r₂ (t r)) / (r - r₁) = cdf f ξ + (1 - cdf f (t r)) / 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcont_v : ContinuousOn (fun v => indiff f v r₂ (t r)) (Icc r r₁) :=
          fun v hv => (hasDerivAt_indiff_r1 hf ⟨by linarith [hr_pos, hv.1], by linarith [h12, hr2, hv.2]⟩ hu_mem).continuousAt.continuousWithinAt
        have hdiff_v : ∀ v ∈ Ioo r r₁, HasDerivAt (fun v => indiff f v r₂ (t r)) (cdf f v + (1 - cdf f (t r)) / 2) v :=
          fun v hv => hasDerivAt_indiff_r1 hf ⟨by linarith [hr_pos, hv.1], by linarith [h12, hr2, hv.2]⟩ hu_mem
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f v r₂ (t r)) (fun v => cdf f v + (1 - cdf f (t r)) / 2) hlt hcont_v hdiff_v
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hr_d1).1, (abs_lt.mp hr_d1).2]
        · rw [hξe]; field_simp [sub_ne_zero.mpr hlt.ne, sub_ne_zero.mpr hlt.ne']; ring
      · have hcont_v : ContinuousOn (fun v => indiff f v r₂ (t r)) (Icc r₁ r) :=
          fun v hv => (hasDerivAt_indiff_r1 hf ⟨by linarith [hr1, hv.1], by linarith [hr_lt2, hr2, hv.2]⟩ hu_mem).continuousAt.continuousWithinAt
        have hdiff_v : ∀ v ∈ Ioo r₁ r, HasDerivAt (fun v => indiff f v r₂ (t r)) (cdf f v + (1 - cdf f (t r)) / 2) v :=
          fun v hv => hasDerivAt_indiff_r1 hf ⟨by linarith [hr1, hv.1], by linarith [hr_lt2, hr2, hv.2]⟩ hu_mem
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f v r₂ (t r)) (fun v => cdf f v + (1 - cdf f (t r)) / 2) hgt hcont_v hdiff_v
        refine ⟨ξ, ?_, hξe.symm⟩
        rw [abs_lt]; constructor <;> linarith [hξm.1, hξm.2, (abs_lt.mp hr_d1).1, (abs_lt.mp hr_d1).2]
    obtain ⟨ξ, hξ_d, hξ_eq⟩ := hξ_bound
    rw [hξ_eq]
    have h1 := hδ₁ (by rwa [Real.dist_eq])
    have h2 := hδ₂ (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at h1 h2 ⊢
    dsimp only [q₁]
    rw [show cdf f ξ + (1 - cdf f (t r)) / 2 - (cdf f r₁ + (1 - cdf f (t r₁)) / 2) =
      (cdf f ξ - cdf f r₁) + ((1 - cdf f (t r)) / 2 - (1 - cdf f (t r₁)) / 2) by ring]
    calc |(cdf f ξ - cdf f r₁) + ((1 - cdf f (t r)) / 2 - (1 - cdf f (t r₁)) / 2)|
        ≤ |cdf f ξ - cdf f r₁| + |(1 - cdf f (t r)) / 2 - (1 - cdf f (t r₁)) / 2| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  have hquot_eq : slope t r₁ =ᶠ[nhdsWithin r₁ {r₁}ᶜ] (fun r => (-ψ r) / φ r) := by
    filter_upwards [ht_spec.filter_mono nhdsWithin_le_nhds,
                    ht_Ioo.filter_mono nhdsWithin_le_nhds,
                    nhdsWithin_le_nhds (Ioo_mem_nhds hr1 h12),
                    self_mem_nhdsWithin] with r hrs hrm ⟨hr_pos, hr_lt2⟩ hne
    have htr_zero : indiff f r r₂ (t r) = 0 := by
      unfold IsCutoff at hrs
      rw [ite_eq_right hr_lt2.ne, ite_eq_right hr2.ne] at hrs
      rcases hrs with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [hrm.2]
    have hr_sub_ne : r - r₁ ≠ 0 := sub_ne_zero.mpr hne
    have htr_ne : t r ≠ t r₁ := by
      intro heq
      have hpos_strict : ∀ a b, 0 < a → a < b → b < r₂ → indiff f a r₂ (t r) < indiff f b r₂ (t r) := by
        intro a b ha hab hb
        have hcont_v : ContinuousOn (fun v => indiff f v r₂ (t r)) (Icc a b) :=
          fun v hv => (hasDerivAt_indiff_r1 hf ⟨by linarith [ha, hv.1], by linarith [hb, hr2, hv.2]⟩ ⟨by linarith [hrm.1], hrm.2.le⟩).continuousAt.continuousWithinAt
        have hdiff_v : ∀ v ∈ Ioo a b, HasDerivAt (fun v => indiff f v r₂ (t r)) (cdf f v + (1 - cdf f (t r)) / 2) v :=
          fun v hv => hasDerivAt_indiff_r1 hf ⟨by linarith [ha, hv.1], by linarith [hb, hr2, hv.2]⟩ ⟨by linarith [hrm.1], hrm.2.le⟩
        obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f v r₂ (t r)) (fun v => cdf f v + (1 - cdf f (t r)) / 2) hab hcont_v hdiff_v
        have hder_pos : 0 < cdf f ξ + (1 - cdf f (t r)) / 2 := by
          have hFξ : 0 ≤ cdf f ξ :=
            intervalIntegral.integral_nonneg (by linarith [ha, hξm.1]) (fun z hz => (hf.2.1 z ⟨hz.1, by linarith [hb, hr2, hξm.2, hz.2]⟩).le)
          have hFt : cdf f (t r) < 1 := by
            have htot : cdf f (t r) + ∫ z in (t r)..1, f z = 1 := by
              unfold cdf
              rw [intervalIntegral.integral_add_adjacent_intervals
                ((hf.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨by linarith [hrm.1], hrm.2.le⟩)).intervalIntegrable)
                ((hf.1.mono (uIcc_subset_Icc ⟨by linarith [hrm.1], hrm.2.le⟩ ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
              exact hf.2.2
            have hpos' : 0 < ∫ z in (t r)..1, f z :=
              intervalIntegral.integral_pos hrm.2 (hf.1.mono (Icc_subset_Icc (by linarith [hrm.1]) le_rfl))
                (fun z hz => (hf.2.1 z ⟨by linarith [hrm.1, hz.1], hz.2⟩).le)
                ⟨t r, left_mem_Icc.mpr hrm.2.le, hf.2.1 (t r) ⟨by linarith [hrm.1], hrm.2.le⟩⟩
            linarith
          linarith
        have := congrArg (· * (b - a)) hξe
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')] at this
        nlinarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hpos_strict r r₁ hr_pos hlt h12; rw [heq] at this htr_zero; linarith
      · have := hpos_strict r₁ r hr1 hgt hr_lt2; rw [heq] at this htr_zero; linarith
    have ht_sub_ne : t r - t r₁ ≠ 0 := sub_ne_zero.mpr htr_ne
    have hind_ne : indiff f r₁ r₂ (t r) ≠ 0 := by
      have hmono := indiff_strictMonoOn hf hr1.le h12 hr2.le
      rcases lt_or_gt_of_ne htr_ne with hlt | hgt
      · have := hmono ⟨hrm.1.le, hrm.2.le⟩ ⟨ht_mem.1.le, ht_mem.2.le⟩ hlt; linarith [ht0_zero]
      · have := hmono ⟨ht_mem.1.le, ht_mem.2.le⟩ ⟨hrm.1.le, hrm.2.le⟩ hgt; linarith [ht0_zero]
    rw [slope_def_field]
    dsimp only [φ, ψ]
    rw [ite_eq_right htr_ne, ite_eq_right (show r ≠ r₁ from hne), htr_zero, ht0_zero]
    field_simp [hr_sub_ne, ht_sub_ne, hind_ne]
    ring
  exact (hψ_lim.div hφ_lim hden_pos.ne').congr' hquot_eq.symm

/-! ## 8. Segment closed forms and existence of the equilibrium `(r₁*, r₂*, t*)` -/

lemma cutoff_mem_Ioo_of_indiff {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ a b : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ha : a ∈ Icc r₂ 1) (hb : b ∈ Icc r₂ 1)
    (hga : indiff f r₁ r₂ a < 0) (hgb : 0 < indiff f r₁ r₂ b) :
    cutoffOf f hf r₁ r₂ hr1 h12.le hr2.le ∈ Ioo a b := by
  have hs := cutoffOf_spec hf hr1 h12.le hr2.le
  have hmono := indiff_strictMonoOn hf hr1 h12 hr2.le
  have hab : a < b := by
    by_contra hc; push Not at hc
    have := hmono.monotoneOn hb ha hc
    linarith
  unfold IsCutoff at hs
  rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
  rcases hs with ⟨hm, hz⟩ | ⟨he, hle⟩
  · constructor
    · by_contra hc; push Not at hc
      have := hmono.monotoneOn ⟨hm.1.le, hm.2.le⟩ ha hc
      linarith
    · by_contra hc; push Not at hc
      have := hmono.monotoneOn hb ⟨hm.1.le, hm.2.le⟩ hc
      linarith
  · exfalso
    have := hmono.monotoneOn hb ⟨hr2.le, le_rfl⟩ hb.2
    linarith

lemma cutoff_lt_of_indiff_pos {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ b : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (hb : b ∈ Icc r₂ 1) (hgb : 0 < indiff f r₁ r₂ b) :
    cutoffOf f hf r₁ r₂ hr1 h12.le hr2.le < b := by
  have hs := cutoffOf_spec hf hr1 h12.le hr2.le
  have hmono := indiff_strictMonoOn hf hr1 h12 hr2.le
  unfold IsCutoff at hs
  rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
  rcases hs with ⟨hm, hz⟩ | ⟨he, hle⟩
  · by_contra hc; push Not at hc
    have := hmono.monotoneOn hb ⟨hm.1.le, hm.2.le⟩ hc; linarith
  · exfalso
    have := hmono.monotoneOn hb ⟨hr2.le, le_rfl⟩ hb.2; linarith

lemma cutoff_gt_of_indiff_neg {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ r₂ a : ℝ} (hr1 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (ha : a ∈ Ico r₂ 1) (hga : indiff f r₁ r₂ a < 0) :
    a < cutoffOf f hf r₁ r₂ hr1 h12.le hr2.le := by
  have hs := cutoffOf_spec hf hr1 h12.le hr2.le
  have hmono := indiff_strictMonoOn hf hr1 h12 hr2.le
  unfold IsCutoff at hs
  rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
  rcases hs with ⟨hm, hz⟩ | ⟨he, hle⟩
  · by_contra hc; push Not at hc
    have := hmono.monotoneOn ⟨hm.1.le, hm.2.le⟩ ⟨ha.1, ha.2.le⟩ hc; linarith
  · rw [he]; exact ha.2

lemma hasDerivAt_foc2_t {f : ℝ → ℝ} (hf : ValidDensity f)
    {r₁ t : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (foc2Val f r₁) ((1 - cdf f t) / 2 - f t * (3 * t / 2 - r₁)) t := by
  have hF : HasDerivAt (cdf f) (f t) t := hasDerivAt_integral_Ioo hf.1 ⟨le_rfl, by norm_num⟩ ht
  have hZ : HasDerivAt (intZf f r₁) (t * f t) t :=
    hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul hf.1) hr1 ht
  have hp : HasDerivAt (fun u => 1 - cdf f u) (-f t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub hF).congr_deriv (by ring)
  have hfeq : foc2Val f r₁ = (fun u => (1 - cdf f u) / 2 * u - (cdf f r₁ + (1 - cdf f u)) * r₁ - intZf f r₁ u) := by
    ext u; unfold foc2Val; ring
  rw [hfeq]
  have hd := (((hp.div_const 2).mul (hasDerivAt_id t)).sub
    (((hasDerivAt_const t (cdf f r₁)).add hp).mul_const r₁)).sub hZ
  exact hd.congr_deriv (by dsimp; ring)

lemma G0_seg2 {x : ℝ} (hlo : k₂ < x) (hhi : x ≤ k₃) :
    G0 x = 4399 / 10000000 + h₁ * (x - k₂) := by
  have h1 : ¬ x ≤ k₁ := by linarith [show k₁ < k₂ by norm_num [k₁, k₂]]
  have h2 : ¬ x ≤ k₂ := not_le.mpr hlo
  unfold G0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hhi]

lemma G0_seg6 {x : ℝ} (hlo : k₆ < x) :
    G0 x = 919077 / 10000000 + h₂ * (x - k₆) := by
  have h1 : ¬ x ≤ k₁ := by linarith [show k₁ < k₆ by norm_num [k₁, k₆]]
  have h2 : ¬ x ≤ k₂ := by linarith [show k₂ < k₆ by norm_num [k₂, k₆]]
  have h3 : ¬ x ≤ k₃ := by linarith [show k₃ < k₆ by norm_num [k₃, k₆]]
  have h4 : ¬ x ≤ k₄ := by linarith [show k₄ < k₆ by norm_num [k₄, k₆]]
  have h5 : ¬ x ≤ k₅ := by linarith [show k₅ < k₆ by norm_num [k₅, k₆]]
  have h6 : ¬ x ≤ k₆ := not_le.mpr hlo
  unfold G0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

lemma Zf0_seg2 {x : ℝ} (hlo : k₂ < x) (hhi : x ≤ k₃) :
    Zf0 x = 1907951 / 15000000000 + k₂ * h₁ * (x - k₂) + (h₁ / 2) * (x - k₂) ^ 2 := by
  have h1 : ¬ x ≤ k₁ := by linarith [show k₁ < k₂ by norm_num [k₁, k₂]]
  have h2 : ¬ x ≤ k₂ := not_le.mpr hlo
  unfold Zf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hhi]

lemma Zf0_seg6 {x : ℝ} (hlo : k₆ < x) :
    Zf0 x = 954720281 / 15000000000 + k₆ * h₂ * (x - k₆) + (h₂ / 2) * (x - k₆) ^ 2 := by
  have h1 : ¬ x ≤ k₁ := by linarith [show k₁ < k₆ by norm_num [k₁, k₆]]
  have h2 : ¬ x ≤ k₂ := by linarith [show k₂ < k₆ by norm_num [k₂, k₆]]
  have h3 : ¬ x ≤ k₃ := by linarith [show k₃ < k₆ by norm_num [k₃, k₆]]
  have h4 : ¬ x ≤ k₄ := by linarith [show k₄ < k₆ by norm_num [k₄, k₆]]
  have h5 : ¬ x ≤ k₅ := by linarith [show k₅ < k₆ by norm_num [k₅, k₆]]
  have h6 : ¬ x ≤ k₆ := not_le.mpr hlo
  unfold Zf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

lemma ZFf0_seg6 {x : ℝ} (hlo : k₆ < x) :
    ZFf0 x = zFfSeg (56244011805031 / 15625000000000000) k₆ (919077 / 10000000) h₂ 0 x := by
  have h1 : ¬ x ≤ k₁ := by linarith [show k₁ < k₆ by norm_num [k₁, k₆]]
  have h2 : ¬ x ≤ k₂ := by linarith [show k₂ < k₆ by norm_num [k₂, k₆]]
  have h3 : ¬ x ≤ k₃ := by linarith [show k₃ < k₆ by norm_num [k₃, k₆]]
  have h4 : ¬ x ≤ k₄ := by linarith [show k₄ < k₆ by norm_num [k₄, k₆]]
  have h5 : ¬ x ≤ k₅ := by linarith [show k₅ < k₆ by norm_num [k₅, k₆]]
  have h6 : ¬ x ≤ k₆ := not_le.mpr hlo
  unfold ZFf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6]

lemma f0_eq_seg6 {x : ℝ} (hlo : k₆ ≤ x) : f0 x = h₂ / M := by
  unfold f0; rw [g0_eq_seg6 hlo]

lemma f0_eq_seg2 {x : ℝ} (hlo : k₂ ≤ x) (hhi : x ≤ k₃) : f0 x = h₁ / M := by
  unfold f0; rw [g0_eq_seg2 hlo hhi]

/-- `foc2Val f0 r₁` is strictly decreasing on `[k₆, 1]` for every `r₁ ∈ [0, 1/2]`. -/
lemma strictAntiOn_foc2_seg6 {r₁ : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) (1 / 2)) :
    StrictAntiOn (foc2Val f0 r₁) (Icc k₆ 1) := by
  have hr1' : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr1.1, by linarith [hr1.2]⟩
  have hderiv : ∀ t ∈ Ioo k₆ 1, HasDerivAt (foc2Val f0 r₁) ((1 - cdf f0 t) / 2 - f0 t * (3 * t / 2 - r₁)) t :=
    fun t ht => hasDerivAt_foc2_t validDensity_f0 hr1' ⟨by norm_num [k₆] at *; linarith [ht.1], ht.2⟩
  have hcont : ContinuousOn (foc2Val f0 r₁) (Icc k₆ 1) := by
    have heq : EqOn (foc2Val f0 r₁) (fun t =>
        (1 / 2) * (1 - (919077 / 10000000 + h₂ * (t - k₆)) / M) * t
        - (G0 r₁ / M + (1 - (919077 / 10000000 + h₂ * (t - k₆)) / M)) * r₁
        - ((954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + (h₂ / 2) * (t - k₆) ^ 2) - Zf0 r₁) / M)
        (Icc k₆ 1) := by
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [k₆] at *; linarith [ht.1], ht.2⟩
      unfold foc2Val
      rw [cdf_f0 t ht', cdf_f0 r₁ hr1', intZf_f0 hr1' ht']
      have hG : G0 t = 919077 / 10000000 + h₂ * (t - k₆) := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · norm_num [G0, k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅]
        · exact G0_seg6 hgt
      have hZ : Zf0 t = 954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + (h₂ / 2) * (t - k₆) ^ 2 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · norm_num [Zf0, k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅]
        · exact Zf0_seg6 hgt
      rw [hG, hZ]
    refine ContinuousOn.congr ?_ heq
    fun_prop
  have hneg : ∀ t ∈ Ioo k₆ 1, (1 - cdf f0 t) / 2 - f0 t * (3 * t / 2 - r₁) < 0 := by
    intro t ht
    have hF0 : 0 ≤ cdf f0 t :=
      intervalIntegral.integral_nonneg (by norm_num [k₆] at *; linarith [ht.1])
        (fun z hz => (f0_pos z).le)
    rw [f0_eq_seg6 ht.1.le]
    have hM := M_pos
    have : (1 - cdf f0 t) / 2 ≤ 1 / 2 := by linarith
    have : 40 < h₂ / M := by norm_num [h₂, M]
    have : (97 : ℝ) / 100 ≤ 3 * t / 2 - r₁ := by norm_num [k₆] at *; linarith [ht.1, hr1.2]
    nlinarith
  exact strictAntiOn_of_deriv_neg (convex_Icc k₆ 1) hcont (fun t ht => by
    rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]; exact hneg t ht)

/-- Equilibrium box constants for `f0`. -/
def r1Lo : ℝ := 34327515 / 100000000
def r1Hi : ℝ := 34327536 / 100000000
def r1Mid : ℝ := 343275255 / 1000000000
def r2Lo : ℝ := 46990490 / 100000000
def r2Hi : ℝ := 46990493 / 100000000
def R1Lb : ℝ := 46268 / 100000
def R2Lb : ℝ := 40713 / 100000

private def tCap (r₁ : ℝ) : ℝ := 9814786038 / 10000000000 - (1674 / 100000) * (r₁ - r1Mid)
private def tFloor (r₁ : ℝ) : ℝ := 9814786043 / 10000000000 - (1674 / 100000) * (r₁ - r1Mid)

lemma eqBox_t_bounds {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi)
    (hr1_0 : 0 ≤ r₁) (hr1_2 : r₁ < r₂) (hr2_1 : r₂ < 1) :
    cutoffOf f0 validDensity_f0 r₁ r₂ hr1_0 hr1_2.le hr2_1.le ∈
      Ioo (9814786 / 10000000) (9814787 / 10000000) := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr1_0, by linarith⟩
  have hG1 : G0 r₁ = 4399 / 10000000 + h₁ * (r₁ - k₂) :=
    G0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  have hZ1 : Zf0 r₁ = 1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2 :=
    Zf0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  refine cutoff_mem_Ioo_of_indiff validDensity_f0 hr1_0 hr1_2 hr2_1
    ⟨by norm_num [r2Hi] at *; linarith [hr2.2], by norm_num⟩
    ⟨by norm_num [r2Hi] at *; linarith [hr2.2], by norm_num⟩ ?_ ?_
  · rw [indiff_f0 hr1_Icc (by norm_num), hG1, hZ1,
        G0_seg6 (by norm_num [k₆]), Zf0_seg6 (by norm_num [k₆])]
    have hM := M_pos
    have hmul : (((4399 / 10000000 + h₁ * (r₁ - k₂)) / M +
          (1 - (919077 / 10000000 + h₂ * (9814786 / 10000000 - k₆)) / M) / 2) * r₁ +
        (954720281 / 15000000000 + k₆ * h₂ * (9814786 / 10000000 - k₆) + h₂ / 2 * (9814786 / 10000000 - k₆) ^ 2 -
          (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M -
        (1 - (1 - (919077 / 10000000 + h₂ * (9814786 / 10000000 - k₆)) / M) / 2) * r₂) * M < 0 := by
      field_simp [hM.ne']
      have h1 := hr1.1; have h2 := hr1.2; have h3 := hr2.1; have h4 := hr2.2
      norm_num [r1Lo, r1Hi, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *
      nlinarith [sq_nonneg (r₁ - 34327515 / 100000000)]
    nlinarith
  · rw [indiff_f0 hr1_Icc (by norm_num), hG1, hZ1,
        G0_seg6 (by norm_num [k₆]), Zf0_seg6 (by norm_num [k₆])]
    have hM := M_pos
    have hmul : 0 < (((4399 / 10000000 + h₁ * (r₁ - k₂)) / M +
          (1 - (919077 / 10000000 + h₂ * (9814787 / 10000000 - k₆)) / M) / 2) * r₁ +
        (954720281 / 15000000000 + k₆ * h₂ * (9814787 / 10000000 - k₆) + h₂ / 2 * (9814787 / 10000000 - k₆) ^ 2 -
          (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M -
        (1 - (1 - (919077 / 10000000 + h₂ * (9814787 / 10000000 - k₆)) / M) / 2) * r₂) * M := by
      field_simp [hM.ne']
      have h1 := hr1.1; have h2 := hr1.2; have h3 := hr2.1; have h4 := hr2.2
      norm_num [r1Lo, r1Hi, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *
      nlinarith [sq_nonneg (r₁ - 34327515 / 100000000)]
    nlinarith

lemma foc2_r2Lo_pos {r₁ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi)
    (hr1_0 : 0 ≤ r₁) (hr1_2 : r₁ < r2Lo) (hr2_1 : r2Lo < 1) :
    0 < foc2Val f0 r₁ (cutoffOf f0 validDensity_f0 r₁ r2Lo hr1_0 hr1_2.le hr2_1.le) := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr1_0, by linarith⟩
  have hr1_half : r₁ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hr1_0, by norm_num [r1Hi] at *; linarith [hr1.2]⟩
  have hG1 : G0 r₁ = 4399 / 10000000 + h₁ * (r₁ - k₂) :=
    G0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  have hZ1 : Zf0 r₁ = 1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2 :=
    Zf0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  have ht_k6 : k₆ < tCap r₁ := by
    have h1 := hr1.1; have h2 := hr1.2
    unfold tCap; norm_num [k₆, r1Lo, r1Hi, r1Mid] at *; linarith
  have ht_1 : tCap r₁ ≤ 1 := by
    have h1 := hr1.1; have h2 := hr1.2
    unfold tCap; norm_num [r1Lo, r1Hi, r1Mid] at *; linarith
  have hg_pos : 0 < indiff f0 r₁ r2Lo (tCap r₁) := by
    rw [indiff_f0 hr1_Icc ⟨by norm_num [k₆] at *; linarith, ht_1⟩, hG1, hZ1, G0_seg6 ht_k6, Zf0_seg6 ht_k6]
    have hM := M_pos
    rw [← mul_pos_iff_of_pos_right hM]
    field_simp [hM.ne']
    set u := r₁ - r1Mid
    have hu : |u| ≤ 105 / 1000000000 := by
      rw [abs_le]; have h1 := hr1.1; have h2 := hr1.2
      norm_num [u, r1Lo, r1Hi, r1Mid] at *; constructor <;> linarith
    have hu_lo := (abs_le.mp hu).1; have hu_hi := (abs_le.mp hu).2
    have hu2 : u ^ 2 ≤ (105 / 1000000000 : ℝ) ^ 2 := by nlinarith
    have htc_eq : tCap r₁ = 9814786038 / 10000000000 - (1674 / 100000) * u := rfl
    have hr1_eq : r₁ = r1Mid + u := by ring
    rw [htc_eq, hr1_eq]
    norm_num [r1Mid, r2Lo, k₂, k₆, h₁, h₂, M]
    nlinarith [sq_nonneg u]
  have ht_lt : cutoffOf f0 validDensity_f0 r₁ r2Lo hr1_0 hr1_2.le hr2_1.le < tCap r₁ :=
    cutoff_lt_of_indiff_pos validDensity_f0 hr1_0 hr1_2 hr2_1
      ⟨by norm_num [k₆, r2Lo] at *; linarith, ht_1⟩ hg_pos
  have ht_ge : k₆ ≤ cutoffOf f0 validDensity_f0 r₁ r2Lo hr1_0 hr1_2.le hr2_1.le := by
    have hb := eqBox_t_bounds hr1 ⟨le_rfl, by norm_num [r2Lo, r2Hi]⟩ hr1_0 hr1_2 hr2_1
    norm_num [k₆] at *; linarith [hb.1]
  have hf2_pos : 0 < foc2Val f0 r₁ (tCap r₁) := by
    unfold foc2Val
    rw [cdf_f0 (tCap r₁) ⟨by norm_num [k₆] at *; linarith, ht_1⟩, cdf_f0 r₁ hr1_Icc,
        intZf_f0 hr1_Icc ⟨by norm_num [k₆] at *; linarith, ht_1⟩, hG1, hZ1, G0_seg6 ht_k6, Zf0_seg6 ht_k6]
    have hM := M_pos
    rw [← mul_pos_iff_of_pos_right hM]
    field_simp [hM.ne']
    set u := r₁ - r1Mid
    have hu : |u| ≤ 105 / 1000000000 := by
      rw [abs_le]; have h1 := hr1.1; have h2 := hr1.2
      norm_num [u, r1Lo, r1Hi, r1Mid] at *; constructor <;> linarith
    have hu_lo := (abs_le.mp hu).1; have hu_hi := (abs_le.mp hu).2
    have hu2 : u ^ 2 ≤ (105 / 1000000000 : ℝ) ^ 2 := by nlinarith
    have htc_eq : tCap r₁ = 9814786038 / 10000000000 - (1674 / 100000) * u := rfl
    have hr1_eq : r₁ = r1Mid + u := by ring
    rw [htc_eq, hr1_eq]
    norm_num [r1Mid, k₂, k₆, h₁, h₂, M]
    nlinarith [sq_nonneg u]
  exact lt_trans hf2_pos (strictAntiOn_foc2_seg6 hr1_half ⟨ht_ge, by linarith⟩ ⟨ht_k6.le, ht_1⟩ ht_lt)

lemma foc2_r2Hi_neg {r₁ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi)
    (hr1_0 : 0 ≤ r₁) (hr1_2 : r₁ < r2Hi) (hr2_1 : r2Hi < 1) :
    foc2Val f0 r₁ (cutoffOf f0 validDensity_f0 r₁ r2Hi hr1_0 hr1_2.le hr2_1.le) < 0 := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr1_0, by linarith⟩
  have hr1_half : r₁ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hr1_0, by norm_num [r1Hi] at *; linarith [hr1.2]⟩
  have hG1 : G0 r₁ = 4399 / 10000000 + h₁ * (r₁ - k₂) :=
    G0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  have hZ1 : Zf0 r₁ = 1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2 :=
    Zf0_seg2 (by norm_num [r1Lo, k₂] at *; linarith [hr1.1]) (by norm_num [r1Hi, k₃] at *; linarith [hr1.2])
  have ht_k6 : k₆ < tFloor r₁ := by
    have h1 := hr1.1; have h2 := hr1.2
    unfold tFloor; norm_num [k₆, r1Lo, r1Hi, r1Mid] at *; linarith
  have ht_1 : tFloor r₁ < 1 := by
    have h1 := hr1.1; have h2 := hr1.2
    unfold tFloor; norm_num [r1Lo, r1Hi, r1Mid] at *; linarith
  have hg_neg : indiff f0 r₁ r2Hi (tFloor r₁) < 0 := by
    rw [indiff_f0 hr1_Icc ⟨by norm_num [k₆] at *; linarith, ht_1.le⟩, hG1, hZ1, G0_seg6 ht_k6, Zf0_seg6 ht_k6]
    have hM := M_pos
    have hmul : (((4399 / 10000000 + h₁ * (r₁ - k₂)) / M +
          (1 - (919077 / 10000000 + h₂ * (tFloor r₁ - k₆)) / M) / 2) * r₁ +
        (954720281 / 15000000000 + k₆ * h₂ * (tFloor r₁ - k₆) + h₂ / 2 * (tFloor r₁ - k₆) ^ 2 -
          (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M -
        (1 - (1 - (919077 / 10000000 + h₂ * (tFloor r₁ - k₆)) / M) / 2) * r2Hi) * M < 0 := by
      field_simp [hM.ne']
      set u := r₁ - r1Mid
      have hu : |u| ≤ 105 / 1000000000 := by
        rw [abs_le]; have h1 := hr1.1; have h2 := hr1.2
        norm_num [u, r1Lo, r1Hi, r1Mid] at *; constructor <;> linarith
      have hu_lo := (abs_le.mp hu).1; have hu_hi := (abs_le.mp hu).2
      have hu2 : u ^ 2 ≤ (105 / 1000000000 : ℝ) ^ 2 := by nlinarith
      have htf_eq : tFloor r₁ = 9814786043 / 10000000000 - (1674 / 100000) * u := rfl
      have hr1_eq : r₁ = r1Mid + u := by ring
      rw [htf_eq, hr1_eq]
      norm_num [r1Mid, r2Hi, k₂, k₆, h₁, h₂, M]
      nlinarith [sq_nonneg u]
    nlinarith
  have ht_gt : tFloor r₁ < cutoffOf f0 validDensity_f0 r₁ r2Hi hr1_0 hr1_2.le hr2_1.le :=
    cutoff_gt_of_indiff_neg validDensity_f0 hr1_0 hr1_2 hr2_1
      ⟨by norm_num [k₆, r2Hi] at *; linarith, ht_1⟩ hg_neg
  have ht_le : cutoffOf f0 validDensity_f0 r₁ r2Hi hr1_0 hr1_2.le hr2_1.le ≤ 1 := by
    have hb := eqBox_t_bounds hr1 ⟨by norm_num [r2Lo, r2Hi], le_rfl⟩ hr1_0 hr1_2 hr2_1
    linarith [hb.2]
  have hf2_neg : foc2Val f0 r₁ (tFloor r₁) < 0 := by
    unfold foc2Val
    rw [cdf_f0 (tFloor r₁) ⟨by norm_num [k₆] at *; linarith, ht_1.le⟩, cdf_f0 r₁ hr1_Icc,
        intZf_f0 hr1_Icc ⟨by norm_num [k₆] at *; linarith, ht_1.le⟩, hG1, hZ1, G0_seg6 ht_k6, Zf0_seg6 ht_k6]
    have hM := M_pos
    have hmul : ((1 - (919077 / 10000000 + h₂ * (tFloor r₁ - k₆)) / M) / 2 * tFloor r₁ -
        ((4399 / 10000000 + h₁ * (r₁ - k₂)) / M + (1 - (919077 / 10000000 + h₂ * (tFloor r₁ - k₆)) / M)) * r₁ -
        (954720281 / 15000000000 + k₆ * h₂ * (tFloor r₁ - k₆) + h₂ / 2 * (tFloor r₁ - k₆) ^ 2 -
          (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M) * M < 0 := by
      field_simp [hM.ne']
      set u := r₁ - r1Mid
      have hu : |u| ≤ 105 / 1000000000 := by
        rw [abs_le]; have h1 := hr1.1; have h2 := hr1.2
        norm_num [u, r1Lo, r1Hi, r1Mid] at *; constructor <;> linarith
      have hu_lo := (abs_le.mp hu).1; have hu_hi := (abs_le.mp hu).2
      have hu2 : u ^ 2 ≤ (105 / 1000000000 : ℝ) ^ 2 := by nlinarith
      have htf_eq : tFloor r₁ = 9814786043 / 10000000000 - (1674 / 100000) * u := rfl
      have hr1_eq : r₁ = r1Mid + u := by ring
      rw [htf_eq, hr1_eq]
      norm_num [r1Mid, k₂, k₆, h₁, h₂, M]
      nlinarith [sq_nonneg u]
    nlinarith
  exact lt_trans (strictAntiOn_foc2_seg6 hr1_half ⟨ht_k6.le, ht_1.le⟩ ⟨by linarith, ht_le⟩ ht_gt) hf2_neg

/-- Helper: total cutoff function on all of `ℝ` (returns `cutoffOf` inside the valid region, `0` outside). -/
private noncomputable def tTot (r₁ r₂ : ℝ) : ℝ :=
  if h : 0 ≤ r₁ ∧ r₁ ≤ r₂ ∧ r₂ ≤ 1 then cutoffOf f0 validDensity_f0 r₁ r₂ h.1 h.2.1 h.2.2 else 0

private lemma tTot_eq {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h21 : r₂ ≤ 1) :
    tTot r₁ r₂ = cutoffOf f0 validDensity_f0 r₁ r₂ h0 h12 h21 := by
  unfold tTot; rw [dite_eq_left ⟨h0, h12, h21⟩]

private lemma tTot_spec_eq {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi) :
    IsCutoff f0 r₁ r₂ (tTot r₁ r₂) := by
  have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have h12 : r₁ ≤ r₂ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2.1]
  have h21 : r₂ ≤ 1 := by norm_num [r2Hi] at *; linarith [hr2.2]
  rw [tTot_eq h0 h12 h21]; exact cutoffOf_spec validDensity_f0 h0 h12 h21

private lemma tTot_mem_eq {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi) :
    tTot r₁ r₂ ∈ Ioo (9814786 / 10000000) (9814787 / 10000000) := by
  have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have h12 : r₁ < r₂ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2.1]
  have h21 : r₂ < 1 := by norm_num [r2Hi] at *; linarith [hr2.2]
  rw [tTot_eq h0 h12.le h21.le]; exact eqBox_t_bounds hr1 hr2 h0 h12 h21

private lemma continuousAt_tTot_r2 {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi) :
    ContinuousAt (fun r => tTot r₁ r) r₂ := by
  have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have h12 : r₁ < r₂ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2.1]
  have h21 : r₂ < 1 := by norm_num [r2Hi] at *; linarith [hr2.2]
  have hspec : ∀ᶠ r in nhds r₂, IsCutoff f0 r₁ r (tTot r₁ r) := by
    filter_upwards [Ioo_mem_nhds h12 h21] with r hr
    rw [tTot_eq h0 hr.1.le hr.2.le]; exact cutoffOf_spec validDensity_f0 h0 hr.1.le hr.2.le
  have hm := tTot_mem_eq hr1 hr2
  exact continuousAt_cutoff_r2 validDensity_f0 h0 h12 h21 hspec
    ⟨by norm_num [r2Hi] at *; linarith [hm.1, hr2.2], by linarith [hm.2]⟩

private lemma continuousAt_tTot_r1 {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi) :
    ContinuousAt (fun r => tTot r r₂) r₁ := by
  have h0 : 0 < r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have h12 : r₁ < r₂ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2.1]
  have h21 : r₂ < 1 := by norm_num [r2Hi] at *; linarith [hr2.2]
  have hspec : ∀ᶠ r in nhds r₁, IsCutoff f0 r r₂ (tTot r r₂) := by
    filter_upwards [Ioo_mem_nhds h0 h12] with r hr
    rw [tTot_eq hr.1.le hr.2.le h21.le]; exact cutoffOf_spec validDensity_f0 hr.1.le hr.2.le h21.le
  have hm := tTot_mem_eq hr1 hr2
  exact continuousAt_cutoff_r1 validDensity_f0 h0 h12 h21 hspec
    ⟨by norm_num [r2Hi] at *; linarith [hm.1, hr2.2], by linarith [hm.2]⟩

/-- Continuous map `foc2(r₁, r₂) = foc2Val f0 r₁ (tTot r₁ r₂)` on the equilibrium box. -/
private lemma continuousOn_foc2_r2 {r₁ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) :
    ContinuousOn (fun r₂ => foc2Val f0 r₁ (tTot r₁ r₂)) (Icc r2Lo r2Hi) := by
  have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨h0, by norm_num [r1Hi] at *; linarith [hr1.2]⟩
  intro r₂ hr2
  have hct : ContinuousAt (fun r => tTot r₁ r) r₂ := continuousAt_tTot_r2 hr1 hr2
  have hm := tTot_mem_eq hr1 hr2
  have htk : tTot r₁ r₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hcf2 : ContinuousAt (foc2Val f0 r₁) (tTot r₁ r₂) :=
    (hasDerivAt_foc2_t validDensity_f0 hr1_Icc htk).continuousAt
  exact (hcf2.comp hct).continuousWithinAt

private lemma continuousAt_foc2_r1_fixed_r2 {r₁ r₂ : ℝ} (hr1 : r₁ ∈ Icc r1Lo r1Hi) (hr2 : r₂ ∈ Icc r2Lo r2Hi) :
    ContinuousAt (fun r => foc2Val f0 r (tTot r r₂)) r₁ := by
  have h0 : 0 < r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
  have h12 : r₁ < r₂ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2.1]
  have h21 : r₂ < 1 := by norm_num [r2Hi] at *; linarith [hr2.2]
  have hct : ContinuousAt (fun r => tTot r r₂) r₁ := continuousAt_tTot_r1 hr1 hr2
  have heq : ∀ᶠ r in nhds r₁, foc2Val f0 r (tTot r r₂) =
      (1 / 2) * (1 - G0 (tTot r r₂) / M) * tTot r r₂
      - (G0 r / M + (1 - G0 (tTot r r₂) / M)) * r
      - (Zf0 (tTot r r₂) - Zf0 r) / M := by
    have ht_ev : ∀ᶠ r in nhds r₁, tTot r r₂ ∈ Ioo (0 : ℝ) 1 :=
      hct.eventually (isOpen_Ioo.mem_nhds ⟨by linarith [(tTot_mem_eq hr1 hr2).1], by linarith [(tTot_mem_eq hr1 hr2).2]⟩)
    filter_upwards [Ioo_mem_nhds h0 h12, ht_ev] with r hr htr
    unfold foc2Val
    rw [cdf_f0 (tTot r r₂) ⟨htr.1.le, htr.2.le⟩, cdf_f0 r ⟨hr.1.le, by linarith [hr.2, h21]⟩,
        intZf_f0 ⟨hr.1.le, by linarith [hr.2, h21]⟩ ⟨htr.1.le, htr.2.le⟩]
  have hG1_ev : ∀ᶠ r in nhds r₁, G0 r = 4399 / 10000000 + h₁ * (r - k₂) := by
    filter_upwards [Ioo_mem_nhds (show k₂ < r₁ by norm_num [r1Lo, k₂] at *; linarith [hr1.1])
      (show r₁ < k₃ by norm_num [r1Hi, k₃] at *; linarith [hr1.2])] with r hr
    exact G0_seg2 hr.1 hr.2.le
  have hZ1_ev : ∀ᶠ r in nhds r₁, Zf0 r = 1907951 / 15000000000 + k₂ * h₁ * (r - k₂) + (h₁ / 2) * (r - k₂) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (show k₂ < r₁ by norm_num [r1Lo, k₂] at *; linarith [hr1.1])
      (show r₁ < k₃ by norm_num [r1Hi, k₃] at *; linarith [hr1.2])] with r hr
    exact Zf0_seg2 hr.1 hr.2.le
  have hGt_ev : ∀ᶠ r in nhds r₁, G0 (tTot r r₂) = 919077 / 10000000 + h₂ * (tTot r r₂ - k₆) := by
    have ht_ev : ∀ᶠ r in nhds r₁, k₆ < tTot r r₂ :=
      hct.eventually (isOpen_Ioi.mem_nhds (by norm_num [k₆] at *; linarith [(tTot_mem_eq hr1 hr2).1]))
    filter_upwards [ht_ev] with r hr; exact G0_seg6 hr
  have hZt_ev : ∀ᶠ r in nhds r₁, Zf0 (tTot r r₂) = 954720281 / 15000000000 + k₆ * h₂ * (tTot r r₂ - k₆) + (h₂ / 2) * (tTot r r₂ - k₆) ^ 2 := by
    have ht_ev : ∀ᶠ r in nhds r₁, k₆ < tTot r r₂ :=
      hct.eventually (isOpen_Ioi.mem_nhds (by norm_num [k₆] at *; linarith [(tTot_mem_eq hr1 hr2).1]))
    filter_upwards [ht_ev] with r hr; exact Zf0_seg6 hr
  have heq' : ∀ᶠ r in nhds r₁, foc2Val f0 r (tTot r r₂) =
      (1 / 2) * (1 - (919077 / 10000000 + h₂ * (tTot r r₂ - k₆)) / M) * tTot r r₂
      - ((4399 / 10000000 + h₁ * (r - k₂)) / M + (1 - (919077 / 10000000 + h₂ * (tTot r r₂ - k₆)) / M)) * r
      - ((954720281 / 15000000000 + k₆ * h₂ * (tTot r r₂ - k₆) + (h₂ / 2) * (tTot r r₂ - k₆) ^ 2)
         - (1907951 / 15000000000 + k₂ * h₁ * (r - k₂) + (h₁ / 2) * (r - k₂) ^ 2)) / M := by
    filter_upwards [heq, hG1_ev, hZ1_ev, hGt_ev, hZt_ev] with r h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
  refine ContinuousAt.congr ?_ (heq'.mono (fun _ h => h.symm))
  fun_prop

set_option maxHeartbeats 1200000 in
/-- Existence of an asymmetric interior stationary point `(r₁*, r₂*, t*)` in the equilibrium box
with exact revenue lower bounds `R1Lb` and `R2Lb`, proved by nested 1D IVT. -/
theorem eq_exists :
    ∃ r₁ r₂ t,
      r₁ ∈ Ioo r1Lo r1Hi ∧ r₂ ∈ Ioo r2Lo r2Hi ∧
      t ∈ Ioo (9814786 / 10000000) (9814787 / 10000000) ∧
      IsCutoff f0 r₁ r₂ t ∧
      foc1Val f0 r₁ r₂ t = 0 ∧
      foc2Val f0 r₁ t = 0 ∧
      R1Lb ≤ R₁Ord f0 r₁ r₂ t ∧
      R2Lb ≤ R₂Ord f0 r₁ r₂ t := by
  -- For each r₁ ∈ [r1Lo, r1Hi], strict antitonicity + IVT gives a unique r₂*(r₁) ∈ (r2Lo, r2Hi)
  have hstrict_r2 : ∀ r₁ ∈ Icc r1Lo r1Hi, StrictAntiOn (fun r₂ => foc2Val f0 r₁ (tTot r₁ r₂)) (Icc r2Lo r2Hi) := by
    intro r₁ hr1 a ha b hb hab
    have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
    have ha12 : r₁ < a := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, ha.1]
    have hb21 : b < 1 := by norm_num [r2Hi] at *; linarith [hb.2]
    have hma := tTot_mem_eq hr1 ha
    have hmb := tTot_mem_eq hr1 hb
    have hlt_t : tTot r₁ a < tTot r₁ b := by
      have hle : tTot r₁ a ≤ tTot r₁ b :=
        cutoff_mono_r2 validDensity_f0 h0 ha12 hab hb21.le
          (tTot_spec_eq hr1 ha) (tTot_spec_eq hr1 hb)
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        have hsa := tTot_spec_eq hr1 ha
        have hsb := tTot_spec_eq hr1 hb
        unfold IsCutoff at hsa hsb
        rw [ite_eq_right ha12.ne, ite_eq_right (by linarith : a ≠ 1)] at hsa
        rw [ite_eq_right (by linarith : r₁ ≠ b), ite_eq_right hb21.ne] at hsb
        have hza : indiff f0 r₁ a (tTot r₁ a) = 0 := by
          rcases hsa with ⟨_, hz⟩ | ⟨he, _⟩
          · exact hz
          · linarith [hma.2]
        have hzb : indiff f0 r₁ b (tTot r₁ b) = 0 := by
          rcases hsb with ⟨_, hz⟩ | ⟨he, _⟩
          · exact hz
          · linarith [hmb.2]
        have hdiff : indiff f0 r₁ b (tTot r₁ a) - indiff f0 r₁ a (tTot r₁ a) =
            -(1 - (1 - cdf f0 (tTot r₁ a)) / 2) * (b - a) := by unfold indiff; ring
        have hF0 : 0 ≤ cdf f0 (tTot r₁ b) :=
          intervalIntegral.integral_nonneg (by linarith [hmb.1]) (fun z _ => (f0_pos z).le)
        rw [heq] at hza hdiff; rw [hzb, hza] at hdiff
        have : 0 < 1 - (1 - cdf f0 (tTot r₁ b)) / 2 := by linarith
        nlinarith
      · exact hlt
    exact strictAntiOn_foc2_seg6 ⟨h0, by norm_num [r1Hi] at *; linarith [hr1.2]⟩
      ⟨by norm_num [k₆] at *; linarith [hma.1], by linarith [hma.2]⟩
      ⟨by norm_num [k₆] at *; linarith [hmb.1], by linarith [hmb.2]⟩ hlt_t
  have hex_r2 : ∀ r₁ ∈ Icc r1Lo r1Hi, ∃ r₂ ∈ Ioo r2Lo r2Hi, foc2Val f0 r₁ (tTot r₁ r₂) = 0 := by
    intro r₁ hr1
    have h0 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
    have hlo12 : r₁ < r2Lo := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2]
    have hhi12 : r₁ < r2Hi := by norm_num [r1Hi, r2Hi] at *; linarith [hr1.2]
    have hpos : 0 < foc2Val f0 r₁ (tTot r₁ r2Lo) := by
      rw [tTot_eq h0 hlo12.le (by norm_num [r2Lo])]
      exact foc2_r2Lo_pos hr1 h0 hlo12 (by norm_num [r2Lo])
    have hneg : foc2Val f0 r₁ (tTot r₁ r2Hi) < 0 := by
      rw [tTot_eq h0 hhi12.le (by norm_num [r2Hi])]
      exact foc2_r2Hi_neg hr1 h0 hhi12 (by norm_num [r2Hi])
    have hcont := continuousOn_foc2_r2 hr1
    have hmem : (0 : ℝ) ∈ Icc (foc2Val f0 r₁ (tTot r₁ r2Hi)) (foc2Val f0 r₁ (tTot r₁ r2Lo)) :=
      ⟨hneg.le, hpos.le⟩
    obtain ⟨r₂, hr2, hz⟩ := intermediate_value_Icc' (by norm_num [r2Lo, r2Hi]) hcont hmem
    refine ⟨r₂, ⟨?_, ?_⟩, hz⟩
    · rcases eq_or_lt_of_le hr2.1 with rfl | hgt
      · linarith
      · exact hgt
    · rcases eq_or_lt_of_le hr2.2 with rfl | hlt
      · linarith
      · exact hlt
  -- Choose the implicit response r2fn : ℝ → ℝ
  classical
  let r2fn : ℝ → ℝ := fun r₁ =>
    if h : r₁ ∈ Icc r1Lo r1Hi then (hex_r2 r₁ h).choose else r2Lo
  have hr2fn_mem : ∀ r₁ ∈ Icc r1Lo r1Hi, r2fn r₁ ∈ Ioo r2Lo r2Hi := by
    intro r₁ hr1; dsimp only [r2fn]; rw [dite_eq_left hr1]; exact (hex_r2 r₁ hr1).choose_spec.1
  have hr2fn_zero : ∀ r₁ ∈ Icc r1Lo r1Hi, foc2Val f0 r₁ (tTot r₁ (r2fn r₁)) = 0 := by
    intro r₁ hr1; dsimp only [r2fn]; rw [dite_eq_left hr1]; exact (hex_r2 r₁ hr1).choose_spec.2
  -- Continuity of r2fn on [r1Lo, r1Hi] via the squeeze argument
  have hcont_r2fn : ContinuousOn r2fn (Icc r1Lo r1Hi) := by
    intro r₁ hr1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hm := hr2fn_mem r₁ hr1
    set η := min (min ε ((r2fn r₁ - r2Lo) / 2)) ((r2Hi - r2fn r₁) / 2)
    have hη_pos : 0 < η := lt_min (lt_min hε (by linarith [hm.1])) (by linarith [hm.2])
    have hη_le_ε : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_le_l : η ≤ (r2fn r₁ - r2Lo) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_le_u : η ≤ (r2Hi - r2fn r₁) / 2 := min_le_right _ _
    have hlo_mem : r2fn r₁ - η ∈ Icc r2Lo r2Hi := ⟨by linarith [hη_le_l, hm.1], by linarith [hm.2]⟩
    have hhi_mem : r2fn r₁ + η ∈ Icc r2Lo r2Hi := ⟨by linarith [hm.1], by linarith [hη_le_u, hm.2]⟩
    have hg_lo : 0 < foc2Val f0 r₁ (tTot r₁ (r2fn r₁ - η)) := by
      have := hstrict_r2 r₁ hr1 hlo_mem ⟨hm.1.le, hm.2.le⟩ (by linarith)
      linarith [hr2fn_zero r₁ hr1]
    have hg_hi : foc2Val f0 r₁ (tTot r₁ (r2fn r₁ + η)) < 0 := by
      have := hstrict_r2 r₁ hr1 ⟨hm.1.le, hm.2.le⟩ hhi_mem (by linarith)
      linarith [hr2fn_zero r₁ hr1]
    have hc_lo := (continuousAt_foc2_r1_fixed_r2 hr1 hlo_mem).eventually (Ioi_mem_nhds hg_lo)
    have hc_hi := (continuousAt_foc2_r1_fixed_r2 hr1 hhi_mem).eventually (Iio_mem_nhds hg_hi)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hc_lo.and hc_hi)
    refine ⟨δ, hδ_pos, ?_⟩
    intro r hr hdist
    obtain ⟨hlr, hhr⟩ := hδ hdist
    have hmr := hr2fn_mem r hr
    have hzr := hr2fn_zero r hr
    have hgt : r2fn r₁ - η < r2fn r := by
      by_contra hc; push Not at hc
      have := (hstrict_r2 r hr).antitoneOn ⟨hmr.1.le, hmr.2.le⟩ hlo_mem hc; linarith
    have hlt : r2fn r < r2fn r₁ + η := by
      by_contra hc; push Not at hc
      have := (hstrict_r2 r hr).antitoneOn hhi_mem ⟨hmr.1.le, hmr.2.le⟩ hc; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- Explicit continuous formula for foc1Val f0 r₁ (r2fn r₁) (tTot r₁ (r2fn r₁)) on [r1Lo, r1Hi]
  let φ₁ : ℝ → ℝ := fun r₁ => foc1Val f0 r₁ (r2fn r₁) (tTot r₁ (r2fn r₁))
  -- Helper: (r₁, r₂) ↦ tTot r₁ r₂ composed with r2fn is continuous on [r1Lo, r1Hi]
  have hcont_t_comp : ContinuousOn (fun r₁ => tTot r₁ (r2fn r₁)) (Icc r1Lo r1Hi) := by
    intro r₁ hr1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hm := tTot_mem_eq hr1 ⟨(hr2fn_mem r₁ hr1).1.le, (hr2fn_mem r₁ hr1).2.le⟩
    have hr2m := hr2fn_mem r₁ hr1
    set t0 := tTot r₁ (r2fn r₁)
    set η := min (min ε ((t0 - 9814786 / 10000000) / 2)) ((9814787 / 10000000 - t0) / 2)
    have hη_pos : 0 < η := lt_min (lt_min hε (by linarith [hm.1])) (by linarith [hm.2])
    have hη_le_ε : η ≤ ε := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη_le_l : η ≤ (t0 - 9814786 / 10000000) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη_le_u : η ≤ (9814787 / 10000000 - t0) / 2 := min_le_right _ _
    have hlo_t : 9814786 / 10000000 ≤ t0 - η := by linarith [hη_le_l, hm.1]
    have hhi_t : t0 + η ≤ 9814787 / 10000000 := by linarith [hη_le_u, hm.2]
    have h0_1 : 0 ≤ r₁ := by norm_num [r1Lo] at *; linarith [hr1.1]
    have h12_1 : r₁ < r2fn r₁ := by norm_num [r1Hi, r2Lo] at *; linarith [hr1.2, hr2m.1]
    have h21_1 : r2fn r₁ < 1 := by norm_num [r2Hi] at *; linarith [hr2m.2]
    have hmono1 := indiff_strictMonoOn validDensity_f0 h0_1 h12_1 h21_1.le
    have hz1 : indiff f0 r₁ (r2fn r₁) t0 = 0 := by
      have hs := tTot_spec_eq hr1 ⟨hr2m.1.le, hr2m.2.le⟩
      unfold IsCutoff at hs; rw [ite_eq_right h12_1.ne, ite_eq_right h21_1.ne] at hs
      rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [hm.2]
    have hr2_lt : r2fn r₁ < 9814786 / 10000000 := by
      have : r2Hi < 9814786 / 10000000 := by norm_num [r2Hi]
      linarith [hr2m.2]
    have h_lo_mem : t0 - η ∈ Icc (r2fn r₁) 1 := ⟨by linarith [hlo_t, hr2_lt], by linarith [hhi_t, hη_pos]⟩
    have h_0_mem : t0 ∈ Icc (r2fn r₁) 1 := ⟨by linarith [hm.1, hr2_lt], by linarith [hm.2]⟩
    have h_hi_mem : t0 + η ∈ Icc (r2fn r₁) 1 := ⟨by linarith [hlo_t, hη_pos, hr2_lt], by linarith [hhi_t]⟩
    have hgl : indiff f0 r₁ (r2fn r₁) (t0 - η) < 0 := by
      have := hmono1 h_lo_mem h_0_mem (by linarith [hη_pos])
      linarith
    have hgh : 0 < indiff f0 r₁ (r2fn r₁) (t0 + η) := by
      have := hmono1 h_0_mem h_hi_mem (by linarith [hη_pos])
      linarith
    -- Continuity of r ↦ indiff f0 r (r2fn r) u on Icc r1Lo r1Hi for fixed u ∈ (k₆, 1)
    have hcont_g : ∀ u, u ∈ Icc (9814786 / 10000000) (9814787 / 10000000) →
        ContinuousWithinAt (fun r => indiff f0 r (r2fn r) u) (Icc r1Lo r1Hi) r₁ := by
      intro u hu
      have heq_g : EqOn (fun r => indiff f0 r (r2fn r) u) (fun r =>
          ((4399 / 10000000 + h₁ * (r - k₂)) / M + (1 - (919077 / 10000000 + h₂ * (u - k₆)) / M) / 2) * r +
          ((954720281 / 15000000000 + k₆ * h₂ * (u - k₆) + (h₂ / 2) * (u - k₆) ^ 2) -
           (1907951 / 15000000000 + k₂ * h₁ * (r - k₂) + (h₁ / 2) * (r - k₂) ^ 2)) / M -
          (1 - (1 - (919077 / 10000000 + h₂ * (u - k₆)) / M) / 2) * r2fn r) (Icc r1Lo r1Hi) := by
        intro r hr
        have hr_Icc : r ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [r1Lo] at *; linarith [hr.1], by norm_num [r1Hi] at *; linarith [hr.2]⟩
        have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hk2_r : k₂ < r := by
          have : k₂ < r1Lo := by norm_num [k₂, r1Lo]
          linarith [hr.1]
        have hr_k3 : r ≤ k₃ := by
          have : r1Hi ≤ k₃ := by norm_num [r1Hi, k₃]
          linarith [hr.2]
        have hk6_u : k₆ < u := by
          have : k₆ < 9814786 / 10000000 := by norm_num [k₆]
          linarith [hu.1]
        dsimp only
        rw [indiff_f0 hr_Icc hu_Icc, G0_seg2 hk2_r hr_k3, Zf0_seg2 hk2_r hr_k3,
            G0_seg6 hk6_u, Zf0_seg6 hk6_u]
      refine ContinuousWithinAt.congr ?_ heq_g (heq_g hr1)
      exact (((((continuousWithinAt_const.add (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))).div_const M).add continuousWithinAt_const).mul continuousWithinAt_id).add
        ((continuousWithinAt_const.sub ((continuousWithinAt_const.add (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const))).add (continuousWithinAt_const.mul ((continuousWithinAt_id.sub continuousWithinAt_const).pow 2)))).div_const M)).sub
        (continuousWithinAt_const.mul (hcont_r2fn r₁ hr1))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp (hcont_g (t0 - η) ⟨hlo_t, by linarith [hhi_t]⟩) (-indiff f0 r₁ (r2fn r₁) (t0 - η)) (by linarith)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hcont_g (t0 + η) ⟨by linarith [hlo_t], hhi_t⟩) (indiff f0 r₁ (r2fn r₁) (t0 + η)) hgh
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
    intro r hr hdist
    have h1 := hδ₁ hr (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := hδ₂ hr (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at h1 h2
    have h0r : 0 ≤ r := by norm_num [r1Lo] at *; linarith [hr.1]
    have hrm := hr2fn_mem r hr
    have h12r : r < r2fn r := by norm_num [r1Hi, r2Lo] at *; linarith [hr.2, hrm.1]
    have h21r : r2fn r < 1 := by norm_num [r2Hi] at *; linarith [hrm.2]
    have htr := tTot_mem_eq hr ⟨hrm.1.le, hrm.2.le⟩
    have hzr : indiff f0 r (r2fn r) (tTot r (r2fn r)) = 0 := by
      have hs := tTot_spec_eq hr ⟨hrm.1.le, hrm.2.le⟩
      unfold IsCutoff at hs; rw [ite_eq_right h12r.ne, ite_eq_right h21r.ne] at hs
      rcases hs with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [htr.2]
    have hmonor := indiff_strictMonoOn validDensity_f0 h0r h12r h21r.le
    have hgt : t0 - η < tTot r (r2fn r) := by
      by_contra hc; push Not at hc
      have := hmonor.monotoneOn ⟨by norm_num [r2Hi] at *; linarith [htr.1, hrm.2], by linarith [htr.2]⟩
        ⟨by norm_num [r2Hi] at *; linarith [hlo_t, hrm.2], by linarith [hhi_t]⟩ hc
      linarith
    have hlt : tTot r (r2fn r) < t0 + η := by
      by_contra hc; push Not at hc
      have := hmonor.monotoneOn ⟨by norm_num [r2Hi] at *; linarith [hlo_t, hrm.2], by linarith [hhi_t]⟩
        ⟨by norm_num [r2Hi] at *; linarith [htr.1, hrm.2], by linarith [htr.2]⟩ hc
      linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- Continuity of φ₁ on [r1Lo, r1Hi]
  have hcont_φ₁ : ContinuousOn φ₁ (Icc r1Lo r1Hi) := by
    have heq_φ : EqOn φ₁ (fun r₁ =>
        let t := tTot r₁ (r2fn r₁)
        let F1 := (4399 / 10000000 + h₁ * (r₁ - k₂)) / M
        let p := 1 - (919077 / 10000000 + h₂ * (t - k₆)) / M
        let q1 := F1 + p / 2
        let D := t - (r₁ + r2fn r₁) / 2
        let I := ((954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + (h₂ / 2) * (t - k₆) ^ 2) -
                  (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2)) / M
        2 * (1 - q1) * D - 2 * r₁ * (h₁ / M) * D + (1 - 2 * q1) * r₁ - (1 / 2) * p * t - I) (Icc r1Lo r1Hi) := by
      intro r₁ hr1
      have hrm := hr2fn_mem r₁ hr1
      have htm := tTot_mem_eq hr1 ⟨hrm.1.le, hrm.2.le⟩
      have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [r1Lo] at *; linarith [hr1.1], by norm_num [r1Hi] at *; linarith [hr1.2]⟩
      have ht_Icc : tTot r₁ (r2fn r₁) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [htm.1], by linarith [htm.2]⟩
      have hk2_r : k₂ < r₁ := by
        have h : k₂ < r1Lo := by norm_num [k₂, r1Lo]
        linarith [hr1.1]
      have hr_k3 : r₁ ≤ k₃ := by
        have h : r1Hi ≤ k₃ := by norm_num [r1Hi, k₃]
        linarith [hr1.2]
      have hk6_t : k₆ < tTot r₁ (r2fn r₁) := by
        have h : k₆ < 9814786 / 10000000 := by norm_num [k₆]
        linarith [htm.1]
      dsimp only [φ₁, foc1Val]
      rw [cdf_f0 r₁ hr1_Icc, cdf_f0 (tTot r₁ (r2fn r₁)) ht_Icc, intZf_f0 hr1_Icc ht_Icc,
          f0_eq_seg2 hk2_r.le hr_k3, G0_seg2 hk2_r hr_k3, Zf0_seg2 hk2_r hr_k3,
          G0_seg6 hk6_t, Zf0_seg6 hk6_t]
    refine ContinuousOn.congr ?_ heq_φ
    have hc_r1 : ContinuousOn (fun r₁ : ℝ => r₁) (Icc r1Lo r1Hi) := continuousOn_id
    have hc_r2 : ContinuousOn r2fn (Icc r1Lo r1Hi) := hcont_r2fn
    have hc_t : ContinuousOn (fun r₁ => tTot r₁ (r2fn r₁)) (Icc r1Lo r1Hi) := hcont_t_comp
    have hc_F1 : ContinuousOn (fun r₁ => (4399 / 10000000 + h₁ * (r₁ - k₂)) / M) (Icc r1Lo r1Hi) :=
      (continuousOn_const.add (continuousOn_const.mul (hc_r1.sub continuousOn_const))).div_const M
    have hc_p : ContinuousOn (fun r₁ => 1 - (919077 / 10000000 + h₂ * (tTot r₁ (r2fn r₁) - k₆)) / M) (Icc r1Lo r1Hi) :=
      continuousOn_const.sub ((continuousOn_const.add (continuousOn_const.mul (hc_t.sub continuousOn_const))).div_const M)
    have hc_q1 : ContinuousOn (fun r₁ => (4399 / 10000000 + h₁ * (r₁ - k₂)) / M +
        (1 - (919077 / 10000000 + h₂ * (tTot r₁ (r2fn r₁) - k₆)) / M) / 2) (Icc r1Lo r1Hi) :=
      hc_F1.add (hc_p.div_const 2)
    have hc_D : ContinuousOn (fun r₁ => tTot r₁ (r2fn r₁) - (r₁ + r2fn r₁) / 2) (Icc r1Lo r1Hi) :=
      hc_t.sub ((hc_r1.add hc_r2).div_const 2)
    have hc_I : ContinuousOn (fun r₁ =>
        ((954720281 / 15000000000 + k₆ * h₂ * (tTot r₁ (r2fn r₁) - k₆) + (h₂ / 2) * (tTot r₁ (r2fn r₁) - k₆) ^ 2) -
         (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2)) / M) (Icc r1Lo r1Hi) :=
      ((continuousOn_const.add (continuousOn_const.mul (hc_t.sub continuousOn_const))).add (continuousOn_const.mul ((hc_t.sub continuousOn_const).pow 2))).sub
        ((continuousOn_const.add (continuousOn_const.mul (hc_r1.sub continuousOn_const))).add (continuousOn_const.mul ((hc_r1.sub continuousOn_const).pow 2))) |>.div_const M
    have hc_all : ContinuousOn (fun r₁ =>
        let t := tTot r₁ (r2fn r₁)
        let F1 := (4399 / 10000000 + h₁ * (r₁ - k₂)) / M
        let p := 1 - (919077 / 10000000 + h₂ * (t - k₆)) / M
        let q1 := F1 + p / 2
        let D := t - (r₁ + r2fn r₁) / 2
        let I := ((954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + (h₂ / 2) * (t - k₆) ^ 2) -
                  (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + (h₁ / 2) * (r₁ - k₂) ^ 2)) / M
        2 * (1 - q1) * D - 2 * r₁ * (h₁ / M) * D + (1 - 2 * q1) * r₁ - (1 / 2) * p * t - I) (Icc r1Lo r1Hi) :=
      (((((continuousOn_const.mul (continuousOn_const.sub hc_q1)).mul hc_D).sub
        (((continuousOn_const.mul hc_r1).mul continuousOn_const).mul hc_D)).add
        ((continuousOn_const.sub (continuousOn_const.mul hc_q1)).mul hc_r1)).sub
        ((continuousOn_const.mul hc_p).mul hc_t)).sub hc_I
    exact hc_all
  -- Endpoint signs of φ₁
  have hφ_lo : 0 < φ₁ r1Lo := by
    have hr1m : r1Lo ∈ Icc r1Lo r1Hi := ⟨le_rfl, by norm_num [r1Lo, r1Hi]⟩
    have hrm := hr2fn_mem r1Lo hr1m
    have htm := tTot_mem_eq hr1m ⟨hrm.1.le, hrm.2.le⟩
    set t := tTot r1Lo (r2fn r1Lo)
    have hk6_t : k₆ < t := by
      have h : k₆ < 9814786 / 10000000 := by norm_num [k₆]
      linarith [htm.1]
    dsimp only [φ₁, foc1Val]
    rw [cdf_f0 r1Lo (by norm_num [r1Lo]), cdf_f0 t ⟨by linarith [htm.1], by linarith [htm.2]⟩,
        intZf_f0 (by norm_num [r1Lo]) ⟨by linarith [htm.1], by linarith [htm.2]⟩,
        f0_eq_seg2 (by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
        G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
        Zf0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
        G0_seg6 hk6_t, Zf0_seg6 hk6_t]
    have hM := M_pos; rw [← mul_pos_iff_of_pos_right hM]; field_simp [hM.ne']
    have ht_eq : tTot r1Lo (r2fn r1Lo) = t := rfl
    rw [ht_eq]
    have ht1 := htm.1; have ht2 := htm.2; have hr21 := hrm.1; have hr22 := hrm.2
    norm_num [r1Lo, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *
    nlinarith [sq_nonneg (t - 9814786 / 10000000)]
  have hφ_hi : φ₁ r1Hi < 0 := by
    have hr1m : r1Hi ∈ Icc r1Lo r1Hi := ⟨by norm_num [r1Lo, r1Hi], le_rfl⟩
    have hrm := hr2fn_mem r1Hi hr1m
    set t := tTot r1Hi (r2fn r1Hi)
    have ht_eq_r1Hi : t = cutoffOf f0 validDensity_f0 r1Hi (r2fn r1Hi)
        (by norm_num [r1Hi])
        (by have h : r1Hi < r2Lo := by norm_num [r1Hi, r2Lo]
            linarith [hrm.1])
        (by have h : r2Hi ≤ 1 := by norm_num [r2Hi]
            linarith [hrm.2]) :=
      tTot_eq _ _ _
    have htm_tight : t ∈ Ioo (9814786019 / 10000000000) (9814786027 / 10000000000) := by
      rw [ht_eq_r1Hi]
      have h12 : r1Hi < r2fn r1Hi := by
        have h : r1Hi < r2Lo := by norm_num [r1Hi, r2Lo]
        linarith [hrm.1]
      have h21 : r2fn r1Hi < 1 := by
        have h : r2Hi < 1 := by norm_num [r2Hi]
        linarith [hrm.2]
      refine cutoff_mem_Ioo_of_indiff validDensity_f0 (by norm_num [r1Hi]) h12 h21
        ⟨by have h : r2Hi < 9814786019 / 10000000000 := by norm_num [r2Hi]
            linarith [hrm.2], by norm_num⟩
        ⟨by have h : r2Hi < 9814786027 / 10000000000 := by norm_num [r2Hi]
            linarith [hrm.2], by norm_num⟩ ?_ ?_
      · rw [indiff_f0 (by norm_num [r1Hi]) (by norm_num),
            G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
            Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
            G0_seg6 (show k₆ < 9814786019 / 10000000000 by norm_num [k₆]),
            Zf0_seg6 (show k₆ < 9814786019 / 10000000000 by norm_num [k₆])]
        have hM := M_pos
        have hr21 := hrm.1; have hr22 := hrm.2
        have hmul : (((4399 / 10000000 + h₁ * (r1Hi - k₂)) / M +
              (1 - (919077 / 10000000 + h₂ * (9814786019 / 10000000000 - k₆)) / M) / 2) * r1Hi +
            (954720281 / 15000000000 + k₆ * h₂ * (9814786019 / 10000000000 - k₆) + h₂ / 2 * (9814786019 / 10000000000 - k₆) ^ 2 -
              (1907951 / 15000000000 + k₂ * h₁ * (r1Hi - k₂) + h₁ / 2 * (r1Hi - k₂) ^ 2)) / M -
            (1 - (1 - (919077 / 10000000 + h₂ * (9814786019 / 10000000000 - k₆)) / M) / 2) * r2fn r1Hi) * M < 0 := by
          field_simp [hM.ne']; norm_num [r1Hi, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *; linarith
        by_contra hc; push Not at hc; linarith [mul_nonneg hc hM.le]
      · rw [indiff_f0 (by norm_num [r1Hi]) (by norm_num),
            G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
            Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
            G0_seg6 (show k₆ < 9814786027 / 10000000000 by norm_num [k₆]),
            Zf0_seg6 (show k₆ < 9814786027 / 10000000000 by norm_num [k₆])]
        have hM := M_pos
        have hr21 := hrm.1; have hr22 := hrm.2
        rw [← mul_pos_iff_of_pos_right hM]; field_simp [hM.ne']
        norm_num [r1Hi, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *; linarith
    have hk6_t : k₆ < t := by
      have h : k₆ < 9814786019 / 10000000000 := by norm_num [k₆]
      linarith [htm_tight.1]
    dsimp only [φ₁, foc1Val]
    rw [cdf_f0 r1Hi (by norm_num [r1Hi]), cdf_f0 t ⟨by linarith [htm_tight.1], by linarith [htm_tight.2]⟩,
        intZf_f0 (by norm_num [r1Hi]) ⟨by linarith [htm_tight.1], by linarith [htm_tight.2]⟩,
        f0_eq_seg2 (by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
        G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
        Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
        G0_seg6 hk6_t, Zf0_seg6 hk6_t]
    have hM := M_pos
    have hmul : (2 * (1 - ((4399 / 10000000 + h₁ * (r1Hi - k₂)) / M + (1 - (919077 / 10000000 + h₂ * (t - k₆)) / M) / 2)) * (t - (r1Hi + r2fn r1Hi) / 2) -
        2 * r1Hi * (h₁ / M) * (t - (r1Hi + r2fn r1Hi) / 2) +
        (1 - 2 * ((4399 / 10000000 + h₁ * (r1Hi - k₂)) / M + (1 - (919077 / 10000000 + h₂ * (t - k₆)) / M) / 2)) * r1Hi -
        1 / 2 * (1 - (919077 / 10000000 + h₂ * (t - k₆)) / M) * t -
        ((954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + h₂ / 2 * (t - k₆) ^ 2) -
          (1907951 / 15000000000 + k₂ * h₁ * (r1Hi - k₂) + h₁ / 2 * (r1Hi - k₂) ^ 2)) / M) * M < 0 := by
      field_simp [hM.ne']
      have ht1 := htm_tight.1; have ht2 := htm_tight.2; have hr21 := hrm.1; have hr22 := hrm.2
      norm_num [r1Hi, r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *
      nlinarith [sq_nonneg (t - 9814786019 / 10000000000)]
    rw [show tTot r1Hi (r2fn r1Hi) = t from rfl]
    by_contra hc; push Not at hc
    have hnn := mul_nonneg hc hM.le
    linarith [hmul, hnn]
  -- Apply 1D IVT to φ₁ on [r1Lo, r1Hi]
  obtain ⟨r₁, hr1, hz1⟩ := intermediate_value_Icc' (by norm_num [r1Lo, r1Hi]) hcont_φ₁ ⟨hφ_hi.le, hφ_lo.le⟩
  have hr1_Ioo : r₁ ∈ Ioo r1Lo r1Hi := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hr1.1 with rfl | hgt
      · linarith
      · exact hgt
    · rcases eq_or_lt_of_le hr1.2 with rfl | hlt
      · linarith
      · exact hlt
  have hr2_Ioo := hr2fn_mem r₁ hr1
  have ht_Ioo := tTot_mem_eq hr1 ⟨hr2_Ioo.1.le, hr2_Ioo.2.le⟩
  have hcut := tTot_spec_eq hr1 ⟨hr2_Ioo.1.le, hr2_Ioo.2.le⟩
  have hfoc2 := hr2fn_zero r₁ hr1
  set t := tTot r₁ (r2fn r₁)
  have h12 : r₁ < r2fn r₁ := by
    have : r1Hi < r2Lo := by norm_num [r1Hi, r2Lo]
    linarith [hr1.2, hr2_Ioo.1]
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by norm_num [r1Lo] at *; linarith [hr1.1], by norm_num [r1Hi] at *; linarith [hr1.2]⟩
  have hk2_r : k₂ < r₁ := by
    have h : k₂ < r1Lo := by norm_num [k₂, r1Lo]
    linarith [hr1.1]
  have hr_k3 : r₁ ≤ k₃ := by
    have h : r1Hi ≤ k₃ := by norm_num [r1Hi, k₃]
    linarith [hr1.2]
  have hk6_t : k₆ < t := by
    have h : k₆ < 9814786 / 10000000 := by norm_num [k₆]
    linarith [ht_Ioo.1]
  have hG1_eq : G0 r₁ = 4399 / 10000000 + h₁ * (r₁ - k₂) := G0_seg2 hk2_r hr_k3
  have hZ1_eq : Zf0 r₁ = 1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2 := Zf0_seg2 hk2_r hr_k3
  have hGt_eq : G0 t = 919077 / 10000000 + h₂ * (t - k₆) := G0_seg6 hk6_t
  have hZt_eq : Zf0 t = 954720281 / 15000000000 + k₆ * h₂ * (t - k₆) + h₂ / 2 * (t - k₆) ^ 2 := Zf0_seg6 hk6_t
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by
    rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by
    rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have hZFt_ub : ZFf0 t ≤ ZFf0 (9814787 / 10000000) := by
    have hnn : 0 ≤ ∫ z in t..(9814787 / 10000000), z * G0 z * g0 z :=
      intervalIntegral.integral_nonneg ht_Ioo.2.le (fun z hz => by
        have hz1 : 0 ≤ z := by linarith [ht_Ioo.1, hz.1]
        have hGnn : 0 ≤ G0 z := by
          have hc := cdf_f0 z ⟨hz1, by linarith [hz.2]⟩
          have hfn : 0 ≤ cdf f0 z := intervalIntegral.integral_nonneg hz1 (fun w _ => (f0_pos w).le)
          have hmul := mul_nonneg hfn M_pos.le
          rwa [hc, div_mul_cancel₀ _ M_pos.ne'] at hmul
        exact mul_nonneg (mul_nonneg hz1 hGnn) (g0_pos z).le)
    have h1 := integral_zGg0_zero_to t ht_Icc
    have h2 := integral_zGg0_zero_to (9814787 / 10000000) (by norm_num)
    have hcont : Continuous fun z => z * G0 z * g0 z := (continuous_id.mul continuous_G0).mul continuous_g0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) t)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t (9814787 / 10000000))
    linarith
  have hZF1_lb : ZFf0 r1Lo ≤ ZFf0 r₁ := by
    have hnn : 0 ≤ ∫ z in r1Lo..r₁, z * G0 z * g0 z :=
      intervalIntegral.integral_nonneg hr1.1 (fun z hz => by
        have hz1 : 0 ≤ z := by norm_num [r1Lo] at *; linarith [hz.1]
        have hGnn : 0 ≤ G0 z := by
          have hc := cdf_f0 z ⟨hz1, by norm_num [r1Hi] at *; linarith [hz.2, hr1.2]⟩
          have hfn : 0 ≤ cdf f0 z := intervalIntegral.integral_nonneg hz1 (fun w _ => (f0_pos w).le)
          have hmul := mul_nonneg hfn M_pos.le
          rwa [hc, div_mul_cancel₀ _ M_pos.ne'] at hmul
        exact mul_nonneg (mul_nonneg hz1 hGnn) (g0_pos z).le)
    have h1 := integral_zGg0_zero_to r1Lo (by norm_num [r1Lo])
    have h2 := integral_zGg0_zero_to r₁ hr1_Icc
    have hcont : Continuous fun z => z * G0 z * g0 z := (continuous_id.mul continuous_G0).mul continuous_g0
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) r1Lo)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) r1Lo r₁)
    linarith
  have hI_tail_lb : intZ1mFf f0 (9814787 / 10000000) 1 ≤ intZ1mFf f0 t 1 := by
    have hsplit : intZ1mFf f0 t 1 = intZ1mFf f0 t (9814787 / 10000000) + intZ1mFf f0 (9814787 / 10000000) 1 := by
      unfold intZ1mFf
      have hc : ContinuousOn (fun z => z * (1 - cdf f0 z) * f0 z) (Icc (0 : ℝ) 1) := by
        have hFc : ContinuousOn (cdf f0) (Icc (0 : ℝ) 1) :=
          (continuous_G0.div_const M).continuousOn.congr (fun z hz => cdf_f0 z hz)
        exact (continuousOn_id.mul (continuousOn_const.sub hFc)).mul validDensity_f0.1
      have hi1 : IntervalIntegrable (fun z => z * (1 - cdf f0 z) * f0 z) MeasureTheory.volume t (9814787 / 10000000) :=
        (hc.mono (uIcc_subset_Icc ht_Icc (by norm_num))).intervalIntegrable
      have hi2 : IntervalIntegrable (fun z => z * (1 - cdf f0 z) * f0 z) MeasureTheory.volume (9814787 / 10000000) 1 :=
        (hc.mono (uIcc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable
      exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hnn : 0 ≤ intZ1mFf f0 t (9814787 / 10000000) := by
      refine intervalIntegral.integral_nonneg ht_Ioo.2.le (fun z hz => ?_)
      have hz_Icc : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.1, hz.1], by linarith [hz.2]⟩
      have hFle : cdf f0 z ≤ 1 := by
        have htot : cdf f0 z + ∫ w in z..1, f0 w = 1 := by
          unfold cdf
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hz_Icc)).intervalIntegrable)
            ((validDensity_f0.1.mono (uIcc_subset_Icc hz_Icc ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
          exact validDensity_f0.2.2
        have hnn' : 0 ≤ ∫ w in z..1, f0 w :=
          intervalIntegral.integral_nonneg hz_Icc.2 (fun w _ => (f0_pos w).le)
        linarith
      exact mul_nonneg (mul_nonneg hz_Icc.1 (by linarith)) (f0_pos z).le
    linarith
  have hIt_num : 35521 / 100000 ≤ intZ1mFf f0 (9814787 / 10000000) 1 := by
    rw [intZ1mFf_f0 (by norm_num) (by norm_num), hZ1m, hZF1m,
        Zf0_seg6 (by norm_num [k₆]), ZFf0_seg6 (by norm_num [k₆])]
    norm_num [zFfSeg, k₆, h₂, M]
  have hp_lo : 1 - G0 (9814787 / 10000000) / M ≤ 1 - G0 t / M := by
    rw [G0_seg6 (by norm_num [k₆]), hGt_eq]; have hM := M_pos
    have : 50 * (t - k₆) ≤ 50 * (9814787 / 10000000 - k₆) := by linarith [ht_Ioo.2]
    norm_num [h₂, M] at *; nlinarith
  have hp_hi : 1 - G0 t / M ≤ 1 - G0 (9814786 / 10000000) / M := by
    rw [G0_seg6 (show k₆ < 9814786 / 10000000 by norm_num [k₆]), hGt_eq]; have hM := M_pos
    have : 50 * (9814786 / 10000000 - k₆) ≤ 50 * (t - k₆) := by linarith [ht_Ioo.1]
    norm_num [h₂, M] at *; nlinarith
  have hR1 : R1Lb ≤ R₁Ord f0 r₁ (r2fn r₁) t := by
    have hF1_lo : G0 r1Lo / M ≤ G0 r₁ / M := by
      rw [G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]), hG1_eq]
      have hM := M_pos; norm_num [h₁, M] at *; nlinarith [hr1.1]
    have hF1_hi : G0 r₁ / M ≤ G0 r1Hi / M := by
      rw [G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]), hG1_eq]
      have hM := M_pos; norm_num [h₁, M] at *; nlinarith [hr1.2]
    have hZ_lo : (Zf0 (9814786 / 10000000) - Zf0 r1Hi) / M ≤ (Zf0 t - Zf0 r₁) / M := by
      rw [Zf0_seg6 (by norm_num [k₆]), hZt_eq, Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]), hZ1_eq]
      have hM := M_pos; norm_num [k₂, k₆, h₁, h₂, M] at *
      nlinarith [hr1.2, ht_Ioo.1, sq_nonneg (t - 9814786 / 10000000), sq_nonneg (r₁ - 34327536 / 100000000)]
    have h1 : 0 ≤ 1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2 := by
      rw [G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]), G0_seg6 (by norm_num [k₆])]
      norm_num [r1Hi, k₂, k₆, h₁, h₂, M]
    have h2 : 0 ≤ G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2 := by
      rw [G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]), G0_seg6 (by norm_num [k₆])]
      norm_num [r1Lo, k₂, k₆, h₁, h₂, M]
    have h3 : 0 ≤ 1 - (1 - G0 (9814786 / 10000000) / M) / 2 := by
      rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
    have hZF_sub_ub : (ZFf0 t - ZFf0 r₁) / M ^ 2 ≤ (ZFf0 (9814787 / 10000000) - ZFf0 r1Lo) / M ^ 2 := by
      exact div_le_div_of_nonneg_right (by linarith [hZFt_ub, hZF1_lb]) (sq_nonneg M)
    have hterm1 : 2 * (1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2) *
          (G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2) * r1Lo ≤
        2 * (1 - G0 r₁ / M - (1 - G0 t / M) / 2) * (G0 r₁ / M + (1 - G0 t / M) / 2) * r₁ := by
      have ha : 1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2 ≤ 1 - G0 r₁ / M - (1 - G0 t / M) / 2 := by linarith
      have hb : G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2 ≤ G0 r₁ / M + (1 - G0 t / M) / 2 := by linarith
      have hr1_nn : 0 ≤ r1Lo := by norm_num [r1Lo]
      have hab : (1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2) *
          (G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2) ≤
          (1 - G0 r₁ / M - (1 - G0 t / M) / 2) * (G0 r₁ / M + (1 - G0 t / M) / 2) :=
        mul_le_mul ha hb h2 (le_trans h1 ha)
      have hab_nn : 0 ≤ (1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2) *
          (G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2) := mul_nonneg h1 h2
      have := mul_le_mul hab hr1.1 hr1_nn (le_trans hab_nn hab)
      linarith
    have hterm2 : 2 * ((1 - (1 - G0 (9814786 / 10000000) / M) / 2) * ((Zf0 (9814786 / 10000000) - Zf0 r1Hi) / M) -
          (ZFf0 (9814787 / 10000000) - ZFf0 r1Lo) / M ^ 2) ≤
        2 * ((1 - (1 - G0 t / M) / 2) * ((Zf0 t - Zf0 r₁) / M) - (ZFf0 t - ZFf0 r₁) / M ^ 2) := by
      have hc : 0 ≤ (Zf0 (9814786 / 10000000) - Zf0 r1Hi) / M := by
        rw [Zf0_seg6 (by norm_num [k₆]), Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃])]
        norm_num [r1Hi, k₂, k₆, h₁, h₂, M]
      have hmul := mul_le_mul (by linarith : 1 - (1 - G0 (9814786 / 10000000) / M) / 2 ≤ 1 - (1 - G0 t / M) / 2) hZ_lo hc (by linarith)
      linarith [hmul, hZF_sub_ub]
    have hIt_eq : 1 / 2 * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) = 1 / 2 * intZ1mFf f0 t 1 := by
      rw [intZ1mFf_f0 ht_Icc (by norm_num)]
    rw [R₁Ord_f0_lt hr1_Icc h12 ht_Icc]; dsimp only
    rw [hIt_eq, show (ZFf0 t - ZFf0 r₁) / (M * M) = (ZFf0 t - ZFf0 r₁) / M ^ 2 by ring]
    have hbase : R1Lb ≤
        2 * (1 - G0 r1Hi / M - (1 - G0 (9814786 / 10000000) / M) / 2) *
          (G0 r1Lo / M + (1 - G0 (9814787 / 10000000) / M) / 2) * r1Lo +
        2 * ((1 - (1 - G0 (9814786 / 10000000) / M) / 2) * ((Zf0 (9814786 / 10000000) - Zf0 r1Hi) / M) -
          (ZFf0 (9814787 / 10000000) - ZFf0 r1Lo) / M ^ 2) +
        1 / 2 * (35521 / 100000) := by
      rw [G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
          G0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
          G0_seg6 (show k₆ < 9814786 / 10000000 by norm_num [k₆]),
          G0_seg6 (show k₆ < 9814787 / 10000000 by norm_num [k₆]),
          Zf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃]),
          Zf0_seg6 (show k₆ < 9814786 / 10000000 by norm_num [k₆]),
          ZFf0_seg6 (show k₆ < 9814787 / 10000000 by norm_num [k₆])]
      have hZF_r1Lo : ZFf0 r1Lo = zFfSeg (21705010171 / 750000000000000000) k₂ (4399 / 10000000) h₁ 0 r1Lo := by
        unfold ZFf0
        rw [ite_eq_right (by norm_num [r1Lo, k₁]), ite_eq_right (by norm_num [r1Lo, k₂]), ite_eq_left (by norm_num [r1Lo, k₃])]
      rw [hZF_r1Lo]
      norm_num [R1Lb, r1Lo, r1Hi, k₂, k₆, h₁, h₂, M, zFfSeg]
    linarith [hterm1, hterm2, hI_tail_lb, hIt_num, hbase]
  have hR2 : R2Lb ≤ R₂Ord f0 r₁ (r2fn r₁) t := by
    have hIt_eq : 1 / 2 * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) = 1 / 2 * intZ1mFf f0 t 1 := by
      rw [intZ1mFf_f0 ht_Icc (by norm_num)]
    have h1 : 0 ≤ 1 - G0 (9814787 / 10000000) / M := by
      rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
    have h2 : 0 ≤ 1 - (1 - G0 (9814786 / 10000000) / M) / 2 := by
      rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
    have hprod : (1 - G0 (9814787 / 10000000) / M) * (1 - (1 - G0 (9814786 / 10000000) / M) / 2) * r2Lo ≤
        (1 - G0 t / M) * (1 - (1 - G0 t / M) / 2) * r2fn r₁ := by
      have ha : 1 - (1 - G0 (9814786 / 10000000) / M) / 2 ≤ 1 - (1 - G0 t / M) / 2 := by linarith
      have hr2_nn : 0 ≤ r2Lo := by norm_num [r2Lo]
      have hab : (1 - G0 (9814787 / 10000000) / M) * (1 - (1 - G0 (9814786 / 10000000) / M) / 2) ≤
          (1 - G0 t / M) * (1 - (1 - G0 t / M) / 2) :=
        mul_le_mul hp_lo ha h2 (le_trans h1 hp_lo)
      exact mul_le_mul hab hr2_Ioo.1.le hr2_nn (le_trans (mul_nonneg h1 h2) hab)
    have hbase : R2Lb ≤
        (1 - G0 (9814787 / 10000000) / M) * (1 - (1 - G0 (9814786 / 10000000) / M) / 2) * r2Lo +
        1 / 2 * (35521 / 100000) := by
      rw [G0_seg6 (show k₆ < 9814787 / 10000000 by norm_num [k₆]),
          G0_seg6 (show k₆ < 9814786 / 10000000 by norm_num [k₆])]
      norm_num [R2Lb, r2Lo, k₆, h₂, M]
    rw [R₂Ord_f0_lt h12 ht_Icc]; dsimp only
    rw [hIt_eq]
    linarith [hprod, hI_tail_lb, hIt_num, hbase]
  exact ⟨r₁, r2fn r₁, t, hr1_Ioo, hr2_Ioo, ht_Ioo, hcut, hz1, hfoc2, hR1, hR2⟩

/-! ## 9. Segment helpers, shut-out, ties, monotonicity, and zero-box high regions -/

lemma G0_seg4 {x : ℝ} (hlo : k₄ < x) (hhi : x ≤ k₅) :
    G0 x = 418500 / 10000000 + h₀ * (x - k₄) := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₄ by norm_num [k₁, k₄]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₄ by norm_num [k₂, k₄]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₄ by norm_num [k₃, k₄]]
  unfold G0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma G0_seg5 {x : ℝ} (hlo : k₅ < x) (hhi : x ≤ k₆) :
    G0 x = 419076 / 10000000 + h₀ * (x - k₅) + (s₅ / 2) * (x - k₅) ^ 2 := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₅ by norm_num [k₁, k₅]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₅ by norm_num [k₂, k₅]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₅ by norm_num [k₃, k₅]]
  have h4 : ¬ x ≤ k₄ := by linarith [hlo, show k₄ < k₅ by norm_num [k₄, k₅]]
  unfold G0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma Zf0_seg4 {x : ℝ} (hlo : k₄ < x) (hhi : x ≤ k₅) :
    Zf0 x = 73207551 / 5000000000 + k₄ * h₀ * (x - k₄) + (h₀ / 2) * (x - k₄) ^ 2 := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₄ by norm_num [k₁, k₄]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₄ by norm_num [k₂, k₄]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₄ by norm_num [k₃, k₄]]
  unfold Zf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma Zf0_seg5 {x : ℝ} (hlo : k₅ < x) (hhi : x ≤ k₆) :
    Zf0 x = 73406271 / 5000000000 + k₅ * h₀ * (x - k₅) + (k₅ * s₅ + h₀) / 2 * (x - k₅) ^ 2 + (s₅ / 3) * (x - k₅) ^ 3 := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₅ by norm_num [k₁, k₅]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₅ by norm_num [k₂, k₅]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₅ by norm_num [k₃, k₅]]
  have h4 : ¬ x ≤ k₄ := by linarith [hlo, show k₄ < k₅ by norm_num [k₄, k₅]]
  unfold Zf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma ZFf0_seg2 {x : ℝ} (hlo : k₂ < x) (hhi : x ≤ k₃) :
    ZFf0 x = zFfSeg (21705010171 / 750000000000000000) k₂ (4399 / 10000000) h₁ 0 x := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₂ by norm_num [k₁, k₂]]
  unfold ZFf0; rw [ite_eq_right h1, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma ZFf0_seg4 {x : ℝ} (hlo : k₄ < x) (hhi : x ≤ k₅) :
    ZFf0 x = zFfSeg (241025765160217 / 750000000000000000) k₄ (837 / 20000) h₀ 0 x := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₄ by norm_num [k₁, k₄]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₄ by norm_num [k₂, k₄]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₄ by norm_num [k₃, k₄]]
  unfold ZFf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma f0_eq_seg5 {x : ℝ} (hlo : k₅ ≤ x) (hhi : x ≤ k₆) : f0 x = (h₀ + s₅ * (x - k₅)) / M := by
  unfold f0; rw [g0_eq_seg5 hlo hhi]

lemma f0_eq_seg4 {x : ℝ} (hlo : k₄ ≤ x) (hhi : x ≤ k₅) : f0 x = h₀ / M := by
  unfold f0; rw [g0_eq_seg4 hlo hhi]

/-- Shut-out lemma: when `t = 1`, the high-reserve seller receives zero revenue. -/
lemma R₂Ord_cutoff_one {r₁ r₂ : ℝ} (h12 : r₁ < r₂) : R₂Ord f0 r₁ r₂ 1 = 0 := by
  rw [R₂Ord_f0_lt h12 (by norm_num)]
  have hG1 : G0 1 = M := by rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
  rw [hG1, div_self M_pos.ne']
  ring

set_option maxHeartbeats 400000 in
/-- `foc2Val f0 r₁` is strictly decreasing on `[97808 / 100000, k₆]` for every `r₁ ∈ [0, 1/2]`. -/
lemma strictAntiOn_foc2_seg5 {r₁ : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) (1 / 2)) :
    StrictAntiOn (foc2Val f0 r₁) (Icc (97808 / 100000) k₆) := by
  have hr1' : r₁ ∈ Icc (0 : ℝ) 1 := ⟨hr1.1, by linarith [hr1.2]⟩
  have hderiv : ∀ t ∈ Ioo (97808 / 100000) k₆,
      HasDerivAt (foc2Val f0 r₁) ((1 - cdf f0 t) / 2 - f0 t * (3 * t / 2 - r₁)) t :=
    fun t ht => hasDerivAt_foc2_t validDensity_f0 hr1' ⟨by linarith [ht.1], by linarith [ht.2, show k₆ < 1 by norm_num [k₆]]⟩
  have hcont : ContinuousOn (foc2Val f0 r₁) (Icc (97808 / 100000) k₆) := by
    have heq : EqOn (foc2Val f0 r₁) (fun t =>
        (1 / 2) * (1 - (419076 / 10000000 + h₀ * (t - k₅) + (s₅ / 2) * (t - k₅) ^ 2) / M) * t
        - (G0 r₁ / M + (1 - (419076 / 10000000 + h₀ * (t - k₅) + (s₅ / 2) * (t - k₅) ^ 2) / M)) * r₁
        - ((73406271 / 5000000000 + k₅ * h₀ * (t - k₅) + (k₅ * s₅ + h₀) / 2 * (t - k₅) ^ 2 + (s₅ / 3) * (t - k₅) ^ 3) - Zf0 r₁) / M)
        (Icc (97808 / 100000) k₆) := by
      intro t ht
      have hk5_t : k₅ < t := by linarith [ht.1, show k₅ < 97808 / 100000 by norm_num [k₅]]
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, show k₆ ≤ 1 by norm_num [k₆]]⟩
      unfold foc2Val
      rw [cdf_f0 t ht', cdf_f0 r₁ hr1', intZf_f0 hr1' ht', G0_seg5 hk5_t ht.2, Zf0_seg5 hk5_t ht.2]
    refine ContinuousOn.congr ?_ heq
    fun_prop
  have hneg : ∀ t ∈ Ioo (97808 / 100000) k₆, (1 - cdf f0 t) / 2 - f0 t * (3 * t / 2 - r₁) < 0 := by
    intro t ht
    have hF0 : 0 ≤ cdf f0 t :=
      intervalIntegral.integral_nonneg (by linarith [ht.1]) (fun z _ => (f0_pos z).le)
    have hk5_t : k₅ ≤ t := by linarith [ht.1, show k₅ ≤ 97808 / 100000 by norm_num [k₅]]
    rw [f0_eq_seg5 hk5_t ht.2.le]
    have hM := M_pos
    have hp_ub : (1 - cdf f0 t) / 2 ≤ 1 / 2 := by linarith
    have hf_lb : 1 < (h₀ + s₅ * (t - k₅)) / M := by
      rw [one_lt_div hM]; norm_num [h₀, s₅, h₂, k₅, k₆, M] at *; linarith [ht.1]
    have hlin_lb : (96 : ℝ) / 100 ≤ 3 * t / 2 - r₁ := by linarith [ht.1, hr1.2]
    nlinarith
  exact strictAntiOn_of_deriv_neg (convex_Icc (97808 / 100000) k₆) hcont (fun t ht => by
    rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]; exact hneg t ht)

/-- Combined strict antitonicity of `foc2Val f0 r₁` on `[97808 / 100000, 1]` for `r₁ ∈ [0, 1/2]`. -/
lemma strictAntiOn_foc2_high {r₁ : ℝ} (hr1 : r₁ ∈ Icc (0 : ℝ) (1 / 2)) :
    StrictAntiOn (foc2Val f0 r₁) (Icc (97808 / 100000) 1) := by
  intro a ha b hb hab
  by_cases ha6 : a ≤ k₆
  · by_cases hb6 : b ≤ k₆
    · exact strictAntiOn_foc2_seg5 hr1 ⟨ha.1, ha6⟩ ⟨hb.1, hb6⟩ hab
    · push Not at hb6
      rcases eq_or_lt_of_le ha6 with rfl | hlt
      · exact strictAntiOn_foc2_seg6 hr1 ⟨le_rfl, by norm_num [k₆]⟩ ⟨hb6.le, hb.2⟩ hb6
      · exact lt_trans
          (strictAntiOn_foc2_seg6 hr1 ⟨le_rfl, by norm_num [k₆]⟩ ⟨hb6.le, hb.2⟩ hb6)
          (strictAntiOn_foc2_seg5 hr1 ⟨ha.1, ha6⟩ ⟨by norm_num [k₆], le_rfl⟩ hlt)
  · push Not at ha6
    exact strictAntiOn_foc2_seg6 hr1 ⟨ha6.le, ha.2⟩ ⟨by linarith, hb.2⟩ hab

/-- Helper: if `foc2Val f0 r₁ (t(r₁, r)) ≤ 0` on `(a, b)`, then `R₂Ord(r₁, b) ≤ R₂Ord(r₁, a)`. -/
lemma R₂Ord_anti_of_foc2_nonpos {r₁ a b : ℝ} (hr1 : 0 ≤ r₁) (ha : r₁ < a) (hab : a ≤ b) (hb : b < 1)
    (ht_in : ∀ r ∈ Icc a b, tTot r₁ r ∈ Ioo r 1)
    (hfoc : ∀ r ∈ Ioo a b, foc2Val f0 r₁ (tTot r₁ r) ≤ 0) :
    R₂Ord f0 r₁ b (tTot r₁ b) ≤ R₂Ord f0 r₁ a (tTot r₁ a) := by
  have hspec : ∀ r ∈ Icc a b, IsCutoff f0 r₁ r (tTot r₁ r) := by
    intro r hr; rw [tTot_eq hr1 (by linarith [hr.1]) (by linarith [hr.2])]
    exact cutoffOf_spec validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2])
  have hderiv : ∀ r ∈ Icc a b,
      HasDerivAt (fun x => R₂Ord f0 r₁ x (tTot r₁ x))
        ((1 - (1 - cdf f0 (tTot r₁ r)) / 2) / (tTot r₁ r - (r₁ + r) / 2) * foc2Val f0 r₁ (tTot r₁ r)) r := by
    intro r hr
    have hsp : ∀ᶠ x in nhds r, IsCutoff f0 r₁ x (tTot r₁ x) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : r₁ < r) (by linarith [hr.2] : r < 1)] with x hx
      rw [tTot_eq hr1 hx.1.le hx.2.le]; exact cutoffOf_spec validDensity_f0 hr1 hx.1.le hx.2.le
    have hdt := hasDerivAt_cutoff_r2 validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) hsp (ht_in r hr)
    have hcont_t := (continuousAt_cutoff_r2 validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) hsp (ht_in r hr))
    have ht_ind : ∀ᶠ x in nhds r, indiff f0 r₁ x (tTot r₁ x) = 0 := by
      filter_upwards [hsp, hcont_t.eventually (isOpen_Ioo.mem_nhds (ht_in r hr)),
                      Ioo_mem_nhds (by linarith [hr.1] : r₁ < r) (by linarith [hr.2] : r < 1)] with x hx htm ⟨h1, h2⟩
      unfold IsCutoff at hx; rw [ite_eq_right h1.ne, ite_eq_right h2.ne] at hx
      rcases hx with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [htm.2]
    exact hasDerivAt_R₂Ord validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) (ht_in r hr) ht_ind hdt
  have hcont : ContinuousOn (fun x => R₂Ord f0 r₁ x (tTot r₁ x)) (Icc a b) :=
    fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun x => R₂Ord f0 r₁ x (tTot r₁ x)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr; rw [interior_Icc] at hr
    rw [(hderiv r ⟨hr.1.le, hr.2.le⟩).deriv]
    have hm := ht_in r ⟨hr.1.le, hr.2.le⟩
    have hF0 : 0 ≤ cdf f0 (tTot r₁ r) :=
      intervalIntegral.integral_nonneg (by linarith [hr1, hr.1, hm.1]) (fun z _ => (f0_pos z).le)
    have hnum_pos : 0 < 1 - (1 - cdf f0 (tTot r₁ r)) / 2 := by linarith
    have hden_pos : 0 < tTot r₁ r - (r₁ + r) / 2 := by linarith [hr.1, hm.1]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hnum_pos.le hden_pos.le) (hfoc r hr)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Helper: if `0 ≤ foc2Val f0 r₁ (t(r₁, r))` on `(a, b)`, then `R₂Ord(r₁, a) ≤ R₂Ord(r₁, b)`. -/
lemma R₂Ord_mono_of_foc2_nonneg {r₁ a b : ℝ} (hr1 : 0 ≤ r₁) (ha : r₁ < a) (hab : a ≤ b) (hb : b < 1)
    (ht_in : ∀ r ∈ Icc a b, tTot r₁ r ∈ Ioo r 1)
    (hfoc : ∀ r ∈ Ioo a b, 0 ≤ foc2Val f0 r₁ (tTot r₁ r)) :
    R₂Ord f0 r₁ a (tTot r₁ a) ≤ R₂Ord f0 r₁ b (tTot r₁ b) := by
  have hderiv : ∀ r ∈ Icc a b,
      HasDerivAt (fun x => R₂Ord f0 r₁ x (tTot r₁ x))
        ((1 - (1 - cdf f0 (tTot r₁ r)) / 2) / (tTot r₁ r - (r₁ + r) / 2) * foc2Val f0 r₁ (tTot r₁ r)) r := by
    intro r hr
    have hsp : ∀ᶠ x in nhds r, IsCutoff f0 r₁ x (tTot r₁ x) := by
      filter_upwards [Ioo_mem_nhds (by linarith [hr.1] : r₁ < r) (by linarith [hr.2] : r < 1)] with x hx
      rw [tTot_eq hr1 hx.1.le hx.2.le]; exact cutoffOf_spec validDensity_f0 hr1 hx.1.le hx.2.le
    have hdt := hasDerivAt_cutoff_r2 validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) hsp (ht_in r hr)
    have hcont_t := (continuousAt_cutoff_r2 validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) hsp (ht_in r hr))
    have ht_ind : ∀ᶠ x in nhds r, indiff f0 r₁ x (tTot r₁ x) = 0 := by
      filter_upwards [hsp, hcont_t.eventually (isOpen_Ioo.mem_nhds (ht_in r hr)),
                      Ioo_mem_nhds (by linarith [hr.1] : r₁ < r) (by linarith [hr.2] : r < 1)] with x hx htm ⟨h1, h2⟩
      unfold IsCutoff at hx; rw [ite_eq_right h1.ne, ite_eq_right h2.ne] at hx
      rcases hx with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [htm.2]
    exact hasDerivAt_R₂Ord validDensity_f0 hr1 (by linarith [hr.1]) (by linarith [hr.2]) (ht_in r hr) ht_ind hdt
  have hcont : ContinuousOn (fun x => R₂Ord f0 r₁ x (tTot r₁ x)) (Icc a b) :=
    fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun x => R₂Ord f0 r₁ x (tTot r₁ x)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr; rw [interior_Icc] at hr
    rw [(hderiv r ⟨hr.1.le, hr.2.le⟩).deriv]
    have hm := ht_in r ⟨hr.1.le, hr.2.le⟩
    have hF0 : 0 ≤ cdf f0 (tTot r₁ r) :=
      intervalIntegral.integral_nonneg (by linarith [hr1, hr.1, hm.1]) (fun z _ => (f0_pos z).le)
    have hnum_pos : 0 < 1 - (1 - cdf f0 (tTot r₁ r)) / 2 := by linarith
    have hden_pos : 0 < tTot r₁ r - (r₁ + r) / 2 := by linarith [hr.1, hm.1]
    exact mul_nonneg (div_nonneg hnum_pos.le hden_pos.le) (hfoc r hr)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Seller 2 tie check: `rev₂ f0 r₁* r₁* r₁* ≤ R2Lb`. -/
lemma S2_tie_le {r₁ : ℝ} (hr1 : r₁ ∈ Ioo r1Lo r1Hi) :
    R₂Ord f0 r₁ r₁ r₁ ≤ R2Lb := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr1.1, show 0 ≤ r1Lo by norm_num [r1Lo]],
    by linarith [hr1.2, show r1Hi ≤ 1 by norm_num [r1Hi]]⟩
  have hk2_r : k₂ < r₁ := by linarith [hr1.1, show k₂ < r1Lo by norm_num [k₂, r1Lo]]
  have hr_k3 : r₁ ≤ k₃ := by linarith [hr1.2, show r1Hi ≤ k₃ by norm_num [r1Hi, k₃]]
  have hF_lo : G0 r1Lo / M ≤ G0 r₁ / M := by
    rw [G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]), G0_seg2 hk2_r hr_k3]
    have hM := M_pos; norm_num [h₁, M] at *; nlinarith [hr1.1]
  have hF_nn : 0 ≤ G0 r1Lo / M := by
    rw [G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃])]; norm_num [r1Lo, k₂, h₁, M]
  have hZ_lo : Zf0 r1Lo ≤ Zf0 r₁ := by
    rw [Zf0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]), Zf0_seg2 hk2_r hr_k3]
    norm_num [r1Lo, k₂, h₁] at *; nlinarith [hr1.1]
  have hZF_ub : ZFf0 r₁ ≤ ZFf0 r1Hi := by
    rw [ZFf0_seg2 hk2_r hr_k3, ZFf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃])]
    have h1 := hr1.1; have h2 := hr1.2
    unfold zFfSeg; norm_num [r1Lo, r1Hi, k₂, h₁] at *
    nlinarith [sq_nonneg (r₁ - 3 / 10), mul_nonneg (by linarith : 0 ≤ r₁ - 3 / 10) (by linarith : 0 ≤ 2145471 / 6250000 - r₁)]
  rw [R₂_tie_f0 hr1_Icc, R_tie_f0 hr1_Icc]
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have hsq : (G0 r1Lo / M) * (G0 r1Lo / M) ≤ (G0 r₁ / M) * (G0 r₁ / M) :=
    mul_le_mul hF_lo hF_lo hF_nn (le_trans hF_nn hF_lo)
  have hprod : (1 - (G0 r₁ / M) * (G0 r₁ / M)) * r₁ ≤ (1 - (G0 r1Lo / M) * (G0 r1Lo / M)) * r1Hi := by
    have h1 : 0 ≤ 1 - (G0 r₁ / M) * (G0 r₁ / M) := by
      rw [G0_seg2 hk2_r hr_k3]; have h2 := hr1.2; norm_num [r1Hi, k₂, h₁, M] at *; nlinarith [hr1.1]
    exact mul_le_mul (by linarith) hr1.2.le (by linarith [hr1_Icc.1]) (by linarith)
  have hdiv1 : (Zf0 1 - Zf0 r₁) / M ≤ (Zf0 1 - Zf0 r1Lo) / M :=
    div_le_div_of_nonneg_right (by linarith) M_pos.le
  have hdiv2 : (ZFf0 1 - ZFf0 r1Hi) / (M * M) ≤ (ZFf0 1 - ZFf0 r₁) / (M * M) :=
    div_le_div_of_nonneg_right (by linarith) (mul_nonneg M_pos.le M_pos.le)
  have hbase : (1 / 2 : ℝ) * (1 - (G0 r1Lo / M) * (G0 r1Lo / M)) * r1Hi +
      (1 / 2 : ℝ) * ((Zf0 1 - Zf0 r1Lo) / M - (ZFf0 1 - ZFf0 r1Hi) / (M * M)) ≤ R2Lb := by
    rw [hZ1m, hZF1m, G0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
        Zf0_seg2 (show k₂ < r1Lo by norm_num [r1Lo, k₂]) (by norm_num [r1Lo, k₃]),
        ZFf0_seg2 (show k₂ < r1Hi by norm_num [r1Hi, k₂]) (by norm_num [r1Hi, k₃])]
    norm_num [R2Lb, r1Lo, r1Hi, k₂, h₁, M, zFfSeg]
  linarith

/-- Seller 1 tie check: `rev₁ f0 r₂* r₂* r₂* ≤ R1Lb`. -/
lemma S1_tie_le {r₂ : ℝ} (hr2 : r₂ ∈ Ioo r2Lo r2Hi) :
    R₁Ord f0 r₂ r₂ r₂ ≤ R1Lb := by
  have hr2_Icc : r₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr2.1, show 0 ≤ r2Lo by norm_num [r2Lo]],
    by linarith [hr2.2, show r2Hi ≤ 1 by norm_num [r2Hi]]⟩
  have hk4_r : k₄ < r₂ := by linarith [hr2.1, show k₄ < r2Lo by norm_num [k₄, r2Lo]]
  have hr_k5 : r₂ ≤ k₅ := by linarith [hr2.2, show r2Hi ≤ k₅ by norm_num [r2Hi, k₅]]
  have hF_lo : G0 r2Lo / M ≤ G0 r₂ / M := by
    rw [G0_seg4 (show k₄ < r2Lo by norm_num [r2Lo, k₄]) (by norm_num [r2Lo, k₅]), G0_seg4 hk4_r hr_k5]
    have hM := M_pos; norm_num [h₀, M] at *; nlinarith [hr2.1]
  have hF_nn : 0 ≤ G0 r2Lo / M := by
    rw [G0_seg4 (show k₄ < r2Lo by norm_num [r2Lo, k₄]) (by norm_num [r2Lo, k₅])]; norm_num [r2Lo, k₄, h₀, M]
  have hZ_lo : Zf0 r2Lo ≤ Zf0 r₂ := by
    rw [Zf0_seg4 (show k₄ < r2Lo by norm_num [r2Lo, k₄]) (by norm_num [r2Lo, k₅]), Zf0_seg4 hk4_r hr_k5]
    norm_num [r2Lo, k₄, h₀] at *; nlinarith [hr2.1]
  have hZF_ub : ZFf0 r₂ ≤ ZFf0 r2Hi := by
    rw [ZFf0_seg4 hk4_r hr_k5, ZFf0_seg4 (show k₄ < r2Hi by norm_num [r2Hi, k₄]) (by norm_num [r2Hi, k₅])]
    have h1 := hr2.1; have h2 := hr2.2
    unfold zFfSeg; norm_num [r2Lo, r2Hi, k₄, h₀] at *
    nlinarith [sq_nonneg (r₂ - 402 / 1000)]
  rw [R_tie_f0 hr2_Icc]
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have hsq : (G0 r2Lo / M) * (G0 r2Lo / M) ≤ (G0 r₂ / M) * (G0 r₂ / M) :=
    mul_le_mul hF_lo hF_lo hF_nn (le_trans hF_nn hF_lo)
  have hprod : (1 - (G0 r₂ / M) * (G0 r₂ / M)) * r₂ ≤ (1 - (G0 r2Lo / M) * (G0 r2Lo / M)) * r2Hi := by
    have h1 : 0 ≤ 1 - (G0 r₂ / M) * (G0 r₂ / M) := by
      rw [G0_seg4 hk4_r hr_k5]; have h2 := hr2.2; norm_num [r2Hi, k₄, h₀, M] at *; nlinarith [hr2.1]
    exact mul_le_mul (by linarith) hr2.2.le (by linarith [hr2_Icc.1]) (by linarith)
  have hdiv1 : (Zf0 1 - Zf0 r₂) / M ≤ (Zf0 1 - Zf0 r2Lo) / M :=
    div_le_div_of_nonneg_right (by linarith) M_pos.le
  have hdiv2 : (ZFf0 1 - ZFf0 r2Hi) / (M * M) ≤ (ZFf0 1 - ZFf0 r₂) / (M * M) :=
    div_le_div_of_nonneg_right (by linarith) (mul_nonneg M_pos.le M_pos.le)
  have hbase : (1 / 2 : ℝ) * (1 - (G0 r2Lo / M) * (G0 r2Lo / M)) * r2Hi +
      (1 / 2 : ℝ) * ((Zf0 1 - Zf0 r2Lo) / M - (ZFf0 1 - ZFf0 r2Hi) / (M * M)) ≤ R1Lb := by
    rw [hZ1m, hZF1m, G0_seg4 (show k₄ < r2Lo by norm_num [r2Lo, k₄]) (by norm_num [r2Lo, k₅]),
        Zf0_seg4 (show k₄ < r2Lo by norm_num [r2Lo, k₄]) (by norm_num [r2Lo, k₅]),
        ZFf0_seg4 (show k₄ < r2Hi by norm_num [r2Hi, k₄]) (by norm_num [r2Hi, k₅])]
    norm_num [R1Lb, r2Lo, r2Hi, k₄, h₀, M, zFfSeg]
  linarith

/-- ZERO-BOX global optimality of `r₂*` for Seller 2 across ALL of `[402/1000, 1]` (60% of the domain!). -/
lemma S2_global_high {r₁ r₂ t t' r₂' : ℝ}
    (hr1 : r₁ ∈ Ioo r1Lo r1Hi) (hr2 : r₂ ∈ Ioo r2Lo r2Hi)
    (ht : t ∈ Ioo (9814786 / 10000000) (9814787 / 10000000))
    (hcut : IsCutoff f0 r₁ r₂ t) (hfoc2 : foc2Val f0 r₁ t = 0)
    (hr2' : r₂' ∈ Icc (402 / 1000) 1) (hcut' : IsCutoff f0 r₁ r₂' t') :
    R₂Ord f0 r₁ r₂' t' ≤ R₂Ord f0 r₁ r₂ t := by
  have hr1_0 : 0 ≤ r₁ := by linarith [hr1.1, show 0 ≤ r1Lo by norm_num [r1Lo]]
  have hr1_half : r₁ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hr1_0, by linarith [hr1.2, show r1Hi ≤ 1 / 2 by norm_num [r1Hi]]⟩
  have hr1_2' : r₁ < r₂' := by linarith [hr1.2, hr2'.1, show r1Hi < 402 / 1000 by norm_num [r1Hi]]
  have h12 : r₁ < r₂ := by linarith [hr1.2, hr2.1, show r1Hi < r2Lo by norm_num [r1Hi, r2Lo]]
  have hr2_1 : r₂ < 1 := by linarith [hr2.2, show r2Hi < 1 by norm_num [r2Hi]]
  have hteq : t = tTot r₁ r₂ := by
    rw [tTot_eq hr1_0 h12.le hr2_1.le]
    exact (cutoffOf_eq_of_isCutoff validDensity_f0 hr1_0 h12.le hr2_1.le hcut).symm
  have ht'eq : t' = tTot r₁ r₂' := by
    rw [tTot_eq hr1_0 hr1_2'.le hr2'.2]
    exact (cutoffOf_eq_of_isCutoff validDensity_f0 hr1_0 hr1_2'.le hr2'.2 hcut').symm
  rw [ht'eq, hteq]
  -- Check shut-out case t' = 1
  by_cases hshut : tTot r₁ r₂' = 1
  · rw [hshut, R₂Ord_cutoff_one hr1_2']
    rw [← hteq]
    unfold R₂Ord; rw [ite_eq_right h12.ne]
    have hp_nn : 0 ≤ 1 - cdf f0 t := by
      rw [cdf_f0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          G0_seg6 (by linarith [ht.1, show k₆ < 9814786 / 10000000 by norm_num [k₆]])]
      norm_num [k₆, h₂, M]; have h2 := ht.2; norm_num at *; nlinarith [M_pos]
    have hIt_nn : 0 ≤ intZ1mFf f0 t 1 := by
      refine intervalIntegral.integral_nonneg (by linarith [ht.2]) (fun z hz => ?_)
      have hz_Icc : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hz.1], by linarith [hz.2]⟩
      have hFle : cdf f0 z ≤ 1 := by
        have htot : cdf f0 z + ∫ w in z..1, f0 w = 1 := by
          unfold cdf
          rw [intervalIntegral.integral_add_adjacent_intervals
            ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hz_Icc)).intervalIntegrable)
            ((validDensity_f0.1.mono (uIcc_subset_Icc hz_Icc ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
          exact validDensity_f0.2.2
        have hnn' : 0 ≤ ∫ w in z..1, f0 w :=
          intervalIntegral.integral_nonneg hz_Icc.2 (fun w _ => (f0_pos w).le)
        linarith
      exact mul_nonneg (mul_nonneg hz_Icc.1 (by linarith)) (f0_pos z).le
    have hp_le1 : 1 - cdf f0 t ≤ 1 := by
      have : 0 ≤ cdf f0 t := intervalIntegral.integral_nonneg (by linarith [ht.1]) (fun w _ => (f0_pos w).le)
      linarith
    have hr2_nn : 0 ≤ r₂ := by linarith [hr2.1, show 0 ≤ r2Lo by norm_num [r2Lo]]
    have h1 : 0 ≤ 1 - (1 - cdf f0 t) / 2 := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg hp_nn h1) hr2_nn) (mul_nonneg (by norm_num) hIt_nn)
  -- Otherwise tTot r₁ r₂' < 1, hence r₂' < 1
  have hr2'_lt1 : r₂' < 1 := by
    by_contra hc; push Not at hc
    have hr1_eq1 : r₂' = 1 := le_antisymm hr2'.2 hc
    have hs := hcut'; unfold IsCutoff at hs; rw [ite_eq_right hr1_2'.ne, ite_eq_left hr1_eq1] at hs
    exact hshut (ht'eq.symm.trans hs)
  -- Check k₆ < t(r₁, 402/1000)
  have hk6_402 : k₆ < tTot r₁ (402 / 1000) := by
    rw [tTot_eq hr1_0 (by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]]) (by norm_num)]
    refine cutoff_gt_of_indiff_neg validDensity_f0 hr1_0
      (by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]])
      (by norm_num) ⟨by norm_num [k₆], by norm_num [k₆]⟩ ?_
    have hGk6 : G0 k₆ = 919077 / 10000000 := by norm_num [G0, k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅]
    have hZk6 : Zf0 k₆ = 954720281 / 15000000000 := by norm_num [Zf0, k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅]
    rw [indiff_f0 ⟨hr1_0, by linarith [hr1.2, show r1Hi ≤ 1 by norm_num [r1Hi]]⟩ (by norm_num [k₆]),
        hGk6, hZk6,
        G0_seg2 (by linarith [hr1.1, show k₂ < r1Lo by norm_num [k₂, r1Lo]])
                (by linarith [hr1.2, show r1Hi ≤ k₃ by norm_num [r1Hi, k₃]]),
        Zf0_seg2 (by linarith [hr1.1, show k₂ < r1Lo by norm_num [k₂, r1Lo]])
                 (by linarith [hr1.2, show r1Hi ≤ k₃ by norm_num [r1Hi, k₃]])]
    have hM := M_pos
    have hmul : (((4399 / 10000000 + h₁ * (r₁ - k₂)) / M + (1 - (919077 / 10000000) / M) / 2) * r₁ +
        (954720281 / 15000000000 - (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M -
        (1 - (1 - (919077 / 10000000) / M) / 2) * (402 / 1000)) * M < 0 := by
      field_simp [hM.ne']; have h1 := hr1.1; have h2 := hr1.2
      norm_num [r1Lo, r1Hi, k₂, h₁, M] at *; nlinarith [sq_nonneg (r₁ - 3 / 10)]
    by_contra hc; push Not at hc; linarith [mul_nonneg hc hM.le]
  have hr1_lt_402 : r₁ < 402 / 1000 := by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]]
  have ht_in_all : ∀ r ∈ Icc (402 / 1000) r₂', tTot r₁ r ∈ Ioo r 1 := by
    intro r hr
    have hsp : IsCutoff f0 r₁ r (tTot r₁ r) := by
      rw [tTot_eq hr1_0 (by linarith [hr1_lt_402, hr.1]) (by linarith [hr.2, hr2'.2])]
      exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [hr1_lt_402, hr.1]) (by linarith [hr.2, hr2'.2])
    have hsp' : IsCutoff f0 r₁ r₂' (tTot r₁ r₂') := by
      rw [← ht'eq]; exact hcut'
    have hle_t : tTot r₁ r ≤ tTot r₁ r₂' := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact le_rfl
      · exact cutoff_mono_r2 validDensity_f0 hr1_0 (by linarith [hr1_lt_402, hr.1]) hlt hr2'.2 hsp hsp'
    have hlt_1 : tTot r₁ r < 1 := lt_of_le_of_lt hle_t (lt_of_le_of_ne (by
      unfold IsCutoff at hsp'; rw [ite_eq_right hr1_2'.ne, ite_eq_right hr2'_lt1.ne] at hsp'
      rcases hsp' with ⟨hm, _⟩ | ⟨he, _⟩
      · exact hm.2.le
      · rw [he]) hshut)
    have hgt_r : r < tTot r₁ r := by
      have hr1_lt_r : r₁ < r := by linarith [hr1.2, hr.1, show r1Hi < 402 / 1000 by norm_num [r1Hi]]
      have hr_lt_1 : r < 1 := by linarith [hr.2, hr2'_lt1]
      unfold IsCutoff at hsp; rw [ite_eq_right hr1_lt_r.ne, ite_eq_right hr_lt_1.ne] at hsp
      rcases hsp with ⟨hm, _⟩ | ⟨he, _⟩
      · exact hm.1
      · linarith
    exact ⟨hgt_r, hlt_1⟩
  rcases le_or_gt r₂' r₂ with hle | hgt
  · refine R₂Ord_mono_of_foc2_nonneg hr1_0 hr1_2' hle hr2_1 (fun r hr => ?_) (fun r hr => ?_)
    · have hsp : IsCutoff f0 r₁ r (tTot r₁ r) := by
        rw [tTot_eq hr1_0 (by linarith [hr1_2', hr.1]) (by linarith [hr.2, hr2_1])]
        exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [hr1_2', hr.1]) (by linarith [hr.2, hr2_1])
      have hsp2 : IsCutoff f0 r₁ r₂ (tTot r₁ r₂) := by rw [← hteq]; exact hcut
      have hle_t : tTot r₁ r ≤ tTot r₁ r₂ := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact le_rfl
        · exact cutoff_mono_r2 validDensity_f0 hr1_0 (by linarith [hr1_2', hr.1]) hlt hr2_1.le hsp hsp2
      have hgt_r : r < tTot r₁ r := by
        have hr1_lt_r : r₁ < r := by linarith [hr1_2', hr.1]
        have hr_lt_1 : r < 1 := by linarith [hr.2, hr2_1]
        unfold IsCutoff at hsp; rw [ite_eq_right hr1_lt_r.ne, ite_eq_right hr_lt_1.ne] at hsp
        rcases hsp with ⟨hm, _⟩ | ⟨he, _⟩
        · exact hm.1
        · linarith [ht.2, hteq]
      exact ⟨hgt_r, lt_of_le_of_lt hle_t (by linarith [ht.2, hteq])⟩
    · have hsp_r : IsCutoff f0 r₁ r (tTot r₁ r) := by
        rw [tTot_eq hr1_0 (by linarith [hr1_2', hr.1]) (by linarith [hr.2, hr2_1])]
        exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [hr1_2', hr.1]) (by linarith [hr.2, hr2_1])
      have hsp_402 : IsCutoff f0 r₁ (402 / 1000) (tTot r₁ (402 / 1000)) := by
        rw [tTot_eq hr1_0 (by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]]) (by norm_num)]
        exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]]) (by norm_num)
      have hge_k6 : k₆ ≤ tTot r₁ r := by
        have hle_402 : tTot r₁ (402 / 1000) ≤ tTot r₁ r := by
          rcases eq_or_lt_of_le (le_trans hr2'.1 hr.1.le) with heq | hlt
          · rw [← heq]
          · exact cutoff_mono_r2 validDensity_f0 hr1_0 (by linarith [hr1.2, show r1Hi < 402 / 1000 by norm_num [r1Hi]])
              hlt (by linarith [hr.2, hr2_1]) hsp_402 hsp_r
        linarith [hk6_402]
      have hle_tstar : tTot r₁ r ≤ t := by
        rw [hteq]
        exact cutoff_mono_r2 validDensity_f0 hr1_0 (by linarith [hr1_2', hr.1]) hr.2 hr2_1.le hsp_r (by rw [← hteq]; exact hcut)
      have := (strictAntiOn_foc2_seg6 hr1_half).antitoneOn ⟨hge_k6, by linarith [ht.2]⟩
        ⟨by linarith [ht.1, show k₆ < 9814786 / 10000000 by norm_num [k₆]], by linarith [ht.2]⟩ hle_tstar
      linarith [hfoc2]
  · refine R₂Ord_anti_of_foc2_nonpos hr1_0 h12 hgt.le hr2'_lt1 (fun r hr => ?_) (fun r hr => ?_)
    · have hsp : IsCutoff f0 r₁ r (tTot r₁ r) := by
        rw [tTot_eq hr1_0 (by linarith [h12, hr.1]) (by linarith [hr.2, hr2'_lt1])]
        exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [h12, hr.1]) (by linarith [hr.2, hr2'_lt1])
      exact ht_in_all r ⟨by linarith [hr2.1, hr.1, show (402 : ℝ) / 1000 ≤ r2Lo by norm_num [r2Lo]], hr.2⟩
    · have hsp_r : IsCutoff f0 r₁ r (tTot r₁ r) := by
        rw [tTot_eq hr1_0 (by linarith [h12, hr.1]) (by linarith [hr.2, hr2'_lt1])]
        exact cutoffOf_spec validDensity_f0 hr1_0 (by linarith [h12, hr.1]) (by linarith [hr.2, hr2'_lt1])
      have hge_tstar : t ≤ tTot r₁ r := by
        rw [hteq]
        exact cutoff_mono_r2 validDensity_f0 hr1_0 h12 hr.1 (by linarith [hr.2, hr2'_lt1]) (by rw [← hteq]; exact hcut) hsp_r
      have hlt_1 : tTot r₁ r ≤ 1 := (ht_in_all r ⟨by linarith [hr2.1, hr.1, show (402 : ℝ) / 1000 ≤ r2Lo by norm_num [r2Lo]], hr.2.le⟩).2.le
      have := (strictAntiOn_foc2_seg6 hr1_half).antitoneOn
        ⟨by linarith [ht.1, show k₆ < 9814786 / 10000000 by norm_num [k₆]], by linarith [ht.2]⟩
        ⟨by linarith [ht.1, show k₆ < 9814786 / 10000000 by norm_num [k₆]], hlt_1⟩ hge_tstar
      linarith [hfoc2]

/-! ## 10. Seller 1 monotonicity helpers and zero-box high region `[0.471, 1]` -/

/-- Helper: if `0 ≤ foc1Val f0 r r₂ (t(r, r₂))` on `(a, b)`, then `R₁Ord(a, r₂) ≤ R₁Ord(b, r₂)`. -/
lemma R₁Ord_mono_of_foc1_nonneg {r₂ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < r₂) (hr2 : r₂ < 1)
    (ht_in : ∀ r ∈ Icc a b, tTot r r₂ ∈ Ioo r₂ 1)
    (hfoc : ∀ r ∈ Ioo a b, 0 ≤ foc1Val f0 r r₂ (tTot r r₂)) :
    R₁Ord f0 a r₂ (tTot a r₂) ≤ R₁Ord f0 b r₂ (tTot b r₂) := by
  have hderiv : ∀ r ∈ Icc a b,
      HasDerivAt (fun x => R₁Ord f0 x r₂ (tTot x r₂))
        (((cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2) / (tTot r r₂ - (r + r₂) / 2)) *
          foc1Val f0 r r₂ (tTot r r₂)) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [ha, hr.1]
    have h12 : r < r₂ := by linarith [hr.2, hb]
    have hsp : ∀ᶠ x in nhds r, IsCutoff f0 x r₂ (tTot x r₂) := by
      filter_upwards [Ioo_mem_nhds hr0 h12] with x hx
      rw [tTot_eq hx.1.le hx.2.le hr2.le]; exact cutoffOf_spec validDensity_f0 hx.1.le hx.2.le hr2.le
    have hdt := hasDerivAt_cutoff_r1 validDensity_f0 hr0 h12 hr2 hsp (ht_in r hr)
    have hcont_t := continuousAt_cutoff_r1 validDensity_f0 hr0 h12 hr2 hsp (ht_in r hr)
    have ht_ind : ∀ᶠ x in nhds r, indiff f0 x r₂ (tTot x r₂) = 0 := by
      filter_upwards [hsp, hcont_t.eventually (isOpen_Ioo.mem_nhds (ht_in r hr)), Ioo_mem_nhds hr0 h12] with x hx htm ⟨h1, h2⟩
      unfold IsCutoff at hx; rw [ite_eq_right h2.ne, ite_eq_right hr2.ne] at hx
      rcases hx with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [htm.2]
    exact hasDerivAt_R₁Ord validDensity_f0 hr0 h12 hr2 (ht_in r hr) ht_ind hdt
  have hcont : ContinuousOn (fun x => R₁Ord f0 x r₂ (tTot x r₂)) (Icc a b) :=
    fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hmono : MonotoneOn (fun x => R₁Ord f0 x r₂ (tTot x r₂)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr; rw [interior_Icc] at hr
    rw [(hderiv r ⟨hr.1.le, hr.2.le⟩).deriv]
    have hm := ht_in r ⟨hr.1.le, hr.2.le⟩
    have hFr : 0 ≤ cdf f0 r := intervalIntegral.integral_nonneg (by linarith [ha, hr.1]) (fun z _ => (f0_pos z).le)
    have hFt : cdf f0 (tTot r r₂) ≤ 1 := by
      have hz_Icc : tTot r r₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha, hr.1, hb, hm.1], hm.2.le⟩
      have htot : cdf f0 (tTot r r₂) + ∫ w in (tTot r r₂)..1, f0 w = 1 := by
        unfold cdf
        rw [intervalIntegral.integral_add_adjacent_intervals
          ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hz_Icc)).intervalIntegrable)
          ((validDensity_f0.1.mono (uIcc_subset_Icc hz_Icc ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
        exact validDensity_f0.2.2
      have hnn' : 0 ≤ ∫ w in (tTot r r₂)..1, f0 w :=
        intervalIntegral.integral_nonneg hz_Icc.2 (fun w _ => (f0_pos w).le)
      linarith
    have hnum_nn : 0 ≤ cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2 := by linarith
    have hden_pos : 0 < tTot r r₂ - (r + r₂) / 2 := by linarith [hr.2, hb, hm.1]
    exact mul_nonneg (div_nonneg hnum_nn hden_pos.le) (hfoc r hr)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Helper: if `foc1Val f0 r r₂ (t(r, r₂)) ≤ 0` on `(a, b)`, then `R₁Ord(b, r₂) ≤ R₁Ord(a, r₂)`. -/
lemma R₁Ord_anti_of_foc1_nonpos {r₂ a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < r₂) (hr2 : r₂ < 1)
    (ht_in : ∀ r ∈ Icc a b, tTot r r₂ ∈ Ioo r₂ 1)
    (hfoc : ∀ r ∈ Ioo a b, foc1Val f0 r r₂ (tTot r r₂) ≤ 0) :
    R₁Ord f0 b r₂ (tTot b r₂) ≤ R₁Ord f0 a r₂ (tTot a r₂) := by
  have hderiv : ∀ r ∈ Icc a b,
      HasDerivAt (fun x => R₁Ord f0 x r₂ (tTot x r₂))
        (((cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2) / (tTot r r₂ - (r + r₂) / 2)) *
          foc1Val f0 r r₂ (tTot r r₂)) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [ha, hr.1]
    have h12 : r < r₂ := by linarith [hr.2, hb]
    have hsp : ∀ᶠ x in nhds r, IsCutoff f0 x r₂ (tTot x r₂) := by
      filter_upwards [Ioo_mem_nhds hr0 h12] with x hx
      rw [tTot_eq hx.1.le hx.2.le hr2.le]; exact cutoffOf_spec validDensity_f0 hx.1.le hx.2.le hr2.le
    have hdt := hasDerivAt_cutoff_r1 validDensity_f0 hr0 h12 hr2 hsp (ht_in r hr)
    have hcont_t := continuousAt_cutoff_r1 validDensity_f0 hr0 h12 hr2 hsp (ht_in r hr)
    have ht_ind : ∀ᶠ x in nhds r, indiff f0 x r₂ (tTot x r₂) = 0 := by
      filter_upwards [hsp, hcont_t.eventually (isOpen_Ioo.mem_nhds (ht_in r hr)), Ioo_mem_nhds hr0 h12] with x hx htm ⟨h1, h2⟩
      unfold IsCutoff at hx; rw [ite_eq_right h2.ne, ite_eq_right hr2.ne] at hx
      rcases hx with ⟨_, hz⟩ | ⟨he, _⟩
      · exact hz
      · linarith [htm.2]
    exact hasDerivAt_R₁Ord validDensity_f0 hr0 h12 hr2 (ht_in r hr) ht_ind hdt
  have hcont : ContinuousOn (fun x => R₁Ord f0 x r₂ (tTot x r₂)) (Icc a b) :=
    fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hanti : AntitoneOn (fun x => R₁Ord f0 x r₂ (tTot x r₂)) (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    intro r hr; rw [interior_Icc] at hr
    rw [(hderiv r ⟨hr.1.le, hr.2.le⟩).deriv]
    have hm := ht_in r ⟨hr.1.le, hr.2.le⟩
    have hFr : 0 ≤ cdf f0 r := intervalIntegral.integral_nonneg (by linarith [ha, hr.1]) (fun z _ => (f0_pos z).le)
    have hFt : cdf f0 (tTot r r₂) ≤ 1 := by
      have hz_Icc : tTot r r₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha, hr.1, hb, hm.1], hm.2.le⟩
      have htot : cdf f0 (tTot r r₂) + ∫ w in (tTot r r₂)..1, f0 w = 1 := by
        unfold cdf
        rw [intervalIntegral.integral_add_adjacent_intervals
          ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ hz_Icc)).intervalIntegrable)
          ((validDensity_f0.1.mono (uIcc_subset_Icc hz_Icc ⟨by norm_num, le_rfl⟩)).intervalIntegrable)]
        exact validDensity_f0.2.2
      have hnn' : 0 ≤ ∫ w in (tTot r r₂)..1, f0 w :=
        intervalIntegral.integral_nonneg hz_Icc.2 (fun w _ => (f0_pos w).le)
      linarith
    have hnum_nn : 0 ≤ cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2 := by linarith
    have hden_pos : 0 < tTot r r₂ - (r + r₂) / 2 := by linarith [hr.2, hb, hm.1]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hnum_nn hden_pos.le) (hfoc r hr)
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

lemma G0_mono_on {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : G0 a ≤ G0 b := by
  have h1 := cdf_f0 a ⟨ha, by linarith⟩
  have h2 := cdf_f0 b ⟨by linarith, hb⟩
  have hsplit : cdf f0 b = cdf f0 a + ∫ w in a..b, f0 w := by
    unfold cdf
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨ha, by linarith⟩)).intervalIntegrable)
      ((validDensity_f0.1.mono (uIcc_subset_Icc ⟨ha, by linarith⟩ ⟨by linarith, hb⟩)).intervalIntegrable)).symm
  have hnn : 0 ≤ ∫ w in a..b, f0 w := intervalIntegral.integral_nonneg hab (fun w _ => (f0_pos w).le)
  have hmul := mul_nonneg (show 0 ≤ cdf f0 b - cdf f0 a by linarith) M_pos.le
  rw [h2, h1, show (G0 b / M - G0 a / M) * M = G0 b - G0 a by field_simp [M_pos.ne']] at hmul
  linarith

lemma intZ1mFf_anti_left {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    intZ1mFf f0 b 1 ≤ intZ1mFf f0 a 1 := by
  have hc : ContinuousOn (fun z => z * (1 - cdf f0 z) * f0 z) (Icc (0 : ℝ) 1) := by
    have hFc : ContinuousOn (cdf f0) (Icc (0 : ℝ) 1) :=
      (continuous_G0.div_const M).continuousOn.congr (fun z hz => cdf_f0 z hz)
    exact (continuousOn_id.mul (continuousOn_const.sub hFc)).mul validDensity_f0.1
  have hsplit : intZ1mFf f0 a 1 = intZ1mFf f0 a b + intZ1mFf f0 b 1 := by
    unfold intZ1mFf
    have hi1 : IntervalIntegrable (fun z => z * (1 - cdf f0 z) * f0 z) MeasureTheory.volume a b :=
      (hc.mono (uIcc_subset_Icc ⟨ha, by linarith⟩ ⟨by linarith, hb⟩)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun z => z * (1 - cdf f0 z) * f0 z) MeasureTheory.volume b 1 :=
      (hc.mono (uIcc_subset_Icc ⟨by linarith, hb⟩ (by norm_num))).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hnn : 0 ≤ intZ1mFf f0 a b := by
    refine intervalIntegral.integral_nonneg hab (fun z hz => ?_)
    have hz_Icc : z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha, hz.1], by linarith [hz.2, hb]⟩
    have hG1 : G0 1 = M := by rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
    have hFle : cdf f0 z ≤ 1 := by
      rw [cdf_f0 z hz_Icc, div_le_one M_pos, ← hG1]; exact G0_mono_on hz_Icc.1 hz_Icc.2 le_rfl
    exact mul_nonneg (mul_nonneg hz_Icc.1 (by linarith)) (f0_pos z).le
  linarith

/-- Reusable exact-rational upper bound for `R₂Ord f0 r₁ r₂ t` given `t ∈ [tLo, tHi]`. -/
lemma R₂Ord_ub_of_t {r₁ r₂ t tLo tHi bound : ℝ}
    (h12 : r₁ < r₂) (hr2_nn : 0 ≤ r₂) (htLo_0 : 0 ≤ tLo) (htLo : tLo ≤ t) (htHi : t ≤ tHi) (htHi_1 : tHi ≤ 1)
    (hbase : (1 - G0 tLo / M) * (1 - (1 - G0 tHi / M) / 2) * r₂ + (1 / 2 : ℝ) * intZ1mFf f0 tLo 1 ≤ bound) :
    R₂Ord f0 r₁ r₂ t ≤ bound := by
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hG_lo := G0_mono_on htLo_0 htLo (by linarith)
  have hG_hi := G0_mono_on ht_Icc.1 htHi htHi_1
  have hG1 : G0 1 = M := by rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
  have hGtHi_le : G0 tHi ≤ M := by rw [← hG1]; exact G0_mono_on (by linarith) htHi_1 le_rfl
  have hGtLo_nn : 0 ≤ G0 tLo := by
    have := G0_mono_on le_rfl htLo_0 (by linarith)
    have h0 : G0 0 = 0 := by unfold G0; rw [ite_eq_left (by norm_num [k₁])]; ring
    linarith
  have hp_hi_nn : 0 ≤ 1 - G0 t / M := by
    rw [sub_nonneg, div_le_one M_pos]; exact le_trans hG_hi hGtHi_le
  have hp_ub : 1 - G0 t / M ≤ 1 - G0 tLo / M := by
    have := div_le_div_of_nonneg_right hG_lo M_pos.le; linarith
  have hp_lb : 1 - G0 tHi / M ≤ 1 - G0 t / M := by
    have := div_le_div_of_nonneg_right hG_hi M_pos.le; linarith
  have h1m_nn : 0 ≤ 1 - (1 - G0 tLo / M) / 2 := by
    have : G0 tLo / M ≤ 1 := by rw [div_le_one M_pos]; linarith [G0_mono_on htLo_0 (le_trans htLo htHi) htHi_1]
    have : 0 ≤ G0 tLo / M := div_nonneg hGtLo_nn M_pos.le
    linarith
  have h1m_ub : 1 - (1 - G0 t / M) / 2 ≤ 1 - (1 - G0 tHi / M) / 2 := by linarith
  have hprod : (1 - G0 t / M) * (1 - (1 - G0 t / M) / 2) * r₂ ≤
      (1 - G0 tLo / M) * (1 - (1 - G0 tHi / M) / 2) * r₂ := by
    have : (1 - G0 t / M) * (1 - (1 - G0 t / M) / 2) ≤ (1 - G0 tLo / M) * (1 - (1 - G0 tHi / M) / 2) :=
      mul_le_mul hp_ub h1m_ub (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right this hr2_nn
  have hIt_ub := intZ1mFf_anti_left htLo_0 htLo (by linarith)
  rw [R₂Ord_f0_lt h12 ht_Icc]
  have hIt_eq : (1 / 2 : ℝ) * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) = (1 / 2 : ℝ) * intZ1mFf f0 t 1 := by
    rw [intZ1mFf_f0 ht_Icc (by norm_num)]
  dsimp only; rw [hIt_eq]
  have h1 : 1 - G0 tHi / M ≤ 1 - G0 tLo / M := by linarith [hp_lb, hp_ub]
  linarith [hprod, hIt_ub, hbase]

/-- ZERO-BOX global optimality for Seller 1 across ALL of `[471/1000, 1]` (53% of the domain!). -/
lemma S1_global_high {r₂ t' r₁' : ℝ}
    (hr2 : r₂ ∈ Ioo r2Lo r2Hi)
    (hr1' : r₁' ∈ Icc (471 / 1000) 1) (hcut' : IsCutoff f0 r₂ r₁' t') :
    R₂Ord f0 r₂ r₁' t' ≤ R1Lb := by
  have hr2_0 : 0 ≤ r₂ := by linarith [hr2.1, show 0 ≤ r2Lo by norm_num [r2Lo]]
  have hr2_half : r₂ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hr2_0, by linarith [hr2.2, show r2Hi ≤ 1 / 2 by norm_num [r2Hi]]⟩
  have h21' : r₂ < r₁' := by linarith [hr2.2, hr1'.1, show r2Hi < 471 / 1000 by norm_num [r2Hi]]
  have hr2_lt_471 : r₂ < 471 / 1000 := by linarith [hr2.2, show r2Hi < 471 / 1000 by norm_num [r2Hi]]
  have ht'eq : t' = tTot r₂ r₁' := by
    rw [tTot_eq hr2_0 h21'.le hr1'.2]
    exact (cutoffOf_eq_of_isCutoff validDensity_f0 hr2_0 h21'.le hr1'.2 hcut').symm
  rw [ht'eq]
  by_cases hshut : tTot r₂ r₁' = 1
  · rw [hshut, R₂Ord_cutoff_one h21']; norm_num [R1Lb]
  have hr1'_lt1 : r₁' < 1 := by
    by_contra hc; push Not at hc
    have heq1 : r₁' = 1 := le_antisymm hr1'.2 hc
    have hs := hcut'; unfold IsCutoff at hs; rw [ite_eq_right h21'.ne, ite_eq_left heq1] at hs
    exact hshut (ht'eq.symm.trans hs)
  -- Bound t(r₂, 471/1000) ∈ (97830/100000, 97832/100000)
  have ht471 : tTot r₂ (471 / 1000) ∈ Ioo (97830 / 100000) (97832 / 100000) := by
    rw [tTot_eq hr2_0 hr2_lt_471.le (by norm_num)]
    have hGr2 := G0_seg4 (x := r₂)
      (by linarith [hr2.1, show k₄ < r2Lo by norm_num [k₄, r2Lo]])
      (by linarith [hr2.2, show r2Hi ≤ k₅ by norm_num [r2Hi, k₅]])
    have hZr2 := Zf0_seg4 (x := r₂)
      (by linarith [hr2.1, show k₄ < r2Lo by norm_num [k₄, r2Lo]])
      (by linarith [hr2.2, show r2Hi ≤ k₅ by norm_num [r2Hi, k₅]])
    refine cutoff_mem_Ioo_of_indiff validDensity_f0 hr2_0 hr2_lt_471 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_ ?_
    · rw [indiff_f0 ⟨hr2_0, by linarith⟩ (by norm_num), hGr2, hZr2,
          G0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆]),
          Zf0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆])]
      have hM := M_pos; have h1 := hr2.1; have h2 := hr2.2
      have hmul : (((418500 / 10000000 + h₀ * (r₂ - k₄)) / M +
            (1 - (419076 / 10000000 + h₀ * (97830 / 100000 - k₅) + s₅ / 2 * (97830 / 100000 - k₅) ^ 2) / M) / 2) * r₂ +
          ((73406271 / 5000000000 + k₅ * h₀ * (97830 / 100000 - k₅) + (k₅ * s₅ + h₀) / 2 * (97830 / 100000 - k₅) ^ 2 + s₅ / 3 * (97830 / 100000 - k₅) ^ 3) -
            (73207551 / 5000000000 + k₄ * h₀ * (r₂ - k₄) + h₀ / 2 * (r₂ - k₄) ^ 2)) / M -
          (1 - (1 - (419076 / 10000000 + h₀ * (97830 / 100000 - k₅) + s₅ / 2 * (97830 / 100000 - k₅) ^ 2) / M) / 2) * (471 / 1000)) * M < 0 := by
        field_simp [hM.ne']; norm_num [r2Lo, r2Hi, k₄, k₅, k₆, h₀, h₂, s₅, M] at *; nlinarith [sq_nonneg (r₂ - 402 / 1000)]
      by_contra hc; push Not at hc; linarith [mul_nonneg hc hM.le]
    · rw [indiff_f0 ⟨hr2_0, by linarith⟩ (by norm_num), hGr2, hZr2,
          G0_seg5 (show k₅ < 97832 / 100000 by norm_num [k₅]) (show (97832 : ℝ) / 100000 ≤ k₆ by norm_num [k₆]),
          Zf0_seg5 (show k₅ < 97832 / 100000 by norm_num [k₅]) (show (97832 : ℝ) / 100000 ≤ k₆ by norm_num [k₆])]
      have hM := M_pos; have h1 := hr2.1; have h2 := hr2.2
      rw [← mul_pos_iff_of_pos_right hM]; field_simp [hM.ne']
      norm_num [r2Lo, r2Hi, k₄, k₅, k₆, h₀, h₂, s₅, M] at *; nlinarith [sq_nonneg (r₂ - 402 / 1000)]
  -- Show foc2Val f0 r₂ (97830/100000) < 0
  have hfoc2_neg : foc2Val f0 r₂ (97830 / 100000) < 0 := by
    unfold foc2Val
    rw [cdf_f0 (97830 / 100000) (by norm_num), cdf_f0 r₂ ⟨hr2_0, by linarith⟩,
        intZf_f0 ⟨hr2_0, by linarith⟩ (by norm_num),
        G0_seg4 (x := r₂)
          (by linarith [hr2.1, show k₄ < r2Lo by norm_num [k₄, r2Lo]])
          (by linarith [hr2.2, show r2Hi ≤ k₅ by norm_num [r2Hi, k₅]]),
        Zf0_seg4 (x := r₂)
          (by linarith [hr2.1, show k₄ < r2Lo by norm_num [k₄, r2Lo]])
          (by linarith [hr2.2, show r2Hi ≤ k₅ by norm_num [r2Hi, k₅]]),
        G0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆]),
        Zf0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆])]
    have hM := M_pos; have h1 := hr2.1; have h2 := hr2.2
    have hmul : ((1 - (419076 / 10000000 + h₀ * (97830 / 100000 - k₅) + s₅ / 2 * (97830 / 100000 - k₅) ^ 2) / M) / 2 * (97830 / 100000) -
        ((418500 / 10000000 + h₀ * (r₂ - k₄)) / M + (1 - (419076 / 10000000 + h₀ * (97830 / 100000 - k₅) + s₅ / 2 * (97830 / 100000 - k₅) ^ 2) / M)) * r₂ -
        ((73406271 / 5000000000 + k₅ * h₀ * (97830 / 100000 - k₅) + (k₅ * s₅ + h₀) / 2 * (97830 / 100000 - k₅) ^ 2 + s₅ / 3 * (97830 / 100000 - k₅) ^ 3) -
          (73207551 / 5000000000 + k₄ * h₀ * (r₂ - k₄) + h₀ / 2 * (r₂ - k₄) ^ 2)) / M) * M < 0 := by
      field_simp [hM.ne']; norm_num [r2Lo, r2Hi, k₄, k₅, k₆, h₀, h₂, s₅, M] at *; nlinarith [sq_nonneg (r₂ - 402 / 1000)]
    by_contra hc; push Not at hc; linarith [mul_nonneg hc hM.le]
  -- By R₂Ord_anti_of_foc2_nonpos + strictAntiOn_foc2_high, R₂Ord(r₂, r₁') ≤ R₂Ord(r₂, 471/1000)
  have hanti : R₂Ord f0 r₂ r₁' (tTot r₂ r₁') ≤ R₂Ord f0 r₂ (471 / 1000) (tTot r₂ (471 / 1000)) := by
    refine R₂Ord_anti_of_foc2_nonpos hr2_0 hr2_lt_471 hr1'.1 hr1'_lt1 (fun r hr => ?_) (fun r hr => ?_)
    · have hsp : IsCutoff f0 r₂ r (tTot r₂ r) := by
        rw [tTot_eq hr2_0 (by linarith [hr2_lt_471, hr.1]) (by linarith [hr.2, hr1'_lt1])]
        exact cutoffOf_spec validDensity_f0 hr2_0 (by linarith [hr2_lt_471, hr.1]) (by linarith [hr.2, hr1'_lt1])
      have hsp' : IsCutoff f0 r₂ r₁' (tTot r₂ r₁') := by rw [← ht'eq]; exact hcut'
      have hle_t : tTot r₂ r ≤ tTot r₂ r₁' := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact le_rfl
        · exact cutoff_mono_r2 validDensity_f0 hr2_0 (by linarith [hr2_lt_471, hr.1]) hlt hr1'_lt1.le hsp hsp'
      have hlt_1 : tTot r₂ r < 1 := lt_of_le_of_lt hle_t (lt_of_le_of_ne (by
        unfold IsCutoff at hsp'; rw [ite_eq_right h21'.ne, ite_eq_right hr1'_lt1.ne] at hsp'
        rcases hsp' with ⟨hm, _⟩ | ⟨he, _⟩
        · exact hm.2.le
        · rw [he]) hshut)
      have hgt_r : r < tTot r₂ r := by
        unfold IsCutoff at hsp; rw [ite_eq_right (by linarith [hr2_lt_471, hr.1] : r₂ ≠ r), ite_eq_right (by linarith [hr.2, hr1'_lt1] : r ≠ 1)] at hsp
        rcases hsp with ⟨hm, _⟩ | ⟨he, _⟩
        · exact hm.1
        · linarith
      exact ⟨hgt_r, hlt_1⟩
    · have hsp_471 : IsCutoff f0 r₂ (471 / 1000) (tTot r₂ (471 / 1000)) := by
        rw [tTot_eq hr2_0 hr2_lt_471.le (by norm_num)]
        exact cutoffOf_spec validDensity_f0 hr2_0 hr2_lt_471.le (by norm_num)
      have hsp_r : IsCutoff f0 r₂ r (tTot r₂ r) := by
        rw [tTot_eq hr2_0 (by linarith [hr2_lt_471, hr.1]) (by linarith [hr.2, hr1'_lt1])]
        exact cutoffOf_spec validDensity_f0 hr2_0 (by linarith [hr2_lt_471, hr.1]) (by linarith [hr.2, hr1'_lt1])
      have hge_t : 97830 / 100000 ≤ tTot r₂ r :=
        le_trans ht471.1.le (cutoff_mono_r2 validDensity_f0 hr2_0 hr2_lt_471 hr.1 (by linarith [hr.2, hr1'_lt1]) hsp_471 hsp_r)
      have hle_1 : tTot r₂ r ≤ 1 := by
        unfold IsCutoff at hsp_r; rw [ite_eq_right (by linarith [hr2_lt_471, hr.1] : r₂ ≠ r), ite_eq_right (by linarith [hr.2, hr1'_lt1] : r ≠ 1)] at hsp_r
        rcases hsp_r with ⟨hm, _⟩ | ⟨he, _⟩
        · exact hm.2.le
        · rw [he]
      have := (strictAntiOn_foc2_high hr2_half).antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hle_1⟩ hge_t
      linarith [hfoc2_neg]
  -- Bound R₂Ord(r₂, 471/1000) ≤ R1Lb
  have h471_ub : R₂Ord f0 r₂ (471 / 1000) (tTot r₂ (471 / 1000)) ≤ R1Lb := by
    have hIt_471 : intZ1mFf f0 (97830 / 100000) 1 = (Zf0 1 - Zf0 (97830 / 100000)) / M - (ZFf0 1 - ZFf0 (97830 / 100000)) / (M * M) :=
      intZ1mFf_f0 (by norm_num) (by norm_num)
    have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
    have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
    have hbase : (1 - G0 (97830 / 100000) / M) * (1 - (1 - G0 (97832 / 100000) / M) / 2) * (471 / 1000) +
        (1 / 2 : ℝ) * intZ1mFf f0 (97830 / 100000) 1 ≤ R1Lb := by
      rw [hIt_471, hZ1m, hZF1m,
          G0_seg5 (show k₅ < 97832 / 100000 by norm_num [k₅]) (show (97832 : ℝ) / 100000 ≤ k₆ by norm_num [k₆]),
          G0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆]),
          Zf0_seg5 (show k₅ < 97830 / 100000 by norm_num [k₅]) (show (97830 : ℝ) / 100000 ≤ k₆ by norm_num [k₆])]
      have hZF_t : ZFf0 (97830 / 100000) = zFfSeg (242274207869977 / 750000000000000000) k₅ (104769 / 2500000) h₀ s₅ (97830 / 100000) := by
        unfold ZFf0
        rw [ite_eq_right (by norm_num [k₁]), ite_eq_right (by norm_num [k₂]), ite_eq_right (by norm_num [k₃]),
            ite_eq_right (by norm_num [k₄]), ite_eq_right (by norm_num [k₅]), ite_eq_left (by norm_num [k₆])]
      rw [hZF_t]; norm_num [R1Lb, k₅, k₆, h₀, h₂, s₅, M, zFfSeg]
    exact R₂Ord_ub_of_t hr2_lt_471 (by norm_num) (by norm_num) ht471.1.le ht471.2.le (by norm_num) hbase
  exact le_trans hanti h471_ub

/-! ## 11. Generic exact-rational box helpers for global best responses -/

lemma G0_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ G0 x := by
  have hc := cdf_f0 x hx
  have hfn : 0 ≤ cdf f0 x := intervalIntegral.integral_nonneg hx.1 (fun w _ => (f0_pos w).le)
  have hmul := mul_nonneg hfn M_pos.le
  rwa [hc, div_mul_cancel₀ _ M_pos.ne'] at hmul

lemma G0_le_M {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : G0 x ≤ M := by
  have hG1 : G0 1 = M := by rw [G0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂, M]
  rw [← hG1]; exact G0_mono_on hx.1 hx.2 le_rfl

lemma Zf0_mono_on {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Zf0 a ≤ Zf0 b := by
  have h1 := integral_zg0_zero_to a ⟨ha, by linarith⟩
  have h2 := integral_zg0_zero_to b ⟨by linarith, hb⟩
  have hcont : Continuous fun z => z * g0 z := continuous_id.mul continuous_g0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) a)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hnn : 0 ≤ ∫ z in a..b, z * g0 z :=
    intervalIntegral.integral_nonneg hab (fun z hz => mul_nonneg (by linarith [ha, hz.1]) (g0_pos z).le)
  linarith

lemma ZFf0_mono_on {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : ZFf0 a ≤ ZFf0 b := by
  have h1 := integral_zGg0_zero_to a ⟨ha, by linarith⟩
  have h2 := integral_zGg0_zero_to b ⟨by linarith, hb⟩
  have hcont : Continuous fun z => z * G0 z * g0 z := (continuous_id.mul continuous_G0).mul continuous_g0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (0 : ℝ) a)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) a b)
  have hnn : 0 ≤ ∫ z in a..b, z * G0 z * g0 z :=
    intervalIntegral.integral_nonneg hab (fun z hz =>
      mul_nonneg (mul_nonneg (by linarith [ha, hz.1]) (G0_nonneg ⟨by linarith [ha, hz.1], by linarith [hz.2, hb]⟩)) (g0_pos z).le)
  linarith

/-- Generic monotone-corner upper bound for `R₁Ord f0 r₁ r₂ t` on `r₁ ∈ [a, b]`, `t ∈ [tl, th]`. -/
lemma R₁Ord_ub_of_box {r₁ r₂ t a b tl th bound : ℝ}
    (ha_0 : 0 ≤ a) (ha : a ≤ r₁) (hb : r₁ ≤ b) (h12 : r₁ < r₂) (hbtl : b ≤ tl)
    (htl : tl ≤ t) (hth : t ≤ th) (hth_1 : th ≤ 1)
    (hbase :
      let F_lo := G0 a / M; let F_hi := G0 b / M
      let p_lo := 1 - G0 th / M; let p_hi := 1 - G0 tl / M
      let q_lo := F_lo + p_lo / 2; let q_hi := F_hi + p_hi / 2
      2 * (1 - q_lo) * q_hi * b +
      2 * ((1 - p_lo / 2) * ((Zf0 th - Zf0 a) / M) - (ZFf0 tl - ZFf0 b) / (M * M)) +
      (1 / 2 : ℝ) * intZ1mFf f0 tl 1 ≤ bound) :
    R₁Ord f0 r₁ r₂ t ≤ bound := by
  have hb_1 : b ≤ 1 := by linarith
  have htl_0 : 0 ≤ tl := by linarith
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hF_lo : G0 a / M ≤ G0 r₁ / M := div_le_div_of_nonneg_right (G0_mono_on ha_0 ha (by linarith)) M_pos.le
  have hF_hi : G0 r₁ / M ≤ G0 b / M := div_le_div_of_nonneg_right (G0_mono_on hr1_Icc.1 hb hb_1) M_pos.le
  have hG_t_lo : G0 tl / M ≤ G0 t / M := div_le_div_of_nonneg_right (G0_mono_on htl_0 htl (by linarith)) M_pos.le
  have hG_t_hi : G0 t / M ≤ G0 th / M := div_le_div_of_nonneg_right (G0_mono_on ht_Icc.1 hth hth_1) M_pos.le
  have hp_lo : 1 - G0 th / M ≤ 1 - G0 t / M := by linarith
  have hp_hi : 1 - G0 t / M ≤ 1 - G0 tl / M := by linarith
  have hF_hi_le1 : G0 b / M ≤ 1 := (div_le_one M_pos).mpr (G0_le_M ⟨by linarith, hb_1⟩)
  have hF_lo_nn : 0 ≤ G0 a / M := div_nonneg (G0_nonneg ⟨ha_0, by linarith⟩) M_pos.le
  have hGt_hi_le1 : G0 th / M ≤ 1 := (div_le_one M_pos).mpr (G0_le_M ⟨by linarith, hth_1⟩)
  have hGt_lo_nn : 0 ≤ G0 tl / M := div_nonneg (G0_nonneg ⟨htl_0, by linarith⟩) M_pos.le
  have hq_nn : 0 ≤ G0 r₁ / M + (1 - G0 t / M) / 2 := by linarith
  have h1mq_nn : 0 ≤ 1 - (G0 r₁ / M + (1 - G0 t / M) / 2) := by
    have : G0 r₁ / M ≤ G0 t / M :=
      div_le_div_of_nonneg_right (G0_mono_on hr1_Icc.1 (by linarith) ht_Icc.2) M_pos.le
    linarith
  have h1mq_ub : 1 - (G0 r₁ / M + (1 - G0 t / M) / 2) ≤ 1 - (G0 a / M + (1 - G0 th / M) / 2) := by linarith
  have hq_ub : G0 r₁ / M + (1 - G0 t / M) / 2 ≤ G0 b / M + (1 - G0 tl / M) / 2 := by linarith
  have hterm1 : 2 * (1 - G0 r₁ / M - (1 - G0 t / M) / 2) * (G0 r₁ / M + (1 - G0 t / M) / 2) * r₁ ≤
      2 * (1 - (G0 a / M + (1 - G0 th / M) / 2)) * (G0 b / M + (1 - G0 tl / M) / 2) * b := by
    have hp1 : (1 - (G0 r₁ / M + (1 - G0 t / M) / 2)) * (G0 r₁ / M + (1 - G0 t / M) / 2) ≤
        (1 - (G0 a / M + (1 - G0 th / M) / 2)) * (G0 b / M + (1 - G0 tl / M) / 2) :=
      mul_le_mul h1mq_ub hq_ub hq_nn (le_trans h1mq_nn h1mq_ub)
    have hp2 := mul_le_mul hp1 hb hr1_Icc.1 (mul_nonneg (le_trans h1mq_nn h1mq_ub) (le_trans hq_nn hq_ub))
    linarith
  have hZ_ub : (Zf0 t - Zf0 r₁) / M ≤ (Zf0 th - Zf0 a) / M :=
    div_le_div_of_nonneg_right (by linarith [Zf0_mono_on ha_0 ha (by linarith), Zf0_mono_on ht_Icc.1 hth hth_1]) M_pos.le
  have hZF_lb : (ZFf0 tl - ZFf0 b) / (M * M) ≤ (ZFf0 t - ZFf0 r₁) / (M * M) :=
    div_le_div_of_nonneg_right (by linarith [ZFf0_mono_on htl_0 htl (by linarith), ZFf0_mono_on hr1_Icc.1 hb hb_1]) (mul_nonneg M_pos.le M_pos.le)
  have hZ_nn : 0 ≤ (Zf0 t - Zf0 r₁) / M :=
    div_nonneg (sub_nonneg.mpr (Zf0_mono_on hr1_Icc.1 (by linarith) ht_Icc.2)) M_pos.le
  have hterm2 : 2 * ((1 - (1 - G0 t / M) / 2) * ((Zf0 t - Zf0 r₁) / M) - (ZFf0 t - ZFf0 r₁) / (M * M)) ≤
      2 * ((1 - (1 - G0 th / M) / 2) * ((Zf0 th - Zf0 a) / M) - (ZFf0 tl - ZFf0 b) / (M * M)) := by
    have hmul := mul_le_mul (by linarith : 1 - (1 - G0 t / M) / 2 ≤ 1 - (1 - G0 th / M) / 2) hZ_ub hZ_nn (by linarith)
    linarith [hmul, hZF_lb]
  have hIt_ub := intZ1mFf_anti_left htl_0 htl (by linarith)
  rw [R₁Ord_f0_lt hr1_Icc h12 ht_Icc]
  dsimp only at hbase ⊢
  rw [intZ1mFf_f0 ht_Icc (by norm_num)] at hIt_ub
  linarith [hterm1, hterm2, hIt_ub, hbase]

/-- Generic monotone-corner lower bound for `foc1Val f0 r₁ r₂ t` on `r₁ ∈ [a, b]`, `r₂ ∈ [r2l, r2h]`, `t ∈ [tl, th]`. -/
lemma foc1_nonneg_of_box {r₁ r₂ t a b r2l r2h tl th fHi : ℝ}
    (ha_0 : 0 ≤ a) (ha : a ≤ r₁) (hb : r₁ ≤ b) (hb_1 : b ≤ 1)
    (hr2l : r2l ≤ r₂) (hr2h : r₂ ≤ r2h)
    (htl_0 : 0 ≤ tl) (htl : tl ≤ t) (hth : t ≤ th) (hth_1 : th ≤ 1)
    (hD_pos : 0 ≤ tl - (b + r2h) / 2)
    (hf_ub : f0 r₁ ≤ fHi) (hfHi_nn : 0 ≤ fHi)
    (hbase :
      let F_hi := G0 b / M
      let p_hi := 1 - G0 tl / M
      let q_hi := F_hi + p_hi / 2
      let D_lo := tl - (b + r2h) / 2; let D_hi := th - (a + r2l) / 2
      let I_hi := (Zf0 th - Zf0 a) / M
      0 ≤ 2 * min ((1 - q_hi) * D_lo) ((1 - q_hi) * D_hi) - 2 * b * fHi * D_hi +
          min ((1 - 2 * q_hi) * a) ((1 - 2 * q_hi) * b) - (1 / 2 : ℝ) * p_hi * th - I_hi) :
    0 ≤ foc1Val f0 r₁ r₂ t := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hF_hi : G0 r₁ / M ≤ G0 b / M := div_le_div_of_nonneg_right (G0_mono_on hr1_Icc.1 hb hb_1) M_pos.le
  have hG_t_lo : G0 tl / M ≤ G0 t / M := div_le_div_of_nonneg_right (G0_mono_on htl_0 htl (by linarith)) M_pos.le
  have hp_hi : 1 - G0 t / M ≤ 1 - G0 tl / M := by linarith
  have hp_nn : 0 ≤ 1 - G0 t / M := by
    rw [sub_nonneg, div_le_one M_pos]; exact G0_le_M ht_Icc
  have hq_ub : G0 r₁ / M + (1 - G0 t / M) / 2 ≤ G0 b / M + (1 - G0 tl / M) / 2 := by linarith
  have hD_lo : tl - (b + r2h) / 2 ≤ t - (r₁ + r₂) / 2 := by linarith
  have hD_hi : t - (r₁ + r₂) / 2 ≤ th - (a + r2l) / 2 := by linarith
  have hI_ub : (Zf0 t - Zf0 r₁) / M ≤ (Zf0 th - Zf0 a) / M :=
    div_le_div_of_nonneg_right (by linarith [Zf0_mono_on ha_0 ha (by linarith), Zf0_mono_on ht_Icc.1 hth hth_1]) M_pos.le
  have h1mq_ub : 1 - (G0 b / M + (1 - G0 tl / M) / 2) ≤ 1 - (G0 r₁ / M + (1 - G0 t / M) / 2) := by linarith
  have ht1 : 2 * min ((1 - (G0 b / M + (1 - G0 tl / M) / 2)) * (tl - (b + r2h) / 2))
      ((1 - (G0 b / M + (1 - G0 tl / M) / 2)) * (th - (a + r2l) / 2)) ≤
      2 * (1 - (G0 r₁ / M + (1 - G0 t / M) / 2)) * (t - (r₁ + r₂) / 2) := by
    have hmul : min ((1 - (G0 b / M + (1 - G0 tl / M) / 2)) * (tl - (b + r2h) / 2))
        ((1 - (G0 b / M + (1 - G0 tl / M) / 2)) * (th - (a + r2l) / 2)) ≤
        (1 - (G0 r₁ / M + (1 - G0 t / M) / 2)) * (t - (r₁ + r₂) / 2) := by
      have h2 := mul_le_mul_of_nonneg_right h1mq_ub (le_trans hD_pos hD_lo)
      by_cases hneg : 1 - (G0 b / M + (1 - G0 tl / M) / 2) ≤ 0
      · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_left hD_hi hneg) h2)
      · push Not at hneg
        exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_left hD_lo hneg.le) h2)
    linarith
  have ht2 : 2 * r₁ * f0 r₁ * (t - (r₁ + r₂) / 2) ≤ 2 * b * fHi * (th - (a + r2l) / 2) := by
    have hrf : r₁ * f0 r₁ ≤ b * fHi := mul_le_mul hb hf_ub (f0_pos r₁).le (by linarith)
    have hmul := mul_le_mul hrf hD_hi (le_trans hD_pos hD_lo) (mul_nonneg (by linarith) hfHi_nn)
    linarith
  have ht3 : min ((1 - 2 * (G0 b / M + (1 - G0 tl / M) / 2)) * a)
      ((1 - 2 * (G0 b / M + (1 - G0 tl / M) / 2)) * b) ≤
      (1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2)) * r₁ := by
    have hc : 1 - 2 * (G0 b / M + (1 - G0 tl / M) / 2) ≤ 1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2) := by linarith
    have hstep1 : (1 - 2 * (G0 b / M + (1 - G0 tl / M) / 2)) * r₁ ≤
        (1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2)) * r₁ := mul_le_mul_of_nonneg_right hc hr1_Icc.1
    by_cases hneg : 1 - 2 * (G0 b / M + (1 - G0 tl / M) / 2) ≤ 0
    · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_left hb hneg) hstep1)
    · push Not at hneg
      exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_left ha hneg.le) hstep1)
  have ht4 : (1 / 2 : ℝ) * (1 - G0 t / M) * t ≤ (1 / 2 : ℝ) * (1 - G0 tl / M) * th := by
    have hmul := mul_le_mul hp_hi hth ht_Icc.1 (le_trans hp_nn hp_hi)
    linarith
  unfold foc1Val
  rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc, intZf_f0 hr1_Icc ht_Icc]
  dsimp only at hbase ⊢
  linarith [ht1, ht2, ht3, ht4, hI_ub, hbase]

/-- Generic monotone-corner upper bound for `foc1Val f0 r₁ r₂ t` on `r₁ ∈ [a, b]`, `r₂ ∈ [r2l, r2h]`, `t ∈ [tl, th]`. -/
lemma foc1_nonpos_of_box {r₁ r₂ t a b r2l r2h tl th fLo : ℝ}
    (ha_0 : 0 ≤ a) (ha : a ≤ r₁) (hb : r₁ ≤ b) (hb_1 : b ≤ 1)
    (hr2l : r2l ≤ r₂) (hr2h : r₂ ≤ r2h)
    (htl_0 : 0 ≤ tl) (htl : tl ≤ t) (hth : t ≤ th) (hth_1 : th ≤ 1)
    (hD_pos : 0 ≤ tl - (b + r2h) / 2)
    (hf_lb : fLo ≤ f0 r₁) (hfLo_nn : 0 ≤ fLo)
    (hbase :
      let F_lo := G0 a / M; let p_lo := 1 - G0 th / M
      let q_lo := F_lo + p_lo / 2
      let D_lo := tl - (b + r2h) / 2; let D_hi := th - (a + r2l) / 2
      let I_lo := (Zf0 tl - Zf0 b) / M
      2 * max ((1 - q_lo) * D_lo) ((1 - q_lo) * D_hi) - 2 * a * fLo * D_lo +
          max ((1 - 2 * q_lo) * a) ((1 - 2 * q_lo) * b) - (1 / 2 : ℝ) * p_lo * tl - I_lo ≤ 0) :
    foc1Val f0 r₁ r₂ t ≤ 0 := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hF_lo : G0 a / M ≤ G0 r₁ / M := div_le_div_of_nonneg_right (G0_mono_on ha_0 ha (by linarith)) M_pos.le
  have hG_t_hi : G0 t / M ≤ G0 th / M := div_le_div_of_nonneg_right (G0_mono_on ht_Icc.1 hth hth_1) M_pos.le
  have hp_lo : 1 - G0 th / M ≤ 1 - G0 t / M := by linarith
  have hp_lo_nn : 0 ≤ 1 - G0 th / M := by
    rw [sub_nonneg, div_le_one M_pos]; exact G0_le_M ⟨by linarith, hth_1⟩
  have hq_lb : G0 a / M + (1 - G0 th / M) / 2 ≤ G0 r₁ / M + (1 - G0 t / M) / 2 := by linarith
  have hD_lo : tl - (b + r2h) / 2 ≤ t - (r₁ + r₂) / 2 := by linarith
  have hD_hi : t - (r₁ + r₂) / 2 ≤ th - (a + r2l) / 2 := by linarith
  have hI_lb : (Zf0 tl - Zf0 b) / M ≤ (Zf0 t - Zf0 r₁) / M :=
    div_le_div_of_nonneg_right (by linarith [Zf0_mono_on htl_0 htl (by linarith), Zf0_mono_on hr1_Icc.1 hb hb_1]) M_pos.le
  have h1mq_lb : 1 - (G0 r₁ / M + (1 - G0 t / M) / 2) ≤ 1 - (G0 a / M + (1 - G0 th / M) / 2) := by linarith
  have ht1 : 2 * (1 - (G0 r₁ / M + (1 - G0 t / M) / 2)) * (t - (r₁ + r₂) / 2) ≤
      2 * max ((1 - (G0 a / M + (1 - G0 th / M) / 2)) * (tl - (b + r2h) / 2))
        ((1 - (G0 a / M + (1 - G0 th / M) / 2)) * (th - (a + r2l) / 2)) := by
    have hmul : (1 - (G0 r₁ / M + (1 - G0 t / M) / 2)) * (t - (r₁ + r₂) / 2) ≤
        max ((1 - (G0 a / M + (1 - G0 th / M) / 2)) * (tl - (b + r2h) / 2))
          ((1 - (G0 a / M + (1 - G0 th / M) / 2)) * (th - (a + r2l) / 2)) := by
      have h2 := mul_le_mul_of_nonneg_right h1mq_lb (le_trans hD_pos hD_lo)
      by_cases hneg : 1 - (G0 a / M + (1 - G0 th / M) / 2) ≤ 0
      · exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_left hD_lo hneg) (le_max_left _ _))
      · push Not at hneg
        exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hD_hi hneg.le) (le_max_right _ _))
    linarith
  have ht2 : 2 * a * fLo * (tl - (b + r2h) / 2) ≤ 2 * r₁ * f0 r₁ * (t - (r₁ + r₂) / 2) := by
    have hrf : a * fLo ≤ r₁ * f0 r₁ := mul_le_mul ha hf_lb hfLo_nn hr1_Icc.1
    have hmul := mul_le_mul hrf hD_lo hD_pos (mul_nonneg hr1_Icc.1 (f0_pos r₁).le)
    linarith
  have ht3 : (1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2)) * r₁ ≤
      max ((1 - 2 * (G0 a / M + (1 - G0 th / M) / 2)) * a)
          ((1 - 2 * (G0 a / M + (1 - G0 th / M) / 2)) * b) := by
    have hc : 1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2) ≤ 1 - 2 * (G0 a / M + (1 - G0 th / M) / 2) := by linarith
    have hstep1 : (1 - 2 * (G0 r₁ / M + (1 - G0 t / M) / 2)) * r₁ ≤
        (1 - 2 * (G0 a / M + (1 - G0 th / M) / 2)) * r₁ := mul_le_mul_of_nonneg_right hc hr1_Icc.1
    by_cases hneg : 1 - 2 * (G0 a / M + (1 - G0 th / M) / 2) ≤ 0
    · exact le_trans hstep1 (le_trans (mul_le_mul_of_nonpos_left ha hneg) (le_max_left _ _))
    · push Not at hneg
      exact le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_left hb hneg.le) (le_max_right _ _))
  have ht4 : (1 / 2 : ℝ) * (1 - G0 th / M) * tl ≤ (1 / 2 : ℝ) * (1 - G0 t / M) * t := by
    have hmul := mul_le_mul hp_lo htl htl_0 (le_trans hp_lo_nn hp_lo)
    linarith
  unfold foc1Val
  rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc, intZf_f0 hr1_Icc ht_Icc]
  dsimp only at hbase ⊢
  linarith [ht1, ht2, ht3, ht4, hI_lb, hbase]

set_option maxHeartbeats 800000 in
/-- Strict local concavity of `foc1Val f0 r₁ r₂ (tTot r₁ r₂)` on `[3422/10000, 3443/10000]`
for any `r₂ ∈ (r2Lo, r2Hi)`: `r₁ ↦ foc1Val f0 r₁ r₂ (tTot r₁ r₂)` is strictly decreasing. -/
lemma strictAntiOn_foc1_local {r₂ : ℝ} (hr2 : r₂ ∈ Ioo r2Lo r2Hi) :
    StrictAntiOn (fun r₁ => foc1Val f0 r₁ r₂ (tTot r₁ r₂)) (Icc (3422 / 10000) (3443 / 10000)) := by
  have hr2_lt1 : r₂ < 1 := by linarith [hr2.2, show r2Hi < 1 by norm_num [r2Hi]]
  have hr2_gt_hi : 3443 / 10000 < r₂ := by linarith [hr2.1, show (3443 : ℝ) / 10000 < r2Lo by norm_num [r2Lo]]
  have ht_in : ∀ r₁ ∈ Icc (3422 / 10000) (3443 / 10000),
      tTot r₁ r₂ ∈ Ioo (98144 / 100000) (98151 / 100000) := by
    intro r₁ hr1
    have h0 : 0 ≤ r₁ := by linarith [hr1.1]
    have h12 : r₁ < r₂ := by linarith [hr1.2, hr2_gt_hi]
    rw [tTot_eq h0 h12.le hr2_lt1.le]
    have hk2_r : k₂ < r₁ := by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]]
    have hr_k3 : r₁ ≤ k₃ := by linarith [hr1.2, show (3443 : ℝ) / 10000 ≤ k₃ by norm_num [k₃]]
    refine cutoff_mem_Ioo_of_indiff validDensity_f0 h0 h12 hr2_lt1
      ⟨by linarith [hr2.2, show r2Hi < 98144 / 100000 by norm_num [r2Hi]], by norm_num⟩
      ⟨by linarith [hr2.2, show r2Hi < 98151 / 100000 by norm_num [r2Hi]], by norm_num⟩ ?_ ?_
    · rw [indiff_f0 ⟨h0, by linarith⟩ (by norm_num), G0_seg2 hk2_r hr_k3, Zf0_seg2 hk2_r hr_k3,
          G0_seg6 (show k₆ < 98144 / 100000 by norm_num [k₆]),
          Zf0_seg6 (show k₆ < 98144 / 100000 by norm_num [k₆])]
      have hM := M_pos; have h1 := hr1.1; have h2 := hr1.2; have h3 := hr2.1; have h4 := hr2.2
      have hmul : (((4399 / 10000000 + h₁ * (r₁ - k₂)) / M +
            (1 - (919077 / 10000000 + h₂ * (98144 / 100000 - k₆)) / M) / 2) * r₁ +
          ((954720281 / 15000000000 + k₆ * h₂ * (98144 / 100000 - k₆) + h₂ / 2 * (98144 / 100000 - k₆) ^ 2) -
            (1907951 / 15000000000 + k₂ * h₁ * (r₁ - k₂) + h₁ / 2 * (r₁ - k₂) ^ 2)) / M -
          (1 - (1 - (919077 / 10000000 + h₂ * (98144 / 100000 - k₆)) / M) / 2) * r₂) * M < 0 := by
        field_simp [hM.ne']; norm_num [r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *; nlinarith [sq_nonneg (r₁ - 3 / 10)]
      by_contra hc; push Not at hc; linarith [mul_nonneg hc hM.le]
    · rw [indiff_f0 ⟨h0, by linarith⟩ (by norm_num), G0_seg2 hk2_r hr_k3, Zf0_seg2 hk2_r hr_k3,
          G0_seg6 (show k₆ < 98151 / 100000 by norm_num [k₆]),
          Zf0_seg6 (show k₆ < 98151 / 100000 by norm_num [k₆])]
      have hM := M_pos; have h1 := hr1.1; have h2 := hr1.2; have h3 := hr2.1; have h4 := hr2.2
      rw [← mul_pos_iff_of_pos_right hM]; field_simp [hM.ne']
      norm_num [r2Lo, r2Hi, k₂, k₆, h₁, h₂, M] at *; nlinarith [sq_nonneg (r₁ - 3 / 10)]
  have hderiv_neg : ∀ r₁ ∈ Icc (3422 / 10000) (3443 / 10000),
      ∃ d < 0, HasDerivAt (fun r => foc1Val f0 r r₂ (tTot r r₂)) d r₁ := by
    intro r₁ hr1
    have h0 : 0 < r₁ := by linarith [hr1.1]
    have h12 : r₁ < r₂ := by linarith [hr1.2, hr2_gt_hi]
    have htm := ht_in r₁ hr1
    have hsp : ∀ᶠ r in nhds r₁, IsCutoff f0 r r₂ (tTot r r₂) := by
      filter_upwards [Ioo_mem_nhds h0 h12] with r hr
      rw [tTot_eq hr.1.le hr.2.le hr2_lt1.le]; exact cutoffOf_spec validDensity_f0 hr.1.le hr.2.le hr2_lt1.le
    have htm_r2 : tTot r₁ r₂ ∈ Ioo r₂ 1 :=
      ⟨by linarith [htm.1, hr2.2, show r2Hi < 98144 / 100000 by norm_num [r2Hi]], by linarith [htm.2]⟩
    have hdt := hasDerivAt_cutoff_r1 validDensity_f0 h0 h12 hr2_lt1 hsp htm_r2
    have hct := continuousAt_cutoff_r1 validDensity_f0 h0 h12 hr2_lt1 hsp htm_r2
    set t := tTot r₁ r₂
    set p := 1 - cdf f0 t
    set F1 := cdf f0 r₁
    set q1 := F1 + p / 2
    set D := t - (r₁ + r₂) / 2
    set ft := f0 t
    set f1 := f0 r₁
    set t' := -q1 / (ft * D)
    set dp := -ft * t'
    set dq1 := f1 + dp / 2
    set dD := t' - 1 / 2
    set dI := t * ft * t' - r₁ * f1
    have hF1_d : HasDerivAt (cdf f0) f1 r₁ :=
      hasDerivAt_integral_Ioo validDensity_f0.1 ⟨le_rfl, by norm_num⟩ ⟨h0, by linarith⟩
    have hFt_d : HasDerivAt (fun r => cdf f0 (tTot r r₂)) (ft * t') r₁ :=
      (hasDerivAt_integral_Ioo validDensity_f0.1 ⟨le_rfl, by norm_num⟩ ⟨by linarith [htm.1], by linarith [htm.2]⟩).comp r₁ hdt
    have hp_d : HasDerivAt (fun r => 1 - cdf f0 (tTot r r₂)) dp r₁ :=
      ((hasDerivAt_const r₁ (1 : ℝ)).sub hFt_d).congr_deriv (by dsimp only [dp]; ring)
    have hq1_d : HasDerivAt (fun r => cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2) dq1 r₁ :=
      (hF1_d.add (hp_d.div_const 2)).congr_deriv (by dsimp only [dq1])
    have hD_d : HasDerivAt (fun r => tTot r r₂ - (r + r₂) / 2) dD r₁ :=
      (hdt.sub (((hasDerivAt_id r₁).add_const r₂).div_const 2)).congr_deriv (by dsimp only [dD])
    have hI_d : HasDerivAt (fun r => intZf f0 r (tTot r r₂)) dI r₁ := by
      have hZ0_t : HasDerivAt (fun r => intZf f0 0 (tTot r r₂)) (t * ft * t') r₁ :=
        (hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul validDensity_f0.1) ⟨le_rfl, by norm_num⟩ ⟨by linarith [htm.1], by linarith [htm.2]⟩).comp r₁ hdt
      have hZ0_r : HasDerivAt (intZf f0 0) (r₁ * f1) r₁ :=
        hasDerivAt_integral_Ioo (continuous_id.continuousOn.mul validDensity_f0.1) ⟨le_rfl, by norm_num⟩ ⟨h0, by linarith⟩
      have heq : ∀ᶠ r in nhds r₁, intZf f0 r (tTot r r₂) = intZf f0 0 (tTot r r₂) - intZf f0 0 r := by
        filter_upwards [Ioo_mem_nhds h0 h12, hct.eventually (isOpen_Ioo.mem_nhds htm_r2)] with r hr htr
        unfold intZf
        have hi1 : IntervalIntegrable (fun u => u * f0 u) MeasureTheory.volume 0 r :=
          ((continuous_id.continuousOn.mul validDensity_f0.1).mono (uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ ⟨hr.1.le, by linarith [hr.2, hr2_lt1]⟩)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun u => u * f0 u) MeasureTheory.volume r (tTot r r₂) :=
          ((continuous_id.continuousOn.mul validDensity_f0.1).mono (uIcc_subset_Icc ⟨hr.1.le, by linarith [hr.2, hr2_lt1]⟩ ⟨by linarith [hr.1, htr.1], htr.2.le⟩)).intervalIntegrable
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      exact (hZ0_t.sub hZ0_r).congr_of_eventuallyEq heq |>.congr_deriv (by dsimp only [dI])
    have hf1_eq_ev : ∀ᶠ r in nhds r₁, f0 r = f1 := by
      filter_upwards [Ioo_mem_nhds (by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]] : k₂ < r₁)
        (by linarith [hr1.2, show (3443 : ℝ) / 10000 < k₃ by norm_num [k₃]] : r₁ < k₃)] with r hr
      dsimp only [f1]
      rw [f0_eq_seg2 hr.1.le hr.2.le, f0_eq_seg2 (by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]])
        (by linarith [hr1.2, show (3443 : ℝ) / 10000 ≤ k₃ by norm_num [k₃]])]
    have hfeq_ev : ∀ᶠ r in nhds r₁, foc1Val f0 r r₂ (tTot r r₂) =
        2 * (1 - (cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2)) * (tTot r r₂ - (r + r₂) / 2) -
        2 * r * f1 * (tTot r r₂ - (r + r₂) / 2) +
        (1 - 2 * (cdf f0 r + (1 - cdf f0 (tTot r r₂)) / 2)) * r -
        (1 / 2 : ℝ) * (1 - cdf f0 (tTot r r₂)) * tTot r r₂ -
        intZf f0 r (tTot r r₂) := by
      filter_upwards [hf1_eq_ev] with r hr; unfold foc1Val; dsimp only; rw [hr]
    set d := 2 * (-dq1) * D + 2 * (1 - q1) * dD - 2 * f1 * D - 2 * r₁ * f1 * dD -
        2 * dq1 * r₁ + (1 - 2 * q1) - (1 / 2 : ℝ) * dp * t - (1 / 2 : ℝ) * p * t' - dI
    have hd_at : HasDerivAt (fun r => foc1Val f0 r r₂ (tTot r r₂)) d r₁ := by
      have h1 := (((hasDerivAt_const r₁ (1 : ℝ)).sub hq1_d).const_mul 2).mul hD_d
      have h2 := (((hasDerivAt_id r₁).const_mul 2).mul_const f1).mul hD_d
      have h3 := ((hasDerivAt_const r₁ (1 : ℝ)).sub (hq1_d.const_mul 2)).mul (hasDerivAt_id r₁)
      have h4 := (hp_d.const_mul (1 / 2 : ℝ)).mul hdt
      exact ((((h1.sub h2).add h3).sub h4).sub hI_d).congr_of_eventuallyEq hfeq_ev |>.congr_deriv (by
        simp only [Pi.sub_apply, id_eq]
        dsimp only [d, q1, p, F1, D, t, t']; ring)
    have hd_neg : d < 0 := by
      have hft_val : ft = h₂ / M := f0_eq_seg6 (by linarith [htm.1, show k₆ < 98144 / 100000 by norm_num [k₆]])
      have hf1_val : f1 = h₁ / M := f0_eq_seg2 (by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]])
        (by linarith [hr1.2, show (3443 : ℝ) / 10000 ≤ k₃ by norm_num [k₃]])
      have hF1_eq : F1 = G0 r₁ / M := cdf_f0 r₁ ⟨h0.le, by linarith⟩
      have hFt_eq : cdf f0 t = G0 t / M := cdf_f0 t ⟨by linarith [htm.1], by linarith [htm.2]⟩
      have hF1_lo : 4399 / 10000000 + h₁ * (3422 / 10000 - k₂) ≤ G0 r₁ := by
        rw [G0_seg2 (by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]])
          (by linarith [hr1.2, show (3443 : ℝ) / 10000 ≤ k₃ by norm_num [k₃]])]
        norm_num [h₁]; linarith [hr1.1]
      have hF1_hi : G0 r₁ ≤ 4399 / 10000000 + h₁ * (3443 / 10000 - k₂) := by
        rw [G0_seg2 (by linarith [hr1.1, show k₂ < 3422 / 10000 by norm_num [k₂]])
          (by linarith [hr1.2, show (3443 : ℝ) / 10000 ≤ k₃ by norm_num [k₃]])]
        norm_num [h₁]; linarith [hr1.2]
      have hGt_lo : 919077 / 10000000 + h₂ * (98144 / 100000 - k₆) ≤ G0 t := by
        rw [G0_seg6 (by linarith [htm.1, show k₆ < 98144 / 100000 by norm_num [k₆]])]
        norm_num [h₂]; linarith [htm.1]
      have hGt_hi : G0 t ≤ 919077 / 10000000 + h₂ * (98151 / 100000 - k₆) := by
        rw [G0_seg6 (by linarith [htm.1, show k₆ < 98144 / 100000 by norm_num [k₆]])]
        norm_num [h₂]; linarith [htm.2]
      have hD_lo : (574 : ℝ) / 1000 ≤ D := by dsimp only [D]; linarith [htm.1, hr1.2, hr2.2, show r2Hi ≤ 46991 / 100000 by norm_num [r2Hi]]
      have hD_hi : D ≤ (576 : ℝ) / 1000 := by dsimp only [D]; linarith [htm.2, hr1.1, hr2.1, show (46990 : ℝ) / 100000 ≤ r2Lo by norm_num [r2Lo]]
      have hq1_lo : (43 : ℝ) / 100 ≤ q1 := by
        dsimp only [q1, p]; rw [hF1_eq, hFt_eq]; norm_num [k₂, k₆, h₁, h₂, M] at *; nlinarith [M_pos]
      have hq1_hi : q1 ≤ (45 : ℝ) / 100 := by
        dsimp only [q1, p]; rw [hF1_eq, hFt_eq]; norm_num [k₂, k₆, h₁, h₂, M] at *; nlinarith [M_pos]
      have hp_lo : (84 : ℝ) / 100 ≤ p := by
        dsimp only [p]; rw [hFt_eq]; norm_num [k₆, h₂, M] at *; nlinarith [M_pos]
      have hp_hi : p ≤ (86 : ℝ) / 100 := by
        dsimp only [p]; rw [hFt_eq]; norm_num [k₆, h₂, M] at *; nlinarith [M_pos]
      have hf1_lo : (37 : ℝ) / 100 ≤ f1 := by rw [hf1_val]; norm_num [h₁, M]
      have hf1_hi : f1 ≤ (38 : ℝ) / 100 := by rw [hf1_val]; norm_num [h₁, M]
      have hft_lo : (45 : ℝ) ≤ ft := by rw [hft_val]; norm_num [h₂, M]
      have hft_hi : ft ≤ (46 : ℝ) := by rw [hft_val]; norm_num [h₂, M]
      have hdp_eq : dp = q1 / D := by
        dsimp only [dp, t']
        have hft_ne : ft ≠ 0 := by linarith
        have hD_ne : D ≠ 0 := by linarith
        field_simp [hft_ne, hD_ne]
      have h_t_ft_tp : t * ft * t' = -t * (q1 / D) := by
        dsimp only [t']
        have hft_ne : ft ≠ 0 := by linarith
        have hD_ne : D ≠ 0 := by linarith
        field_simp [hft_ne, hD_ne]
      have htp_lo : -(18 : ℝ) / 1000 ≤ t' := by
        dsimp only [t']; rw [le_div_iff₀ (by nlinarith : 0 < ft * D)]; nlinarith
      have htp_hi : t' ≤ -(16 : ℝ) / 1000 := by
        dsimp only [t']; rw [div_le_iff₀ (by nlinarith : 0 < ft * D)]; nlinarith
      have hdp_lo : (74 : ℝ) / 100 ≤ dp := by rw [hdp_eq, le_div_iff₀ (by linarith)]; nlinarith
      have hdp_hi : dp ≤ (79 : ℝ) / 100 := by rw [hdp_eq, div_le_iff₀ (by linarith)]; nlinarith
      have hdq_lo : (74 : ℝ) / 100 ≤ dq1 := by dsimp only [dq1]; linarith
      have hdq_hi : dq1 ≤ (78 : ℝ) / 100 := by dsimp only [dq1]; linarith
      have hdD_lo : -(52 : ℝ) / 100 ≤ dD := by dsimp only [dD]; linarith
      have hdD_hi : dD ≤ -(51 : ℝ) / 100 := by dsimp only [dD]; linarith
      dsimp only [d, dI]
      rw [h_t_ft_tp, ← hdp_eq]
      have ht_lo := htm.1.le; have ht_hi := htm.2.le
      have hr1_lo := hr1.1; have hr1_hi := hr1.2
      have hb1 : -dq1 * D ≤ -(74 / 100) * (574 / 1000) := by nlinarith
      have hb2 : (1 - q1) * dD ≤ (1 - 45 / 100) * (-(51 / 100)) := by nlinarith
      have hb3 : -f1 * D ≤ -(37 / 100) * (574 / 1000) := by nlinarith
      have hb4_1 : r₁ * f1 ≤ (3443 / 10000) * (38 / 100) := by nlinarith
      have hb4_nn : 0 ≤ r₁ * f1 := by nlinarith
      have hb4 : -r₁ * f1 * dD ≤ (3443 / 10000) * (38 / 100) * (52 / 100) := by nlinarith
      have hb5 : -dq1 * r₁ ≤ -(74 / 100) * (3422 / 10000) := by
        have := mul_le_mul hdq_lo hr1_lo (by norm_num : (0 : ℝ) ≤ 3422 / 10000) (by linarith)
        linarith
      have hb6 : (1 / 2 : ℝ) * dp * t ≤ (1 / 2) * (79 / 100) * (98151 / 100000) := by
        have := mul_le_mul hdp_hi ht_hi (by linarith : 0 ≤ t) (by norm_num : (0 : ℝ) ≤ 79 / 100)
        linarith
      have hb7 : -(1 / 2 : ℝ) * p * t' ≤ (1 / 2) * (86 / 100) * (18 / 1000) := by
        have := mul_le_mul hp_hi (by linarith : -t' ≤ 18 / 1000) (by linarith : 0 ≤ -t') (by norm_num : (0 : ℝ) ≤ 86 / 100)
        linarith
      have hb8 : r₁ * f1 ≤ (3443 / 10000) * (38 / 100) := hb4_1
      linarith [hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hq1_lo]
    exact ⟨d, hd_neg, hd_at⟩
  exact strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r₁ hr1 => (hderiv_neg r₁ hr1).choose_spec.2.continuousAt.continuousWithinAt)
    (fun r₁ hr1 => by
      rw [interior_Icc] at hr1
      obtain ⟨d, hd_neg, hd_at⟩ := hderiv_neg r₁ ⟨hr1.1.le, hr1.2.le⟩
      rw [hd_at.deriv]; exact hd_neg)





/-! ## 12. Complete global certificate and `asym_psne_exists` -/

/-! ## 12. Complete global certificate and `asym_psne_exists` -/

lemma G0_seg0 {x : ℝ} (hhi : x ≤ k₁) : G0 x = h₀ * x := by
  unfold G0; rw [ite_eq_left hhi]

lemma G0_seg1 {x : ℝ} (hlo : k₁ < x) (hhi : x ≤ k₂) :
    G0 x = 298 / 10000000 + h₀ * (x - k₁) + (s₁ / 2) * (x - k₁) ^ 2 := by
  unfold G0; rw [ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma G0_seg3 {x : ℝ} (hlo : k₃ < x) (hhi : x ≤ k₄) :
    G0 x = 414399 / 10000000 + h₁ * (x - k₃) + (s₃ / 2) * (x - k₃) ^ 2 := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₃ by norm_num [k₁, k₃]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₃ by norm_num [k₂, k₃]]
  unfold G0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma Zf0_seg0 {x : ℝ} (hhi : x ≤ k₁) : Zf0 x = (h₀ / 2) * x ^ 2 := by
  unfold Zf0; rw [ite_eq_left hhi]

lemma Zf0_seg1 {x : ℝ} (hlo : k₁ < x) (hhi : x ≤ k₂) :
    Zf0 x = 22201 / 5000000000 + k₁ * h₀ * (x - k₁) + (k₁ * s₁ + h₀) / 2 * (x - k₁) ^ 2 + (s₁ / 3) * (x - k₁) ^ 3 := by
  unfold Zf0; rw [ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma Zf0_seg3 {x : ℝ} (hlo : k₃ < x) (hhi : x ≤ k₄) :
    Zf0 x = 217157951 / 15000000000 + k₃ * h₁ * (x - k₃) + (k₃ * s₃ + h₁) / 2 * (x - k₃) ^ 2 + (s₃ / 3) * (x - k₃) ^ 3 := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₃ by norm_num [k₁, k₃]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₃ by norm_num [k₂, k₃]]
  unfold Zf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma ZFf0_seg0 {x : ℝ} (hhi : x ≤ k₁) : ZFf0 x = zFfSeg 0 0 0 h₀ 0 x := by
  unfold ZFf0; rw [ite_eq_left hhi]

lemma ZFf0_seg1 {x : ℝ} (hlo : k₁ < x) (hhi : x ≤ k₂) :
    ZFf0 x = zFfSeg (3307949 / 37500000000000000) k₁ (149 / 5000000) h₀ s₁ x := by
  unfold ZFf0; rw [ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma ZFf0_seg3 {x : ℝ} (hlo : k₃ < x) (hhi : x ≤ k₄) :
    ZFf0 x = zFfSeg (235893628760171 / 750000000000000000) k₃ (414399 / 10000000) h₁ s₃ x := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₃ by norm_num [k₁, k₃]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₃ by norm_num [k₂, k₃]]
  unfold ZFf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma ZFf0_seg5 {x : ℝ} (hlo : k₅ < x) (hhi : x ≤ k₆) :
    ZFf0 x = zFfSeg (242274207869977 / 750000000000000000) k₅ (104769 / 2500000) h₀ s₅ x := by
  have h1 : ¬ x ≤ k₁ := by linarith [hlo, show k₁ < k₅ by norm_num [k₁, k₅]]
  have h2 : ¬ x ≤ k₂ := by linarith [hlo, show k₂ < k₅ by norm_num [k₂, k₅]]
  have h3 : ¬ x ≤ k₃ := by linarith [hlo, show k₃ < k₅ by norm_num [k₃, k₅]]
  have h4 : ¬ x ≤ k₄ := by linarith [hlo, show k₄ < k₅ by norm_num [k₄, k₅]]
  unfold ZFf0; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right (not_le.mpr hlo), ite_eq_left hhi]

lemma f0_eq_seg0 {x : ℝ} (hhi : x ≤ k₁) : f0 x = h₀ / M := by
  unfold f0; rw [g0_eq_seg0 hhi]

lemma f0_eq_seg1 {x : ℝ} (hlo : k₁ ≤ x) (hhi : x ≤ k₂) : f0 x = (h₀ + s₁ * (x - k₁)) / M := by
  unfold f0; rw [g0_eq_seg1 hlo hhi]

/-- Endpoint monotonicity of `indiff f0`: increasing in `r₁`, decreasing in `r₂`. -/
lemma indiff_mono_r1 {r₁ r₁' r₂ t : ℝ} (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₁') (h1 : r₁' ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    indiff f0 r₁ r₂ t ≤ indiff f0 r₁' r₂ t := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hcont : ContinuousOn (fun v => indiff f0 v r₂ t) (Icc r₁ r₁') := by
    intro v hv
    have hv_Icc : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h0, hv.1], by linarith [hv.2, h1]⟩
    have hZ : ContinuousAt (fun x => intZf f0 0 x) v := by
      have hc : Continuous fun u => u * f0 u := continuous_id.mul continuous_f0
      exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).continuousAt
    have hF : ContinuousAt (cdf f0) v := by
      exact (intervalIntegral.continuous_primitive (fun a b => continuous_f0.intervalIntegrable a b) 0).continuousAt
    have heq : (fun x => indiff f0 x r₂ t) = (fun x =>
        (cdf f0 x + (1 - cdf f0 t) / 2) * x + (intZf f0 0 t - intZf f0 0 x) - (1 - (1 - cdf f0 t) / 2) * r₂) := by
      ext x; unfold indiff intZf
      have hc : Continuous fun u => u * f0 u := continuous_id.mul continuous_f0
      linarith [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (hc.intervalIntegrable (μ := MeasureTheory.volume) x t)]
    rw [heq]
    exact ((((hF.add continuousAt_const).mul continuousAt_id).add (continuousAt_const.sub hZ)).sub continuousAt_const).continuousWithinAt
  have hdiff : ∀ v ∈ Ioo r₁ r₁', HasDerivAt (fun x => indiff f0 x r₂ t) (cdf f0 v + (1 - cdf f0 t) / 2) v :=
    fun v hv => hasDerivAt_indiff_r1 validDensity_f0 ⟨by linarith [h0, hv.1], by linarith [hv.2, h1]⟩ ht
  obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun v => indiff f0 v r₂ t) (fun v => cdf f0 v + (1 - cdf f0 t) / 2) hlt hcont hdiff
  have hnn : 0 ≤ cdf f0 ξ + (1 - cdf f0 t) / 2 := by
    have hFξ : 0 ≤ cdf f0 ξ := intervalIntegral.integral_nonneg (by linarith [h0, hξm.1]) (fun z _ => (f0_pos z).le)
    have hFt : cdf f0 t ≤ 1 := by
      rw [cdf_f0 t ht, div_le_one M_pos]; exact G0_le_M ht
    linarith
  have := congrArg (· * (r₁' - r₁)) hξe
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at this
  nlinarith

lemma indiff_anti_r2 {r₁ r₂ r₂' t : ℝ} (hle : r₂ ≤ r₂') (ht : t ∈ Icc (0 : ℝ) 1) :
    indiff f0 r₁ r₂' t ≤ indiff f0 r₁ r₂ t := by
  have hdiff : indiff f0 r₁ r₂' t - indiff f0 r₁ r₂ t = -(1 - (1 - cdf f0 t) / 2) * (r₂' - r₂) := by
    unfold indiff; ring
  have hnn : 0 ≤ cdf f0 t := intervalIntegral.integral_nonneg ht.1 (fun z _ => (f0_pos z).le)
  have : 0 ≤ 1 - (1 - cdf f0 t) / 2 := by linarith
  nlinarith

/-- One-line cutoff enclosure from two corner point evaluations of `indiff f0`. -/
lemma tTot_mem_of_endpoints {r₁ r₂ a b r2l r2h tl th : ℝ}
    (h1_lo : a ≤ r₁) (h1_hi : r₁ ≤ b) (hr_lo : r2l ≤ r₂) (hr_hi : r₂ ≤ r2h)
    (ha_0 : 0 ≤ a) (hb_r2l : b < r2l) (hr2h_lt1 : r2h < 1) (hr2h_tl : r2h ≤ tl) (htl_lt_th : tl < th) (hth_1 : th ≤ 1)
    (hg_neg : indiff f0 b r2l tl < 0) (hg_pos : 0 < indiff f0 a r2h th) :
    tTot r₁ r₂ ∈ Ioo tl th := by
  have hr1_0 : 0 ≤ r₁ := by linarith
  have h12 : r₁ < r₂ := by linarith
  have hr2_1 : r₂ < 1 := by linarith
  rw [tTot_eq hr1_0 h12.le hr2_1.le]
  have hgl : indiff f0 r₁ r₂ tl < 0 := by
    have h1 := indiff_mono_r1 hr1_0 h1_hi (by linarith) ⟨by linarith, by linarith⟩ (r₂ := r₂) (t := tl)
    have h2 := indiff_anti_r2 hr_lo ⟨by linarith, by linarith⟩ (r₁ := b) (t := tl)
    linarith
  have hgr : 0 < indiff f0 r₁ r₂ th := by
    have h1 := indiff_mono_r1 ha_0 h1_lo (by linarith) ⟨by linarith, by linarith⟩ (r₂ := r₂) (t := th)
    have h2 := indiff_anti_r2 hr_hi ⟨by linarith, by linarith⟩ (r₁ := a) (t := th)
    linarith
  exact cutoff_mem_Ioo_of_indiff validDensity_f0 hr1_0 h12 hr2_1
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hgl hgr

/-- Sister lemma for boxes touching the tie diagonal: uses `r2l ≤ r₂ ≤ tTot r₁ r₂` unconditionally. -/
lemma tTot_mem_of_upper {r₁ r₂ a b r2l r2h th : ℝ}
    (h1_lo : a ≤ r₁) (_h1_hi : r₁ ≤ b) (hr_lo : r2l ≤ r₂) (hr_hi : r₂ ≤ r2h) (h12 : r₁ < r₂)
    (ha_0 : 0 ≤ a) (_hb_r2l : b ≤ r2l) (hr2h_lt1 : r2h < 1) (hr2h_th : r2h ≤ th) (hth_1 : th ≤ 1)
    (hg_pos : 0 < indiff f0 a r2h th) :
    tTot r₁ r₂ ∈ Ico r2l th := by
  have hr1_0 : 0 ≤ r₁ := by linarith
  have hr2_1 : r₂ < 1 := by linarith
  rw [tTot_eq hr1_0 h12.le hr2_1.le]
  have hgr : 0 < indiff f0 r₁ r₂ th := by
    have h1 := indiff_mono_r1 ha_0 h1_lo (by linarith) ⟨by linarith, by linarith⟩ (r₂ := r₂) (t := th)
    have h2 := indiff_anti_r2 hr_hi ⟨by linarith, by linarith⟩ (r₁ := a) (t := th)
    linarith
  have hlt := cutoff_lt_of_indiff_pos validDensity_f0 hr1_0 h12 hr2_1 ⟨by linarith, by linarith⟩ hgr
  have hs := cutoffOf_spec validDensity_f0 hr1_0 h12.le hr2_1.le
  unfold IsCutoff at hs; rw [ite_eq_right h12.ne, ite_eq_right hr2_1.ne] at hs
  refine ⟨?_, hlt⟩
  rcases hs with ⟨hm, _⟩ | ⟨he, _⟩
  · linarith [hm.1, hr_lo]
  · linarith [he, hr_lo, hr2h_lt1, hr_hi]


set_option maxHeartbeats 1600000 in
lemma cert_s1_400_402 {r r_fix : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (2 / 5 : ℝ) ≤ r) (hhi : r ≤ (201 / 500 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R1Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_1 : r ≤ (401 / 1000 : ℝ)
  ·
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (2 / 5 : ℝ)) (b := (401 / 1000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9804351209 / 10000000000 : ℝ)) (th := (1960909161 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (401 / 1000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9804351209 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804351209 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804351209 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (2 / 5 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1960909161 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1960909161 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1960909161 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (2 / 5 : ℝ)) (b := (401 / 1000 : ℝ)) (tl := (9804351209 / 10000000000 : ℝ)) (th := (1960909161 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9804351209 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), ZFf0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804351209 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804351209 / 10000000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (9804351209 / 10000000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (1960909161 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1960909161 / 2000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_1
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (401 / 1000 : ℝ)) (b := (201 / 500 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9804156181 / 10000000000 : ℝ)) (th := (9804351217 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (201 / 500 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9804156181 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804156181 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804156181 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (401 / 1000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9804351217 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804351217 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804351217 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (401 / 1000 : ℝ)) (b := (201 / 500 : ℝ)) (tl := (9804156181 / 10000000000 : ℝ)) (th := (9804351217 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9804156181 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (401 / 1000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), ZFf0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804156181 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804156181 / 10000000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (9804156181 / 10000000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (9804351217 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804351217 / 10000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

set_option maxHeartbeats 1600000 in
lemma cert_s1_468_r2lo {r r_fix : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (117 / 250 : ℝ) ≤ r) (hhi : r ≤ (4699049 / 10000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R1Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_16 : r ≤ (9379049 / 20000000 : ℝ)
  ·
    by_cases h2_8 : r ≤ (18739049 / 40000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (37459049 / 80000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (74899049 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (149779049 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (117 / 250 : ℝ)) (b := (149779049 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (2446007123 / 2500000000 : ℝ)) (th := (611505853 / 625000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149779049 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (2446007123 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2446007123 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446007123 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (117 / 250 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (611505853 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (117 / 250 : ℝ)) (b := (149779049 / 320000000 : ℝ)) (tl := (2446007123 / 2500000000 : ℝ)) (th := (611505853 / 625000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2446007123 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2446007123 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446007123 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2446007123 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149779049 / 320000000 : ℝ)) (b := (74899049 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (978396229 / 1000000000 : ℝ)) (th := (4892014263 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (74899049 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (978396229 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978396229 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978396229 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149779049 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4892014263 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4892014263 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892014263 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149779049 / 320000000 : ℝ)) (b := (74899049 / 160000000 : ℝ)) (tl := (978396229 / 1000000000 : ℝ)) (th := (4892014263 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978396229 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149779049 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978396229 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978396229 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978396229 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892014263 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892014263 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (149817147 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (74899049 / 160000000 : ℝ)) (b := (149817147 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1956778991 / 2000000000 : ℝ)) (th := (391358493 / 400000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149817147 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (1956778991 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1956778991 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956778991 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (74899049 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (391358493 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (391358493 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391358493 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (74899049 / 160000000 : ℝ)) (b := (149817147 / 320000000 : ℝ)) (tl := (1956778991 / 2000000000 : ℝ)) (th := (391358493 / 400000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1956778991 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74899049 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1956778991 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956778991 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956778991 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (391358493 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391358493 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149817147 / 320000000 : ℝ)) (b := (37459049 / 80000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891913213 / 5000000000 : ℝ)) (th := (9783894991 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (37459049 / 80000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891913213 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891913213 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891913213 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149817147 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783894991 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783894991 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783894991 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149817147 / 320000000 : ℝ)) (b := (37459049 / 80000000 : ℝ)) (tl := (4891913213 / 5000000000 : ℝ)) (th := (9783894991 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891913213 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149817147 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891913213 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891913213 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891913213 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783894991 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783894991 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (74937147 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (29971049 / 64000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (37459049 / 80000000 : ℝ)) (b := (29971049 / 64000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891878319 / 5000000000 : ℝ)) (th := (4891913231 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (29971049 / 64000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891878319 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891878319 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891878319 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (37459049 / 80000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4891913231 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891913231 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891913231 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (37459049 / 80000000 : ℝ)) (b := (29971049 / 64000000 : ℝ)) (tl := (4891878319 / 5000000000 : ℝ)) (th := (4891913231 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891878319 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37459049 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891878319 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891878319 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891878319 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891913231 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891913231 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (29971049 / 64000000 : ℝ)) (b := (74937147 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (122296069 / 125000000 : ℝ)) (th := (391350267 / 400000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (74937147 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (122296069 / 125000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (122296069 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (122296069 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (29971049 / 64000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (391350267 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (391350267 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391350267 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (29971049 / 64000000 : ℝ)) (b := (74937147 / 160000000 : ℝ)) (tl := (122296069 / 125000000 : ℝ)) (th := (391350267 / 400000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (122296069 / 125000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (29971049 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (122296069 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (122296069 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (122296069 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (391350267 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391350267 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (149893343 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (74937147 / 160000000 : ℝ)) (b := (149893343 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (152868953 / 156250000 : ℝ)) (th := (9783685557 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149893343 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (152868953 / 156250000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (152868953 / 156250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (152868953 / 156250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (74937147 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783685557 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783685557 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783685557 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (74937147 / 160000000 : ℝ)) (b := (149893343 / 320000000 : ℝ)) (tl := (152868953 / 156250000 : ℝ)) (th := (9783685557 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (152868953 / 156250000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (74937147 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (152868953 / 156250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (152868953 / 156250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (152868953 / 156250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783685557 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783685557 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149893343 / 320000000 : ℝ)) (b := (18739049 / 40000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1222942371 / 1250000000 : ℝ)) (th := (978361303 / 1000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (18739049 / 40000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (1222942371 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1222942371 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222942371 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149893343 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (978361303 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978361303 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978361303 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149893343 / 320000000 : ℝ)) (b := (18739049 / 40000000 : ℝ)) (tl := (1222942371 / 1250000000 : ℝ)) (th := (978361303 / 1000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1222942371 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149893343 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1222942371 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222942371 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1222942371 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978361303 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978361303 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (37497147 / 80000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (14995049 / 32000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (149931441 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (18739049 / 40000000 : ℝ)) (b := (149931441 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9783463353 / 10000000000 : ℝ)) (th := (9783539007 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149931441 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9783463353 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783463353 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783463353 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (18739049 / 40000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783539007 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783539007 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783539007 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (18739049 / 40000000 : ℝ)) (b := (149931441 / 320000000 : ℝ)) (tl := (9783463353 / 10000000000 : ℝ)) (th := (9783539007 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783463353 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18739049 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783463353 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783463353 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783463353 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783539007 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783539007 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149931441 / 320000000 : ℝ)) (b := (14995049 / 32000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9783386039 / 10000000000 : ℝ)) (th := (9783463393 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (14995049 / 32000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9783386039 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783386039 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783386039 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149931441 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783463393 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783463393 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783463393 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149931441 / 320000000 : ℝ)) (b := (14995049 / 32000000 : ℝ)) (tl := (9783386039 / 10000000000 : ℝ)) (th := (9783463393 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783386039 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149931441 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783386039 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783386039 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783386039 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783463393 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783463393 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (149969539 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (14995049 / 32000000 : ℝ)) (b := (149969539 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9783306907 / 10000000000 : ℝ)) (th := (9783386079 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149969539 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9783306907 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783306907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783306907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (14995049 / 32000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783386079 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783386079 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783386079 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (14995049 / 32000000 : ℝ)) (b := (149969539 / 320000000 : ℝ)) (tl := (9783306907 / 10000000000 : ℝ)) (th := (9783386079 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783306907 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (14995049 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783306907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783306907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783306907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783386079 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783386079 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149969539 / 320000000 : ℝ)) (b := (37497147 / 80000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (305725807 / 312500000 : ℝ)) (th := (9783306949 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (37497147 / 80000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (305725807 / 312500000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (305725807 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305725807 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149969539 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783306949 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783306949 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783306949 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149969539 / 320000000 : ℝ)) (b := (37497147 / 80000000 : ℝ)) (tl := (305725807 / 312500000 : ℝ)) (th := (9783306949 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (305725807 / 312500000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (149969539 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (305725807 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305725807 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (305725807 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783306949 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783306949 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (75013343 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (150007637 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (37497147 / 80000000 : ℝ)) (b := (150007637 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9783142639 / 10000000000 : ℝ)) (th := (9783225867 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150007637 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9783142639 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783142639 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783142639 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (37497147 / 80000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9783225867 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783225867 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783225867 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (37497147 / 80000000 : ℝ)) (b := (150007637 / 320000000 : ℝ)) (tl := (9783142639 / 10000000000 : ℝ)) (th := (9783225867 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783142639 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37497147 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783142639 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783142639 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783142639 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783225867 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783225867 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150007637 / 320000000 : ℝ)) (b := (75013343 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9783057179 / 10000000000 : ℝ)) (th := (4891571341 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (75013343 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9783057179 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783057179 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783057179 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150007637 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4891571341 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891571341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891571341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150007637 / 320000000 : ℝ)) (b := (75013343 / 160000000 : ℝ)) (tl := (9783057179 / 10000000000 : ℝ)) (th := (4891571341 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783057179 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150007637 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783057179 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783057179 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783057179 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891571341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891571341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (30009147 / 64000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (75013343 / 160000000 : ℝ)) (b := (30009147 / 64000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9782969249 / 10000000000 : ℝ)) (th := (1222882153 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (30009147 / 64000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9782969249 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782969249 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782969249 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (75013343 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1222882153 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1222882153 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222882153 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (75013343 / 160000000 : ℝ)) (b := (30009147 / 64000000 : ℝ)) (tl := (9782969249 / 10000000000 : ℝ)) (th := (1222882153 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782969249 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75013343 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782969249 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782969249 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782969249 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1222882153 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222882153 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (30009147 / 64000000 : ℝ)) (b := (9379049 / 20000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891439311 / 5000000000 : ℝ)) (th := (1956593859 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (9379049 / 20000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891439311 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891439311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891439311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (30009147 / 64000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1956593859 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1956593859 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956593859 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (30009147 / 64000000 : ℝ)) (b := (9379049 / 20000000 : ℝ)) (tl := (4891439311 / 5000000000 : ℝ)) (th := (1956593859 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891439311 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (30009147 / 64000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891439311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891439311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891439311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956593859 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956593859 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_16
    by_cases h2_8 : r ≤ (18777147 / 40000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (7507049 / 16000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (75051441 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (150083833 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (9379049 / 20000000 : ℝ)) (b := (150083833 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891392517 / 5000000000 : ℝ)) (th := (9782878669 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150083833 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891392517 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891392517 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891392517 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (9379049 / 20000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9782878669 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782878669 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782878669 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (9379049 / 20000000 : ℝ)) (b := (150083833 / 320000000 : ℝ)) (tl := (4891392517 / 5000000000 : ℝ)) (th := (9782878669 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891392517 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (9379049 / 20000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891392517 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891392517 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891392517 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782878669 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782878669 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150083833 / 320000000 : ℝ)) (b := (75051441 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9782688177 / 10000000000 : ℝ)) (th := (9782785083 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (75051441 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9782688177 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782688177 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782688177 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150083833 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9782785083 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782785083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782785083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150083833 / 320000000 : ℝ)) (b := (75051441 / 160000000 : ℝ)) (tl := (9782688177 / 10000000000 : ℝ)) (th := (9782785083 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782688177 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150083833 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782688177 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782688177 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782688177 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782785083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782785083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (150121931 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (75051441 / 160000000 : ℝ)) (b := (150121931 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9782587683 / 10000000000 : ℝ)) (th := (2445672057 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150121931 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9782587683 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782587683 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782587683 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (75051441 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (2445672057 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445672057 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445672057 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (75051441 / 160000000 : ℝ)) (b := (150121931 / 320000000 : ℝ)) (tl := (9782587683 / 10000000000 : ℝ)) (th := (2445672057 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782587683 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75051441 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782587683 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782587683 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782587683 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445672057 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445672057 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150121931 / 320000000 : ℝ)) (b := (7507049 / 16000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9782483111 / 10000000000 : ℝ)) (th := (1222823467 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (7507049 / 16000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9782483111 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782483111 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782483111 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150121931 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1222823467 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1222823467 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222823467 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150121931 / 320000000 : ℝ)) (b := (7507049 / 16000000 : ℝ)) (tl := (9782483111 / 10000000000 : ℝ)) (th := (1222823467 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782483111 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150121931 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782483111 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782483111 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782483111 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1222823467 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222823467 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (75089539 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (150160029 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (7507049 / 16000000 : ℝ)) (b := (150160029 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891186961 / 5000000000 : ℝ)) (th := (4891241583 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150160029 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891186961 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891186961 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891186961 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (7507049 / 16000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4891241583 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891241583 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891241583 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (7507049 / 16000000 : ℝ)) (b := (150160029 / 320000000 : ℝ)) (tl := (4891186961 / 5000000000 : ℝ)) (th := (4891241583 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891186961 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (7507049 / 16000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891186961 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891186961 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891186961 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891241583 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891241583 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150160029 / 320000000 : ℝ)) (b := (75089539 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891129723 / 5000000000 : ℝ)) (th := (9782373979 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (75089539 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891129723 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891129723 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891129723 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150160029 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9782373979 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782373979 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782373979 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150160029 / 320000000 : ℝ)) (b := (75089539 / 160000000 : ℝ)) (tl := (4891129723 / 5000000000 : ℝ)) (th := (9782373979 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891129723 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150160029 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891129723 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891129723 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891129723 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782373979 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782373979 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (150198127 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (75089539 / 160000000 : ℝ)) (b := (150198127 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4891069417 / 5000000000 : ℝ)) (th := (4891129753 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150198127 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4891069417 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891069417 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891069417 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (75089539 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4891129753 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891129753 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891129753 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (75089539 / 160000000 : ℝ)) (b := (150198127 / 320000000 : ℝ)) (tl := (4891069417 / 5000000000 : ℝ)) (th := (4891129753 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891069417 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75089539 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891069417 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891069417 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891069417 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891129753 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891129753 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150198127 / 320000000 : ℝ)) (b := (18777147 / 40000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9782010983 / 10000000000 : ℝ)) (th := (9782138897 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (18777147 / 40000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9782010983 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782010983 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782010983 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150198127 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9782138897 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782138897 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782138897 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150198127 / 320000000 : ℝ)) (b := (18777147 / 40000000 : ℝ)) (tl := (9782010983 / 10000000000 : ℝ)) (th := (9782138897 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782010983 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150198127 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782010983 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782010983 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782010983 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782138897 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782138897 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (37573343 / 80000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (75127637 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (6009449 / 12800000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (18777147 / 40000000 : ℝ)) (b := (6009449 / 12800000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (2445468603 / 2500000000 : ℝ)) (th := (195640221 / 200000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (6009449 / 12800000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (2445468603 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445468603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445468603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (18777147 / 40000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (195640221 / 200000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (195640221 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195640221 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (18777147 / 40000000 : ℝ)) (b := (6009449 / 12800000 : ℝ)) (tl := (2445468603 / 2500000000 : ℝ)) (th := (195640221 / 200000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2445468603 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (18777147 / 40000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445468603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445468603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2445468603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (195640221 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195640221 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (6009449 / 12800000 : ℝ)) (b := (75127637 / 160000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (2445431763 / 2500000000 : ℝ)) (th := (2445468621 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (75127637 / 160000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (2445431763 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445431763 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445431763 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (6009449 / 12800000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (2445468621 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445468621 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445468621 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (6009449 / 12800000 : ℝ)) (b := (75127637 / 160000000 : ℝ)) (tl := (2445431763 / 2500000000 : ℝ)) (th := (2445468621 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2445431763 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (6009449 / 12800000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445431763 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445431763 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2445431763 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445468621 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445468621 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (150274323 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (75127637 / 160000000 : ℝ)) (b := (150274323 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4890782931 / 5000000000 : ℝ)) (th := (9781727131 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150274323 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4890782931 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890782931 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890782931 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (75127637 / 160000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9781727131 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9781727131 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781727131 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (75127637 / 160000000 : ℝ)) (b := (150274323 / 320000000 : ℝ)) (tl := (4890782931 / 5000000000 : ℝ)) (th := (9781727131 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890782931 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (75127637 / 160000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890782931 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890782931 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890782931 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781727131 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781727131 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150274323 / 320000000 : ℝ)) (b := (37573343 / 80000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4890693011 / 5000000000 : ℝ)) (th := (2445391487 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (37573343 / 80000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4890693011 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890693011 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890693011 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150274323 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (2445391487 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445391487 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445391487 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150274323 / 320000000 : ℝ)) (b := (37573343 / 80000000 : ℝ)) (tl := (4890693011 / 5000000000 : ℝ)) (th := (2445391487 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890693011 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150274323 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890693011 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890693011 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890693011 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445391487 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445391487 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (15033147 / 32000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (150312421 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (37573343 / 80000000 : ℝ)) (b := (150312421 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (978117903 / 1000000000 : ℝ)) (th := (244534653 / 250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150312421 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (978117903 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978117903 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978117903 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (37573343 / 80000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (244534653 / 250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (244534653 / 250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (244534653 / 250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (37573343 / 80000000 : ℝ)) (b := (150312421 / 320000000 : ℝ)) (tl := (978117903 / 1000000000 : ℝ)) (th := (244534653 / 250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978117903 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (37573343 / 80000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978117903 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978117903 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978117903 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (244534653 / 250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (244534653 / 250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (150312421 / 320000000 : ℝ)) (b := (15033147 / 32000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9780926869 / 10000000000 : ℝ)) (th := (1956235829 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (15033147 / 32000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9780926869 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9780926869 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9780926869 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (150312421 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1956235829 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (1956235829 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956235829 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150312421 / 320000000 : ℝ)) (b := (15033147 / 32000000 : ℝ)) (tl := (9780926869 / 10000000000 : ℝ)) (th := (1956235829 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9780926869 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150312421 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9780926869 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9780926869 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9780926869 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956235829 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956235829 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (150350519 / 320000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (15033147 / 32000000 : ℝ)) (b := (150350519 / 320000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (978057269 / 1000000000 : ℝ)) (th := (4890463507 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150350519 / 320000000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (978057269 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978057269 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978057269 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (15033147 / 32000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4890463507 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890463507 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890463507 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (15033147 / 32000000 : ℝ)) (b := (150350519 / 320000000 : ℝ)) (tl := (978057269 / 1000000000 : ℝ)) (th := (4890463507 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978057269 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (15033147 / 32000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978057269 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978057269 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978057269 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4890463507 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890463507 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_upper (r₁ := r) (r₂ := r_fix) (a := (150350519 / 320000000 : ℝ)) (b := (4699049 / 10000000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (th := (2445143231 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (150350519 / 320000000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (2445143231 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445143231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445143231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (150350519 / 320000000 : ℝ)) (b := (4699049 / 10000000 : ℝ)) (tl := (46990490 / 100000000 : ℝ)) (th := (2445143231 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1 htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (46990490 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (150350519 / 320000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (4699049 / 10000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (4699049 / 10000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445143231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445143231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

set_option maxHeartbeats 1600000 in
lemma cert_s1_r2hi_471 {r_fix r : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (46990493 / 100000000 : ℝ) ≤ r) (hhi : r ≤ (471 / 1000 : ℝ)) (h12 : r_fix < r) :
    R₂Ord f0 r_fix r (tTot r_fix r) ≤ R1Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_4 : r ≤ (94090493 / 200000000 : ℝ)
  ·
    by_cases h2_2 : r ≤ (188071479 / 400000000 : ℝ)
    ·
      by_cases h3_1 : r ≤ (376033451 / 800000000 : ℝ)
      ·
        have htb := tTot_mem_of_upper (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (46990493 / 100000000 : ℝ)) (r2h := (376033451 / 800000000 : ℝ)) (th := (4890504673 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (376033451 / 800000000 : ℝ)) (t := (4890504673 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890504673 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890504673 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (46990493 / 100000000 : ℝ) / M := by rw [G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (4890504673 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4890504673 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (376033451 / 800000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (46990493 / 100000000 : ℝ) / M) * (1 - (1 - G0 (4890504673 / 5000000000 : ℝ) / M) / 2) * (376033451 / 800000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (46990493 / 100000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (46990493 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890504673 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (46990493 / 100000000 : ℝ)) (tHi := (4890504673 / 5000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1 htb.2.le (by norm_num) (by linarith)
      · push Not at h3_1
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (376033451 / 800000000 : ℝ)) (r2h := (188071479 / 400000000 : ℝ)) (tl := (9781009213 / 10000000000 : ℝ)) (th := (9781496907 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (376033451 / 800000000 : ℝ)) (t := (9781009213 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (188071479 / 400000000 : ℝ)) (t := (9781496907 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9781496907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781496907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (9781009213 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (9781496907 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9781496907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (188071479 / 400000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (9781009213 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (9781496907 / 10000000000 : ℝ) / M) / 2) * (188071479 / 400000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9781009213 / 10000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (9781009213 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9781009213 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781496907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9781009213 / 10000000000 : ℝ)) (tHi := (9781496907 / 10000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
    · push Not at h2_2
      by_cases h3_1 : r ≤ (75250493 / 160000000 : ℝ)
      ·
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (188071479 / 400000000 : ℝ)) (r2h := (75250493 / 160000000 : ℝ)) (tl := (9781496817 / 10000000000 : ℝ)) (th := (2445465223 / 2500000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (188071479 / 400000000 : ℝ)) (t := (9781496817 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (75250493 / 160000000 : ℝ)) (t := (2445465223 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2445465223 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445465223 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (9781496817 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (2445465223 / 2500000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (2445465223 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (75250493 / 160000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (9781496817 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (2445465223 / 2500000000 : ℝ) / M) / 2) * (75250493 / 160000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9781496817 / 10000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (9781496817 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9781496817 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445465223 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9781496817 / 10000000000 : ℝ)) (tHi := (2445465223 / 2500000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_1
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (75250493 / 160000000 : ℝ)) (r2h := (94090493 / 200000000 : ℝ)) (tl := (9781860819 / 10000000000 : ℝ)) (th := (978216457 / 1000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (75250493 / 160000000 : ℝ)) (t := (9781860819 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (94090493 / 200000000 : ℝ)) (t := (978216457 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (978216457 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978216457 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (9781860819 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (978216457 / 1000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (978216457 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (94090493 / 200000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (9781860819 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (978216457 / 1000000000 : ℝ) / M) / 2) * (94090493 / 200000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9781860819 / 10000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (9781860819 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9781860819 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978216457 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9781860819 / 10000000000 : ℝ)) (tHi := (978216457 / 1000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
  · push Not at h1_4
    by_cases h2_2 : r ≤ (188290493 / 400000000 : ℝ)
    ·
      by_cases h3_1 : r ≤ (376471479 / 800000000 : ℝ)
      ·
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (94090493 / 200000000 : ℝ)) (r2h := (376471479 / 800000000 : ℝ)) (tl := (9782164507 / 10000000000 : ℝ)) (th := (9782430653 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (94090493 / 200000000 : ℝ)) (t := (9782164507 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (376471479 / 800000000 : ℝ)) (t := (9782430653 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782430653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782430653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (9782164507 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (9782430653 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9782430653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (376471479 / 800000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (9782164507 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (9782430653 / 10000000000 : ℝ) / M) / 2) * (376471479 / 800000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9782164507 / 10000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (9782164507 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782164507 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782430653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9782164507 / 10000000000 : ℝ)) (tHi := (9782430653 / 10000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_1
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (376471479 / 800000000 : ℝ)) (r2h := (188290493 / 400000000 : ℝ)) (tl := (9782430597 / 10000000000 : ℝ)) (th := (9782670403 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (376471479 / 800000000 : ℝ)) (t := (9782430597 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (188290493 / 400000000 : ℝ)) (t := (9782670403 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9782670403 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782670403 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (9782430597 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (9782670403 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9782670403 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (188290493 / 400000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (9782430597 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (9782670403 / 10000000000 : ℝ) / M) / 2) * (188290493 / 400000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9782430597 / 10000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (9782430597 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782430597 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782670403 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9782430597 / 10000000000 : ℝ)) (tHi := (9782670403 / 10000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
    · push Not at h2_2
      by_cases h3_1 : r ≤ (376690493 / 800000000 : ℝ)
      ·
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (188290493 / 400000000 : ℝ)) (r2h := (376690493 / 800000000 : ℝ)) (tl := (611416897 / 625000000 : ℝ)) (th := (4891445191 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (188290493 / 400000000 : ℝ)) (t := (611416897 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (376690493 / 800000000 : ℝ)) (t := (4891445191 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891445191 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891445191 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (611416897 / 625000000 : ℝ) / M := by rw [G0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (4891445191 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4891445191 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (376690493 / 800000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (611416897 / 625000000 : ℝ) / M) * (1 - (1 - G0 (4891445191 / 5000000000 : ℝ) / M) / 2) * (376690493 / 800000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (611416897 / 625000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (611416897 / 625000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (611416897 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891445191 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (611416897 / 625000000 : ℝ)) (tHi := (4891445191 / 5000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_1
        have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (r2l := (376690493 / 800000000 : ℝ)) (r2h := (471 / 1000 : ℝ)) (tl := (4891445167 / 5000000000 : ℝ)) (th := (9783094809 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (46990493 / 100000000 : ℝ)) (r₂ := (376690493 / 800000000 : ℝ)) (t := (4891445167 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (46990490 / 100000000 : ℝ)) (r₂ := (471 / 1000 : ℝ)) (t := (9783094809 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9783094809 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783094809 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        have hGtl : 0 ≤ 1 - G0 (4891445167 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hGth : 0 ≤ 1 - (1 - G0 (9783094809 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9783094809 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        have hmul := mul_le_mul_of_nonneg_left (show r ≤ (471 / 1000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
        have hbase' : (1 - G0 (4891445167 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (9783094809 / 10000000000 : ℝ) / M) / 2) * (471 / 1000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4891445167 / 5000000000 : ℝ) 1 ≤ R1Lb := by rw [intZ1mFf_f0 (x := (4891445167 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891445167 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783094809 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
        exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4891445167 / 5000000000 : ℝ)) (tHi := (9783094809 / 10000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)

set_option maxHeartbeats 1600000 in
lemma cert_s2_r1hi_402 {r_fix r : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (2145471 / 6250000 : ℝ) ≤ r) (hhi : r ≤ (201 / 500 : ℝ)) (h12 : r_fix < r) :
    R₂Ord f0 r_fix r (tTot r_fix r) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_8 : r ≤ (4657971 / 12500000 : ℝ)
  ·
    by_cases h2_4 : r ≤ (6938913 / 20000000 : ℝ)
    ·
      by_cases h3_2 : r ≤ (137677173 / 400000000 : ℝ)
      ·
        by_cases h4_1 : r ≤ (274987317 / 800000000 : ℝ)
        ·
          have htb := tTot_mem_of_upper (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (2145471 / 6250000 : ℝ)) (r2h := (274987317 / 800000000 : ℝ)) (th := (378758049 / 1000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (274987317 / 800000000 : ℝ)) (t := (378758049 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (378758049 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (378758049 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (2145471 / 6250000 : ℝ) / M := by rw [G0_seg2 (x := (2145471 / 6250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (378758049 / 1000000000 : ℝ) / M) / 2 := by rw [G0_seg2 (x := (378758049 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (274987317 / 800000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (2145471 / 6250000 : ℝ) / M) * (1 - (1 - G0 (378758049 / 1000000000 : ℝ) / M) / 2) * (274987317 / 800000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (2145471 / 6250000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (2145471 / 6250000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (2145471 / 6250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (2145471 / 6250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (2145471 / 6250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (378758049 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (2145471 / 6250000 : ℝ)) (tHi := (378758049 / 1000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1 htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (274987317 / 800000000 : ℝ)) (r2h := (137677173 / 400000000 : ℝ)) (tl := (1893750447 / 5000000000 : ℝ)) (th := (1967926159 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (274987317 / 800000000 : ℝ)) (t := (1893750447 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (137677173 / 400000000 : ℝ)) (t := (1967926159 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1967926159 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1967926159 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (1893750447 / 5000000000 : ℝ) / M := by rw [G0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (1967926159 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg2 (x := (1967926159 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (137677173 / 400000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (1893750447 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (1967926159 / 5000000000 : ℝ) / M) / 2) * (137677173 / 400000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (1893750447 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (1893750447 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1893750447 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1967926159 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (1893750447 / 5000000000 : ℝ)) (tHi := (1967926159 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_2
        by_cases h4_1 : r ≤ (69022101 / 200000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (137677173 / 400000000 : ℝ)) (r2h := (69022101 / 200000000 : ℝ)) (tl := (1967898173 / 5000000000 : ℝ)) (th := (611378951 / 625000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (137677173 / 400000000 : ℝ)) (t := (1967898173 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (69022101 / 200000000 : ℝ)) (t := (611378951 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (611378951 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611378951 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (1967898173 / 5000000000 : ℝ) / M := by rw [G0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (611378951 / 625000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (611378951 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (69022101 / 200000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (1967898173 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (611378951 / 625000000 : ℝ) / M) / 2) * (69022101 / 200000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (1967898173 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (1967898173 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1967898173 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (611378951 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (1967898173 / 5000000000 : ℝ)) (tHi := (611378951 / 625000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (69022101 / 200000000 : ℝ)) (r2h := (6938913 / 20000000 : ℝ)) (tl := (4891031433 / 5000000000 : ℝ)) (th := (9784172139 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (69022101 / 200000000 : ℝ)) (t := (4891031433 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (6938913 / 20000000 : ℝ)) (t := (9784172139 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784172139 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784172139 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4891031433 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (9784172139 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9784172139 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (6938913 / 20000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4891031433 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (9784172139 / 10000000000 : ℝ) / M) / 2) * (6938913 / 20000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4891031433 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4891031433 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891031433 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784172139 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4891031433 / 5000000000 : ℝ)) (tHi := (9784172139 / 10000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
    · push Not at h2_4
      by_cases h3_2 : r ≤ (8948913 / 25000000 : ℝ)
      ·
        by_cases h4_1 : r ≤ (17530797 / 50000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (6938913 / 20000000 : ℝ)) (r2h := (17530797 / 50000000 : ℝ)) (tl := (1956834393 / 2000000000 : ℝ)) (th := (1957323811 / 2000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (6938913 / 20000000 : ℝ)) (t := (1956834393 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (17530797 / 50000000 : ℝ)) (t := (1957323811 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957323811 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957323811 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (1956834393 / 2000000000 : ℝ) / M := by rw [G0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (1957323811 / 2000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (1957323811 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (17530797 / 50000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (1956834393 / 2000000000 : ℝ) / M) * (1 - (1 - G0 (1957323811 / 2000000000 : ℝ) / M) / 2) * (17530797 / 50000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (1956834393 / 2000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (1956834393 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956834393 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957323811 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (1956834393 / 2000000000 : ℝ)) (tHi := (1957323811 / 2000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (17530797 / 50000000 : ℝ)) (r2h := (8948913 / 25000000 : ℝ)) (tl := (4893309473 / 5000000000 : ℝ)) (th := (4894925981 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (17530797 / 50000000 : ℝ)) (t := (4893309473 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (8948913 / 25000000 : ℝ)) (t := (4894925981 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4894925981 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4894925981 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4893309473 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (4894925981 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4894925981 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (8948913 / 25000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4893309473 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (4894925981 / 5000000000 : ℝ) / M) / 2) * (8948913 / 25000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4893309473 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4893309473 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893309473 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4894925981 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4893309473 / 5000000000 : ℝ)) (tHi := (4894925981 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_2
        by_cases h4_1 : r ≤ (3652971 / 10000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (8948913 / 25000000 : ℝ)) (r2h := (3652971 / 10000000 : ℝ)) (tl := (611865743 / 625000000 : ℝ)) (th := (4896142321 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (8948913 / 25000000 : ℝ)) (t := (611865743 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (3652971 / 10000000 : ℝ)) (t := (4896142321 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4896142321 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4896142321 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (611865743 / 625000000 : ℝ) / M := by rw [G0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (4896142321 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4896142321 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (3652971 / 10000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (611865743 / 625000000 : ℝ) / M) * (1 - (1 - G0 (4896142321 / 5000000000 : ℝ) / M) / 2) * (3652971 / 10000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (611865743 / 625000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (611865743 / 625000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (611865743 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4896142321 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (611865743 / 625000000 : ℝ)) (tHi := (4896142321 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (3652971 / 10000000 : ℝ)) (r2h := (4657971 / 12500000 : ℝ)) (tl := (9792284583 / 10000000000 : ℝ)) (th := (9794331109 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (3652971 / 10000000 : ℝ)) (t := (9792284583 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (4657971 / 12500000 : ℝ)) (t := (9794331109 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9794331109 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9794331109 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (9792284583 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (9794331109 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9794331109 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (4657971 / 12500000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (9792284583 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (9794331109 / 10000000000 : ℝ) / M) / 2) * (4657971 / 12500000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9792284583 / 10000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (9792284583 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9792284583 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9794331109 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9792284583 / 10000000000 : ℝ)) (tHi := (9794331109 / 10000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
  · push Not at h1_8
    by_cases h2_4 : r ≤ (9682971 / 25000000 : ℝ)
    ·
      by_cases h3_2 : r ≤ (18998913 / 50000000 : ℝ)
      ·
        by_cases h4_1 : r ≤ (37630797 / 100000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (4657971 / 12500000 : ℝ)) (r2h := (37630797 / 100000000 : ℝ)) (tl := (4897165529 / 5000000000 : ℝ)) (th := (4897629717 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (4657971 / 12500000 : ℝ)) (t := (4897165529 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (37630797 / 100000000 : ℝ)) (t := (4897629717 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4897629717 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4897629717 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4897165529 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (4897629717 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4897629717 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (37630797 / 100000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4897165529 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (4897629717 / 5000000000 : ℝ) / M) / 2) * (37630797 / 100000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4897165529 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4897165529 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4897165529 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4897629717 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4897165529 / 5000000000 : ℝ)) (tHi := (4897629717 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (37630797 / 100000000 : ℝ)) (r2h := (18998913 / 50000000 : ℝ)) (tl := (4897629693 / 5000000000 : ℝ)) (th := (1959227873 / 2000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (37630797 / 100000000 : ℝ)) (t := (4897629693 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (18998913 / 50000000 : ℝ)) (t := (1959227873 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1959227873 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1959227873 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4897629693 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (1959227873 / 2000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (1959227873 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (18998913 / 50000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4897629693 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (1959227873 / 2000000000 : ℝ) / M) / 2) * (18998913 / 50000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4897629693 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4897629693 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4897629693 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1959227873 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4897629693 / 5000000000 : ℝ)) (tHi := (1959227873 / 2000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_2
        by_cases h4_1 : r ≤ (7672971 / 20000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (18998913 / 50000000 : ℝ)) (r2h := (7672971 / 20000000 : ℝ)) (tl := (9796139319 / 10000000000 : ℝ)) (th := (4898489237 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (18998913 / 50000000 : ℝ)) (t := (9796139319 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (7672971 / 20000000 : ℝ)) (t := (4898489237 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4898489237 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4898489237 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (9796139319 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (4898489237 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (4898489237 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (7672971 / 20000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (9796139319 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (4898489237 / 5000000000 : ℝ) / M) / 2) * (7672971 / 20000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9796139319 / 10000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (9796139319 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9796139319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4898489237 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9796139319 / 10000000000 : ℝ)) (tHi := (4898489237 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (7672971 / 20000000 : ℝ)) (r2h := (9682971 / 25000000 : ℝ)) (tl := (9796978431 / 10000000000 : ℝ)) (th := (9797782587 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (7672971 / 20000000 : ℝ)) (t := (9796978431 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (9682971 / 25000000 : ℝ)) (t := (9797782587 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9797782587 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9797782587 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (9796978431 / 10000000000 : ℝ) / M := by rw [G0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (9797782587 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9797782587 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (9682971 / 25000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (9796978431 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (9797782587 / 10000000000 : ℝ) / M) / 2) * (9682971 / 25000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9796978431 / 10000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (9796978431 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9796978431 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9797782587 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9796978431 / 10000000000 : ℝ)) (tHi := (9797782587 / 10000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
    · push Not at h2_4
      by_cases h3_2 : r ≤ (19732971 / 50000000 : ℝ)
      ·
        by_cases h4_1 : r ≤ (39098913 / 100000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (9682971 / 25000000 : ℝ)) (r2h := (39098913 / 100000000 : ℝ)) (tl := (1959556509 / 2000000000 : ℝ)) (th := (9798556293 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (9682971 / 25000000 : ℝ)) (t := (1959556509 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (39098913 / 100000000 : ℝ)) (t := (9798556293 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9798556293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9798556293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (1959556509 / 2000000000 : ℝ) / M := by rw [G0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (9798556293 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (9798556293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (39098913 / 100000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (1959556509 / 2000000000 : ℝ) / M) * (1 - (1 - G0 (9798556293 / 10000000000 : ℝ) / M) / 2) * (39098913 / 100000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (1959556509 / 2000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (1959556509 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1959556509 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9798556293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (1959556509 / 2000000000 : ℝ)) (tHi := (9798556293 / 10000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (39098913 / 100000000 : ℝ)) (r2h := (19732971 / 50000000 : ℝ)) (tl := (4899278127 / 5000000000 : ℝ)) (th := (2449825823 / 2500000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (39098913 / 100000000 : ℝ)) (t := (4899278127 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (19732971 / 50000000 : ℝ)) (t := (2449825823 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2449825823 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2449825823 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4899278127 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (2449825823 / 2500000000 : ℝ) / M) / 2 := by rw [G0_seg5 (x := (2449825823 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (19732971 / 50000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4899278127 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (2449825823 / 2500000000 : ℝ) / M) / 2) * (19732971 / 50000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4899278127 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4899278127 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4899278127 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2449825823 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4899278127 / 5000000000 : ℝ)) (tHi := (2449825823 / 2500000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
      · push Not at h3_2
        by_cases h4_1 : r ≤ (39832971 / 100000000 : ℝ)
        ·
          have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (19732971 / 50000000 : ℝ)) (r2h := (39832971 / 100000000 : ℝ)) (tl := (4899651627 / 5000000000 : ℝ)) (th := (2450006657 / 2500000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (19732971 / 50000000 : ℝ)) (t := (4899651627 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (39832971 / 100000000 : ℝ)) (t := (2450006657 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (2450006657 / 2500000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (2450006657 / 2500000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          have hGtl : 0 ≤ 1 - G0 (4899651627 / 5000000000 : ℝ) / M := by rw [G0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hGth : 0 ≤ 1 - (1 - G0 (2450006657 / 2500000000 : ℝ) / M) / 2 := by rw [G0_seg6 (x := (2450006657 / 2500000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          have hmul := mul_le_mul_of_nonneg_left (show r ≤ (39832971 / 100000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
          have hbase' : (1 - G0 (4899651627 / 5000000000 : ℝ) / M) * (1 - (1 - G0 (2450006657 / 2500000000 : ℝ) / M) / 2) * (39832971 / 100000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (4899651627 / 5000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (4899651627 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4899651627 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg6 (x := (2450006657 / 2500000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
          exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (4899651627 / 5000000000 : ℝ)) (tHi := (2450006657 / 2500000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
        · push Not at h4_1
          by_cases h5_1 : r ≤ (80032971 / 200000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (39832971 / 100000000 : ℝ)) (r2h := (80032971 / 200000000 : ℝ)) (tl := (9800026591 / 10000000000 : ℝ)) (th := (4900191903 / 5000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (39832971 / 100000000 : ℝ)) (t := (9800026591 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (80032971 / 200000000 : ℝ)) (t := (4900191903 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4900191903 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4900191903 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            have hGtl : 0 ≤ 1 - G0 (9800026591 / 10000000000 : ℝ) / M := by rw [G0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            have hGth : 0 ≤ 1 - (1 - G0 (4900191903 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg6 (x := (4900191903 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            have hmul := mul_le_mul_of_nonneg_left (show r ≤ (80032971 / 200000000 : ℝ) by linarith) (mul_nonneg hGtl hGth)
            have hbase' : (1 - G0 (9800026591 / 10000000000 : ℝ) / M) * (1 - (1 - G0 (4900191903 / 5000000000 : ℝ) / M) / 2) * (80032971 / 200000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (9800026591 / 10000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (9800026591 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (9800026591 / 10000000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (4900191903 / 5000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (9800026591 / 10000000000 : ℝ)) (tHi := (4900191903 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r_fix) (r₂ := r) (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (r2l := (80032971 / 200000000 : ℝ)) (r2h := (201 / 500 : ℝ)) (tl := (980038377 / 1000000000 : ℝ)) (th := (9800742043 / 10000000000 : ℝ)) hr_lo hr_hi (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34327536 / 100000000 : ℝ)) (r₂ := (80032971 / 200000000 : ℝ)) (t := (980038377 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34327515 / 100000000 : ℝ)) (r₂ := (201 / 500 : ℝ)) (t := (9800742043 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9800742043 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9800742043 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            have hGtl : 0 ≤ 1 - G0 (980038377 / 1000000000 : ℝ) / M := by rw [G0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            have hGth : 0 ≤ 1 - (1 - G0 (9800742043 / 10000000000 : ℝ) / M) / 2 := by rw [G0_seg6 (x := (9800742043 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            have hmul := mul_le_mul_of_nonneg_left (show r ≤ (201 / 500 : ℝ) by linarith) (mul_nonneg hGtl hGth)
            have hbase' : (1 - G0 (980038377 / 1000000000 : ℝ) / M) * (1 - (1 - G0 (9800742043 / 10000000000 : ℝ) / M) / 2) * (201 / 500 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (980038377 / 1000000000 : ℝ) 1 ≤ R2Lb := by rw [intZ1mFf_f0 (x := (980038377 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (980038377 / 1000000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (9800742043 / 10000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
            exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (980038377 / 1000000000 : ℝ)) (tHi := (9800742043 / 10000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) htb.1.le htb.2.le (by norm_num) (by linarith)

set_option maxHeartbeats 1600000 in
lemma cert_s2_335_q1 {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (67 / 200 : ℝ) ≤ r) (hhi : r ≤ (26965503 / 80000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_16 : r ≤ (53765503 / 160000000 : ℝ)
  ·
    by_cases h2_8 : r ≤ (107365503 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (214565503 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (428965503 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (857765503 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (67 / 200 : ℝ)) (b := (857765503 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489342189 / 500000000 : ℝ)) (th := (9786875537 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (857765503 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489342189 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489342189 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489342189 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (67 / 200 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786875537 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (67 / 200 : ℝ)) (b := (857765503 / 2560000000 : ℝ)) (tl := (489342189 / 500000000 : ℝ)) (th := (9786875537 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489342189 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489342189 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489342189 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489342189 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (857765503 / 2560000000 : ℝ)) (b := (428965503 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4893405991 / 5000000000 : ℝ)) (th := (9786843891 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (428965503 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4893405991 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893405991 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893405991 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (857765503 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786843891 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786843891 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786843891 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (857765503 / 2560000000 : ℝ)) (b := (428965503 / 1280000000 : ℝ)) (tl := (4893405991 / 5000000000 : ℝ)) (th := (9786843891 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4893405991 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (857765503 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893405991 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893405991 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893405991 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786843891 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786843891 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (858096509 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (428965503 / 1280000000 : ℝ)) (b := (858096509 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786780029 / 10000000000 : ℝ)) (th := (9786812093 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (858096509 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786780029 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786780029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786780029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (428965503 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786812093 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786812093 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786812093 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (428965503 / 1280000000 : ℝ)) (b := (858096509 / 2560000000 : ℝ)) (tl := (9786780029 / 10000000000 : ℝ)) (th := (9786812093 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786780029 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (428965503 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786780029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786780029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786780029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786812093 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786812093 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (858096509 / 2560000000 : ℝ)) (b := (214565503 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (122334349 / 125000000 : ℝ)) (th := (9786780141 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (214565503 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (122334349 / 125000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (122334349 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (122334349 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (858096509 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786780141 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786780141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786780141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (858096509 / 2560000000 : ℝ)) (b := (214565503 / 640000000 : ℝ)) (tl := (122334349 / 125000000 : ℝ)) (th := (9786780141 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (122334349 / 125000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858096509 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (122334349 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (122334349 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (122334349 / 125000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786780141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786780141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (429296509 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (171685503 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (214565503 / 640000000 : ℝ)) (b := (171685503 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786715653 / 10000000000 : ℝ)) (th := (76458969 / 78125000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (171685503 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786715653 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786715653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786715653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (214565503 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (76458969 / 78125000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (76458969 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (76458969 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (214565503 / 640000000 : ℝ)) (b := (171685503 / 512000000 : ℝ)) (tl := (9786715653 / 10000000000 : ℝ)) (th := (76458969 / 78125000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786715653 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214565503 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786715653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786715653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786715653 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (76458969 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (76458969 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (171685503 / 512000000 : ℝ)) (b := (429296509 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (391467329 / 400000000 : ℝ)) (th := (1957343153 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (429296509 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (391467329 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391467329 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391467329 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (171685503 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957343153 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957343153 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957343153 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (171685503 / 512000000 : ℝ)) (b := (429296509 / 1280000000 : ℝ)) (tl := (391467329 / 400000000 : ℝ)) (th := (1957343153 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (391467329 / 400000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (171685503 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391467329 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391467329 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (391467329 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957343153 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957343153 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (858758521 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (429296509 / 1280000000 : ℝ)) (b := (858758521 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786650633 / 10000000000 : ℝ)) (th := (4893341669 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (858758521 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786650633 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786650633 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786650633 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (429296509 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893341669 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893341669 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893341669 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (429296509 / 1280000000 : ℝ)) (b := (858758521 / 2560000000 : ℝ)) (tl := (9786650633 / 10000000000 : ℝ)) (th := (4893341669 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786650633 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429296509 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786650633 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786650633 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786650633 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893341669 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893341669 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (858758521 / 2560000000 : ℝ)) (b := (107365503 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2446654469 / 2500000000 : ℝ)) (th := (9786650747 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (107365503 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2446654469 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446654469 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446654469 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (858758521 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786650747 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786650747 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786650747 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (858758521 / 2560000000 : ℝ)) (b := (107365503 / 320000000 : ℝ)) (tl := (2446654469 / 2500000000 : ℝ)) (th := (9786650747 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2446654469 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (858758521 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446654469 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446654469 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2446654469 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786650747 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786650747 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (214896509 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (85925503 / 256000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (859089527 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (107365503 / 320000000 : ℝ)) (b := (859089527 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786584951 / 10000000000 : ℝ)) (th := (978661799 / 1000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (859089527 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786584951 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786584951 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786584951 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (107365503 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (978661799 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978661799 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978661799 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (107365503 / 320000000 : ℝ)) (b := (859089527 / 2560000000 : ℝ)) (tl := (9786584951 / 10000000000 : ℝ)) (th := (978661799 / 1000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786584951 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107365503 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786584951 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786584951 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786584951 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978661799 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978661799 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (859089527 / 2560000000 : ℝ)) (b := (85925503 / 256000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1957310371 / 2000000000 : ℝ)) (th := (4893292533 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (85925503 / 256000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1957310371 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957310371 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957310371 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (859089527 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893292533 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893292533 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893292533 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (859089527 / 2560000000 : ℝ)) (b := (85925503 / 256000000 : ℝ)) (tl := (1957310371 / 2000000000 : ℝ)) (th := (4893292533 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1957310371 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859089527 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957310371 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957310371 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1957310371 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893292533 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893292533 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (859420533 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (85925503 / 256000000 : ℝ)) (b := (859420533 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4893259293 / 5000000000 : ℝ)) (th := (978655197 / 1000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (859420533 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4893259293 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893259293 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893259293 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (85925503 / 256000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (978655197 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978655197 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978655197 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (85925503 / 256000000 : ℝ)) (b := (859420533 / 2560000000 : ℝ)) (tl := (4893259293 / 5000000000 : ℝ)) (th := (978655197 / 1000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4893259293 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (85925503 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893259293 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893259293 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893259293 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978655197 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978655197 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (859420533 / 2560000000 : ℝ)) (b := (214896509 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786485141 / 10000000000 : ℝ)) (th := (4893259351 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (214896509 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786485141 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786485141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786485141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (859420533 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893259351 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893259351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893259351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (859420533 / 2560000000 : ℝ)) (b := (214896509 / 640000000 : ℝ)) (tl := (9786485141 / 10000000000 : ℝ)) (th := (4893259351 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786485141 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859420533 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786485141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786485141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786485141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893259351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893259351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (429958521 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (859751539 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (214896509 / 640000000 : ℝ)) (b := (859751539 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4893225759 / 5000000000 : ℝ)) (th := (4893242629 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (859751539 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4893225759 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893225759 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893225759 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (214896509 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893242629 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893242629 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893242629 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (214896509 / 640000000 : ℝ)) (b := (859751539 / 2560000000 : ℝ)) (tl := (4893225759 / 5000000000 : ℝ)) (th := (4893242629 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4893225759 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (214896509 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893225759 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893225759 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893225759 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893242629 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893242629 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (859751539 / 2560000000 : ℝ)) (b := (429958521 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786417713 / 10000000000 : ℝ)) (th := (1957290327 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (429958521 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786417713 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786417713 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786417713 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (859751539 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957290327 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957290327 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957290327 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (859751539 / 2560000000 : ℝ)) (b := (429958521 / 1280000000 : ℝ)) (tl := (9786417713 / 10000000000 : ℝ)) (th := (1957290327 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786417713 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (859751539 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786417713 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786417713 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786417713 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957290327 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957290327 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (172016509 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (429958521 / 1280000000 : ℝ)) (b := (172016509 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786383723 / 10000000000 : ℝ)) (th := (978641783 / 1000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (172016509 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786383723 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786383723 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786383723 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (429958521 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (978641783 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978641783 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978641783 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (429958521 / 1280000000 : ℝ)) (b := (172016509 / 512000000 : ℝ)) (tl := (9786383723 / 10000000000 : ℝ)) (th := (978641783 / 1000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786383723 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (429958521 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786383723 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786383723 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786383723 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978641783 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978641783 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (172016509 / 512000000 : ℝ)) (b := (53765503 / 160000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786349547 / 10000000000 : ℝ)) (th := (4893191921 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (53765503 / 160000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786349547 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786349547 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786349547 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (172016509 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893191921 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893191921 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893191921 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (172016509 / 512000000 : ℝ)) (b := (53765503 / 160000000 : ℝ)) (tl := (9786349547 / 10000000000 : ℝ)) (th := (4893191921 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786349547 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172016509 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786349547 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786349547 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786349547 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893191921 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893191921 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_16
    by_cases h2_8 : r ≤ (107696509 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (43045503 / 128000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (430289527 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (860413551 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (53765503 / 160000000 : ℝ)) (b := (860413551 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489315759 / 500000000 : ℝ)) (th := (4893174833 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (860413551 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489315759 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489315759 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489315759 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (53765503 / 160000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4893174833 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893174833 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893174833 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (53765503 / 160000000 : ℝ)) (b := (860413551 / 2560000000 : ℝ)) (tl := (489315759 / 500000000 : ℝ)) (th := (4893174833 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489315759 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (53765503 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489315759 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489315759 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489315759 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4893174833 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893174833 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (860413551 / 2560000000 : ℝ)) (b := (430289527 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489314031 / 500000000 : ℝ)) (th := (97863153 / 100000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (430289527 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489314031 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489314031 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489314031 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (860413551 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (97863153 / 100000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (97863153 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (97863153 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (860413551 / 2560000000 : ℝ)) (b := (430289527 / 1280000000 : ℝ)) (tl := (489314031 / 500000000 : ℝ)) (th := (97863153 / 100000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489314031 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860413551 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489314031 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489314031 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489314031 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (97863153 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (97863153 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (860744557 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (430289527 / 1280000000 : ℝ)) (b := (860744557 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786245863 / 10000000000 : ℝ)) (th := (489314037 / 500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (860744557 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786245863 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786245863 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786245863 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (430289527 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (489314037 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489314037 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489314037 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (430289527 / 1280000000 : ℝ)) (b := (860744557 / 2560000000 : ℝ)) (tl := (9786245863 / 10000000000 : ℝ)) (th := (489314037 / 500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786245863 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430289527 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786245863 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786245863 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786245863 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (489314037 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489314037 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (860744557 / 2560000000 : ℝ)) (b := (43045503 / 128000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4893105453 / 5000000000 : ℝ)) (th := (305820187 / 312500000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (43045503 / 128000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4893105453 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893105453 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893105453 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (860744557 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (305820187 / 312500000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (305820187 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305820187 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (860744557 / 2560000000 : ℝ)) (b := (43045503 / 128000000 : ℝ)) (tl := (4893105453 / 5000000000 : ℝ)) (th := (305820187 / 312500000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4893105453 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (860744557 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893105453 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893105453 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893105453 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (305820187 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305820187 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (430620533 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (861075563 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (43045503 / 128000000 : ℝ)) (b := (861075563 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1957235149 / 2000000000 : ℝ)) (th := (9786211027 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (861075563 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1957235149 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957235149 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957235149 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (43045503 / 128000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786211027 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786211027 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786211027 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (43045503 / 128000000 : ℝ)) (b := (861075563 / 2560000000 : ℝ)) (tl := (1957235149 / 2000000000 : ℝ)) (th := (9786211027 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1957235149 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43045503 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957235149 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957235149 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1957235149 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786211027 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786211027 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (861075563 / 2560000000 : ℝ)) (b := (430620533 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4893070189 / 5000000000 : ℝ)) (th := (2446543967 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (430620533 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4893070189 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893070189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893070189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (861075563 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446543967 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446543967 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446543967 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (861075563 / 2560000000 : ℝ)) (b := (430620533 / 1280000000 : ℝ)) (tl := (4893070189 / 5000000000 : ℝ)) (th := (2446543967 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4893070189 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861075563 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4893070189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893070189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4893070189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446543967 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446543967 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (861406569 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (430620533 / 1280000000 : ℝ)) (b := (861406569 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786104801 / 10000000000 : ℝ)) (th := (9786140501 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (861406569 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786104801 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786104801 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786104801 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (430620533 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786140501 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786140501 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786140501 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (430620533 / 1280000000 : ℝ)) (b := (861406569 / 2560000000 : ℝ)) (tl := (9786104801 / 10000000000 : ℝ)) (th := (9786140501 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786104801 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430620533 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786104801 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786104801 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786104801 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786140501 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786140501 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (861406569 / 2560000000 : ℝ)) (b := (107696509 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786069009 / 10000000000 : ℝ)) (th := (2446526231 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (107696509 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786069009 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786069009 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786069009 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (861406569 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446526231 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446526231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446526231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (861406569 / 2560000000 : ℝ)) (b := (107696509 / 320000000 : ℝ)) (tl := (9786069009 / 10000000000 : ℝ)) (th := (2446526231 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786069009 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (861406569 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786069009 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786069009 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786069009 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446526231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446526231 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (215558521 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (430951539 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (34469503 / 102400000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (107696509 / 320000000 : ℝ)) (b := (34469503 / 102400000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786032999 / 10000000000 : ℝ)) (th := (9786069133 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34469503 / 102400000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786032999 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786032999 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786032999 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (107696509 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786069133 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786069133 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786069133 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (107696509 / 320000000 : ℝ)) (b := (34469503 / 102400000 : ℝ)) (tl := (9786032999 / 10000000000 : ℝ)) (th := (9786069133 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786032999 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (107696509 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786032999 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786032999 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786032999 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786069133 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786069133 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (34469503 / 102400000 : ℝ)) (b := (430951539 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785996767 / 10000000000 : ℝ)) (th := (2446508281 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (430951539 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785996767 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785996767 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785996767 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34469503 / 102400000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446508281 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446508281 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446508281 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (34469503 / 102400000 : ℝ)) (b := (430951539 / 1280000000 : ℝ)) (tl := (9785996767 / 10000000000 : ℝ)) (th := (2446508281 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785996767 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34469503 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785996767 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785996767 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785996767 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446508281 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446508281 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (862068581 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (430951539 / 1280000000 : ℝ)) (b := (862068581 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (978596031 / 1000000000 : ℝ)) (th := (9785996893 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (862068581 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (978596031 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978596031 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978596031 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (430951539 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9785996893 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785996893 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785996893 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (430951539 / 1280000000 : ℝ)) (b := (862068581 / 2560000000 : ℝ)) (tl := (978596031 / 1000000000 : ℝ)) (th := (9785996893 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978596031 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (430951539 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978596031 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978596031 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978596031 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9785996893 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785996893 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (862068581 / 2560000000 : ℝ)) (b := (215558521 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892961811 / 5000000000 : ℝ)) (th := (2446490109 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (215558521 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892961811 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892961811 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892961811 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (862068581 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446490109 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446490109 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446490109 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (862068581 / 2560000000 : ℝ)) (b := (215558521 / 640000000 : ℝ)) (tl := (4892961811 / 5000000000 : ℝ)) (th := (2446490109 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892961811 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862068581 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892961811 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892961811 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892961811 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446490109 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446490109 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (86256509 / 256000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (862399587 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (215558521 / 640000000 : ℝ)) (b := (862399587 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (97858867 / 100000000 : ℝ)) (th := (7828739 / 8000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (862399587 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (97858867 / 100000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (97858867 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (97858867 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (215558521 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (7828739 / 8000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (7828739 / 8000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (7828739 / 8000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (215558521 / 640000000 : ℝ)) (b := (862399587 / 2560000000 : ℝ)) (tl := (97858867 / 100000000 : ℝ)) (th := (7828739 / 8000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (97858867 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215558521 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (97858867 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (97858867 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (97858867 / 100000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (7828739 / 8000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (7828739 / 8000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (862399587 / 2560000000 : ℝ)) (b := (86256509 / 256000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785849539 / 10000000000 : ℝ)) (th := (2446471707 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (86256509 / 256000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785849539 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785849539 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785849539 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (862399587 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446471707 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446471707 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446471707 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (862399587 / 2560000000 : ℝ)) (b := (86256509 / 256000000 : ℝ)) (tl := (9785849539 / 10000000000 : ℝ)) (th := (2446471707 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785849539 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862399587 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785849539 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785849539 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785849539 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446471707 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446471707 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (862730593 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (86256509 / 256000000 : ℝ)) (b := (862730593 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892906067 / 5000000000 : ℝ)) (th := (2446462417 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (862730593 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892906067 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892906067 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892906067 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (86256509 / 256000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446462417 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446462417 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446462417 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (86256509 / 256000000 : ℝ)) (b := (862730593 / 2560000000 : ℝ)) (tl := (4892906067 / 5000000000 : ℝ)) (th := (2446462417 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892906067 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86256509 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892906067 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892906067 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892906067 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446462417 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446462417 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (862730593 / 2560000000 : ℝ)) (b := (26965503 / 80000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892887241 / 5000000000 : ℝ)) (th := (1223226533 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (26965503 / 80000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892887241 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892887241 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892887241 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (862730593 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1223226533 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1223226533 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223226533 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (862730593 / 2560000000 : ℝ)) (b := (26965503 / 80000000 : ℝ)) (tl := (4892887241 / 5000000000 : ℝ)) (th := (1223226533 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892887241 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (862730593 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892887241 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892887241 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892887241 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1223226533 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223226533 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

set_option maxHeartbeats 1600000 in
lemma cert_s2_q1_q2 {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (26965503 / 80000000 : ℝ) ≤ r) (hhi : r ≤ (13565503 / 40000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_16 : r ≤ (54096509 / 160000000 : ℝ)
  ·
    by_cases h2_8 : r ≤ (21605503 / 64000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (215889527 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (431613551 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (863061599 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (26965503 / 80000000 : ℝ)) (b := (863061599 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (76451067 / 78125000 : ℝ)) (th := (2446443653 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (863061599 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (76451067 / 78125000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (76451067 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (76451067 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (26965503 / 80000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446443653 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446443653 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446443653 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (26965503 / 80000000 : ℝ)) (b := (863061599 / 2560000000 : ℝ)) (tl := (76451067 / 78125000 : ℝ)) (th := (2446443653 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (76451067 / 78125000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (26965503 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (76451067 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (76451067 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (76451067 / 78125000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446443653 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446443653 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (863061599 / 2560000000 : ℝ)) (b := (431613551 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2446424603 / 2500000000 : ℝ)) (th := (2446434177 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (431613551 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2446424603 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446424603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446424603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (863061599 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446434177 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446434177 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446434177 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (863061599 / 2560000000 : ℝ)) (b := (431613551 / 1280000000 : ℝ)) (tl := (2446424603 / 2500000000 : ℝ)) (th := (2446434177 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2446424603 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863061599 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446424603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446424603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2446424603 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446434177 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446434177 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (172678521 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (431613551 / 1280000000 : ℝ)) (b := (172678521 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1957131997 / 2000000000 : ℝ)) (th := (1957139709 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (172678521 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1957131997 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957131997 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957131997 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (431613551 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957139709 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957139709 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957139709 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (431613551 / 1280000000 : ℝ)) (b := (172678521 / 512000000 : ℝ)) (tl := (1957131997 / 2000000000 : ℝ)) (th := (1957139709 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1957131997 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431613551 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957131997 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957131997 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1957131997 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957139709 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957139709 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (172678521 / 512000000 : ℝ)) (b := (215889527 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785621289 / 10000000000 : ℝ)) (th := (4892830059 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (215889527 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785621289 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785621289 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785621289 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (172678521 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892830059 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892830059 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892830059 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (172678521 / 512000000 : ℝ)) (b := (215889527 / 640000000 : ℝ)) (tl := (9785621289 / 10000000000 : ℝ)) (th := (4892830059 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785621289 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (172678521 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785621289 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785621289 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785621289 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892830059 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892830059 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (431944557 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (863723611 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (215889527 / 640000000 : ℝ)) (b := (863723611 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785582319 / 10000000000 : ℝ)) (th := (9785621423 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (863723611 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785582319 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785582319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785582319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (215889527 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9785621423 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785621423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785621423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (215889527 / 640000000 : ℝ)) (b := (863723611 / 2560000000 : ℝ)) (tl := (9785582319 / 10000000000 : ℝ)) (th := (9785621423 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785582319 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (215889527 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785582319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785582319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785582319 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9785621423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785621423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (863723611 / 2560000000 : ℝ)) (b := (431944557 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2446385767 / 2500000000 : ℝ)) (th := (4892791227 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (431944557 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2446385767 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446385767 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446385767 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (863723611 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892791227 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892791227 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892791227 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (863723611 / 2560000000 : ℝ)) (b := (431944557 / 1280000000 : ℝ)) (tl := (2446385767 / 2500000000 : ℝ)) (th := (4892791227 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2446385767 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (863723611 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446385767 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446385767 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2446385767 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892791227 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892791227 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (864054617 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (431944557 / 1280000000 : ℝ)) (b := (864054617 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785503531 / 10000000000 : ℝ)) (th := (2446385801 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (864054617 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785503531 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785503531 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785503531 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (431944557 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446385801 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446385801 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446385801 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (431944557 / 1280000000 : ℝ)) (b := (864054617 / 2560000000 : ℝ)) (tl := (9785503531 / 10000000000 : ℝ)) (th := (2446385801 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785503531 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (431944557 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785503531 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785503531 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785503531 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446385801 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446385801 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (864054617 / 2560000000 : ℝ)) (b := (21605503 / 64000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892731851 / 5000000000 : ℝ)) (th := (2446375917 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (21605503 / 64000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892731851 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892731851 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892731851 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (864054617 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446375917 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446375917 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446375917 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (864054617 / 2560000000 : ℝ)) (b := (21605503 / 64000000 : ℝ)) (tl := (4892731851 / 5000000000 : ℝ)) (th := (2446375917 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892731851 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864054617 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892731851 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892731851 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892731851 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446375917 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446375917 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (216220533 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (432275563 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (864385623 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (21605503 / 64000000 : ℝ)) (b := (864385623 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (391416943 / 400000000 : ℝ)) (th := (61159149 / 62500000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (864385623 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (391416943 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391416943 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391416943 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (21605503 / 64000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (61159149 / 62500000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (61159149 / 62500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (61159149 / 62500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (21605503 / 64000000 : ℝ)) (b := (864385623 / 2560000000 : ℝ)) (tl := (391416943 / 400000000 : ℝ)) (th := (61159149 / 62500000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (391416943 / 400000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21605503 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391416943 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391416943 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (391416943 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (61159149 / 62500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (61159149 / 62500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (864385623 / 2560000000 : ℝ)) (b := (432275563 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785383141 / 10000000000 : ℝ)) (th := (4892711857 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (432275563 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785383141 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785383141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785383141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (864385623 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892711857 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892711857 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892711857 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (864385623 / 2560000000 : ℝ)) (b := (432275563 / 1280000000 : ℝ)) (tl := (9785383141 / 10000000000 : ℝ)) (th := (4892711857 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785383141 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864385623 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785383141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785383141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785383141 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892711857 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892711857 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (864716629 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (432275563 / 1280000000 : ℝ)) (b := (864716629 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2446335599 / 2500000000 : ℝ)) (th := (4892691641 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (864716629 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2446335599 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446335599 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446335599 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (432275563 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892691641 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892691641 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892691641 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (432275563 / 1280000000 : ℝ)) (b := (864716629 / 2560000000 : ℝ)) (tl := (2446335599 / 2500000000 : ℝ)) (th := (4892691641 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2446335599 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432275563 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446335599 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446335599 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2446335599 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892691641 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892691641 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (864716629 / 2560000000 : ℝ)) (b := (216220533 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (978530133 / 1000000000 : ℝ)) (th := (9785342537 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (216220533 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (978530133 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978530133 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978530133 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (864716629 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9785342537 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785342537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785342537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (864716629 / 2560000000 : ℝ)) (b := (216220533 / 640000000 : ℝ)) (tl := (978530133 / 1000000000 : ℝ)) (th := (9785342537 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978530133 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (864716629 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978530133 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978530133 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978530133 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9785342537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785342537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (432606569 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (173009527 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (216220533 / 640000000 : ℝ)) (b := (173009527 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892629969 / 5000000000 : ℝ)) (th := (9785301473 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (173009527 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892629969 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892629969 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892629969 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (216220533 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9785301473 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785301473 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785301473 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (216220533 / 640000000 : ℝ)) (b := (173009527 / 512000000 : ℝ)) (tl := (4892629969 / 5000000000 : ℝ)) (th := (9785301473 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892629969 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216220533 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892629969 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892629969 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892629969 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9785301473 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785301473 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (173009527 / 512000000 : ℝ)) (b := (432606569 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785218211 / 10000000000 : ℝ)) (th := (9785260081 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (432606569 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785218211 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785218211 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785218211 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (173009527 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9785260081 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785260081 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785260081 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (173009527 / 512000000 : ℝ)) (b := (432606569 / 1280000000 : ℝ)) (tl := (9785218211 / 10000000000 : ℝ)) (th := (9785260081 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785218211 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173009527 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785218211 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785218211 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785218211 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9785260081 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785260081 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (865378641 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (432606569 / 1280000000 : ℝ)) (b := (865378641 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489258807 / 500000000 : ℝ)) (th := (1957043671 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (865378641 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489258807 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489258807 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489258807 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (432606569 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957043671 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957043671 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957043671 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (432606569 / 1280000000 : ℝ)) (b := (865378641 / 2560000000 : ℝ)) (tl := (489258807 / 500000000 : ℝ)) (th := (1957043671 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489258807 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (432606569 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489258807 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489258807 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489258807 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957043671 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957043671 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (865378641 / 2560000000 : ℝ)) (b := (54096509 / 160000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785133719 / 10000000000 : ℝ)) (th := (4892588143 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (54096509 / 160000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785133719 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785133719 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785133719 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (865378641 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892588143 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892588143 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892588143 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (865378641 / 2560000000 : ℝ)) (b := (54096509 / 160000000 : ℝ)) (tl := (9785133719 / 10000000000 : ℝ)) (th := (4892588143 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785133719 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865378641 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785133719 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785133719 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785133719 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892588143 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892588143 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_16
    by_cases h2_8 : r ≤ (108358521 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (216551539 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (17317503 / 51200000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (865709647 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (54096509 / 160000000 : ℝ)) (b := (865709647 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9785090937 / 10000000000 : ℝ)) (th := (4892566933 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (865709647 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9785090937 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785090937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785090937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (54096509 / 160000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892566933 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892566933 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892566933 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (54096509 / 160000000 : ℝ)) (b := (865709647 / 2560000000 : ℝ)) (tl := (9785090937 / 10000000000 : ℝ)) (th := (4892566933 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9785090937 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54096509 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9785090937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785090937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9785090937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892566933 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892566933 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (865709647 / 2560000000 : ℝ)) (b := (17317503 / 51200000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1957009557 / 2000000000 : ℝ)) (th := (1957018217 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (17317503 / 51200000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1957009557 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957009557 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957009557 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (865709647 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957018217 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957018217 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957018217 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (865709647 / 2560000000 : ℝ)) (b := (17317503 / 51200000 : ℝ)) (tl := (1957009557 / 2000000000 : ℝ)) (th := (1957018217 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1957009557 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (865709647 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957009557 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957009557 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1957009557 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957018217 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957018217 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (866040653 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (17317503 / 51200000 : ℝ)) (b := (866040653 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1957000851 / 2000000000 : ℝ)) (th := (1957009587 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (866040653 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1957000851 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957000851 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957000851 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (17317503 / 51200000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1957009587 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957009587 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957009587 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (17317503 / 51200000 : ℝ)) (b := (866040653 / 2560000000 : ℝ)) (tl := (1957000851 / 2000000000 : ℝ)) (th := (1957009587 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1957000851 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (17317503 / 51200000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1957000851 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957000851 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1957000851 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1957009587 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1957009587 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (866040653 / 2560000000 : ℝ)) (b := (216551539 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (611560021 / 625000000 : ℝ)) (th := (4892502203 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (216551539 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (611560021 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (611560021 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611560021 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (866040653 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892502203 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892502203 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892502203 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (866040653 / 2560000000 : ℝ)) (b := (216551539 / 640000000 : ℝ)) (tl := (611560021 / 625000000 : ℝ)) (th := (4892502203 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (611560021 / 625000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866040653 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (611560021 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611560021 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (611560021 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892502203 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892502203 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (433268581 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (866371659 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (216551539 / 640000000 : ℝ)) (b := (866371659 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784916017 / 10000000000 : ℝ)) (th := (1223120061 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (866371659 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784916017 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784916017 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784916017 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (216551539 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1223120061 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1223120061 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223120061 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (216551539 / 640000000 : ℝ)) (b := (866371659 / 2560000000 : ℝ)) (tl := (9784916017 / 10000000000 : ℝ)) (th := (1223120061 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784916017 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (216551539 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784916017 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784916017 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784916017 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1223120061 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223120061 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (866371659 / 2560000000 : ℝ)) (b := (433268581 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1223108911 / 1250000000 : ℝ)) (th := (9784916171 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (433268581 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1223108911 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1223108911 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223108911 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (866371659 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784916171 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784916171 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784916171 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (866371659 / 2560000000 : ℝ)) (b := (433268581 / 1280000000 : ℝ)) (tl := (1223108911 / 1250000000 : ℝ)) (th := (9784916171 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1223108911 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (866371659 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1223108911 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1223108911 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1223108911 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784916171 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784916171 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (173340533 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (433268581 / 1280000000 : ℝ)) (b := (173340533 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892413069 / 5000000000 : ℝ)) (th := (9784871443 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (173340533 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892413069 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892413069 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892413069 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (433268581 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784871443 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784871443 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784871443 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (433268581 / 1280000000 : ℝ)) (b := (173340533 / 512000000 : ℝ)) (tl := (4892413069 / 5000000000 : ℝ)) (th := (9784871443 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892413069 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433268581 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892413069 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892413069 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892413069 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784871443 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784871443 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (173340533 / 512000000 : ℝ)) (b := (108358521 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892390277 / 5000000000 : ℝ)) (th := (4892413147 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (108358521 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892390277 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892390277 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892390277 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (173340533 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892413147 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892413147 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892413147 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (173340533 / 512000000 : ℝ)) (b := (108358521 / 320000000 : ℝ)) (tl := (4892390277 / 5000000000 : ℝ)) (th := (4892413147 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892390277 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173340533 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892390277 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892390277 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892390277 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892413147 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892413147 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (43376509 / 128000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (433599587 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (867033671 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (108358521 / 320000000 : ℝ)) (b := (867033671 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784734523 / 10000000000 : ℝ)) (th := (9784780711 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (867033671 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784734523 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784734523 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784734523 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (108358521 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784780711 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784780711 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784780711 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (108358521 / 320000000 : ℝ)) (b := (867033671 / 2560000000 : ℝ)) (tl := (9784734523 / 10000000000 : ℝ)) (th := (9784780711 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784734523 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108358521 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784734523 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784734523 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784734523 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784780711 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784780711 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (867033671 / 2560000000 : ℝ)) (b := (433599587 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892344017 / 5000000000 : ℝ)) (th := (4892367341 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (433599587 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892344017 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892344017 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892344017 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (867033671 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892367341 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892367341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892367341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (867033671 / 2560000000 : ℝ)) (b := (433599587 / 1280000000 : ℝ)) (tl := (4892344017 / 5000000000 : ℝ)) (th := (4892367341 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892344017 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867033671 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892344017 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892344017 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892344017 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892367341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892367341 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (867364677 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (433599587 / 1280000000 : ℝ)) (b := (867364677 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784641071 / 10000000000 : ℝ)) (th := (4892344097 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (867364677 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784641071 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784641071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784641071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (433599587 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892344097 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892344097 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892344097 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (433599587 / 1280000000 : ℝ)) (b := (867364677 / 2560000000 : ℝ)) (tl := (9784641071 / 10000000000 : ℝ)) (th := (4892344097 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784641071 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433599587 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784641071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784641071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784641071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892344097 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892344097 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (867364677 / 2560000000 : ℝ)) (b := (43376509 / 128000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784593621 / 10000000000 : ℝ)) (th := (9784641233 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (43376509 / 128000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784593621 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784593621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784593621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (867364677 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784641233 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784641233 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784641233 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (867364677 / 2560000000 : ℝ)) (b := (43376509 / 128000000 : ℝ)) (tl := (9784593621 / 10000000000 : ℝ)) (th := (9784641233 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784593621 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867364677 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784593621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784593621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784593621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784641233 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784641233 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (433930593 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (867695683 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (43376509 / 128000000 : ℝ)) (b := (867695683 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784545667 / 10000000000 : ℝ)) (th := (1956918757 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (867695683 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784545667 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784545667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784545667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (43376509 / 128000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1956918757 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956918757 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956918757 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (43376509 / 128000000 : ℝ)) (b := (867695683 / 2560000000 : ℝ)) (tl := (9784545667 / 10000000000 : ℝ)) (th := (1956918757 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784545667 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (43376509 / 128000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784545667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784545667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784545667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956918757 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956918757 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (867695683 / 2560000000 : ℝ)) (b := (433930593 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1956899439 / 2000000000 : ℝ)) (th := (9784545833 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (433930593 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1956899439 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956899439 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956899439 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (867695683 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784545833 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784545833 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784545833 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (867695683 / 2560000000 : ℝ)) (b := (433930593 / 1280000000 : ℝ)) (tl := (1956899439 / 2000000000 : ℝ)) (th := (9784545833 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1956899439 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (867695683 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956899439 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956899439 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956899439 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784545833 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784545833 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (868026689 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (433930593 / 1280000000 : ℝ)) (b := (868026689 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784448187 / 10000000000 : ℝ)) (th := (9784497363 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (868026689 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784448187 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784448187 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784448187 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (433930593 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784497363 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784497363 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784497363 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (433930593 / 1280000000 : ℝ)) (b := (868026689 / 2560000000 : ℝ)) (tl := (9784448187 / 10000000000 : ℝ)) (th := (9784497363 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784448187 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (433930593 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784448187 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784448187 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784448187 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784497363 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784497363 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (868026689 / 2560000000 : ℝ)) (b := (13565503 / 40000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (78275189 / 80000000 : ℝ)) (th := (2446112089 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (13565503 / 40000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (78275189 / 80000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (78275189 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (78275189 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (868026689 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446112089 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446112089 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446112089 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (868026689 / 2560000000 : ℝ)) (b := (13565503 / 40000000 : ℝ)) (tl := (78275189 / 80000000 : ℝ)) (th := (2446112089 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (78275189 / 80000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868026689 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (78275189 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (78275189 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (78275189 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446112089 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446112089 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

set_option maxHeartbeats 1600000 in
lemma cert_s2_q2_q3 {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (13565503 / 40000000 : ℝ) ≤ r) (hhi : r ≤ (27296509 / 80000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_16 : r ≤ (10885503 / 32000000 : ℝ)
  ·
    by_cases h2_8 : r ≤ (108689527 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (217213551 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (434261599 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (173671539 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (13565503 / 40000000 : ℝ)) (b := (173671539 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (978434849 / 1000000000 : ℝ)) (th := (2446099699 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (173671539 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (978434849 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978434849 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978434849 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (13565503 / 40000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2446099699 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2446099699 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446099699 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (13565503 / 40000000 : ℝ)) (b := (173671539 / 512000000 : ℝ)) (tl := (978434849 / 1000000000 : ℝ)) (th := (2446099699 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978434849 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (13565503 / 40000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978434849 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978434849 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978434849 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2446099699 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446099699 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (173671539 / 512000000 : ℝ)) (b := (434261599 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892148881 / 5000000000 : ℝ)) (th := (9784348663 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (434261599 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892148881 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892148881 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892148881 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (173671539 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784348663 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784348663 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784348663 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (173671539 / 512000000 : ℝ)) (b := (434261599 / 1280000000 : ℝ)) (tl := (4892148881 / 5000000000 : ℝ)) (th := (9784348663 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892148881 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (173671539 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892148881 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892148881 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892148881 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784348663 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784348663 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (868688701 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (434261599 / 1280000000 : ℝ)) (b := (868688701 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489212321 / 500000000 : ℝ)) (th := (9784297937 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (868688701 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489212321 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489212321 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489212321 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (434261599 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784297937 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784297937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784297937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (434261599 / 1280000000 : ℝ)) (b := (868688701 / 2560000000 : ℝ)) (tl := (489212321 / 500000000 : ℝ)) (th := (9784297937 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489212321 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434261599 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489212321 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489212321 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489212321 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784297937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784297937 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (868688701 / 2560000000 : ℝ)) (b := (217213551 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892097221 / 5000000000 : ℝ)) (th := (4892123299 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (217213551 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892097221 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892097221 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892097221 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (868688701 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4892123299 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892123299 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892123299 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (868688701 / 2560000000 : ℝ)) (b := (217213551 / 640000000 : ℝ)) (tl := (4892097221 / 5000000000 : ℝ)) (th := (4892123299 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892097221 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (868688701 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892097221 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892097221 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892097221 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4892123299 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892123299 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (86918521 / 256000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (869019707 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (217213551 / 640000000 : ℝ)) (b := (869019707 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892070901 / 5000000000 : ℝ)) (th := (9784194621 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (869019707 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892070901 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892070901 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892070901 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (217213551 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784194621 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784194621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784194621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (217213551 / 640000000 : ℝ)) (b := (869019707 / 2560000000 : ℝ)) (tl := (4892070901 / 5000000000 : ℝ)) (th := (9784194621 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892070901 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217213551 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892070901 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892070901 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892070901 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784194621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784194621 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (869019707 / 2560000000 : ℝ)) (b := (86918521 / 256000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9784088477 / 10000000000 : ℝ)) (th := (305754437 / 312500000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (86918521 / 256000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9784088477 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784088477 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784088477 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (869019707 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (305754437 / 312500000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (305754437 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305754437 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (869019707 / 2560000000 : ℝ)) (b := (86918521 / 256000000 : ℝ)) (tl := (9784088477 / 10000000000 : ℝ)) (th := (305754437 / 312500000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9784088477 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869019707 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784088477 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784088477 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9784088477 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (305754437 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (305754437 / 312500000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (869350713 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (86918521 / 256000000 : ℝ)) (b := (869350713 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4892017219 / 5000000000 : ℝ)) (th := (9784088661 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (869350713 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4892017219 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892017219 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892017219 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (86918521 / 256000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9784088661 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9784088661 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784088661 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (86918521 / 256000000 : ℝ)) (b := (869350713 / 2560000000 : ℝ)) (tl := (4892017219 / 5000000000 : ℝ)) (th := (9784088661 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892017219 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (86918521 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4892017219 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892017219 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892017219 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9784088661 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9784088661 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (869350713 / 2560000000 : ℝ)) (b := (108689527 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783979657 / 10000000000 : ℝ)) (th := (78272277 / 80000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (108689527 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783979657 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783979657 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783979657 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (869350713 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (78272277 / 80000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (78272277 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (78272277 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (869350713 / 2560000000 : ℝ)) (b := (108689527 / 320000000 : ℝ)) (tl := (9783979657 / 10000000000 : ℝ)) (th := (78272277 / 80000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783979657 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869350713 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783979657 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783979657 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783979657 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (78272277 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (78272277 / 80000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (217544557 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (434923611 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (869681719 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (108689527 / 320000000 : ℝ)) (b := (869681719 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4891962051 / 5000000000 : ℝ)) (th := (4891989923 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (869681719 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4891962051 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891962051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891962051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (108689527 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4891989923 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891989923 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891989923 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (108689527 / 320000000 : ℝ)) (b := (869681719 / 2560000000 : ℝ)) (tl := (4891962051 / 5000000000 : ℝ)) (th := (4891989923 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891962051 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (108689527 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891962051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891962051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891962051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891989923 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891989923 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (869681719 / 2560000000 : ℝ)) (b := (434923611 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489193387 / 500000000 : ℝ)) (th := (9783924293 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (434923611 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489193387 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489193387 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489193387 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (869681719 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783924293 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783924293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783924293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (869681719 / 2560000000 : ℝ)) (b := (434923611 / 1280000000 : ℝ)) (tl := (489193387 / 500000000 : ℝ)) (th := (9783924293 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489193387 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (869681719 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489193387 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489193387 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489193387 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783924293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783924293 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (34800509 / 102400000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (434923611 / 1280000000 : ℝ)) (b := (34800509 / 102400000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1956762107 / 2000000000 : ℝ)) (th := (4891933967 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (34800509 / 102400000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1956762107 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956762107 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956762107 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (434923611 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4891933967 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891933967 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891933967 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (434923611 / 1280000000 : ℝ)) (b := (34800509 / 102400000 : ℝ)) (tl := (1956762107 / 2000000000 : ℝ)) (th := (4891933967 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1956762107 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (434923611 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956762107 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956762107 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956762107 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891933967 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891933967 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (34800509 / 102400000 : ℝ)) (b := (217544557 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783752449 / 10000000000 : ℝ)) (th := (9783810733 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (217544557 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783752449 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783752449 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783752449 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (34800509 / 102400000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783810733 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783810733 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783810733 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (34800509 / 102400000 : ℝ)) (b := (217544557 / 640000000 : ℝ)) (tl := (9783752449 / 10000000000 : ℝ)) (th := (9783810733 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783752449 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34800509 / 102400000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783752449 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783752449 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783752449 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783810733 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783810733 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (435254617 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (870343731 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (217544557 / 640000000 : ℝ)) (b := (870343731 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (15287021 / 15625000 : ℝ)) (th := (195675053 / 200000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (870343731 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (15287021 / 15625000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (15287021 / 15625000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (15287021 / 15625000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (217544557 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (195675053 / 200000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (195675053 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195675053 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (217544557 / 640000000 : ℝ)) (b := (870343731 / 2560000000 : ℝ)) (tl := (15287021 / 15625000 : ℝ)) (th := (195675053 / 200000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (15287021 / 15625000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217544557 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (15287021 / 15625000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (15287021 / 15625000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (15287021 / 15625000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (195675053 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195675053 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (870343731 / 2560000000 : ℝ)) (b := (435254617 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1222954183 / 1250000000 : ℝ)) (th := (2445923411 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (435254617 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1222954183 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222954183 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222954183 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (870343731 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2445923411 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445923411 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445923411 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (870343731 / 2560000000 : ℝ)) (b := (435254617 / 1280000000 : ℝ)) (tl := (1222954183 / 1250000000 : ℝ)) (th := (2445923411 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1222954183 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870343731 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222954183 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222954183 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1222954183 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445923411 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445923411 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (870674737 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (435254617 / 1280000000 : ℝ)) (b := (870674737 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783572471 / 10000000000 : ℝ)) (th := (9783633671 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (870674737 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783572471 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783572471 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783572471 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (435254617 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783633671 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783633671 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783633671 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (435254617 / 1280000000 : ℝ)) (b := (870674737 / 2560000000 : ℝ)) (tl := (9783572471 / 10000000000 : ℝ)) (th := (9783633671 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783572471 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435254617 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783572471 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783572471 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783572471 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783633671 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783633671 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (870674737 / 2560000000 : ℝ)) (b := (10885503 / 32000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1222938801 / 1250000000 : ℝ)) (th := (9783572681 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (10885503 / 32000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1222938801 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222938801 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222938801 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (870674737 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783572681 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783572681 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783572681 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (870674737 / 2560000000 : ℝ)) (b := (10885503 / 32000000 : ℝ)) (tl := (1222938801 / 1250000000 : ℝ)) (th := (9783572681 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1222938801 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (870674737 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222938801 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222938801 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1222938801 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783572681 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783572681 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_16
    by_cases h2_8 : r ≤ (109020533 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (217875563 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (435585623 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (871005743 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (10885503 / 32000000 : ℝ)) (b := (871005743 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4891723609 / 5000000000 : ℝ)) (th := (4891755311 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (871005743 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4891723609 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891723609 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891723609 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (10885503 / 32000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4891755311 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891755311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891755311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (10885503 / 32000000 : ℝ)) (b := (871005743 / 2560000000 : ℝ)) (tl := (4891723609 / 5000000000 : ℝ)) (th := (4891755311 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891723609 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (10885503 / 32000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891723609 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891723609 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891723609 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891755311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891755311 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (871005743 / 2560000000 : ℝ)) (b := (435585623 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783382837 / 10000000000 : ℝ)) (th := (2445861859 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (435585623 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783382837 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783382837 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783382837 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (871005743 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2445861859 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445861859 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445861859 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (871005743 / 2560000000 : ℝ)) (b := (435585623 / 1280000000 : ℝ)) (tl := (9783382837 / 10000000000 : ℝ)) (th := (2445861859 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783382837 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871005743 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783382837 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783382837 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783382837 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445861859 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445861859 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (871336749 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (435585623 / 1280000000 : ℝ)) (b := (871336749 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2445829299 / 2500000000 : ℝ)) (th := (9783383059 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (871336749 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2445829299 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445829299 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445829299 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (435585623 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783383059 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783383059 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783383059 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (435585623 / 1280000000 : ℝ)) (b := (871336749 / 2560000000 : ℝ)) (tl := (2445829299 / 2500000000 : ℝ)) (th := (9783383059 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2445829299 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435585623 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445829299 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445829299 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2445829299 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783383059 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783383059 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (871336749 / 2560000000 : ℝ)) (b := (217875563 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783250219 / 10000000000 : ℝ)) (th := (9783317423 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (217875563 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783250219 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783250219 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783250219 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (871336749 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783317423 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783317423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783317423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (871336749 / 2560000000 : ℝ)) (b := (217875563 / 640000000 : ℝ)) (tl := (9783250219 / 10000000000 : ℝ)) (th := (9783317423 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783250219 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871336749 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783250219 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783250219 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783250219 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783317423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783317423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (435916629 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (174333551 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (217875563 / 640000000 : ℝ)) (b := (174333551 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783181821 / 10000000000 : ℝ)) (th := (195665009 / 200000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (174333551 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783181821 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783181821 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783181821 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (217875563 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (195665009 / 200000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (195665009 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195665009 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (217875563 / 640000000 : ℝ)) (b := (174333551 / 512000000 : ℝ)) (tl := (9783181821 / 10000000000 : ℝ)) (th := (195665009 / 200000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783181821 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (217875563 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783181821 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783181821 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783181821 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (195665009 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (195665009 / 200000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (174333551 / 512000000 : ℝ)) (b := (435916629 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9783111909 / 10000000000 : ℝ)) (th := (4891591029 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (435916629 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9783111909 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783111909 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783111909 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (174333551 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4891591029 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891591029 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891591029 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (174333551 / 512000000 : ℝ)) (b := (435916629 / 1280000000 : ℝ)) (tl := (9783111909 / 10000000000 : ℝ)) (th := (4891591029 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9783111909 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174333551 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783111909 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783111909 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9783111909 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891591029 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891591029 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (871998761 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (435916629 / 1280000000 : ℝ)) (b := (871998761 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4891520189 / 5000000000 : ℝ)) (th := (9783112151 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (871998761 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4891520189 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891520189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891520189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (435916629 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9783112151 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9783112151 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783112151 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (435916629 / 1280000000 : ℝ)) (b := (871998761 / 2560000000 : ℝ)) (tl := (4891520189 / 5000000000 : ℝ)) (th := (9783112151 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891520189 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (435916629 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891520189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891520189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891520189 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9783112151 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9783112151 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (871998761 / 2560000000 : ℝ)) (b := (109020533 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1222870889 / 1250000000 : ℝ)) (th := (4891520313 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (109020533 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1222870889 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222870889 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222870889 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (871998761 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4891520313 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891520313 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891520313 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (871998761 / 2560000000 : ℝ)) (b := (109020533 / 320000000 : ℝ)) (tl := (1222870889 / 1250000000 : ℝ)) (th := (4891520313 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1222870889 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (871998761 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1222870889 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1222870889 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1222870889 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4891520313 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891520313 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (218206569 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (87249527 / 256000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (872329767 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (109020533 / 320000000 : ℝ)) (b := (872329767 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9782891977 / 10000000000 : ℝ)) (th := (1956593473 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (872329767 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9782891977 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782891977 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782891977 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (109020533 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1956593473 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956593473 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956593473 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (109020533 / 320000000 : ℝ)) (b := (872329767 / 2560000000 : ℝ)) (tl := (9782891977 / 10000000000 : ℝ)) (th := (1956593473 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782891977 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109020533 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782891977 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782891977 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782891977 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956593473 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956593473 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (872329767 / 2560000000 : ℝ)) (b := (87249527 / 256000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (391312593 / 400000000 : ℝ)) (th := (9782892237 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (87249527 / 256000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (391312593 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391312593 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391312593 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (872329767 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782892237 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782892237 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782892237 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (872329767 / 2560000000 : ℝ)) (b := (87249527 / 256000000 : ℝ)) (tl := (391312593 / 400000000 : ℝ)) (th := (9782892237 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (391312593 / 400000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872329767 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391312593 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391312593 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (391312593 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782892237 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782892237 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (872660773 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (87249527 / 256000000 : ℝ)) (b := (872660773 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2445683871 / 2500000000 : ℝ)) (th := (2445703773 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (872660773 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2445683871 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445683871 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445683871 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (87249527 / 256000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2445703773 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445703773 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445703773 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (87249527 / 256000000 : ℝ)) (b := (872660773 / 2560000000 : ℝ)) (tl := (2445683871 / 2500000000 : ℝ)) (th := (2445703773 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2445683871 / 2500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87249527 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2445683871 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445683871 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (2445683871 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (2445703773 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2445703773 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (872660773 / 2560000000 : ℝ)) (b := (218206569 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (30570793 / 31250000 : ℝ)) (th := (9782735759 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (218206569 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (30570793 / 31250000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (30570793 / 31250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (30570793 / 31250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (872660773 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782735759 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782735759 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782735759 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (872660773 / 2560000000 : ℝ)) (b := (218206569 / 640000000 : ℝ)) (tl := (30570793 / 31250000 : ℝ)) (th := (9782735759 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (30570793 / 31250000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872660773 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (30570793 / 31250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (30570793 / 31250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (30570793 / 31250000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782735759 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782735759 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (436578641 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (872991779 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (218206569 / 640000000 : ℝ)) (b := (872991779 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9782569423 / 10000000000 : ℝ)) (th := (9782654043 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (872991779 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9782569423 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782569423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782569423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (218206569 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782654043 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782654043 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782654043 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (218206569 / 640000000 : ℝ)) (b := (872991779 / 2560000000 : ℝ)) (tl := (9782569423 / 10000000000 : ℝ)) (th := (9782654043 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782569423 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218206569 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782569423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782569423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782569423 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782654043 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782654043 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (872991779 / 2560000000 : ℝ)) (b := (436578641 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9782482207 / 10000000000 : ℝ)) (th := (1956513943 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (436578641 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9782482207 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782482207 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782482207 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (872991779 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1956513943 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956513943 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956513943 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (872991779 / 2560000000 : ℝ)) (b := (436578641 / 1280000000 : ℝ)) (tl := (9782482207 / 10000000000 : ℝ)) (th := (1956513943 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782482207 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (872991779 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782482207 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782482207 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782482207 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956513943 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956513943 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (174664557 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (436578641 / 1280000000 : ℝ)) (b := (174664557 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9782391799 / 10000000000 : ℝ)) (th := (978248251 / 1000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (174664557 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9782391799 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782391799 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782391799 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (436578641 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (978248251 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978248251 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978248251 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (436578641 / 1280000000 : ℝ)) (b := (174664557 / 512000000 : ℝ)) (tl := (9782391799 / 10000000000 : ℝ)) (th := (978248251 / 1000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9782391799 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436578641 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782391799 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782391799 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9782391799 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (978248251 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978248251 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (174664557 / 512000000 : ℝ)) (b := (27296509 / 80000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (489114891 / 500000000 : ℝ)) (th := (9782392113 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (27296509 / 80000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (489114891 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489114891 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489114891 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (174664557 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782392113 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782392113 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782392113 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (174664557 / 512000000 : ℝ)) (b := (27296509 / 80000000 : ℝ)) (tl := (489114891 / 500000000 : ℝ)) (th := (9782392113 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (489114891 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174664557 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (489114891 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (489114891 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (489114891 / 500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782392113 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782392113 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

set_option maxHeartbeats 1600000 in
lemma cert_s2_q3_r1lo {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (27296509 / 80000000 : ℝ) ≤ r) (hhi : r ≤ (6865503 / 20000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  by_cases h1_16 : r ≤ (875639827 / 2560000000 : ℝ)
  ·
    by_cases h2_8 : r ≤ (109351539 / 320000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (8741503 / 25600000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (436909647 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (873653791 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (27296509 / 80000000 : ℝ)) (b := (873653791 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4891099907 / 5000000000 : ℝ)) (th := (9782298147 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (873653791 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4891099907 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891099907 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891099907 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (27296509 / 80000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782298147 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782298147 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782298147 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (27296509 / 80000000 : ℝ)) (b := (873653791 / 2560000000 : ℝ)) (tl := (4891099907 / 5000000000 : ℝ)) (th := (9782298147 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4891099907 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (27296509 / 80000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4891099907 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4891099907 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4891099907 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782298147 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782298147 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (873653791 / 2560000000 : ℝ)) (b := (436909647 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1956419443 / 2000000000 : ℝ)) (th := (1956440031 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (436909647 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1956419443 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956419443 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956419443 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (873653791 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1956440031 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956440031 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956440031 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (873653791 / 2560000000 : ℝ)) (b := (436909647 / 1280000000 : ℝ)) (tl := (1956419443 / 2000000000 : ℝ)) (th := (1956440031 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1956419443 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873653791 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956419443 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956419443 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956419443 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956440031 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956440031 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (873984797 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (436909647 / 1280000000 : ℝ)) (b := (873984797 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4890994657 / 5000000000 : ℝ)) (th := (9782097573 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (873984797 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4890994657 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890994657 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890994657 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (436909647 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9782097573 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9782097573 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782097573 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (436909647 / 1280000000 : ℝ)) (b := (873984797 / 2560000000 : ℝ)) (tl := (4890994657 / 5000000000 : ℝ)) (th := (9782097573 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890994657 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (436909647 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890994657 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890994657 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890994657 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9782097573 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9782097573 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (873984797 / 2560000000 : ℝ)) (b := (8741503 / 25600000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4890937597 / 5000000000 : ℝ)) (th := (9781989691 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (8741503 / 25600000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4890937597 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890937597 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890937597 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (873984797 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9781989691 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9781989691 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781989691 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (873984797 / 2560000000 : ℝ)) (b := (8741503 / 25600000 : ℝ)) (tl := (4890937597 / 5000000000 : ℝ)) (th := (9781989691 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890937597 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (873984797 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890937597 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890937597 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890937597 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781989691 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781989691 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (437240653 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (874315803 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (8741503 / 25600000 : ℝ)) (b := (874315803 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4890876821 / 5000000000 : ℝ)) (th := (4890937797 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (874315803 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4890876821 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890876821 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890876821 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (8741503 / 25600000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4890937797 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890937797 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890937797 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (8741503 / 25600000 : ℝ)) (b := (874315803 / 2560000000 : ℝ)) (tl := (4890876821 / 5000000000 : ℝ)) (th := (4890937797 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890876821 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (8741503 / 25600000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890876821 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890876821 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890876821 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (4890937797 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890937797 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (874315803 / 2560000000 : ℝ)) (b := (437240653 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (978162299 / 1000000000 : ℝ)) (th := (9781754071 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (437240653 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (978162299 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978162299 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978162299 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (874315803 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9781754071 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9781754071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781754071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (874315803 / 2560000000 : ℝ)) (b := (437240653 / 1280000000 : ℝ)) (tl := (978162299 / 1000000000 : ℝ)) (th := (9781754071 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978162299 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874315803 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978162299 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978162299 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978162299 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781754071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781754071 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (874646809 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (437240653 / 1280000000 : ℝ)) (b := (874646809 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (978148083 / 1000000000 : ℝ)) (th := (9781623453 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (874646809 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (978148083 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978148083 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978148083 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (437240653 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9781623453 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9781623453 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781623453 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (437240653 / 1280000000 : ℝ)) (b := (874646809 / 2560000000 : ℝ)) (tl := (978148083 / 1000000000 : ℝ)) (th := (9781623453 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (978148083 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437240653 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (978148083 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (978148083 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (978148083 / 1000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781623453 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781623453 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (874646809 / 2560000000 : ℝ)) (b := (109351539 / 320000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4890661729 / 5000000000 : ℝ)) (th := (9781481337 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (109351539 / 320000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4890661729 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890661729 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890661729 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (874646809 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9781481337 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9781481337 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781481337 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (874646809 / 2560000000 : ℝ)) (b := (109351539 / 320000000 : ℝ)) (tl := (4890661729 / 5000000000 : ℝ)) (th := (9781481337 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890661729 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (874646809 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890661729 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890661729 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890661729 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781481337 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781481337 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (218868581 / 640000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (437571659 / 1280000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (174995563 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (109351539 / 320000000 : ℝ)) (b := (174995563 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4890572309 / 5000000000 : ℝ)) (th := (391252961 / 400000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (174995563 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4890572309 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890572309 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890572309 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (109351539 / 320000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (391252961 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391252961 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391252961 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (109351539 / 320000000 : ℝ)) (b := (174995563 / 512000000 : ℝ)) (tl := (4890572309 / 5000000000 : ℝ)) (th := (391252961 / 400000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4890572309 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (109351539 / 320000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890572309 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890572309 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4890572309 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (391252961 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391252961 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (174995563 / 512000000 : ℝ)) (b := (437571659 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9780932031 / 10000000000 : ℝ)) (th := (9781145273 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (437571659 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9780932031 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9780932031 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9780932031 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (174995563 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9781145273 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9781145273 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781145273 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (174995563 / 512000000 : ℝ)) (b := (437571659 / 1280000000 : ℝ)) (tl := (9780932031 / 10000000000 : ℝ)) (th := (9781145273 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9780932031 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (174995563 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9780932031 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9780932031 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9780932031 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9781145273 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9781145273 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (875308821 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (437571659 / 1280000000 : ℝ)) (b := (875308821 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1956130711 / 2000000000 : ℝ)) (th := (1956186567 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (875308821 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1956130711 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956130711 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956130711 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (437571659 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1956186567 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956186567 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956186567 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (437571659 / 1280000000 : ℝ)) (b := (875308821 / 2560000000 : ℝ)) (tl := (1956130711 / 2000000000 : ℝ)) (th := (1956186567 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1956130711 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (437571659 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (1956130711 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956130711 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (1956130711 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (1956186567 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1956186567 / 2000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (875308821 / 2560000000 : ℝ)) (b := (218868581 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1919282783 / 2000000000 : ℝ)) (th := (4890327351 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (218868581 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1919282783 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (1919282783 / 2000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1919282783 / 2000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (875308821 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4890327351 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (4890327351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890327351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (875308821 / 2560000000 : ℝ)) (b := (218868581 / 640000000 : ℝ)) (tl := (1919282783 / 2000000000 : ℝ)) (th := (4890327351 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1919282783 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875308821 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (1919282783 / 2000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1919282783 / 2000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (1919282783 / 2000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4890327351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4890327351 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (700478761 / 2048000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (1751114151 / 5120000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (218868581 / 640000000 : ℝ)) (b := (1751114151 / 5120000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (5154368523 / 10000000000 : ℝ)) (th := (9615678489 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1751114151 / 5120000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (5154368523 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (5154368523 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (5154368523 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (218868581 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9615678489 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (9615678489 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (9615678489 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (218868581 / 640000000 : ℝ)) (b := (1751114151 / 5120000000 : ℝ)) (tl := (5154368523 / 10000000000 : ℝ)) (th := (9615678489 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (5154368523 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (218868581 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (5154368523 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (5154368523 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (5154368523 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (9615678489 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (9615678489 / 10000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (1751114151 / 5120000000 : ℝ)) (b := (700478761 / 2048000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4008863561 / 10000000000 : ℝ)) (th := (65274283 / 125000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (700478761 / 2048000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4008863561 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (4008863561 / 10000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (4008863561 / 10000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (1751114151 / 5120000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (65274283 / 125000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg4 (x := (65274283 / 125000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (65274283 / 125000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (1751114151 / 5120000000 : ℝ)) (b := (700478761 / 2048000000 : ℝ)) (tl := (4008863561 / 10000000000 : ℝ)) (th := (65274283 / 125000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4008863561 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751114151 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (4008863561 / 10000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (4008863561 / 10000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), ZFf0_seg3 (x := (4008863561 / 10000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg4 (x := (65274283 / 125000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (65274283 / 125000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (7004953113 / 20480000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (700478761 / 2048000000 : ℝ)) (b := (7004953113 / 20480000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (200296987 / 500000000 : ℝ)) (th := (801790687 / 2000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (7004953113 / 20480000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (200296987 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (200296987 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (200296987 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (700478761 / 2048000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (801790687 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (801790687 / 2000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (801790687 / 2000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (700478761 / 2048000000 : ℝ)) (b := (7004953113 / 20480000000 : ℝ)) (tl := (200296987 / 500000000 : ℝ)) (th := (801790687 / 2000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (200296987 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (700478761 / 2048000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (200296987 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (200296987 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), ZFf0_seg3 (x := (200296987 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg3 (x := (801790687 / 2000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (801790687 / 2000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (7004953113 / 20480000000 : ℝ)) (b := (875639827 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (2001758111 / 5000000000 : ℝ)) (th := (250375699 / 625000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (875639827 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (2001758111 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (2001758111 / 5000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (2001758111 / 5000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (7004953113 / 20480000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (250375699 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (250375699 / 625000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (250375699 / 625000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (7004953113 / 20480000000 : ℝ)) (b := (875639827 / 2560000000 : ℝ)) (tl := (2001758111 / 5000000000 : ℝ)) (th := (250375699 / 625000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (2001758111 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (7004953113 / 20480000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (2001758111 / 5000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (2001758111 / 5000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), ZFf0_seg3 (x := (2001758111 / 5000000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg3 (x := (250375699 / 625000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (250375699 / 625000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  · push Not at h1_16
    by_cases h2_8 : r ≤ (438233671 / 1280000000 : ℝ)
    ·
      by_cases h3_4 : r ≤ (1751776163 / 5120000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (1751445157 / 5120000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (3502724811 / 10240000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (875639827 / 2560000000 : ℝ)) (b := (3502724811 / 10240000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3999483873 / 10000000000 : ℝ)) (th := (200178869 / 500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (3502724811 / 10240000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3999483873 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3999483873 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3999483873 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (875639827 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (200178869 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (200178869 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (200178869 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (875639827 / 2560000000 : ℝ)) (b := (3502724811 / 10240000000 : ℝ)) (tl := (3999483873 / 10000000000 : ℝ)) (th := (200178869 / 500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3999483873 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875639827 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3999483873 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3999483873 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3999483873 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg3 (x := (200178869 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (200178869 / 500000000 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3502724811 / 10240000000 : ℝ)) (b := (1751445157 / 5120000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3995734523 / 10000000000 : ℝ)) (th := (3999534543 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1751445157 / 5120000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3995734523 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3995734523 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3995734523 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3502724811 / 10240000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3999534543 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3999534543 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3999534543 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3502724811 / 10240000000 : ℝ)) (b := (1751445157 / 5120000000 : ℝ)) (tl := (3995734523 / 10000000000 : ℝ)) (th := (3999534543 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3995734523 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3502724811 / 10240000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3995734523 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3995734523 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3995734523 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3999534543 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3999534543 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (87580533 / 256000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (1751445157 / 5120000000 : ℝ)) (b := (87580533 / 256000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (797631461 / 2000000000 : ℝ)) (th := (499473191 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (87580533 / 256000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (797631461 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (797631461 / 2000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (797631461 / 2000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (1751445157 / 5120000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (499473191 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (499473191 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (499473191 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (1751445157 / 5120000000 : ℝ)) (b := (87580533 / 256000000 : ℝ)) (tl := (797631461 / 2000000000 : ℝ)) (th := (499473191 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (797631461 / 2000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751445157 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (797631461 / 2000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (797631461 / 2000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (797631461 / 2000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (499473191 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (499473191 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (87580533 / 256000000 : ℝ)) (b := (1751776163 / 5120000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (398047173 / 1000000000 : ℝ)) (th := (3988208999 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1751776163 / 5120000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (398047173 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (398047173 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (398047173 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (87580533 / 256000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3988208999 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3988208999 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3988208999 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (87580533 / 256000000 : ℝ)) (b := (1751776163 / 5120000000 : ℝ)) (tl := (398047173 / 1000000000 : ℝ)) (th := (3988208999 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (398047173 / 1000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (87580533 / 256000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (398047173 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (398047173 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (398047173 / 1000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3988208999 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3988208999 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (54758521 / 160000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (875970833 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (1751776163 / 5120000000 : ℝ)) (b := (875970833 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1986336561 / 5000000000 : ℝ)) (th := (1990262071 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (875970833 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1986336561 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1986336561 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1986336561 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (1751776163 / 5120000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1990262071 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1990262071 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1990262071 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (1751776163 / 5120000000 : ℝ)) (b := (875970833 / 2560000000 : ℝ)) (tl := (1986336561 / 5000000000 : ℝ)) (th := (1990262071 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1986336561 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1751776163 / 5120000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1986336561 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1986336561 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1986336561 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1990262071 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1990262071 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (875970833 / 2560000000 : ℝ)) (b := (54758521 / 160000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1978358163 / 5000000000 : ℝ)) (th := (993181571 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (54758521 / 160000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1978358163 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1978358163 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1978358163 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (875970833 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (993181571 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (993181571 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (993181571 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (875970833 / 2560000000 : ℝ)) (b := (54758521 / 160000000 : ℝ)) (tl := (1978358163 / 5000000000 : ℝ)) (th := (993181571 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1978358163 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (875970833 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1978358163 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1978358163 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1978358163 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (993181571 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (993181571 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (876301839 / 2560000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (54758521 / 160000000 : ℝ)) (b := (876301839 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3940241867 / 10000000000 : ℝ)) (th := (989192773 / 2500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (876301839 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3940241867 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3940241867 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3940241867 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (54758521 / 160000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (989192773 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (989192773 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (989192773 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (54758521 / 160000000 : ℝ)) (b := (876301839 / 2560000000 : ℝ)) (tl := (3940241867 / 10000000000 : ℝ)) (th := (989192773 / 2500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3940241867 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54758521 / 160000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3940241867 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3940241867 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3940241867 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (989192773 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (989192773 / 2500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (876301839 / 2560000000 : ℝ)) (b := (438233671 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3923197043 / 10000000000 : ℝ)) (th := (1970149197 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (438233671 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3923197043 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3923197043 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3923197043 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (876301839 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1970149197 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1970149197 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1970149197 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (876301839 / 2560000000 : ℝ)) (b := (438233671 / 1280000000 : ℝ)) (tl := (3923197043 / 10000000000 : ℝ)) (th := (1970149197 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3923197043 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (876301839 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3923197043 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3923197043 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3923197043 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1970149197 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1970149197 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    · push Not at h2_8
      by_cases h3_4 : r ≤ (21936509 / 64000000 : ℝ)
      ·
        by_cases h4_2 : r ≤ (219199587 / 640000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (175326569 / 512000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (438233671 / 1280000000 : ℝ)) (b := (175326569 / 512000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (61023743 / 156250000 : ℝ)) (th := (3923255517 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (175326569 / 512000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (61023743 / 156250000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (61023743 / 156250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (61023743 / 156250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (438233671 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3923255517 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3923255517 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3923255517 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (438233671 / 1280000000 : ℝ)) (b := (175326569 / 512000000 : ℝ)) (tl := (61023743 / 156250000 : ℝ)) (th := (3923255517 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (61023743 / 156250000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438233671 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (61023743 / 156250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (61023743 / 156250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (61023743 / 156250000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3923255517 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3923255517 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (175326569 / 512000000 : ℝ)) (b := (219199587 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3887134847 / 10000000000 : ℝ)) (th := (1952790097 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (219199587 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3887134847 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3887134847 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3887134847 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (175326569 / 512000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1952790097 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1952790097 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1952790097 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (175326569 / 512000000 : ℝ)) (b := (219199587 / 640000000 : ℝ)) (tl := (3887134847 / 10000000000 : ℝ)) (th := (1952790097 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3887134847 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (175326569 / 512000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3887134847 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3887134847 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3887134847 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1952790097 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1952790097 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (438564677 / 1280000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (219199587 / 640000000 : ℝ)) (b := (438564677 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1923930433 / 5000000000 : ℝ)) (th := (1943598961 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (438564677 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1923930433 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1923930433 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1923930433 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (219199587 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1943598961 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1943598961 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1943598961 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (219199587 / 640000000 : ℝ)) (b := (438564677 / 1280000000 : ℝ)) (tl := (1923930433 / 5000000000 : ℝ)) (th := (1943598961 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1923930433 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219199587 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1923930433 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1923930433 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1923930433 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1943598961 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1943598961 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (438564677 / 1280000000 : ℝ)) (b := (21936509 / 64000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (190217427 / 500000000 : ℝ)) (th := (192396493 / 500000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (21936509 / 64000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (190217427 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (190217427 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (190217427 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (438564677 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (192396493 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (192396493 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (192396493 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (438564677 / 1280000000 : ℝ)) (b := (21936509 / 64000000 : ℝ)) (tl := (190217427 / 500000000 : ℝ)) (th := (192396493 / 500000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (190217427 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438564677 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (190217427 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (190217427 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (190217427 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (192396493 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (192396493 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      · push Not at h3_4
        by_cases h4_2 : r ≤ (219530593 / 640000000 : ℝ)
        ·
          by_cases h5_1 : r ≤ (438895683 / 1280000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (21936509 / 64000000 : ℝ)) (b := (438895683 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (187743491 / 500000000 : ℝ)) (th := (3804425553 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (438895683 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (187743491 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (187743491 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (187743491 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (21936509 / 64000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3804425553 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3804425553 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3804425553 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (21936509 / 64000000 : ℝ)) (b := (438895683 / 1280000000 : ℝ)) (tl := (187743491 / 500000000 : ℝ)) (th := (3804425553 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (187743491 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (21936509 / 64000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (187743491 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (187743491 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (187743491 / 500000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3804425553 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3804425553 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (438895683 / 1280000000 : ℝ)) (b := (219530593 / 640000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (3696055339 / 10000000000 : ℝ)) (th := (1877479291 / 5000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (219530593 / 640000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (3696055339 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3696055339 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3696055339 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (438895683 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1877479291 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1877479291 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1877479291 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (438895683 / 1280000000 : ℝ)) (b := (219530593 / 640000000 : ℝ)) (tl := (3696055339 / 10000000000 : ℝ)) (th := (1877479291 / 5000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (3696055339 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (438895683 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3696055339 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3696055339 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (3696055339 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1877479291 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1877479291 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
        · push Not at h4_2
          by_cases h5_1 : r ≤ (439226689 / 1280000000 : ℝ)
          ·
            have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (219530593 / 640000000 : ℝ)) (b := (439226689 / 1280000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (452400821 / 1250000000 : ℝ)) (th := (3696163807 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (439226689 / 1280000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (452400821 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (452400821 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (452400821 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (219530593 / 640000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3696163807 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3696163807 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3696163807 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (219530593 / 640000000 : ℝ)) (b := (439226689 / 1280000000 : ℝ)) (tl := (452400821 / 1250000000 : ℝ)) (th := (3696163807 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (452400821 / 1250000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (219530593 / 640000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (452400821 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (452400821 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (452400821 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3696163807 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3696163807 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
          · push Not at h5_1
            by_cases h6_1 : r ≤ (878618881 / 2560000000 : ℝ)
            ·
              have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (439226689 / 1280000000 : ℝ)) (b := (878618881 / 2560000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (1782365111 / 5000000000 : ℝ)) (th := (3619359499 / 10000000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (878618881 / 2560000000 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (1782365111 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1782365111 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1782365111 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (439226689 / 1280000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (3619359499 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3619359499 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3619359499 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
              exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (439226689 / 1280000000 : ℝ)) (b := (878618881 / 2560000000 : ℝ)) (tl := (1782365111 / 5000000000 : ℝ)) (th := (3619359499 / 10000000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (1782365111 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (439226689 / 1280000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1782365111 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1782365111 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1782365111 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (3619359499 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3619359499 / 10000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
            · push Not at h6_1
              have htb := tTot_mem_of_upper (r₁ := r) (r₂ := r_fix) (a := (878618881 / 2560000000 : ℝ)) (b := (6865503 / 20000000 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (th := (445618247 / 1250000000 : ℝ)) (by linarith) (by linarith) hr_lo hr_hi h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (878618881 / 2560000000 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (445618247 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (445618247 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (445618247 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
              exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (878618881 / 2560000000 : ℝ)) (b := (6865503 / 20000000 : ℝ)) (tl := (34327515 / 100000000 : ℝ)) (th := (445618247 / 1250000000 : ℝ)) (by norm_num) (by linarith) (by linarith) h12 (by norm_num) htb.1 htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (34327515 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (878618881 / 2560000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (6865503 / 20000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (6865503 / 20000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (445618247 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (445618247 / 1250000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])



set_option maxHeartbeats 800000 in
lemma sign_s1_seg0_inc {r_fix x y : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ (149 / 500 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    by_cases h0 : r ≤ (149 / 1000 : ℝ)
    · have hbx_lo : (0 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (149 / 1000 : ℝ) := h0
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (0 : ℝ)) (b := (149 / 1000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4920812049 / 5000000000 : ℝ)) (th := (9857358377 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149 / 1000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4920812049 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4920812049 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4920812049 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (0 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9857358377 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (9857358377 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9857358377 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg0 (by linarith [hbx_hi, show (149 / 1000 : ℝ) ≤ k₁ by norm_num [k₁]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (4920812049 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (9857358377 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (0 : ℝ)) (b := (149 / 1000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4920812049 / 5000000000 : ℝ)) (th := (9857358377 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4920812049 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9857358377 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h0_gt : (149 / 1000 : ℝ) < r := lt_of_not_ge h0
    have hbx_lo : (149 / 1000 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (149 / 500 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149 / 1000 : ℝ)) (b := (149 / 500 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1964386537 / 2000000000 : ℝ)) (th := (1968325221 / 2000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149 / 500 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (1964386537 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (1964386537 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1964386537 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149 / 1000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1968325221 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (1968325221 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1968325221 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg0 (by linarith [hbx_hi, show (149 / 500 : ℝ) ≤ k₁ by norm_num [k₁]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (1964386537 / 2000000000 : ℝ) by norm_num], by linarith [htb.2, show (1968325221 / 2000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149 / 1000 : ℝ)) (b := (149 / 500 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1964386537 / 2000000000 : ℝ)) (th := (1968325221 / 2000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (1964386537 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1968325221 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg0 (x := (149 / 1000 : ℝ)) (by norm_num [k₁])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s1_seg1_inc {r_fix x y : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hx : (149 / 500 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (3 / 10 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    have hbx_lo : (149 / 500 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (3 / 10 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149 / 500 : ℝ)) (b := (3 / 10 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4910817209 / 5000000000 : ℝ)) (th := (9821934693 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (3 / 10 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4910817209 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg6 (x := (4910817209 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4910817209 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149 / 500 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9821934693 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (9821934693 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9821934693 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ (4100000 / 10919077 : ℝ) := by rw [f0_eq_seg1 (by linarith [hbx_lo, show k₁ ≤ (149 / 500 : ℝ) by norm_num [k₁]]) (by linarith [hbx_hi, show (3 / 10 : ℝ) ≤ k₂ by norm_num [k₂]])]; norm_num [k₁, k₂, h₀, h₁, s₁, M]; linarith [hbx_lo, hbx_hi]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (4910817209 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (9821934693 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149 / 500 : ℝ)) (b := (3 / 10 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4910817209 / 5000000000 : ℝ)) (th := (9821934693 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg6 (x := (4910817209 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9821934693 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s1_seg2_inc {r_fix x y : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hx : (3 / 10 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (1711 / 5000 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    by_cases h0 : r ≤ (3211 / 10000 : ℝ)
    · have hbx_lo : (3 / 10 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (3211 / 10000 : ℝ) := h0
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3 / 10 : ℝ)) (b := (3211 / 10000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (981839169 / 1000000000 : ℝ)) (th := (392865457 / 400000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (3211 / 10000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (981839169 / 1000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (981839169 / 1000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (981839169 / 1000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3 / 10 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (392865457 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg6 (x := (392865457 / 400000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (392865457 / 400000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (3 / 10 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (3211 / 10000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (981839169 / 1000000000 : ℝ) by norm_num], by linarith [htb.2, show (392865457 / 400000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3 / 10 : ℝ)) (b := (3211 / 10000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (981839169 / 1000000000 : ℝ)) (th := (392865457 / 400000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (981839169 / 1000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (392865457 / 400000000 : ℝ)) (by norm_num [k₆]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h0_gt : (3211 / 10000 : ℝ) < r := lt_of_not_ge h0
    by_cases h1 : r ≤ (6633 / 20000 : ℝ)
    · have hbx_lo : (3211 / 10000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (6633 / 20000 : ℝ) := h1
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3211 / 10000 : ℝ)) (b := (6633 / 20000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9816701911 / 10000000000 : ℝ)) (th := (4909196849 / 5000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (6633 / 20000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9816701911 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9816701911 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9816701911 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3211 / 10000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4909196849 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4909196849 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4909196849 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (3211 / 10000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (6633 / 20000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9816701911 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (4909196849 / 5000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3211 / 10000 : ℝ)) (b := (6633 / 20000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9816701911 / 10000000000 : ℝ)) (th := (4909196849 / 5000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9816701911 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4909196849 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (3211 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h1_gt : (6633 / 20000 : ℝ) < r := lt_of_not_ge h1
    by_cases h2 : r ≤ (13477 / 40000 : ℝ)
    · have hbx_lo : (6633 / 20000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (13477 / 40000 : ℝ) := h2
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (6633 / 20000 : ℝ)) (b := (13477 / 40000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9815839353 / 10000000000 : ℝ)) (th := (4908351959 / 5000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (13477 / 40000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9815839353 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9815839353 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9815839353 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (6633 / 20000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4908351959 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4908351959 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4908351959 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (6633 / 20000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (13477 / 40000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9815839353 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (4908351959 / 5000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (6633 / 20000 : ℝ)) (b := (13477 / 40000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9815839353 / 10000000000 : ℝ)) (th := (4908351959 / 5000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9815839353 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4908351959 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (6633 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h2_gt : (13477 / 40000 : ℝ) < r := lt_of_not_ge h2
    by_cases h3 : r ≤ (5433 / 16000 : ℝ)
    · have hbx_lo : (13477 / 40000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (5433 / 16000 : ℝ) := h3
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (13477 / 40000 : ℝ)) (b := (5433 / 16000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1963080717 / 2000000000 : ℝ)) (th := (9815841361 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (5433 / 16000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (1963080717 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1963080717 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1963080717 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (13477 / 40000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9815841361 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9815841361 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9815841361 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (13477 / 40000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (5433 / 16000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (1963080717 / 2000000000 : ℝ) by norm_num], by linarith [htb.2, show (9815841361 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (13477 / 40000 : ℝ)) (b := (5433 / 16000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1963080717 / 2000000000 : ℝ)) (th := (9815841361 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1963080717 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9815841361 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (13477 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h3_gt : (5433 / 16000 : ℝ) < r := lt_of_not_ge h3
    by_cases h4 : r ≤ (54541 / 160000 : ℝ)
    · have hbx_lo : (5433 / 16000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (54541 / 160000 : ℝ) := h4
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (5433 / 16000 : ℝ)) (b := (54541 / 160000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9815184569 / 10000000000 : ℝ)) (th := (1226925699 / 1250000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (54541 / 160000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9815184569 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9815184569 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9815184569 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (5433 / 16000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1226925699 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1226925699 / 1250000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1226925699 / 1250000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (5433 / 16000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (54541 / 160000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9815184569 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (1226925699 / 1250000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (5433 / 16000 : ℝ)) (b := (54541 / 160000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9815184569 / 10000000000 : ℝ)) (th := (1226925699 / 1250000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9815184569 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1226925699 / 1250000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (5433 / 16000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h4_gt : (54541 / 160000 : ℝ) < r := lt_of_not_ge h4
    have hbx_lo : (54541 / 160000 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (1711 / 5000 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (54541 / 160000 : ℝ)) (b := (1711 / 5000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4907482397 / 5000000000 : ℝ)) (th := (613449161 / 625000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1711 / 5000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4907482397 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (1711 / 5000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1711 / 5000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4907482397 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4907482397 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (54541 / 160000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (613449161 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (613449161 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (613449161 / 625000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (54541 / 160000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (1711 / 5000 : ℝ) ≤ k₃ by norm_num [k₃]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (4907482397 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (613449161 / 625000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (54541 / 160000 : ℝ)) (b := (1711 / 5000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4907482397 / 5000000000 : ℝ)) (th := (613449161 / 625000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg2 (x := (1711 / 5000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4907482397 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (613449161 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (54541 / 160000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s1_seg2_dec {r_fix x y : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hx : (3443 / 10000 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (2 / 5 : ℝ)) :
    R₁Ord f0 y r_fix (tTot y r_fix) ≤ R₁Ord f0 x r_fix (tTot x r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ foc1Val f0 r r_fix (tTot r r_fix) ≤ 0 := by
    intro r hr
    by_cases h0 : r ≤ (220909 / 640000 : ℝ)
    · have hbx_lo : (3443 / 10000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (220909 / 640000 : ℝ) := h0
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3443 / 10000 : ℝ)) (b := (220909 / 640000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9814466991 / 10000000000 : ℝ)) (th := (9814615259 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (220909 / 640000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9814466991 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814466991 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814466991 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3443 / 10000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9814615259 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (3443 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3443 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814615259 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814615259 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (3443 / 10000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (220909 / 640000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9814466991 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (9814615259 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3443 / 10000 : ℝ)) (b := (220909 / 640000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9814466991 / 10000000000 : ℝ)) (th := (9814615259 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (3443 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814615259 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814466991 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h0_gt : (220909 / 640000 : ℝ) < r := lt_of_not_ge h0
    by_cases h1 : r ≤ (110733 / 320000 : ℝ)
    · have hbx_lo : (220909 / 640000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (110733 / 320000 : ℝ) := h1
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (220909 / 640000 : ℝ)) (b := (110733 / 320000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9814320397 / 10000000000 : ℝ)) (th := (9814468999 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (110733 / 320000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9814320397 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814320397 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814320397 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (220909 / 640000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9814468999 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814468999 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814468999 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (220909 / 640000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (110733 / 320000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9814320397 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (9814468999 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (220909 / 640000 : ℝ)) (b := (110733 / 320000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9814320397 / 10000000000 : ℝ)) (th := (9814468999 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (220909 / 640000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9814468999 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9814320397 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h1_gt : (110733 / 320000 : ℝ) < r := lt_of_not_ge h1
    by_cases h2 : r ≤ (11129 / 32000 : ℝ)
    · have hbx_lo : (110733 / 320000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (11129 / 32000 : ℝ) := h2
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (110733 / 320000 : ℝ)) (b := (11129 / 32000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1962805241 / 2000000000 : ℝ)) (th := (1962864481 / 2000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (11129 / 32000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (1962805241 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1962805241 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1962805241 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (110733 / 320000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1962864481 / 2000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1962864481 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1962864481 / 2000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (110733 / 320000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (11129 / 32000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (1962805241 / 2000000000 : ℝ) by norm_num], by linarith [htb.2, show (1962864481 / 2000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (110733 / 320000 : ℝ)) (b := (11129 / 32000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (1962805241 / 2000000000 : ℝ)) (th := (1962864481 / 2000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (110733 / 320000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1962864481 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1962805241 / 2000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h2_gt : (11129 / 32000 : ℝ) < r := lt_of_not_ge h2
    by_cases h3 : r ≤ (28101 / 80000 : ℝ)
    · have hbx_lo : (11129 / 32000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (28101 / 80000 : ℝ) := h3
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (11129 / 32000 : ℝ)) (b := (28101 / 80000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (613339611 / 625000000 : ℝ)) (th := (2453507053 / 2500000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (28101 / 80000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (613339611 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (613339611 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (613339611 / 625000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (11129 / 32000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (2453507053 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (2453507053 / 2500000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (2453507053 / 2500000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (11129 / 32000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (28101 / 80000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (613339611 / 625000000 : ℝ) by norm_num], by linarith [htb.2, show (2453507053 / 2500000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (11129 / 32000 : ℝ)) (b := (28101 / 80000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (613339611 / 625000000 : ℝ)) (th := (2453507053 / 2500000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (11129 / 32000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (2453507053 / 2500000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (613339611 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h3_gt : (28101 / 80000 : ℝ) < r := lt_of_not_ge h3
    by_cases h4 : r ≤ (14329 / 40000 : ℝ)
    · have hbx_lo : (28101 / 80000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (14329 / 40000 : ℝ) := h4
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (28101 / 80000 : ℝ)) (b := (14329 / 40000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9812232569 / 10000000000 : ℝ)) (th := (1226679473 / 1250000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (14329 / 40000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9812232569 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9812232569 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9812232569 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (28101 / 80000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (1226679473 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1226679473 / 1250000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1226679473 / 1250000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (28101 / 80000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (14329 / 40000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9812232569 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (1226679473 / 1250000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (28101 / 80000 : ℝ)) (b := (14329 / 40000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9812232569 / 10000000000 : ℝ)) (th := (1226679473 / 1250000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (28101 / 80000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1226679473 / 1250000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9812232569 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h4_gt : (14329 / 40000 : ℝ) < r := lt_of_not_ge h4
    by_cases h5 : r ≤ (7443 / 20000 : ℝ)
    · have hbx_lo : (14329 / 40000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (7443 / 20000 : ℝ) := h5
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (14329 / 40000 : ℝ)) (b := (7443 / 20000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (392390531 / 400000000 : ℝ)) (th := (613264661 / 625000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (7443 / 20000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (392390531 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (392390531 / 400000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (392390531 / 400000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (14329 / 40000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (613264661 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (613264661 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (613264661 / 625000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (14329 / 40000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (7443 / 20000 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (392390531 / 400000000 : ℝ) by norm_num], by linarith [htb.2, show (613264661 / 625000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (14329 / 40000 : ℝ)) (b := (7443 / 20000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (392390531 / 400000000 : ℝ)) (th := (613264661 / 625000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (14329 / 40000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (613264661 / 625000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (392390531 / 400000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h5_gt : (7443 / 20000 : ℝ) < r := lt_of_not_ge h5
    have hbx_lo : (7443 / 20000 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (2 / 5 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (7443 / 20000 : ℝ)) (b := (2 / 5 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4902272399 / 5000000000 : ℝ)) (th := (9809765283 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (2 / 5 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4902272399 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (4902272399 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4902272399 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (7443 / 20000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9809765283 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9809765283 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9809765283 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : h₁ / M ≤ f0 r := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (7443 / 20000 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (2 / 5 : ℝ) ≤ k₃ by norm_num [k₃]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (4902272399 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (9809765283 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonpos_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (7443 / 20000 : ℝ)) (b := (2 / 5 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4902272399 / 5000000000 : ℝ)) (th := (9809765283 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg2 (x := (7443 / 20000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (9809765283 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4902272399 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg2 (x := (2 / 5 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_anti_of_foc1_nonpos (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s1_seg4_inc {r_fix x y : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hx : (201 / 500 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (117 / 250 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    by_cases h0 : r ≤ (87 / 200 : ℝ)
    · have hbx_lo : (201 / 500 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (87 / 200 : ℝ) := h0
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (201 / 500 : ℝ)) (b := (87 / 200 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9797329021 / 10000000000 : ℝ)) (th := (9804157189 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (87 / 200 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9797329021 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9797329021 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9797329021 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (201 / 500 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9804157189 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), Zf0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄]), G0_seg6 (x := (9804157189 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9804157189 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (201 / 500 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (87 / 200 : ℝ) ≤ k₅ by norm_num [k₅]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9797329021 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (9804157189 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (201 / 500 : ℝ)) (b := (87 / 200 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9797329021 / 10000000000 : ℝ)) (th := (9804157189 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9797329021 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg6 (x := (9804157189 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg3 (x := (201 / 500 : ℝ)) (by norm_num [k₃]) (by norm_num [k₄])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h0_gt : (87 / 200 : ℝ) < r := lt_of_not_ge h0
    by_cases h1 : r ≤ (903 / 2000 : ℝ)
    · have hbx_lo : (87 / 200 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (903 / 2000 : ℝ) := h1
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (87 / 200 : ℝ)) (b := (903 / 2000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9792682917 / 10000000000 : ℝ)) (th := (9797331029 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (903 / 2000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9792682917 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9792682917 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9792682917 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (87 / 200 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9797331029 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9797331029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9797331029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (87 / 200 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (903 / 2000 : ℝ) ≤ k₅ by norm_num [k₅]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9792682917 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (9797331029 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (87 / 200 : ℝ)) (b := (903 / 2000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9792682917 / 10000000000 : ℝ)) (th := (9797331029 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9792682917 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9797331029 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg4 (x := (87 / 200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h1_gt : (903 / 2000 : ℝ) < r := lt_of_not_ge h1
    by_cases h2 : r ≤ (1839 / 4000 : ℝ)
    · have hbx_lo : (903 / 2000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (1839 / 4000 : ℝ) := h2
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (903 / 2000 : ℝ)) (b := (1839 / 4000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9789455537 / 10000000000 : ℝ)) (th := (9792684929 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1839 / 4000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9789455537 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9789455537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9789455537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (903 / 2000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9792684929 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9792684929 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9792684929 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (903 / 2000 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (1839 / 4000 : ℝ) ≤ k₅ by norm_num [k₅]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9789455537 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (9792684929 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (903 / 2000 : ℝ)) (b := (1839 / 4000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9789455537 / 10000000000 : ℝ)) (th := (9792684929 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9789455537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9792684929 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg4 (x := (903 / 2000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h2_gt : (1839 / 4000 : ℝ) < r := lt_of_not_ge h2
    by_cases h3 : r ≤ (3711 / 8000 : ℝ)
    · have hbx_lo : (1839 / 4000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (3711 / 8000 : ℝ) := h3
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (1839 / 4000 : ℝ)) (b := (3711 / 8000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9787296083 / 10000000000 : ℝ)) (th := (611841097 / 625000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (3711 / 8000 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (9787296083 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9787296083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9787296083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (1839 / 4000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (611841097 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (611841097 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611841097 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (1839 / 4000 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (3711 / 8000 : ℝ) ≤ k₅ by norm_num [k₅]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (9787296083 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (611841097 / 625000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (1839 / 4000 : ℝ)) (b := (3711 / 8000 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (9787296083 / 10000000000 : ℝ)) (th := (611841097 / 625000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9787296083 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611841097 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg4 (x := (1839 / 4000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h3_gt : (3711 / 8000 : ℝ) < r := lt_of_not_ge h3
    by_cases h4 : r ≤ (1491 / 3200 : ℝ)
    · have hbx_lo : (3711 / 8000 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (1491 / 3200 : ℝ) := h4
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3711 / 8000 : ℝ)) (b := (1491 / 3200 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (2446479661 / 2500000000 : ℝ)) (th := (4893649051 / 5000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1491 / 3200 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (2446479661 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2446479661 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2446479661 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3711 / 8000 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (4893649051 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4893649051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893649051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (3711 / 8000 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (1491 / 3200 : ℝ) ≤ k₅ by norm_num [k₅]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (2446479661 / 2500000000 : ℝ) by norm_num], by linarith [htb.2, show (4893649051 / 5000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3711 / 8000 : ℝ)) (b := (1491 / 3200 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (2446479661 / 2500000000 : ℝ)) (th := (4893649051 / 5000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (2446479661 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4893649051 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg4 (x := (3711 / 8000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h4_gt : (1491 / 3200 : ℝ) < r := lt_of_not_ge h4
    have hbx_lo : (1491 / 3200 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (117 / 250 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (1491 / 3200 : ℝ)) (b := (117 / 250 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4892046307 / 5000000000 : ℝ)) (th := (9785920667 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (117 / 250 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4892046307 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4892046307 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892046307 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (1491 / 3200 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9785920667 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (9785920667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785920667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg4 (by linarith [hbx_lo, show k₄ ≤ (1491 / 3200 : ℝ) by norm_num [k₄]]) (by linarith [hbx_hi, show (117 / 250 : ℝ) ≤ k₅ by norm_num [k₅]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (46990493 / 100000000 : ℝ) ≤ (4892046307 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (9785920667 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (1491 / 3200 : ℝ)) (b := (117 / 250 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4892046307 / 5000000000 : ℝ)) (th := (9785920667 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4892046307 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9785920667 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg4 (x := (1491 / 3200 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s2_seg0_inc {r_fix x y : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ (149 / 500 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    have hbx_lo : (0 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (149 / 500 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (0 : ℝ)) (b := (149 / 500 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4898442431 / 5000000000 : ℝ)) (th := (4917225771 / 5000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (149 / 500 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4898442431 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg5 (x := (4898442431 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4898442431 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (0 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4917225771 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4917225771 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4917225771 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ h₀ / M := by rw [f0_eq_seg0 (by linarith [hbx_hi, show (149 / 500 : ℝ) ≤ k₁ by norm_num [k₁]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (34327536 / 100000000 : ℝ) ≤ (4898442431 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (4917225771 / 5000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (0 : ℝ)) (b := (149 / 500 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4898442431 / 5000000000 : ℝ)) (th := (4917225771 / 5000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg5 (x := (4898442431 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg6 (x := (4917225771 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s2_seg1_inc {r_fix x y : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hx : (149 / 500 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (3 / 10 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    have hbx_lo : (149 / 500 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (3 / 10 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (149 / 500 : ℝ)) (b := (3 / 10 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4898257773 / 5000000000 : ℝ)) (th := (9796886907 / 10000000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (3 / 10 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4898257773 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg5 (x := (4898257773 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4898257773 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (149 / 500 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9796886907 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁]), G0_seg5 (x := (9796886907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796886907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ (4100000 / 10919077 : ℝ) := by rw [f0_eq_seg1 (by linarith [hbx_lo, show k₁ ≤ (149 / 500 : ℝ) by norm_num [k₁]]) (by linarith [hbx_hi, show (3 / 10 : ℝ) ≤ k₂ by norm_num [k₂]])]; norm_num [k₁, k₂, h₀, h₁, s₁, M]; linarith [hbx_lo, hbx_hi]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (34327536 / 100000000 : ℝ) ≤ (4898257773 / 5000000000 : ℝ) by norm_num], by linarith [htb.2, show (9796886907 / 10000000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (149 / 500 : ℝ)) (b := (3 / 10 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4898257773 / 5000000000 : ℝ)) (th := (9796886907 / 10000000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg5 (x := (4898257773 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9796886907 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg0 (x := (149 / 500 : ℝ)) (by norm_num [k₁])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

set_option maxHeartbeats 800000 in
lemma sign_s2_seg2_inc {r_fix x y : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hx : (3 / 10 : ℝ) ≤ x) (hxy : x ≤ y) (hy : y ≤ (67 / 200 : ℝ)) :
    R₁Ord f0 x r_fix (tTot x r_fix) ≤ R₁Ord f0 y r_fix (tTot y r_fix) := by
  have hboth : ∀ r ∈ Icc x y, tTot r r_fix ∈ Ioo r_fix 1 ∧ 0 ≤ foc1Val f0 r r_fix (tTot r r_fix) := by
    intro r hr
    by_cases h0 : r ≤ (127 / 400 : ℝ)
    · have hbx_lo : (3 / 10 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (127 / 400 : ℝ) := h0
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (3 / 10 : ℝ)) (b := (127 / 400 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (612046337 / 625000000 : ℝ)) (th := (1224564699 / 1250000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (127 / 400 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (612046337 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (612046337 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (612046337 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (3 / 10 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (1224564699 / 1250000000 : ℝ)) (by norm_num) (by norm_num), G0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂]), G0_seg5 (x := (1224564699 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1224564699 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (3 / 10 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (127 / 400 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (34327536 / 100000000 : ℝ) ≤ (612046337 / 625000000 : ℝ) by norm_num], by linarith [htb.2, show (1224564699 / 1250000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (3 / 10 : ℝ)) (b := (127 / 400 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (612046337 / 625000000 : ℝ)) (th := (1224564699 / 1250000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (612046337 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (1224564699 / 1250000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg1 (x := (3 / 10 : ℝ)) (by norm_num [k₁]) (by norm_num [k₂])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h0_gt : (127 / 400 : ℝ) < r := lt_of_not_ge h0
    by_cases h1 : r ≤ (261 / 800 : ℝ)
    · have hbx_lo : (127 / 400 : ℝ) ≤ r := by linarith [hr.1]
      have hbx_hi : r ≤ (261 / 800 : ℝ) := h1
      have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (127 / 400 : ℝ)) (b := (261 / 800 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9790266351 / 10000000000 : ℝ)) (th := (2448185863 / 2500000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (261 / 800 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9790266351 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9790266351 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9790266351 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (127 / 400 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (2448185863 / 2500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (2448185863 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2448185863 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
      have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (127 / 400 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (261 / 800 : ℝ) ≤ k₃ by norm_num [k₃]])]
      refine ⟨⟨by linarith [htb.1, hr_hi, show (34327536 / 100000000 : ℝ) ≤ (9790266351 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (2448185863 / 2500000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
      refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (127 / 400 : ℝ)) (b := (261 / 800 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9790266351 / 10000000000 : ℝ)) (th := (2448185863 / 2500000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
      dsimp only; rw [G0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9790266351 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (2448185863 / 2500000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg2 (x := (127 / 400 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    have h1_gt : (261 / 800 : ℝ) < r := lt_of_not_ge h1
    have hbx_lo : (261 / 800 : ℝ) ≤ r := by linarith [hr.1]
    have hbx_hi : r ≤ (67 / 200 : ℝ) := by linarith [hr.2]
    have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (261 / 800 : ℝ)) (b := (67 / 200 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786874427 / 10000000000 : ℝ)) (th := (391610737 / 400000000 : ℝ)) hbx_lo hbx_hi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (67 / 200 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786874427 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786874427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786874427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (261 / 800 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (391610737 / 400000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (391610737 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391610737 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
    have hf : f0 r ≤ h₁ / M := by rw [f0_eq_seg2 (by linarith [hbx_lo, show k₂ ≤ (261 / 800 : ℝ) by norm_num [k₂]]) (by linarith [hbx_hi, show (67 / 200 : ℝ) ≤ k₃ by norm_num [k₃]])]
    refine ⟨⟨by linarith [htb.1, hr_hi, show (34327536 / 100000000 : ℝ) ≤ (9786874427 / 10000000000 : ℝ) by norm_num], by linarith [htb.2, show (391610737 / 400000000 : ℝ) ≤ 1 by norm_num]⟩, ?_⟩
    refine foc1_nonneg_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (261 / 800 : ℝ)) (b := (67 / 200 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786874427 / 10000000000 : ℝ)) (th := (391610737 / 400000000 : ℝ)) (by norm_num) hbx_lo hbx_hi (by norm_num) hr_lo hr_hi (by norm_num) htb.1.le htb.2.le (by norm_num) (by norm_num) hf (by norm_num [h₀, h₁, M]) ?_
    dsimp only; rw [G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786874427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (391610737 / 400000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg2 (x := (261 / 800 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₁Ord_mono_of_foc1_nonneg (by linarith) hxy (by linarith) (by linarith) (fun r hr => (hboth r hr).1) (fun r hr => (hboth r ⟨hr.1.le, hr.2.le⟩).2)

lemma cert_s1_zero {r r_fix : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (0 : ℝ) ≤ r) (hhi : r ≤ (1 / 100 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R1Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (0 : ℝ)) (b := (1 / 100 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (492820049 / 500000000 : ℝ)) (th := (9857357377 / 10000000000 : ℝ)) hlo hhi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1 / 100 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (492820049 / 500000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (492820049 / 500000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (492820049 / 500000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (0 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (9857357377 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (9857357377 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9857357377 / 10000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (0 : ℝ)) (b := (1 / 100 : ℝ)) (tl := (492820049 / 500000000 : ℝ)) (th := (9857357377 / 10000000000 : ℝ)) (by norm_num) hlo hhi h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (492820049 / 500000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), ZFf0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (492820049 / 500000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (492820049 / 500000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (492820049 / 500000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (9857357377 / 10000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (9857357377 / 10000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma cert_s1_468 {r r_fix : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (117 / 250 : ℝ) ≤ r) (hhi : r ≤ (117 / 250 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R1Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (117 / 250 : ℝ)) (b := (117 / 250 : ℝ)) (r2l := (46990490 / 100000000 : ℝ)) (r2h := (46990493 / 100000000 : ℝ)) (tl := (4892046807 / 5000000000 : ℝ)) (th := (611505853 / 625000000 : ℝ)) hlo hhi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (117 / 250 : ℝ)) (r₂ := (46990490 / 100000000 : ℝ)) (t := (4892046807 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4892046807 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892046807 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (117 / 250 : ℝ)) (r₂ := (46990493 / 100000000 : ℝ)) (t := (611505853 / 625000000 : ℝ)) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (117 / 250 : ℝ)) (b := (117 / 250 : ℝ)) (tl := (4892046807 / 5000000000 : ℝ)) (th := (611505853 / 625000000 : ℝ)) (by norm_num) hlo hhi h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4892046807 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (117 / 250 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg5 (x := (4892046807 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (4892046807 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (4892046807 / 5000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (611505853 / 625000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma cert_s2_zero {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (0 : ℝ) ≤ r) (hhi : r ≤ (1 / 100 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (0 : ℝ)) (b := (1 / 100 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (4916712243 / 5000000000 : ℝ)) (th := (4917225271 / 5000000000 : ℝ)) hlo hhi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (1 / 100 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (4916712243 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4916712243 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4916712243 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (0 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (4917225271 / 5000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4917225271 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4917225271 / 5000000000 : ℝ)) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (0 : ℝ)) (b := (1 / 100 : ℝ)) (tl := (4916712243 / 5000000000 : ℝ)) (th := (4917225271 / 5000000000 : ℝ)) (by norm_num) hlo hhi h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (4916712243 / 5000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), Zf0_seg0 (x := (0 : ℝ)) (by norm_num [k₁]), G0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), ZFf0_seg0 (x := (1 / 100 : ℝ)) (by norm_num [k₁]), G0_seg6 (x := (4916712243 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4916712243 / 5000000000 : ℝ)) (by norm_num [k₆]), ZFf0_seg6 (x := (4916712243 / 5000000000 : ℝ)) (by norm_num [k₆]), G0_seg6 (x := (4917225271 / 5000000000 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (4917225271 / 5000000000 : ℝ)) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma cert_s2_335 {r r_fix : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (67 / 200 : ℝ) ≤ r) (hhi : r ≤ (67 / 200 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have htb := tTot_mem_of_endpoints (r₁ := r) (r₂ := r_fix) (a := (67 / 200 : ℝ)) (b := (67 / 200 : ℝ)) (r2l := (34327515 / 100000000 : ℝ)) (r2h := (34327536 / 100000000 : ℝ)) (tl := (9786875427 / 10000000000 : ℝ)) (th := (9786875537 / 10000000000 : ℝ)) hlo hhi hr_lo hr_hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [indiff_f0 (r₁ := (67 / 200 : ℝ)) (r₂ := (34327515 / 100000000 : ℝ)) (t := (9786875427 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786875427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]) (by rw [indiff_f0 (r₁ := (67 / 200 : ℝ)) (r₂ := (34327536 / 100000000 : ℝ)) (t := (9786875537 / 10000000000 : ℝ)) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])
  exact R₁Ord_ub_of_box (r₁ := r) (r₂ := r_fix) (t := tTot r r_fix) (a := (67 / 200 : ℝ)) (b := (67 / 200 : ℝ)) (tl := (9786875427 / 10000000000 : ℝ)) (th := (9786875537 / 10000000000 : ℝ)) (by norm_num) hlo hhi h12 (by norm_num) htb.1.le htb.2.le (by norm_num) (by dsimp only; rw [intZ1mFf_f0 (x := (9786875427 / 10000000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (67 / 200 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg5 (x := (9786875427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), ZFf0_seg5 (x := (9786875427 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), G0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), Zf0_seg5 (x := (9786875537 / 10000000000 : ℝ)) (by norm_num [k₅]) (by norm_num [k₆]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma R₁Ord_ub_diag {r₁ r₂ t a b th bound : ℝ}
    (ha_0 : 0 ≤ a) (ha : a ≤ r₁) (hb : r₁ ≤ b) (hb_1 : b ≤ 1) (h12 : r₁ < r₂)
    (hr1_t : r₁ ≤ t) (hth : t ≤ th) (hth_1 : th ≤ 1)
    (hbase :
      let F_lo := G0 a / M; let F_hi := G0 b / M
      let p_lo := 1 - G0 th / M; let p_hi := 1 - F_lo
      let q_lo := F_lo + p_lo / 2; let q_hi := F_hi + p_hi / 2
      2 * (1 - q_lo) * q_hi * b +
      2 * ((1 - p_lo / 2) * ((Zf0 th - Zf0 a) / M)) +
      (1 / 2 : ℝ) * ((Zf0 1 - Zf0 a) / M - (ZFf0 1 - ZFf0 th) / (M * M)) ≤ bound) :
    R₁Ord f0 r₁ r₂ t ≤ bound := by
  have hr1_Icc : r₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hF_lo : G0 a / M ≤ G0 r₁ / M := div_le_div_of_nonneg_right (G0_mono_on ha_0 ha (by linarith)) M_pos.le
  have hF_hi : G0 r₁ / M ≤ G0 b / M := div_le_div_of_nonneg_right (G0_mono_on hr1_Icc.1 hb (by linarith)) M_pos.le
  have hG_t_lo : G0 a / M ≤ G0 t / M := div_le_div_of_nonneg_right (G0_mono_on ha_0 (by linarith) ht_Icc.2) M_pos.le
  have hG_t_hi : G0 t / M ≤ G0 th / M := div_le_div_of_nonneg_right (G0_mono_on ht_Icc.1 hth hth_1) M_pos.le
  have hp_lo : 1 - G0 th / M ≤ 1 - G0 t / M := by linarith
  have hp_hi : 1 - G0 t / M ≤ 1 - G0 a / M := by linarith
  have hF_lo_nn : 0 ≤ G0 a / M := div_nonneg (G0_nonneg ⟨ha_0, by linarith⟩) M_pos.le
  have hG_th_le : G0 th / M ≤ 1 := (div_le_one M_pos).mpr (G0_le_M ⟨by linarith, hth_1⟩)
  have hp_lo_nn : 0 ≤ 1 - G0 th / M := by linarith
  have hq_hi_nn : 0 ≤ G0 b / M + (1 - G0 a / M) / 2 := by linarith
  have h1mq_lo_nn : 0 ≤ 1 - (G0 a / M + (1 - G0 th / M) / 2) := by
    have : G0 a / M ≤ G0 th / M := div_le_div_of_nonneg_right (G0_mono_on ha_0 (by linarith) hth_1) M_pos.le
    linarith
  have h1mq_hi : 1 - (cdf f0 r₁ + (1 - cdf f0 t) / 2) ≤ 1 - (G0 a / M + (1 - G0 th / M) / 2) := by
    rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc]; linarith
  have hq_le : cdf f0 r₁ + (1 - cdf f0 t) / 2 ≤ G0 b / M + (1 - G0 a / M) / 2 := by
    rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc]; linarith
  have h1mq_nn : 0 ≤ 1 - (cdf f0 r₁ + (1 - cdf f0 t) / 2) := by
    have h1 : G0 r₁ / M ≤ G0 t / M := div_le_div_of_nonneg_right (G0_mono_on hr1_Icc.1 hr1_t ht_Icc.2) M_pos.le
    have h2 : G0 t / M ≤ 1 := (div_le_one M_pos).mpr (G0_le_M ht_Icc)
    rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc]; linarith
  have hq_nn : 0 ≤ cdf f0 r₁ + (1 - cdf f0 t) / 2 := by
    have h1 : 0 ≤ G0 r₁ / M := div_nonneg (G0_nonneg hr1_Icc) M_pos.le
    have h2 : G0 t / M ≤ 1 := (div_le_one M_pos).mpr (G0_le_M ht_Icc)
    rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc]; linarith
  have ht1 : 2 * (1 - (cdf f0 r₁ + (1 - cdf f0 t) / 2)) * (cdf f0 r₁ + (1 - cdf f0 t) / 2) * r₁ ≤
      2 * (1 - (G0 a / M + (1 - G0 th / M) / 2)) * (G0 b / M + (1 - G0 a / M) / 2) * b := by
    have m1 : (1 - (cdf f0 r₁ + (1 - cdf f0 t) / 2)) * (cdf f0 r₁ + (1 - cdf f0 t) / 2) ≤
        (1 - (G0 a / M + (1 - G0 th / M) / 2)) * (G0 b / M + (1 - G0 a / M) / 2) :=
      mul_le_mul h1mq_hi hq_le hq_nn h1mq_lo_nn
    have m2 := mul_le_mul m1 hb hr1_Icc.1 (mul_nonneg h1mq_lo_nn hq_hi_nn)
    linarith
  have ht2 : 2 * ((1 - (1 - G0 t / M) / 2) * ((Zf0 t - Zf0 r₁) / M) - (ZFf0 t - ZFf0 r₁) / (M * M)) ≤
      2 * ((1 - (1 - G0 th / M) / 2) * ((Zf0 th - Zf0 a) / M)) := by
    have hI_pos : 0 ≤ (Zf0 t - Zf0 r₁) / M := by
      rw [← intZf_f0 hr1_Icc ht_Icc]
      exact intervalIntegral.integral_nonneg hr1_t (fun z hz => mul_nonneg (by linarith [hr1_Icc.1, hz.1]) (f0_pos z).le)
    have hI_le : (Zf0 t - Zf0 r₁) / M ≤ (Zf0 th - Zf0 a) / M :=
      div_le_div_of_nonneg_right (by linarith [Zf0_mono_on ht_Icc.1 hth hth_1, Zf0_mono_on ha_0 ha hr1_Icc.2]) M_pos.le
    have hZF_nn : 0 ≤ (ZFf0 t - ZFf0 r₁) / (M * M) :=
      div_nonneg (by linarith [ZFf0_mono_on hr1_Icc.1 hr1_t ht_Icc.2]) (mul_pos M_pos M_pos).le
    have hc_le : 1 - (1 - G0 t / M) / 2 ≤ 1 - (1 - G0 th / M) / 2 := by linarith
    have m1 := mul_le_mul hc_le hI_le hI_pos (by linarith)
    linarith
  have ht3 : (1 / 2 : ℝ) * ((Zf0 1 - Zf0 t) / M - (ZFf0 1 - ZFf0 t) / (M * M)) ≤
      (1 / 2 : ℝ) * ((Zf0 1 - Zf0 a) / M - (ZFf0 1 - ZFf0 th) / (M * M)) := by
    have hZ : Zf0 1 - Zf0 t ≤ Zf0 1 - Zf0 a := by linarith [Zf0_mono_on ha_0 (by linarith) ht_Icc.2]
    have hZF : ZFf0 1 - ZFf0 th ≤ ZFf0 1 - ZFf0 t := by linarith [ZFf0_mono_on ht_Icc.1 hth hth_1]
    have d1 := div_le_div_of_nonneg_right hZ M_pos.le
    have d2 := div_le_div_of_nonneg_right hZF (mul_pos M_pos M_pos).le
    linarith
  rw [R₁Ord_f0_lt hr1_Icc h12 ht_Icc]
  rw [cdf_f0 r₁ hr1_Icc, cdf_f0 t ht_Icc] at ht1
  dsimp only at hbase ⊢
  linarith

lemma tTot_mem_Ico_of_pos {r₁ r₂ th : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ < r₂) (hr2 : r₂ < 1)
    (hth_lo : r₂ ≤ th) (hth_1 : th ≤ 1) (hg : 0 < indiff f0 r₁ r₂ th) :
    tTot r₁ r₂ ∈ Ico r₂ th := by
  rw [tTot_eq h0 h12.le hr2.le]
  have hlt := cutoff_lt_of_indiff_pos validDensity_f0 h0 h12 hr2 ⟨by linarith, hth_1⟩ hg
  have hs := cutoffOf_spec validDensity_f0 h0 h12.le hr2.le
  unfold IsCutoff at hs; rw [ite_eq_right h12.ne, ite_eq_right hr2.ne] at hs
  refine ⟨?_, hlt⟩
  rcases hs with ⟨hm, _⟩ | ⟨he, _⟩
  · exact hm.1.le
  · linarith [he, hr2]

lemma cert_s1_box_lo {r r_fix : ℝ} (_hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (hlo : (46990490 / 100000000 : ℝ) ≤ r) (hhi : r ≤ (46990493 / 100000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R1Lb := by
  have hg : 0 < indiff f0 r r_fix (488347511 / 1000000000 : ℝ) := by
    have h1 := indiff_mono_r1 (by norm_num) hlo (by linarith) ⟨by norm_num, by norm_num⟩ (r₂ := r_fix) (t := (488347511 / 1000000000 : ℝ))
    have h2 := indiff_anti_r2 hr_hi ⟨by norm_num, by norm_num⟩ (r₁ := (46990490 / 100000000 : ℝ)) (t := (488347511 / 1000000000 : ℝ))
    have h3 : 0 < indiff f0 (46990490 / 100000000 : ℝ) (46990493 / 100000000 : ℝ) (488347511 / 1000000000 : ℝ) := by
      rw [indiff_f0 (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]
      norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    linarith
  have htb := tTot_mem_Ico_of_pos (by linarith) h12 (by linarith) (by linarith) (by norm_num) hg
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  exact R₁Ord_ub_diag (a := (46990490 / 100000000 : ℝ)) (b := (46990493 / 100000000 : ℝ)) (th := (488347511 / 1000000000 : ℝ))
    (by norm_num) hlo hhi (by norm_num) h12 (by linarith [htb.1]) htb.2.le (by norm_num)
    (by dsimp only; rw [G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (46990493 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma cert_s1_box_hi {r_fix r : ℝ} (hr_lo : (46990490 / 100000000 : ℝ) ≤ r_fix) (_hr_hi : r_fix ≤ (46990493 / 100000000 : ℝ))
    (_hlo : (46990490 / 100000000 : ℝ) ≤ r) (hhi : r ≤ (46990493 / 100000000 : ℝ)) (h12 : r_fix < r) :
    R₂Ord f0 r_fix r (tTot r_fix r) ≤ R1Lb := by
  have hg : 0 < indiff f0 r_fix r (488347511 / 1000000000 : ℝ) := by
    have h1 := indiff_mono_r1 (by norm_num) hr_lo (by linarith) ⟨by norm_num, by norm_num⟩ (r₂ := r) (t := (488347511 / 1000000000 : ℝ))
    have h2 := indiff_anti_r2 hhi ⟨by norm_num, by norm_num⟩ (r₁ := (46990490 / 100000000 : ℝ)) (t := (488347511 / 1000000000 : ℝ))
    have h3 : 0 < indiff f0 (46990490 / 100000000 : ℝ) (46990493 / 100000000 : ℝ) (488347511 / 1000000000 : ℝ) := by
      rw [indiff_f0 (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]
      norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    linarith
  have htb := tTot_mem_Ico_of_pos (by linarith) h12 (by linarith) (by linarith) (by norm_num) hg
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have hGtl : 0 ≤ 1 - G0 (46990490 / 100000000 : ℝ) / M := by rw [G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  have hGth : 0 ≤ 1 - (1 - G0 (488347511 / 1000000000 : ℝ) / M) / 2 := by rw [G0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg hGtl hGth)
  have hbase' : (1 - G0 (46990490 / 100000000 : ℝ) / M) * (1 - (1 - G0 (488347511 / 1000000000 : ℝ) / M) / 2) * (46990493 / 100000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (46990490 / 100000000 : ℝ) 1 ≤ R1Lb := by
    rw [intZ1mFf_f0 (x := (46990490 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), Zf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), ZFf0_seg4 (x := (46990490 / 100000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), G0_seg4 (x := (488347511 / 1000000000 : ℝ)) (by norm_num [k₄]) (by norm_num [k₅]), hZ1m, hZF1m]
    norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (46990490 / 100000000 : ℝ)) (tHi := (488347511 / 1000000000 : ℝ)) (bound := R1Lb) h12 (by linarith) (by norm_num) (by linarith [htb.1]) htb.2.le (by norm_num) (by linarith)

lemma cert_s2_box_lo {r r_fix : ℝ} (_hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (hlo : (34327515 / 100000000 : ℝ) ≤ r) (hhi : r ≤ (34327536 / 100000000 : ℝ)) (h12 : r < r_fix) :
    R₁Ord f0 r r_fix (tTot r r_fix) ≤ R2Lb := by
  have hg : 0 < indiff f0 r r_fix (1720146497 / 5000000000 : ℝ) := by
    have h1 := indiff_mono_r1 (by norm_num) hlo (by linarith) ⟨by norm_num, by norm_num⟩ (r₂ := r_fix) (t := (1720146497 / 5000000000 : ℝ))
    have h2 := indiff_anti_r2 hr_hi ⟨by norm_num, by norm_num⟩ (r₁ := (34327515 / 100000000 : ℝ)) (t := (1720146497 / 5000000000 : ℝ))
    have h3 : 0 < indiff f0 (34327515 / 100000000 : ℝ) (34327536 / 100000000 : ℝ) (1720146497 / 5000000000 : ℝ) := by
      rw [indiff_f0 (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]
      norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    linarith
  have htb := tTot_mem_Ico_of_pos (by linarith) h12 (by linarith) (by linarith) (by norm_num) hg
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  exact R₁Ord_ub_diag (a := (34327515 / 100000000 : ℝ)) (b := (34327536 / 100000000 : ℝ)) (th := (1720146497 / 5000000000 : ℝ))
    (by norm_num) hlo hhi (by norm_num) h12 (by linarith [htb.1]) htb.2.le (by norm_num)
    (by dsimp only; rw [G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (34327536 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb])

lemma cert_s2_box_hi {r_fix r : ℝ} (hr_lo : (34327515 / 100000000 : ℝ) ≤ r_fix) (_hr_hi : r_fix ≤ (34327536 / 100000000 : ℝ))
    (_hlo : (34327515 / 100000000 : ℝ) ≤ r) (hhi : r ≤ (34327536 / 100000000 : ℝ)) (h12 : r_fix < r) :
    R₂Ord f0 r_fix r (tTot r_fix r) ≤ R2Lb := by
  have hg : 0 < indiff f0 r_fix r (1720146497 / 5000000000 : ℝ) := by
    have h1 := indiff_mono_r1 (by norm_num) hr_lo (by linarith) ⟨by norm_num, by norm_num⟩ (r₂ := r) (t := (1720146497 / 5000000000 : ℝ))
    have h2 := indiff_anti_r2 hhi ⟨by norm_num, by norm_num⟩ (r₁ := (34327515 / 100000000 : ℝ)) (t := (1720146497 / 5000000000 : ℝ))
    have h3 : 0 < indiff f0 (34327515 / 100000000 : ℝ) (34327536 / 100000000 : ℝ) (1720146497 / 5000000000 : ℝ) := by
      rw [indiff_f0 (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]
      norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    linarith
  have htb := tTot_mem_Ico_of_pos (by linarith) h12 (by linarith) (by linarith) (by norm_num) hg
  have hZ1m : Zf0 1 = 15804720281 / 15000000000 := by rw [Zf0_seg6 (by norm_num [k₆])]; norm_num [k₆, h₂]
  have hZF1m : ZFf0 1 = 27715073738540093 / 46875000000000000 := by rw [ZFf0_seg6 (by norm_num [k₆])]; norm_num [zFfSeg, k₆, h₂]
  have hGtl : 0 ≤ 1 - G0 (34327515 / 100000000 : ℝ) / M := by rw [G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  have hGth : 0 ≤ 1 - (1 - G0 (1720146497 / 5000000000 : ℝ) / M) / 2 := by rw [G0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃])]; norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  have hmul := mul_le_mul_of_nonneg_left hhi (mul_nonneg hGtl hGth)
  have hbase' : (1 - G0 (34327515 / 100000000 : ℝ) / M) * (1 - (1 - G0 (1720146497 / 5000000000 : ℝ) / M) / 2) * (34327536 / 100000000 : ℝ) + (1 / 2 : ℝ) * intZ1mFf f0 (34327515 / 100000000 : ℝ) 1 ≤ R2Lb := by
    rw [intZ1mFf_f0 (x := (34327515 / 100000000 : ℝ)) (y := 1) (by norm_num) (by norm_num), G0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), ZFf0_seg2 (x := (34327515 / 100000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg2 (x := (1720146497 / 5000000000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), hZ1m, hZF1m]
    norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
  exact R₂Ord_ub_of_t (r₁ := r_fix) (r₂ := r) (t := tTot r_fix r) (tLo := (34327515 / 100000000 : ℝ)) (tHi := (1720146497 / 5000000000 : ℝ)) (bound := R2Lb) h12 (by linarith) (by norm_num) (by linarith [htb.1]) htb.2.le (by norm_num) (by linarith)

/-- **Disproof of Virág (2010), p. 253, footnote 11.**
For the continuous, strictly positive piecewise-linear density `f0` on `[0, 1]`,
there exists an asymmetric pure-strategy Nash equilibrium `(r₁, r₂)` with `r₁ < r₂`
in the two-seller competing second-price auctions game (global best responses over
all reserve prices in `[0, 1]`, including ties and shut-out reserves). -/
theorem asym_psne_exists : ∃ r₁ r₂, IsAsymPSNE f0 r₁ r₂ := by
  obtain ⟨r₁, r₂, t, hr1, hr2, ht, hcut, hfoc1, hfoc2, hR1lb, hR2lb⟩ := eq_exists
  have hr1_lo : (34327515 / 100000000 : ℝ) ≤ r₁ := by linarith [hr1.1, show r1Lo = 34327515 / 100000000 by norm_num [r1Lo]]
  have hr1_hi : r₁ ≤ (34327536 / 100000000 : ℝ) := by linarith [hr1.2, show r1Hi = 34327536 / 100000000 by norm_num [r1Hi]]
  have hr2_lo : (46990490 / 100000000 : ℝ) ≤ r₂ := by linarith [hr2.1, show r2Lo = 46990490 / 100000000 by norm_num [r2Lo]]
  have hr2_hi : r₂ ≤ (46990493 / 100000000 : ℝ) := by linarith [hr2.2, show r2Hi = 46990493 / 100000000 by norm_num [r2Hi]]
  have hr1_0 : 0 ≤ r₁ := by linarith
  have hr1_lt_r2 : r₁ < r₂ := by linarith
  have hr2_le_1 : r₂ ≤ 1 := by linarith
  have ht_eq : t = tTot r₁ r₂ := by
    rw [tTot_eq hr1_0 hr1_lt_r2.le hr2_le_1]
    exact isCutoff_unique validDensity_f0 hr1_0 hr1_lt_r2.le hr2_le_1 hcut
      (cutoffOf_spec validDensity_f0 hr1_0 hr1_lt_r2.le hr2_le_1)
  have hrev1_eq : rev₁ f0 r₁ r₂ t = R₁Ord f0 r₁ r₂ t := by unfold rev₁; rw [ite_eq_left hr1_lt_r2.le]
  have hrev2_eq : rev₂ f0 r₁ r₂ t = R₂Ord f0 r₁ r₂ t := by unfold rev₂; rw [ite_eq_left hr1_lt_r2.le]
  have hind1_pos : ∀ r ∈ Icc (3422 / 10000 : ℝ) (3443 / 10000), 0 < indiff f0 r r₂ 1 := by
    intro r hr
    have h1 := indiff_mono_r1 (by norm_num) hr.1 (by linarith [hr.2]) ⟨by norm_num, by norm_num⟩ (r₂ := r₂) (t := 1)
    have h2 := indiff_anti_r2 hr2_hi ⟨by norm_num, by norm_num⟩ (r₁ := (3422 / 10000 : ℝ)) (t := 1)
    have h3 : 0 < indiff f0 (3422 / 10000 : ℝ) (46990493 / 100000000 : ℝ) 1 := by
      rw [indiff_f0 (by norm_num) (by norm_num), G0_seg2 (x := (3422 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), Zf0_seg2 (x := (3422 / 10000 : ℝ)) (by norm_num [k₂]) (by norm_num [k₃]), G0_seg6 (x := (1 : ℝ)) (by norm_num [k₆]), Zf0_seg6 (x := (1 : ℝ)) (by norm_num [k₆])]
      norm_num [k₁, k₂, k₃, k₄, k₅, k₆, h₀, h₁, h₂, s₁, s₃, s₅, M, zFfSeg, R1Lb, R2Lb]
    linarith
  have ht_loc : ∀ r ∈ Icc (3422 / 10000 : ℝ) (3443 / 10000), tTot r r₂ ∈ Ioo r₂ 1 := by
    intro r hr
    have h0' : 0 ≤ r := by linarith [hr.1]
    have h12' : r < r₂ := by linarith [hr.2]
    have hr2_lt1 : r₂ < 1 := by linarith
    rw [tTot_eq h0' h12'.le hr2_lt1.le]
    have hs := cutoffOf_spec validDensity_f0 h0' h12'.le hr2_lt1.le
    unfold IsCutoff at hs; rw [ite_eq_right h12'.ne, ite_eq_right hr2_lt1.ne] at hs
    rcases hs with ⟨hm, _⟩ | ⟨_, hle⟩
    · exact hm
    · linarith [hind1_pos r hr]
  have hloc_le : R₁Ord f0 (1711 / 5000) r₂ (tTot (1711 / 5000) r₂) ≤ R₁Ord f0 r₁ r₂ t := by
    have hanti := strictAntiOn_foc1_local hr2
    rw [ht_eq]
    exact R₁Ord_mono_of_foc1_nonneg (by norm_num) (by linarith : (1711 / 5000 : ℝ) ≤ r₁) (by linarith) (by linarith)
      (fun r hr => ht_loc r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => by
        have h := (hanti ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨by linarith, by linarith⟩ hr.2).le
        dsimp only at h; rw [← ht_eq, hfoc1] at h; exact h)
  have hloc_ge : R₁Ord f0 (3443 / 10000) r₂ (tTot (3443 / 10000) r₂) ≤ R₁Ord f0 r₁ r₂ t := by
    have hanti := strictAntiOn_foc1_local hr2
    rw [ht_eq]
    exact R₁Ord_anti_of_foc1_nonpos (by linarith) (by linarith : r₁ ≤ 3443 / 10000) (by linarith) (by linarith)
      (fun r hr => ht_loc r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (fun r hr => by
        have h := (hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1).le
        dsimp only at h; rw [← ht_eq, hfoc1] at h; exact h)
  refine ⟨r₁, r₂, hr1_0, hr1_lt_r2, hr2_le_1, t, hcut, ?_, ?_⟩
  · -- Seller 1 global best response for all r₁' ∈ [0, 1]
    intro r₁' hr1' t' hcut'
    rw [hrev1_eq]
    by_cases hlt : r₁' < r₂
    · have ht'eq : t' = tTot r₁' r₂ := by
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hcut'
        rw [tTot_eq hr1'.1 hlt.le hr2_le_1]
        exact isCutoff_unique validDensity_f0 hr1'.1 hlt.le hr2_le_1 hcut'
          (cutoffOf_spec validDensity_f0 hr1'.1 hlt.le hr2_le_1)
      have hrv : rev₁ f0 r₁' r₂ t' = R₁Ord f0 r₁' r₂ (tTot r₁' r₂) := by
        unfold rev₁; rw [ite_eq_left hlt.le, ht'eq]
      rw [hrv]
      by_cases h0 : r₁' ≤ (1 / 100 : ℝ)
      · exact (cert_s1_zero hr2_lo hr2_hi hr1'.1 h0 hlt).trans hR1lb
      push Not at h0
      by_cases h1 : r₁' ≤ (149 / 500 : ℝ)
      · have s0 := sign_s1_seg0_inc hr2_lo hr2_hi (by linarith : 0 < r₁') h1 le_rfl
        have s1 := sign_s1_seg1_inc hr2_lo hr2_hi le_rfl (by norm_num : (149 / 500 : ℝ) ≤ 3 / 10) le_rfl
        have s2 := sign_s1_seg2_inc hr2_lo hr2_hi le_rfl (by norm_num : (3 / 10 : ℝ) ≤ 1711 / 5000) le_rfl
        exact (((s0.trans s1).trans s2).trans hloc_le)
      push Not at h1
      by_cases h2 : r₁' ≤ (3 / 10 : ℝ)
      · have s1 := sign_s1_seg1_inc hr2_lo hr2_hi h1.le h2 le_rfl
        have s2 := sign_s1_seg2_inc hr2_lo hr2_hi le_rfl (by norm_num : (3 / 10 : ℝ) ≤ 1711 / 5000) le_rfl
        exact (s1.trans s2).trans hloc_le
      push Not at h2
      by_cases h3 : r₁' ≤ (1711 / 5000 : ℝ)
      · exact (sign_s1_seg2_inc hr2_lo hr2_hi h2.le h3 le_rfl).trans hloc_le
      push Not at h3
      by_cases h4 : r₁' ≤ (3443 / 10000 : ℝ)
      · have hanti := strictAntiOn_foc1_local hr2
        rcases le_or_gt r₁' r₁ with hle | hgt
        · rw [ht_eq]
          exact R₁Ord_mono_of_foc1_nonneg (by linarith) hle (by linarith) (by linarith)
            (fun r hr => ht_loc r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => by
              have h := (hanti ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨by linarith, by linarith⟩ hr.2).le
              dsimp only at h; rw [← ht_eq, hfoc1] at h; exact h)
        · rw [ht_eq]
          exact R₁Ord_anti_of_foc1_nonpos (by linarith) hgt.le (by linarith) (by linarith)
            (fun r hr => ht_loc r ⟨by linarith [hr.1], by linarith [hr.2]⟩)
            (fun r hr => by
              have h := (hanti ⟨by linarith, by linarith⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1).le
              dsimp only at h; rw [← ht_eq, hfoc1] at h; exact h)
      push Not at h4
      by_cases h5 : r₁' ≤ (2 / 5 : ℝ)
      · exact (sign_s1_seg2_dec hr2_lo hr2_hi le_rfl h4.le h5).trans hloc_ge
      push Not at h5
      by_cases h6 : r₁' ≤ (201 / 500 : ℝ)
      · exact (cert_s1_400_402 hr2_lo hr2_hi h5.le h6 hlt).trans hR1lb
      push Not at h6
      by_cases h7 : r₁' ≤ (117 / 250 : ℝ)
      · exact ((sign_s1_seg4_inc hr2_lo hr2_hi h6.le h7 le_rfl).trans
          (cert_s1_468 hr2_lo hr2_hi le_rfl le_rfl (by linarith))).trans hR1lb
      push Not at h7
      by_cases h8 : r₁' ≤ (4699049 / 10000000 : ℝ)
      · exact (cert_s1_468_r2lo hr2_lo hr2_hi h7.le h8 hlt).trans hR1lb
      push Not at h8
      exact (cert_s1_box_lo hr2_lo hr2_hi (by linarith) (by linarith) hlt).trans hR1lb
    · push Not at hlt
      rcases eq_or_lt_of_le hlt with rfl | hgt
      · rw [min_self, max_self] at hcut'
        unfold IsCutoff at hcut'; rw [ite_eq_left rfl] at hcut'
        unfold rev₁; rw [ite_eq_left le_rfl, hcut']
        exact (S1_tie_le hr2).trans hR1lb
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hcut'
        have ht'eq : t' = tTot r₂ r₁' := by
          rw [tTot_eq (by linarith) hgt.le hr1'.2]
          exact isCutoff_unique validDensity_f0 (by linarith) hgt.le hr1'.2 hcut'
            (cutoffOf_spec validDensity_f0 (by linarith) hgt.le hr1'.2)
        have hrv : rev₁ f0 r₁' r₂ t' = R₂Ord f0 r₂ r₁' t' := by
          unfold rev₁; rw [ite_eq_right (not_le.mpr hgt)]
        rw [hrv]
        by_cases hbox : r₁' ≤ (46990493 / 100000000 : ℝ)
        · rw [ht'eq]
          exact (cert_s1_box_hi hr2_lo hr2_hi (by linarith) hbox hgt).trans hR1lb
        push Not at hbox
        by_cases hh : r₁' ≤ (471 / 1000 : ℝ)
        · rw [ht'eq]
          exact (cert_s1_r2hi_471 hr2_lo hr2_hi hbox.le hh hgt).trans hR1lb
        push Not at hh
        exact (S1_global_high hr2 ⟨hh.le, hr1'.2⟩ hcut').trans hR1lb
  · -- Seller 2 global best response for all r₂' ∈ [0, 1]
    intro r₂' hr2' t' hcut'
    rw [hrev2_eq]
    by_cases hge : r₁ < r₂'
    · rw [min_eq_left hge.le, max_eq_right hge.le] at hcut'
      have hrv : rev₂ f0 r₁ r₂' t' = R₂Ord f0 r₁ r₂' t' := by
        unfold rev₂; rw [ite_eq_left hge.le]
      rw [hrv]
      by_cases hbox : r₂' ≤ (34327536 / 100000000 : ℝ)
      · have ht'eq : t' = tTot r₁ r₂' := by
          rw [tTot_eq hr1_0 hge.le (by linarith)]
          exact isCutoff_unique validDensity_f0 hr1_0 hge.le (by linarith) hcut'
            (cutoffOf_spec validDensity_f0 hr1_0 hge.le (by linarith))
        rw [ht'eq]
        exact (cert_s2_box_hi hr1_lo hr1_hi (by linarith) hbox hge).trans hR2lb
      push Not at hbox
      by_cases hh : r₂' ≤ (201 / 500 : ℝ)
      · have ht'eq : t' = tTot r₁ r₂' := by
          rw [tTot_eq hr1_0 hge.le (by linarith)]
          exact isCutoff_unique validDensity_f0 hr1_0 hge.le (by linarith) hcut'
            (cutoffOf_spec validDensity_f0 hr1_0 hge.le (by linarith))
        rw [ht'eq]
        exact (cert_s2_r1hi_402 hr1_lo hr1_hi (by linarith) hh hge).trans hR2lb
      push Not at hh
      exact S2_global_high hr1 hr2 ht hcut hfoc2 ⟨by linarith, hr2'.2⟩ hcut'
    · push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · rw [min_self, max_self] at hcut'
        unfold IsCutoff at hcut'; rw [ite_eq_left rfl] at hcut'
        unfold rev₂; rw [ite_eq_left le_rfl, hcut']
        exact (S2_tie_le hr1).trans hR2lb
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hcut'
        have ht'eq : t' = tTot r₂' r₁ := by
          rw [tTot_eq hr2'.1 hlt.le (by linarith)]
          exact isCutoff_unique validDensity_f0 hr2'.1 hlt.le (by linarith) hcut'
            (cutoffOf_spec validDensity_f0 hr2'.1 hlt.le (by linarith))
        have hrv : rev₂ f0 r₁ r₂' t' = R₁Ord f0 r₂' r₁ (tTot r₂' r₁) := by
          unfold rev₂; rw [ite_eq_right (not_le.mpr hlt), ht'eq]
        rw [hrv]
        by_cases h0 : r₂' ≤ (1 / 100 : ℝ)
        · exact (cert_s2_zero hr1_lo hr1_hi hr2'.1 h0 hlt).trans hR2lb
        push Not at h0
        by_cases h1 : r₂' ≤ (149 / 500 : ℝ)
        · exact (((sign_s2_seg0_inc hr1_lo hr1_hi (by linarith : 0 < r₂') h1 le_rfl).trans
            (sign_s2_seg1_inc hr1_lo hr1_hi le_rfl (by norm_num) le_rfl)).trans
            (sign_s2_seg2_inc hr1_lo hr1_hi le_rfl (by norm_num) le_rfl)).trans
            ((cert_s2_335 hr1_lo hr1_hi le_rfl le_rfl (by linarith)).trans hR2lb)
        push Not at h1
        by_cases h2 : r₂' ≤ (3 / 10 : ℝ)
        · exact ((sign_s2_seg1_inc hr1_lo hr1_hi h1.le h2 le_rfl).trans
            (sign_s2_seg2_inc hr1_lo hr1_hi le_rfl (by norm_num) le_rfl)).trans
            ((cert_s2_335 hr1_lo hr1_hi le_rfl le_rfl (by linarith)).trans hR2lb)
        push Not at h2
        by_cases h3 : r₂' ≤ (67 / 200 : ℝ)
        · exact (sign_s2_seg2_inc hr1_lo hr1_hi h2.le h3 le_rfl).trans
            ((cert_s2_335 hr1_lo hr1_hi le_rfl le_rfl (by linarith)).trans hR2lb)
        push Not at h3
        by_cases h4 : r₂' ≤ (26965503 / 80000000 : ℝ)
        · exact (cert_s2_335_q1 hr1_lo hr1_hi h3.le h4 hlt).trans hR2lb
        push Not at h4
        by_cases h5 : r₂' ≤ (13565503 / 40000000 : ℝ)
        · exact (cert_s2_q1_q2 hr1_lo hr1_hi h4.le h5 hlt).trans hR2lb
        push Not at h5
        by_cases h6 : r₂' ≤ (27296509 / 80000000 : ℝ)
        · exact (cert_s2_q2_q3 hr1_lo hr1_hi h5.le h6 hlt).trans hR2lb
        push Not at h6
        by_cases h7 : r₂' ≤ (6865503 / 20000000 : ℝ)
        · exact (cert_s2_q3_r1lo hr1_lo hr1_hi h6.le h7 hlt).trans hR2lb
        push Not at h7
        exact (cert_s2_box_lo hr1_lo hr1_hi (by linarith) (by linarith) hlt).trans hR2lb

end Virag2010Counterexample

#print axioms Virag2010Counterexample.asym_psne_exists
