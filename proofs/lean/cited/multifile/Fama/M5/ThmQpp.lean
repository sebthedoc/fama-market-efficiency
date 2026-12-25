import Fama.M5.ThmQFull

/-!
# Theorem Q″, the wider Theorem Q (a.e. form), and a non-affine witness

This file contains three things.

1. **`SpectralGapLemma`** (the single NAMED missing lemma) and **Theorem Q″ conditional on it**
   (`unbounded_of_V1`, `V1_empty`, `thmQ_dprime`): in the uncapped game (`D v = ℝ`), with all
   order laws having all moments, `V1 = ∅`.  Everything in the paper's proof of Q″ other than
   the Fourier statement `SpectralGapLemma` is checked: reduction to `f*ν_{v0} ≡ v0`
   (`lemmaQ1`), the one-sided tail bound `t(m_{v1}−v0) ≥ |Δ|/2` from `sup U < ∞`
   (`tail_alg`), the four sign cases, the passage "no best reply ⇒ `V1 = ∅`" and the finite
   support consequence.

2. **`thmQ_ae`**: `v = v'` as soon as `f*ν = v` holds `ν'`-a.e. and `f*ν' = v'` holds
   `ν`-a.e.; no analyticity, no accumulation point.

3. **`cos_instance`**: `f = v0 + c cos(π y/x0)`, `ν` uniform on one period: `f` is not
   affine, `f*ν ≡ v0`, and all hypotheses of `ThmQ.thmQ` hold.

Why `SpectralGapLemma` is not proved: its proof (paper, Q″) needs (i) the Fourier transform of a
function of linear growth as a tempered distribution and the identity `ĥ = ĝ·ν̂` for `h = g*ν`
(Schwartz-side `ν̂`), (ii) smoothness/non-vanishing of `ν̂` near `0` and division of a
compactly Fourier-supported Schwartz function by it, (iii) a non-negative Schwartz `φ` with
`supp φ̂` in a prescribed small interval, translated to `+∞`.  Mathlib has
`Analysis/Distribution/TemperedDistribution` and Schwartz-space Fourier theory, but not the
convolution/Fourier-multiplier calculus for tempered functions of linear growth against
a Gaussian-smoothed probability law, nor a `φ ≥ 0` with compactly supported `φ̂` supplied
as ready-made lemma; assembling that is a project in itself.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace Fama.M5.ThmQpp

open Fama.M5.ThmQ Fama.M5.ThmQ0 Fama.M5.ThmQFull

/-! ## Part 2: wider Theorem Q -/

/-- **Theorem Q, a.e. form.**  `v = v'` whenever `f*ν = v` `ν'`-a.e. and `f*ν' = v'` `ν`-a.e.
(`f` measurable, linear growth; `ν, ν'` probability with first moments).  No analyticity and no
accumulation point.  `ThmQ.thmQ` is the special case of everywhere-constancy. -/
theorem thmQ_ae (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : Integrable id ν) (hν' : Integrable id ν')
    (v v' : ℝ) (h1 : ∀ᵐ t ∂ν', conv f ν t = v) (h2 : ∀ᵐ s ∂ν, conv f ν' s = v') :
    v = v' := by
  have hint0 := integrable_prod f L C hf hb ν ν' hν hν' 0
  have hint : Integrable (Function.uncurry fun s t => f (s + t)) (ν.prod ν') := by
    simp only [zero_add] at hint0
    exact hint0
  have swap := integral_integral_swap (μ := ν) (ν := ν')
    (f := fun s t => f (s + t)) hint
  have e1 : ∫ t, ∫ s, f (s + t) ∂ν ∂ν' = v := by
    have : ∫ t, ∫ s, f (s + t) ∂ν ∂ν' = ∫ _t, v ∂ν' := by
      refine integral_congr_ae (h1.mono fun t ht => ?_)
      simp only [conv] at ht
      simpa only [add_comm] using ht
    rw [this]; simp
  have e2 : ∫ s, ∫ t, f (s + t) ∂ν' ∂ν = v' := by
    have : ∫ s, ∫ t, f (s + t) ∂ν' ∂ν = ∫ _s, v' ∂ν := by
      refine integral_congr_ae (h2.mono fun s hs => ?_)
      simpa only [conv] using hs
    rw [this]; simp
  rw [← e2, swap, e1]

/-- The a.e. form implies the analytic form `ThmQ.thmQ` (everywhere ⇒ a.e.), consistency check. -/
theorem thmQ_of_thmQ_ae (f : ℝ → ℝ) (L C : ℝ) (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ L * |y| + C)
    (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (hν : Integrable id ν) (hν' : Integrable id ν') (v v' : ℝ)
    (h1 : ∀ t, conv f ν t = v) (h2 : ∀ s, conv f ν' s = v') : v = v' :=
  thmQ_ae f L C hf hb ν ν' hν hν' v v' (Eventually.of_forall h1) (Eventually.of_forall h2)

/-! ## Part 3: a non-affine witness -/

/-- `f(y) = v0 + c cos(π y / x0)`. -/
noncomputable def cosF (v0 c x0 : ℝ) (y : ℝ) : ℝ := v0 + c * Real.cos (Real.pi * y / x0)

/-- Uniform law on the period `(0, 2 x0]`. -/
noncomputable def perMeasure (x0 : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * x0)) • volume.restrict (Set.Ioc 0 (2 * x0))

lemma perMeasure_prob {x0 : ℝ} (hx : 0 < x0) : IsProbabilityMeasure (perMeasure x0) := by
  constructor
  simp only [perMeasure, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Ioc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (by positivity)]
  have : 1 / (2 * x0) * (2 * x0 - 0) = 1 := by field_simp; ring
  rw [this]; simp

lemma perMeasure_integrable {x0 : ℝ} (hx : 0 < x0) : Integrable id (perMeasure x0) := by
  unfold perMeasure
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (continuous_id.integrableOn_Icc (a := 0) (b := 2 * x0)).mono_set Set.Ioc_subset_Icc_self

lemma cosF_bound (v0 c x0 : ℝ) (y : ℝ) : |cosF v0 c x0 y| ≤ 0 * |y| + (|v0| + |c|) := by
  unfold cosF
  have h1 : |c * Real.cos (Real.pi * y / x0)| ≤ |c| := by
    rw [abs_mul]
    calc |c| * |Real.cos (Real.pi * y / x0)| ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |c| := mul_one _
  calc |v0 + c * Real.cos (Real.pi * y / x0)| ≤ |v0| + |c * Real.cos (Real.pi * y / x0)| :=
        abs_add_le _ _
    _ ≤ 0 * |y| + (|v0| + |c|) := by linarith

lemma cosF_measurable (v0 c x0 : ℝ) : Measurable (cosF v0 c x0) := by
  unfold cosF; fun_prop

/-- `f * ν ≡ v0` for the uniform law on one period. -/
theorem conv_cosF {x0 : ℝ} (hx : 0 < x0) (v0 c : ℝ) (x : ℝ) :
    conv (cosF v0 c x0) (perMeasure x0) x = v0 := by
  unfold conv perMeasure cosF
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hcos : ∫ s in (0:ℝ)..(2 * x0), Real.cos (Real.pi * (x + s) / x0) = 0 := by
    have hd : ∀ s ∈ Set.uIcc (0:ℝ) (2 * x0),
        HasDerivAt (fun s => x0 / Real.pi * Real.sin (Real.pi * (x + s) / x0))
          (Real.cos (Real.pi * (x + s) / x0)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => Real.pi * (x + s) / x0) (Real.pi / x0) s := by
        have := ((hasDerivAt_id s).const_add x).const_mul Real.pi |>.div_const x0
        simpa using this
      have h2 := (Real.hasDerivAt_sin (Real.pi * (x + s) / x0)).comp s h1
      have h3 := h2.const_mul (x0 / Real.pi)
      have h4 : x0 / Real.pi * (Real.cos (Real.pi * (x + s) / x0) * (Real.pi / x0))
          = Real.cos (Real.pi * (x + s) / x0) := by
        field_simp [Real.pi_ne_zero, hx.ne']
      rw [h4] at h3
      exact h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply Continuous.intervalIntegrable; fun_prop)]
    have : Real.pi * (x + 2 * x0) / x0 = Real.pi * x / x0 + 2 * Real.pi := by
      field_simp
    simp only [mul_zero, add_zero]
    rw [this, Real.sin_add_two_pi]; ring
  have hsplit : ∫ s in (0:ℝ)..(2 * x0), (v0 + c * Real.cos (Real.pi * (x + s) / x0))
      = 2 * x0 * v0 := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, hcos]
    simp
  rw [hsplit]; field_simp

/-- **Non-vacuity of the `thmQ` hypotheses with non-affine `f`.**  For `x0 > 0`, `c ≠ 0`:
`f = v0 + c cos(π y/x0)` is measurable, of linear growth (`L = 0`), **not affine**, `ν` is a
probability law with first moment, and `f*ν ≡ v0` (hence real-analytic, with `S = ℝ`). -/
theorem cos_instance {x0 : ℝ} (hx : 0 < x0) (v0 c : ℝ) (hc : c ≠ 0) :
    ∃ (ν : Measure ℝ), IsProbabilityMeasure ν ∧ Integrable id ν ∧
      Measurable (cosF v0 c x0) ∧ (∀ y, |cosF v0 c x0 y| ≤ 0 * |y| + (|v0| + |c|)) ∧
      (¬ ∃ a b : ℝ, ∀ y, cosF v0 c x0 y = a * y + b) ∧
      (∀ x, conv (cosF v0 c x0) ν x = v0) ∧
      AnalyticOnNhd ℝ (conv (cosF v0 c x0) ν) Set.univ := by
  refine ⟨perMeasure x0, perMeasure_prob hx, perMeasure_integrable hx, cosF_measurable _ _ _,
    cosF_bound _ _ _, ?_, conv_cosF hx v0 c, ?_⟩
  · rintro ⟨a, b, hab⟩
    have e0 := hab 0
    have e1 := hab x0
    have e2 := hab (2 * x0)
    simp only [cosF] at e0 e1 e2
    have c0 : Real.cos (Real.pi * 0 / x0) = 1 := by simp
    have c1 : Real.cos (Real.pi * x0 / x0) = -1 := by
      rw [show Real.pi * x0 / x0 = Real.pi by field_simp]; simp
    have c2 : Real.cos (Real.pi * (2 * x0) / x0) = 1 := by
      rw [show Real.pi * (2 * x0) / x0 = 2 * Real.pi by field_simp]; simp
    rw [c0] at e0; rw [c1] at e1; rw [c2] at e2
    have ha : a * x0 = 0 := by nlinarith
    have hxa : a = 0 := by
      rcases mul_eq_zero.mp ha with h | h
      · exact h
      · exact absurd h hx.ne'
    apply hc
    rw [hxa] at e0 e1; linarith
  · have : conv (cosF v0 c x0) (perMeasure x0) = fun _ => v0 := funext (conv_cosF hx v0 c)
    rw [this]; exact analyticOnNhd_const

/-- Instantiating `thmQ` itself at the non-affine instance (two copies of the law). -/
theorem thmQ_cos_instance {x0 : ℝ} (hx : 0 < x0) (v0 c : ℝ) :
    v0 = v0 := by
  haveI := perMeasure_prob hx
  have hA : AnalyticOnNhd ℝ (conv (cosF v0 c x0) (perMeasure x0)) Set.univ := by
    have : conv (cosF v0 c x0) (perMeasure x0) = fun _ => v0 := funext (conv_cosF hx v0 c)
    rw [this]; exact analyticOnNhd_const
  have hacc : AccPt (0:ℝ) (𝓟 (Set.univ : Set ℝ)) := accPt_univ0
  exact thmQ (cosF v0 c x0) 0 (|v0| + |c|) (cosF_measurable _ _ _) (cosF_bound _ _ _)
    (perMeasure x0) (perMeasure x0) (perMeasure_integrable hx) (perMeasure_integrable hx)
    hA hA v0 v0 Set.univ Set.univ 0 0 hacc hacc (fun x _ => conv_cosF hx v0 c x)
    (fun x _ => conv_cosF hx v0 c x)

/-! ## Part 1: Theorem Q″ conditional on the NAMED lemma -/

/-- **THE NAMED MISSING LEMMA (spectral gap, Fourier/tempered-distribution part of Q″).**

Let `f` be measurable of linear growth, `ν0 = N(0,a0) * ρ0`, `ν1 = N(0,a1) * ρ1` Gaussian-smoothed
laws with `ρ0, ρ1` having ALL moments, and `f * ν0 ≡ c`.  Then `f * ν1 − c` cannot stay
`≥ ε > 0` (in the direction `t = ±1`) along a half-line `{x : s x ≥ R}` (`s = ±1`).

Paper proof: `g = f − c` is tempered with `ĝ ν̂0 = 0`, `ν̂0(0) = 1` so `ĝ = 0` on `(−δ,δ)`; `h = g*ν1`
has `ĥ = ĝ ν̂1 = 0` there; test against a translate `φ_T` (`φ ≥ 0`, `supp φ̂ ⊂ (−2,2)`,
`T > 2/δ`) to get `∫ h φ_T = 0`, contradicting `h ≥ ε` on a half-line. -/
def SpectralGapLemma : Prop :=
  ∀ (f : ℝ → ℝ) (L C : ℝ), Measurable f → (∀ y, |f y| ≤ L * |y| + C) →
  ∀ (a0 a1 : ℝ≥0), a0 ≠ 0 → a1 ≠ 0 →
  ∀ (ρ0 ρ1 : Measure ℝ) [IsProbabilityMeasure ρ0] [IsProbabilityMeasure ρ1],
  (∀ k : ℕ, Integrable (fun s : ℝ => |s| ^ k) ρ0) →
  (∀ k : ℕ, Integrable (fun s : ℝ => |s| ^ k) ρ1) →
  ∀ c : ℝ, (∀ x, conv f (nu a0 ρ0) x = c) →
  ∀ s t : ℝ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
    ¬ (∀ x : ℝ, R ≤ s * x → ε ≤ t * (conv f (nu a1 ρ1) x - c))

/-- Sign function with `sg r ∈ {±1}`. -/
noncomputable def sg (r : ℝ) : ℝ := if 0 < r then 1 else -1

lemma sg_cases (r : ℝ) : sg r = 1 ∨ sg r = -1 := by
  unfold sg; split_ifs <;> simp

lemma sg_sq (r : ℝ) : sg r * sg r = 1 := by
  rcases sg_cases r with h | h <;> rw [h] <;> norm_num

lemma abs_eq_sg_mul (r : ℝ) (hr : r ≠ 0) : r = |r| * sg r := by
  unfold sg
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hr)]; ring

lemma sg_mul_self_eq_abs (r : ℝ) (hr : r ≠ 0) : sg r * r = |r| := by
  have := abs_eq_sg_mul r hr
  calc sg r * r = sg r * (|r| * sg r) := by rw [← this]
    _ = |r| * (sg r * sg r) := by ring
    _ = |r| := by rw [sg_sq]; ring

/-- Algebraic core: a one-sided bound on `U = q x (v1 − m)` yields a tail bound on `m − v0`. -/
lemma tail_alg (q a t s x v1 v0 m B R : ℝ) (ha : 0 < a) (hq : q = a * (t * s))
    (ht : t * t = 1) (hΔ : t * (v1 - v0) = |v1 - v0|) (hΔ0 : v1 - v0 ≠ 0)
    (hR1 : 1 ≤ R) (hR : 2 * |B| ≤ a * |v1 - v0| * R) (hx : R ≤ s * x)
    (hU : q * x * (v1 - m) ≤ B) : |v1 - v0| / 2 ≤ t * (m - v0) := by
  have hΔpos : 0 < |v1 - v0| := abs_pos.mpr hΔ0
  set y := s * x with hy
  set w := t * (v1 - m) with hw
  have hqx : q * x * (v1 - m) = a * y * w := by
    rw [hq, hy, hw]; ring
  have hdec : t * (m - v0) = |v1 - v0| - w := by
    rw [← hΔ, hw]; ring
  have hypos : 0 < y := by linarith
  have h1 : a * y * w ≤ |B| := by
    calc a * y * w = q * x * (v1 - m) := hqx.symm
      _ ≤ B := hU
      _ ≤ |B| := le_abs_self B
  by_contra hcon
  have hw2 : |v1 - v0| / 2 < w := by
    rw [hdec] at hcon; linarith
  have hwpos : 0 < w := by linarith
  have h2 : a * R * w ≤ a * y * w := by
    have : a * R ≤ a * y := mul_le_mul_of_nonneg_left hx ha.le
    exact mul_le_mul_of_nonneg_right this hwpos.le
  have h3 : a * R * (|v1 - v0| / 2) < a * R * w :=
    mul_lt_mul_of_pos_left hw2 (by positivity)
  nlinarith

section dprime
variable {f : ℝ → ℝ} {var : ℝ → ℝ≥0} {ρ : ℝ → Measure ℝ} {q : ℝ → ℝ} {D : ℝ → Set ℝ}

/-- **Q″, core.**  Assume `SpectralGapLemma`, `D v = ℝ` (uncapped), all `ρ v` with all moments.
If `v0 ∈ V1` then for every `v1 ≠ v0`, `sup_x U(x; v1) = +∞`: no best reply exists. -/
theorem unbounded_of_V1 (SG : SpectralGapLemma)
    (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hmom : ∀ v (k : ℕ), Integrable (fun s : ℝ => |s| ^ k) (ρ v))
    (hq : ∀ v, q v ≠ 0) {v0 : ℝ} (hv0 : v0 ∈ V1 f var ρ q D) {v1 : ℝ} (hne : v1 ≠ v0)
    (B : ℝ) : ∃ x, B < U f var ρ q v1 x := by
  by_contra hcon
  push_neg at hcon
  have hc := (lemmaQ1 L C hf hb hvar hρ hq hv0).1
  have hΔ0 : v1 - v0 ≠ 0 := sub_ne_zero.mpr hne
  have hq1 := hq v1
  set t := sg (v1 - v0) with ht
  set s := t * sg (q v1) with hs
  have hts : t * s = sg (q v1) := by
    rw [hs, ← mul_assoc, ht, sg_sq]; ring
  have hqeq : q v1 = |q v1| * (t * s) := by
    rw [hts]; exact abs_eq_sg_mul _ hq1
  have hapos : 0 < |q v1| := abs_pos.mpr hq1
  have hΔt : t * (v1 - v0) = |v1 - v0| := by
    rw [ht]; exact sg_mul_self_eq_abs _ hΔ0
  have hΔpos : 0 < |v1 - v0| := abs_pos.mpr hΔ0
  have hs' : s = 1 ∨ s = -1 := by
    rcases sg_cases (v1 - v0) with h1 | h1 <;> rcases sg_cases (q v1) with h2 | h2 <;>
      simp [hs, ht, h1, h2]
  have ht' : t = 1 ∨ t = -1 := sg_cases _
  have htt : t * t = 1 := sg_sq _
  set R := max 1 (2 * |B| / (|q v1| * |v1 - v0|)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 2 * |B| ≤ |q v1| * |v1 - v0| * R := by
    have h := le_max_right 1 (2 * |B| / (|q v1| * |v1 - v0|))
    rw [← hR] at h
    have hpos : 0 < |q v1| * |v1 - v0| := by positivity
    calc 2 * |B| = (2 * |B| / (|q v1| * |v1 - v0|)) * (|q v1| * |v1 - v0|) := by
          field_simp
      _ ≤ R * (|q v1| * |v1 - v0|) := mul_le_mul_of_nonneg_right h hpos.le
      _ = |q v1| * |v1 - v0| * R := by ring
  haveI := hP v0
  haveI := hP v1
  refine SG f L C hf hb (var v0) (var v1) (hvar v0) (hvar v1) (ρ v0) (ρ v1) (hmom v0) (hmom v1)
    v0 hc s t hs' ht' (|v1 - v0| / 2) (by positivity) R (fun x hx => ?_)
  exact tail_alg (q v1) |q v1| t s x v1 v0 (conv f (nu (var v1) (ρ v1)) x) B R hapos hqeq htt hΔt
    hΔ0 hR1 hR2 hx (by
      have := hcon x
      simpa [U, mul_assoc] using this)

/-- A probability measure carried by the argmax set forces the argmax set to be nonempty. -/
lemma argmax_nonempty_of_carried (v : ℝ) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hσ : σ (argmaxSet f var ρ q D v)ᶜ = 0) : (argmaxSet f var ρ q D v).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  rw [h, Set.compl_empty, measure_univ] at hσ
  exact one_ne_zero hσ

/-- **Theorem Q″ (conditional on `SpectralGapLemma`).**  Uncapped game, all moments: if two
distinct types have a best reply (an argmax of `U`), then `V1 = ∅`. -/
theorem V1_empty (SG : SpectralGapLemma)
    (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hmom : ∀ v (k : ℕ), Integrable (fun s : ℝ => |s| ^ k) (ρ v))
    (hq : ∀ v, q v ≠ 0) (hD : ∀ v, D v = Set.univ)
    (two : ∃ a b : ℝ, a ≠ b ∧ (argmaxSet f var ρ q D a).Nonempty ∧
      (argmaxSet f var ρ q D b).Nonempty) :
    V1 f var ρ q D = ∅ := by
  by_contra hne
  obtain ⟨v0, hv0⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨a, b, hab, ha, hb'⟩ := two
  have key : ∀ v1, v1 ≠ v0 → (argmaxSet f var ρ q D v1).Nonempty → False := by
    intro v1 h1 ⟨x, hx⟩
    obtain ⟨y, hy⟩ := unbounded_of_V1 (D := D) SG L C hf hb hvar hρ hmom hq hv0 h1
      (U f var ρ q v1 x)
    exact absurd (hx.2 y (by rw [hD]; trivial)) (not_le.mpr hy)
  by_cases h : a = v0
  · exact key b (fun hb0 => hab (h.trans hb0.symm)) hb'
  · exact key a h ha

/-- **Theorem Q″ in the paper's form.**  Uncapped game (`D v = ℝ`), `σ v` probability measures
carried by `argmax U(·; v)` for all `v` (best reply), all `ρ v` with all moments, and the
`SpectralGapLemma`: `V1 = ∅` and `σ v` has finite support in every compact for every `v`. -/
theorem thmQ_dprime (SG : SpectralGapLemma)
    (L C : ℝ) (hf : Measurable f) (hb : ∀ y, |f y| ≤ L * |y| + C)
    (hvar : ∀ v, var v ≠ 0) [hP : ∀ v, IsProbabilityMeasure (ρ v)]
    (hρ : ∀ v, Integrable id (ρ v)) (hmom : ∀ v (k : ℕ), Integrable (fun s : ℝ => |s| ^ k) (ρ v))
    (hq : ∀ v, q v ≠ 0) (hD : ∀ v, D v = Set.univ)
    (σ : ℝ → Measure ℝ) [hσP : ∀ v, IsProbabilityMeasure (σ v)]
    (hσ : ∀ v, σ v (argmaxSet f var ρ q D v)ᶜ = 0) :
    V1 f var ρ q D = ∅ ∧
    ∀ v (R : ℝ), ∃ F : Finset ℝ, (↑F ⊆ argmaxSet f var ρ q D v) ∧ σ v (Set.Icc (-R) R \ ↑F) = 0 := by
  have hV : V1 f var ρ q D = ∅ :=
    V1_empty SG L C hf hb hvar hρ hmom hq hD
      ⟨0, 1, zero_ne_one, argmax_nonempty_of_carried 0 (σ 0) (hσ 0),
        argmax_nonempty_of_carried 1 (σ 1) (hσ 1)⟩
  refine ⟨hV, fun v R => support_finite_of_not_V1 ?_ (σ v) (hσ v) R⟩
  rw [hV]; exact Set.notMem_empty v

#print axioms thmQ_ae
#print axioms thmQ_of_thmQ_ae
#print axioms conv_cosF
#print axioms cos_instance
#print axioms thmQ_cos_instance
#print axioms tail_alg
#print axioms unbounded_of_V1
#print axioms V1_empty
#print axioms thmQ_dprime

end dprime

end Fama.M5.ThmQpp
