/-
Malamud and Petrov, "Portfolio Delegation and Market Efficiency", working paper (EPFL / Swiss
Finance Institute), 5 February 2014, after eq. (20), p. 13:

  "Our extensive numerical tests indicate that A < 0. However, we do not know whether the
   inequality A < 0 always holds."

Theorem `A_neg` below: A < 0 for every admissible parameter.

The parameters and assumptions are those of the print: θ_H = θ, θ_L = -θ (the paper's
normalisation), contract b + a R + d (R - c)^+ with a, d > 0 and c > 1, leverage limit
κ ≥ 2 (c - 1) / (θ_H - θ_L) (Assumption 2.1), signal noise N(0, σ_K²) with σ_U > σ_I > 0 and
uniform noise demand (Assumption 2.3; the uniform law is used in the print to get eq. (13) and
the price densities (14)-(15), which are taken here as printed).

The integral limits of eq. (20). The page prints both A and B as integrals "from θ_H to θ_L".
Read literally that is the negative of the quantity the paper derives: `gain_eq` shows that the
expected gain from information, the integral of Δ against the price density over the set of
prices (a set integral, with no orientation), equals μ_I A + B with A and B integrated from θ_L
to θ_H, as Theorem 2.2 uses them. `A` is that quantity; `A_printed` is the literal one.
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Order.ExtendFrom

namespace MalamudPetrov

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral ProbabilityTheory

/-! ### The objects of the print -/

/-- Density of the normal law with mean zero and standard deviation `σ` (Assumption 2.3). -/
def eta (σ x : ℝ) : ℝ := (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2))

/-- Distribution function of the standard normal law. -/
def Phi (x : ℝ) : ℝ := ∫ t in Iic x, eta 1 t

/-- The parameters with the assumptions of the print. -/
structure Par where
  θ : ℝ
  a : ℝ
  d : ℝ
  c : ℝ
  κ : ℝ
  σI : ℝ
  σU : ℝ
  θ_pos : 0 < θ
  a_pos : 0 < a
  d_pos : 0 < d
  one_lt_c : 1 < c
  /-- Assumption 2.1: `κ ≥ 2 (c - 1) / (θ_H - θ_L)`. -/
  leverage : 2 * (c - 1) / (θ - -θ) ≤ κ
  σI_pos : 0 < σI
  /-- Assumption 2.3: `σ_U > σ_I`. -/
  σI_lt_σU : σI < σU

variable (P : Par)

/-- `α = 2a/d`. -/
def alpha : ℝ := 2 * P.a / P.d

/-- `β = (c - 1)/κ`. -/
def beta : ℝ := (P.c - 1) / P.κ

/-- The threshold probability `π*(p)`, eq. (5) (= eq. (48)), with `θ_L = -θ`, `θ_H = θ`. -/
def piStar (p : ℝ) : ℝ :=
  if p ≤ -P.θ + beta P then
    alpha P * (p - -P.θ) /
      ((-P.θ + beta P - p) + (alpha P + 1) * (P.θ - -P.θ) - 2 * beta P)
  else if p ≤ P.θ - beta P then
    ((alpha P + 1) * (p - (-P.θ + beta P)) + alpha P * beta P) /
      ((alpha P + 1) * (P.θ - -P.θ) - 2 * beta P)
  else
    ((alpha P + 1) * (p - (-P.θ + beta P)) + alpha P * beta P) /
      ((p - (P.θ - beta P)) + (alpha P + 1) * (P.θ - -P.θ) - 2 * beta P)

/-- The informed manager's signal threshold, eq. (13). -/
def XI (p : ℝ) : ℝ :=
  P.σI ^ 2 / (2 * (P.θ - -P.θ)) * Real.log (piStar P p / (1 - piStar P p))

/-- `σ_U² / σ_I²`; the uninformed threshold is this number times `XI`. -/
def ratio : ℝ := P.σU ^ 2 / P.σI ^ 2

/-- The gain from being informed at price `p` in state `θi`, eq. (19). -/
def Delta (θi p : ℝ) : ℝ :=
  (-2 * P.a * P.κ * (θi - p)
      + P.d * (1 - P.κ * (θi - p) - P.c) * (if θi + (P.c - 1) / P.κ ≤ p then 1 else 0)
      - P.d * (1 + P.κ * (θi - p) - P.c) * (if p ≤ θi - (P.c - 1) / P.κ then 1 else 0))
    * (Phi ((XI P p - θi) / P.σI) - Phi ((P.σU ^ 2 / P.σI ^ 2 * XI P p - θi) / P.σU))

/-- Price density in state `θi` when all are informed, eq. (15). -/
def fI (θi p : ℝ) : ℝ := eta P.σI (XI P p - θi) * deriv (XI P) p

/-- Price density in state `θi` when all are uninformed, eq. (15). -/
def fU (θi p : ℝ) : ℝ :=
  eta P.σU (P.σU ^ 2 / P.σI ^ 2 * XI P p - θi) * (P.σU ^ 2 / P.σI ^ 2) * deriv (XI P) p

/-- The integrand of `A` in eq. (20). -/
def integrandA (θi p : ℝ) : ℝ :=
  Delta P θi p *
    (eta P.σI (XI P p - θi)
      - eta P.σU (P.σU ^ 2 / P.σI ^ 2 * XI P p - θi) * (P.σU ^ 2 / P.σI ^ 2))
    * deriv (XI P) p

/-- The integrand of `B` in eq. (20). -/
def integrandB (θi p : ℝ) : ℝ :=
  Delta P θi p * eta P.σU (P.σU ^ 2 / P.σI ^ 2 * XI P p - θi) * (P.σU ^ 2 / P.σI ^ 2)
    * deriv (XI P) p

/-- `A` of eq. (20), integrated from `θ_L` to `θ_H`. -/
def A : ℝ :=
  1 / 2 * ((∫ p in (-P.θ)..P.θ, integrandA P P.θ p) + ∫ p in (-P.θ)..P.θ, integrandA P (-P.θ) p)

/-- `B` of eq. (20), integrated from `θ_L` to `θ_H`. -/
def B : ℝ :=
  1 / 2 * ((∫ p in (-P.θ)..P.θ, integrandB P P.θ p) + ∫ p in (-P.θ)..P.θ, integrandB P (-P.θ) p)

/-- `A` with the limits exactly as typeset, from `θ_H` to `θ_L`. -/
def A_printed : ℝ :=
  1 / 2 * ((∫ p in P.θ..(-P.θ), integrandA P P.θ p) + ∫ p in P.θ..(-P.θ), integrandA P (-P.θ) p)

/-- Expected gain `E[V^I - V^U]` when a mass `μ` is informed: the states have probability one half
each and the price has density `μ f^I + (1 - μ) f^U` (eq. (14)) on `(θ_L, θ_H)`. -/
def gain (μ : ℝ) : ℝ :=
  1 / 2 * ((∫ p in Ioo (-P.θ) P.θ, Delta P P.θ p * (μ * fI P P.θ p + (1 - μ) * fU P P.θ p))
    + ∫ p in Ioo (-P.θ) P.θ, Delta P (-P.θ) p * (μ * fI P (-P.θ) p + (1 - μ) * fU P (-P.θ) p))

/-! ### Elementary facts -/

lemma κ_pos : 0 < P.κ := by
  have h1 : 0 < 2 * (P.c - 1) / (P.θ - -P.θ) := by
    have := P.one_lt_c; have := P.θ_pos
    apply div_pos <;> linarith
  exact lt_of_lt_of_le h1 P.leverage

lemma beta_pos : 0 < beta P :=
  div_pos (by have := P.one_lt_c; linarith) (κ_pos P)

lemma beta_le : beta P ≤ P.θ := by
  have h := P.leverage
  have hθ := P.θ_pos
  rw [div_le_iff₀ (by linarith)] at h
  unfold beta
  rw [div_le_iff₀ (κ_pos P)]
  nlinarith

lemma alpha_pos : 0 < alpha P :=
  div_pos (by have := P.a_pos; linarith) P.d_pos

lemma σU_pos : 0 < P.σU := lt_trans P.σI_pos P.σI_lt_σU

lemma ratio_pos : 0 < ratio P := div_pos (pow_pos (σU_pos P) 2) (pow_pos P.σI_pos 2)

/-! ### The normal law -/

lemma eta_pos {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : 0 < eta σ x := by
  unfold eta
  have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  positivity

lemma eta_one : eta 1 = gaussianPDFReal 0 1 := by
  funext x
  simp [eta, gaussianPDFReal]

lemma eta_scale {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : eta 1 (x / σ) * σ⁻¹ = eta σ x := by
  unfold eta
  have e : -(x / σ) ^ 2 / (2 * (1 : ℝ) ^ 2) = -x ^ 2 / (2 * σ ^ 2) := by
    field_simp
  rw [e, mul_one, mul_inv]
  ring

lemma integrable_eta_one : Integrable (eta 1) := by
  rw [eta_one]; exact integrable_gaussianPDFReal 0 1

lemma continuous_eta (σ : ℝ) : Continuous (eta σ) := by unfold eta; fun_prop

lemma Phi_eq_cdf : Phi = fun x => cdf (gaussianReal 0 1) x := by
  funext x
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  · rw [Phi, eta_one]
  · exact setIntegral_nonneg measurableSet_Iic fun t _ => gaussianPDFReal_nonneg _ _ _

lemma hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (eta 1 x) x := by
  have h : Phi = fun y => Phi 0 + ∫ t in (0 : ℝ)..y, eta 1 t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_eta_one.integrableOn
      integrable_eta_one.integrableOn]
    unfold Phi; ring
  rw [h]
  have hc := continuous_eta 1
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

lemma strictMono_Phi : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_Phi x).deriv]; exact eta_pos one_pos x

lemma continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi x).continuousAt

lemma tendsto_Phi_atBot : Tendsto Phi atBot (𝓝 0) := by
  rw [Phi_eq_cdf]; exact tendsto_cdf_atBot _

lemma tendsto_Phi_atTop : Tendsto Phi atTop (𝓝 1) := by
  rw [Phi_eq_cdf]; exact tendsto_cdf_atTop _

/-! ### The payoff difference `w` and the threshold probability -/

/-- `u(1 + κ t) - u(1 - κ t)`, the gain from being on the right side when the price is `t` away
from the value. -/
def w (t : ℝ) : ℝ :=
  P.d * P.κ * (alpha P * t + max (t - beta P) 0 + min (t + beta P) 0)

/-- Its derivative away from `±β`. -/
def w' (t : ℝ) : ℝ :=
  P.d * P.κ * (alpha P + (if beta P < t then 1 else 0) + (if t < -beta P then 1 else 0))

lemma continuous_w : Continuous (w P) := by unfold w; fun_prop

lemma w_neg (t : ℝ) : w P (-t) = -w P t := by
  have h1 : max (-t - beta P) 0 = -min (t + beta P) 0 := by
    rw [show -t - beta P = -(t + beta P) by ring]
    simpa using max_neg_neg (t + beta P) 0
  have h2 : min (-t + beta P) 0 = -max (t - beta P) 0 := by
    rw [show -t + beta P = -(t - beta P) by ring]
    simpa using min_neg_neg (t - beta P) 0
  unfold w
  rw [h1, h2]; ring

lemma w_pos {t : ℝ} (ht : 0 < t) : 0 < w P t := by
  have hb := beta_pos P
  have h1 : min (t + beta P) 0 = 0 := min_eq_right (by linarith)
  have h2 : (0 : ℝ) ≤ max (t - beta P) 0 := le_max_right _ _
  have h3 := mul_pos (alpha_pos P) ht
  have h4 := mul_pos P.d_pos (κ_pos P)
  unfold w
  rw [h1]
  exact mul_pos h4 (by linarith)

lemma w'_lower (t : ℝ) : P.d * P.κ * alpha P ≤ w' P t := by
  have h4 := mul_pos P.d_pos (κ_pos P)
  unfold w'
  apply mul_le_mul_of_nonneg_left _ h4.le
  split_ifs <;> linarith

lemma w'_upper (t : ℝ) : w' P t ≤ P.d * P.κ * (alpha P + 2) := by
  have h4 := mul_pos P.d_pos (κ_pos P)
  unfold w'
  apply mul_le_mul_of_nonneg_left _ h4.le
  split_ifs <;> linarith

lemma w'_nonneg (t : ℝ) : 0 ≤ w' P t :=
  le_trans (mul_pos (mul_pos P.d_pos (κ_pos P)) (alpha_pos P)).le (w'_lower P t)

lemma measurable_w' : Measurable (w' P) := by
  unfold w'
  refine Measurable.const_mul (Measurable.add (Measurable.const_add ?_ _) ?_) _
  · exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  · exact Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma hasDerivAt_w {t : ℝ} (h1 : t ≠ beta P) (h2 : t ≠ -beta P) :
    HasDerivAt (w P) (w' P t) t := by
  have hmax : HasDerivAt (fun s => max (s - beta P) 0) (if beta P < t then 1 else 0) t := by
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [ite_eq_right (not_lt.2 h.le)]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [mem_Iio] at hs
      exact max_eq_right (by linarith)
    · rw [ite_eq_left h]
      refine ((hasDerivAt_id t).sub_const (beta P)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [mem_Ioi] at hs
      exact max_eq_left (show 0 ≤ s - beta P by linarith)
  have hmin : HasDerivAt (fun s => min (s + beta P) 0) (if t < -beta P then 1 else 0) t := by
    rcases lt_or_gt_of_ne h2 with h | h
    · rw [ite_eq_left h]
      refine ((hasDerivAt_id t).add_const (beta P)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with s hs
      rw [mem_Iio] at hs
      exact min_eq_left (show s + beta P ≤ 0 by linarith)
    · rw [ite_eq_right (not_lt.2 h.le)]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with s hs
      rw [mem_Ioi] at hs
      exact min_eq_right (by linarith)
  have h := ((((hasDerivAt_id t).const_mul (alpha P)).add hmax).add hmin).const_mul (P.d * P.κ)
  rw [mul_one] at h
  exact h

/-- One formula for the three branches of eq. (5). -/
lemma piStar_eq {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) :
    piStar P p = w P (P.θ + p) / (w P (P.θ - p) + w P (P.θ + p)) := by
  obtain ⟨h1, h2⟩ := hp
  have hb := beta_pos P
  have hbθ := beta_le P
  have hθ := P.θ_pos
  have hk : P.d * P.κ ≠ 0 := (mul_pos P.d_pos (κ_pos P)).ne'
  have zmin : ∀ t : ℝ, 0 < t → min (t + beta P) 0 = 0 := fun t ht => min_eq_right (by linarith)
  unfold piStar w
  rw [zmin (P.θ + p) (by linarith), zmin (P.θ - p) (by linarith), add_zero, add_zero]
  split_ifs with c1 c2
  · rw [max_eq_right (show P.θ + p - beta P ≤ 0 by linarith),
      max_eq_left (show 0 ≤ P.θ - p - beta P by linarith), add_zero, ← mul_add,
      mul_div_mul_left _ _ hk]
    congr 1 <;> ring
  · rw [max_eq_left (show 0 ≤ P.θ + p - beta P by linarith),
      max_eq_left (show 0 ≤ P.θ - p - beta P by linarith), ← mul_add, mul_div_mul_left _ _ hk]
    congr 1 <;> ring
  · rw [max_eq_left (show 0 ≤ P.θ + p - beta P by linarith),
      max_eq_right (show P.θ - p - beta P ≤ 0 by linarith), add_zero, ← mul_add,
      mul_div_mul_left _ _ hk]
    congr 1 <;> ring

/-- `XI` written as a difference of logarithms. -/
def Y (p : ℝ) : ℝ :=
  P.σI ^ 2 / (4 * P.θ) * (Real.log (w P (P.θ + p)) - Real.log (w P (P.θ - p)))

lemma XI_eq {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) : XI P p = Y P p := by
  have hN : 0 < w P (P.θ + p) := w_pos P (by linarith [hp.1])
  have hM : 0 < w P (P.θ - p) := w_pos P (by linarith [hp.2])
  have h : piStar P p / (1 - piStar P p) = w P (P.θ + p) / w P (P.θ - p) := by
    rw [piStar_eq P hp]
    have hs : w P (P.θ - p) + w P (P.θ + p) ≠ 0 := (add_pos hM hN).ne'
    rw [one_sub_div hs, add_sub_cancel_right, div_div_div_cancel_right₀ hs]
  unfold XI Y
  rw [h, Real.log_div hN.ne' hM.ne']
  congr 2
  ring

lemma Y_zero : Y P 0 = 0 := by simp [Y]

/-- The derivative of `Y` away from the two kinks. -/
def Y' (p : ℝ) : ℝ :=
  P.σI ^ 2 / (4 * P.θ) *
    (w' P (P.θ + p) / w P (P.θ + p) + w' P (P.θ - p) / w P (P.θ - p))

/-- The two prices where `π*` has a kink. -/
def K : Set ℝ := {-P.θ + beta P, P.θ - beta P}

lemma K_countable : (K P).Countable := ((Set.finite_singleton _).insert _).countable

lemma hasDerivAt_w_plus {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) :
    HasDerivAt (fun q => w P (P.θ + q)) (w' P (P.θ + p)) p := by
  have hb := beta_pos P
  have h1 : P.θ + p ≠ beta P := fun h => hK (Or.inl (by linarith))
  have h2 : P.θ + p ≠ -beta P := by intro h; linarith [hp.1]
  exact (hasDerivAt_w P h1 h2).comp_const_add P.θ p

lemma hasDerivAt_w_minus {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) :
    HasDerivAt (fun q => w P (P.θ - q)) (-w' P (P.θ - p)) p := by
  have hb := beta_pos P
  have h1 : P.θ - p ≠ beta P := fun h => hK (Or.inr (mem_singleton_iff.2 (by linarith)))
  have h2 : P.θ - p ≠ -beta P := by intro h; linarith [hp.2]
  exact (hasDerivAt_w P h1 h2).comp_const_sub P.θ p

lemma hasDerivAt_Y {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) :
    HasDerivAt (Y P) (Y' P p) p := by
  have hN : 0 < w P (P.θ + p) := w_pos P (by linarith [hp.1])
  have hM : 0 < w P (P.θ - p) := w_pos P (by linarith [hp.2])
  have h := (((hasDerivAt_w_plus P hp hK).log hN.ne').sub
    ((hasDerivAt_w_minus P hp hK).log hM.ne')).const_mul (P.σI ^ 2 / (4 * P.θ))
  refine h.congr_deriv ?_
  unfold Y'
  ring

lemma deriv_XI {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) : deriv (XI P) p = Y' P p := by
  refine ((hasDerivAt_Y P hp hK).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using XI_eq P hq

lemma Y'_nonneg {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) : 0 ≤ Y' P p := by
  have hN : 0 < w P (P.θ + p) := w_pos P (by linarith [hp.1])
  have hM : 0 < w P (P.θ - p) := w_pos P (by linarith [hp.2])
  have hθ := P.θ_pos
  exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith))
    (add_nonneg (div_nonneg (w'_nonneg P _) hN.le) (div_nonneg (w'_nonneg P _) hM.le))

lemma continuousOn_Y : ContinuousOn (Y P) (Ioo (-P.θ) P.θ) := by
  have hw := continuous_w P
  refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
  · exact ContinuousOn.log (by fun_prop) fun p hp => (w_pos P (by linarith [hp.1])).ne'
  · exact ContinuousOn.log (by fun_prop) fun p hp => (w_pos P (by linarith [hp.2])).ne'

lemma w_zero : w P 0 = 0 := by
  have h := w_neg P 0
  rw [neg_zero] at h
  linarith

lemma tendsto_log_w {f : ℝ → ℝ} {l : Filter ℝ} (hf : Tendsto f l (𝓝 0))
    (hpos : ∀ᶠ p in l, 0 < f p) : Tendsto (fun p => Real.log (w P (f p))) l atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h := ((continuous_w P).tendsto 0).comp hf
    rwa [w_zero] at h
  · filter_upwards [hpos] with p hp using w_pos P hp

lemma tendsto_Y_left : Tendsto (Y P) (𝓝[>] (-P.θ)) atBot := by
  have hθ := P.θ_pos
  have hw := continuous_w P
  have h1 : Tendsto (fun p => Real.log (w P (P.θ + p))) (𝓝[>] (-P.θ)) atBot := by
    refine tendsto_log_w P ?_ ?_
    · have : ContinuousWithinAt (fun p => P.θ + p) (Ioi (-P.θ)) (-P.θ) := by fun_prop
      simpa [ContinuousWithinAt] using this
    · filter_upwards [self_mem_nhdsWithin] with p (hp : -P.θ < p)
      linarith
  have h2 : Tendsto (fun p => -Real.log (w P (P.θ - p))) (𝓝[>] (-P.θ))
      (𝓝 (-Real.log (w P (P.θ - -P.θ)))) := by
    have hne : w P (P.θ - -P.θ) ≠ 0 := (w_pos P (by linarith)).ne'
    have : ContinuousAt (fun p => Real.log (w P (P.θ - p))) (-P.θ) :=
      ContinuousAt.log (f := fun p => w P (P.θ - p)) (by fun_prop) hne
    exact this.neg.continuousWithinAt
  have h := h1.atBot_add h2
  have hc : 0 < P.σI ^ 2 / (4 * P.θ) := div_pos (pow_pos P.σI_pos 2) (by linarith)
  refine (h.const_mul_atBot hc).congr fun p => ?_
  unfold Y; ring

lemma tendsto_Y_right : Tendsto (Y P) (𝓝[<] P.θ) atTop := by
  have hθ := P.θ_pos
  have hw := continuous_w P
  have h1 : Tendsto (fun p => -Real.log (w P (P.θ - p))) (𝓝[<] P.θ) atTop := by
    refine tendsto_neg_atBot_atTop.comp (tendsto_log_w P ?_ ?_)
    · have : ContinuousWithinAt (fun p => P.θ - p) (Iio P.θ) P.θ := by fun_prop
      simpa [ContinuousWithinAt] using this
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p < P.θ)
      linarith
  have h2 : Tendsto (fun p => Real.log (w P (P.θ + p))) (𝓝[<] P.θ)
      (𝓝 (Real.log (w P (P.θ + P.θ)))) := by
    have hne : w P (P.θ + P.θ) ≠ 0 := (w_pos P (by linarith)).ne'
    have : ContinuousAt (fun p => Real.log (w P (P.θ + p))) P.θ :=
      ContinuousAt.log (by fun_prop) hne
    exact this.continuousWithinAt
  have h := h2.add_atTop h1
  have hc : 0 < P.σI ^ 2 / (4 * P.θ) := div_pos (pow_pos P.σI_pos 2) (by linarith)
  refine (h.const_mul_atTop hc).congr fun p => ?_
  unfold Y; ring

/-! ### The probability of going short, as a function of the price -/

/-- `Φ((k Y(p) - m)/σ)`: the probability that a manager with noise `σ` and threshold `k XI`
sells, in state `m`. -/
def F (σ k m p : ℝ) : ℝ := Phi ((k * Y P p - m) / σ)

/-- `F` extended by its limits to the closed interval of prices. -/
def G (σ k m : ℝ) : ℝ → ℝ := extendFrom (Ioo (-P.θ) P.θ) (F P σ k m)

/-- The derivative of `F`. -/
def G' (σ k m p : ℝ) : ℝ := eta σ (k * Y P p - m) * k * Y' P p

section
variable {σ k : ℝ} (hσ : 0 < σ) (hk : 0 < k) (m : ℝ)
include hσ hk

omit hσ hk in
lemma continuousOn_F : ContinuousOn (F P σ k m) (Ioo (-P.θ) P.θ) :=
  continuous_Phi.comp_continuousOn
    (((continuousOn_const.mul (continuousOn_Y P)).sub continuousOn_const).div_const _)

lemma F_left : Tendsto (F P σ k m) (𝓝[>] (-P.θ)) (𝓝 0) := by
  refine tendsto_Phi_atBot.comp (Tendsto.atBot_div_const hσ ?_)
  simpa [sub_eq_add_neg] using
    tendsto_atBot_add_const_right _ (-m) ((tendsto_Y_left P).const_mul_atBot hk)

lemma F_right : Tendsto (F P σ k m) (𝓝[<] P.θ) (𝓝 1) := by
  refine tendsto_Phi_atTop.comp (Tendsto.atTop_div_const hσ ?_)
  simpa [sub_eq_add_neg] using
    tendsto_atTop_add_const_right _ (-m) ((tendsto_Y_right P).const_mul_atTop hk)

lemma continuousOn_G : ContinuousOn (G P σ k m) (Icc (-P.θ) P.θ) :=
  continuousOn_Icc_extendFrom_Ioo (continuousOn_F P m)
    (F_left P hσ hk m) (F_right P hσ hk m)

lemma G_at_left : G P σ k m (-P.θ) = 0 :=
  eq_lim_at_left_extendFrom_Ioo (by linarith [P.θ_pos]) (F_left P hσ hk m)

lemma G_at_right : G P σ k m P.θ = 1 :=
  eq_lim_at_right_extendFrom_Ioo (by linarith [P.θ_pos]) (F_right P hσ hk m)

lemma G_eq {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) : G P σ k m p = F P σ k m p :=
  extendFrom_extends (continuousOn_F P m) p hp

lemma hasDerivAt_G {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) :
    HasDerivAt (G P σ k m) (G' P σ k m p) p := by
  have h : HasDerivAt (F P σ k m) (G' P σ k m p) p := by
    have h1 := (((hasDerivAt_Y P hp hK).const_mul k).sub_const m).div_const σ
    refine ((hasDerivAt_Phi _).comp p h1).congr_deriv ?_
    rw [G', ← eta_scale hσ]
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq using G_eq P hσ hk m hq

lemma integrable_G' : IntervalIntegrable (G' P σ k m) volume (-P.θ) P.θ := by
  have hb := beta_pos P
  have hbθ := beta_le P
  have piece : ∀ u v : ℝ, -P.θ ≤ u → u ≤ v → v ≤ P.θ → (∀ p ∈ Ioo u v, p ∉ K P) →
      IntervalIntegrable (G' P σ k m) volume u v := by
    intro u v hu huv hv hK
    have sub : Ioo u v ⊆ Ioo (-P.θ) P.θ := Ioo_subset_Ioo hu hv
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      ((continuousOn_G P hσ hk m).mono (Icc_subset_Icc hu hv))
      (fun p hp => hasDerivAt_G P hσ hk m (sub hp) (hK p hp)) (fun p hp => ?_)
    exact mul_nonneg (mul_nonneg (eta_pos hσ _).le hk.le) (Y'_nonneg P (sub hp))
  have out : ∀ p : ℝ, p ≠ -P.θ + beta P → p ≠ P.θ - beta P → p ∉ K P := by
    intro p h1 h2 h
    rcases h with h | h
    · exact h1 h
    · exact h2 h
  refine ((piece (-P.θ) (-P.θ + beta P) le_rfl (by linarith) (by linarith [P.θ_pos]) ?_).trans
    (piece (-P.θ + beta P) (P.θ - beta P) (by linarith) (by linarith) (by linarith) ?_)).trans
    (piece (P.θ - beta P) P.θ (by linarith [P.θ_pos]) (by linarith) le_rfl ?_)
  · intro p hp
    exact out p (by linarith [hp.2]) (by linarith [hp.2])
  · intro p hp
    exact out p (by linarith [hp.1]) (by linarith [hp.2])
  · intro p hp
    exact out p (by linarith [hp.1]) (by linarith [hp.1])

/-- The price density integrates to one (from `θ_L` to `θ_H`). -/
lemma integral_G' : ∫ p in (-P.θ)..P.θ, G' P σ k m p = 1 := by
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (G P σ k m)
    (G' P σ k m) (a := -P.θ) (b := P.θ) (by linarith [P.θ_pos]) (K_countable P)
    (continuousOn_G P hσ hk m) (fun p hp => hasDerivAt_G P hσ hk m hp.1 hp.2)
    (integrable_G' P hσ hk m)
  rw [h, G_at_right P hσ hk m, G_at_left P hσ hk m, sub_zero]

end

/-! ### The heart of the matter -/

/-- The difference between the uninformed and the informed probability of selling. -/
def D (m p : ℝ) : ℝ := G P P.σU (ratio P) m p - G P P.σI 1 m p

lemma continuousOn_D (m : ℝ) : ContinuousOn (D P m) (Icc (-P.θ) P.θ) :=
  (continuousOn_G P (σU_pos P) (ratio_pos P) m).sub (continuousOn_G P P.σI_pos one_pos m)

lemma D_ne_zero {m : ℝ} (hm : m ≠ 0) : D P m 0 ≠ 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-P.θ) P.θ := ⟨by linarith [P.θ_pos], P.θ_pos⟩
  unfold D
  rw [G_eq P (σU_pos P) (ratio_pos P) m h0, G_eq P P.σI_pos one_pos m h0, F, F, Y_zero]
  refine sub_ne_zero.2 fun h => ?_
  have h' := strictMono_Phi.injective h
  rw [mul_zero, mul_zero, zero_sub,
    div_eq_div_iff (σU_pos P).ne' P.σI_pos.ne'] at h'
  have h2 : m * (P.σU - P.σI) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hm h3
  · exact absurd P.σI_lt_σU (by linarith)

set_option maxHeartbeats 1000000 in
/-- For any weight `W` that falls at rate at least `μ`, the integral of `W D (dF_I - dF_U)` is
negative: it equals one half of the integral of `D² dW`. -/
lemma key {m μ C : ℝ} (hm : m ≠ 0) (hμ : 0 < μ) (W W' : ℝ → ℝ)
    (hW : ContinuousOn W (Icc (-P.θ) P.θ))
    (hW' : ∀ p ∈ Ioo (-P.θ) P.θ \ K P, HasDerivAt W (W' p) p)
    (hmeas : Measurable W') (hbd : ∀ p, |W' p| ≤ C) (hup : ∀ p, W' p ≤ -μ) :
    ∫ p in (-P.θ)..P.θ, W p * D P m p * (G' P P.σI 1 m p - G' P P.σU (ratio P) m p) < 0 := by
  have hθ := P.θ_pos
  have hle : -P.θ ≤ P.θ := by linarith
  have hu : uIcc (-P.θ) P.θ = Icc (-P.θ) P.θ := uIcc_of_le hle
  have hD := continuousOn_D P m
  have iD2 : IntervalIntegrable (fun p => D P m p ^ 2) volume (-P.θ) P.θ :=
    ContinuousOn.intervalIntegrable (by rw [hu]; exact hD.pow 2)
  have i1 : IntervalIntegrable (fun p => W' p * (D P m p ^ 2 / 2)) volume (-P.θ) P.θ := by
    refine IntervalIntegrable.mono_fun' (g := fun p => C * (D P m p ^ 2 / 2))
      ((iD2.div_const 2).const_mul C) ?_ ?_
    · exact (hmeas.aestronglyMeasurable).mul (iD2.div_const 2).def'.aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      have h0 : (0 : ℝ) ≤ D P m p ^ 2 / 2 := by positivity
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_right (hbd p) h0
  have i2 : IntervalIntegrable
      (fun p => W p * D P m p * (G' P P.σI 1 m p - G' P P.σU (ratio P) m p))
      volume (-P.θ) P.θ :=
    ((integrable_G' P P.σI_pos one_pos m).sub
      (integrable_G' P (σU_pos P) (ratio_pos P) m)).continuousOn_mul (by rw [hu]; exact hW.mul hD)
  have h0 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun p => W p * (D P m p ^ 2 / 2))
    (fun p => W' p * (D P m p ^ 2 / 2)
      - W p * D P m p * (G' P P.σI 1 m p - G' P P.σU (ratio P) m p))
    hle (K_countable P) (hW.mul ((hD.pow 2).div_const 2))
    (fun p hp => by
      have hDd : HasDerivAt (D P m) (G' P P.σU (ratio P) m p - G' P P.σI 1 m p) p :=
        (hasDerivAt_G P (σU_pos P) (ratio_pos P) m hp.1 hp.2).sub
          (hasDerivAt_G P P.σI_pos one_pos m hp.1 hp.2)
      refine ((hW' p hp).mul ((hDd.pow 2).div_const 2)).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast
      ring)
    (i1.sub i2)
  have z1 : D P m P.θ = 0 := by
    unfold D
    rw [G_at_right P (σU_pos P) (ratio_pos P), G_at_right P P.σI_pos one_pos, sub_self]
  have z2 : D P m (-P.θ) = 0 := by
    unfold D
    rw [G_at_left P (σU_pos P) (ratio_pos P), G_at_left P P.σI_pos one_pos, sub_self]
  rw [intervalIntegral.integral_sub i1 i2, z1, z2] at h0
  have e : ∫ p in (-P.θ)..P.θ, W p * D P m p * (G' P P.σI 1 m p - G' P P.σU (ratio P) m p)
      = ∫ p in (-P.θ)..P.θ, W' p * (D P m p ^ 2 / 2) := by
    simp at h0
    linarith
  rw [e]
  have hpos : 0 < ∫ p in (-P.θ)..P.θ, D P m p ^ 2 := by
    refine intervalIntegral.integral_pos (by linarith) (hD.pow 2) (fun p _ => sq_nonneg _)
      ⟨0, ⟨by linarith, hθ.le⟩, ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (D_ne_zero P hm)).symm
  calc ∫ p in (-P.θ)..P.θ, W' p * (D P m p ^ 2 / 2)
      ≤ ∫ p in (-P.θ)..P.θ, (-μ / 2) * D P m p ^ 2 := by
        refine intervalIntegral.integral_mono_on hle i1 (iD2.const_mul _) fun p _ => ?_
        have := mul_le_mul_of_nonneg_right (hup p) (show (0:ℝ) ≤ D P m p ^ 2 / 2 by positivity)
        linarith
    _ = (-μ / 2) * ∫ p in (-P.θ)..P.θ, D P m p ^ 2 := intervalIntegral.integral_const_mul _ _
    _ < 0 := mul_neg_of_neg_of_pos (by linarith) hpos

/-! ### From eq. (19)-(20) to the two weighted integrals -/

lemma Delta_eq (θi p : ℝ) :
    Delta P θi p = w P (θi - p) *
      (Phi ((ratio P * XI P p - θi) / P.σU) - Phi ((XI P p - θi) / P.σI)) := by
  have hκ := κ_pos P
  have hb := beta_pos P
  have hc : P.c = 1 + P.κ * beta P := by
    unfold beta; rw [mul_div_cancel₀ _ hκ.ne']; ring
  have ha : P.a = alpha P * P.d / 2 := by
    unfold alpha; rw [div_mul_cancel₀ _ P.d_pos.ne']; ring
  have hbr : -2 * P.a * P.κ * (θi - p)
      + P.d * (1 - P.κ * (θi - p) - P.c) * (if θi + (P.c - 1) / P.κ ≤ p then 1 else 0)
      - P.d * (1 + P.κ * (θi - p) - P.c) * (if p ≤ θi - (P.c - 1) / P.κ then 1 else 0)
      = -w P (θi - p) := by
    have e : (P.c - 1) / P.κ = beta P := rfl
    rw [e, ha, hc]
    unfold w
    by_cases h1 : θi + beta P ≤ p
    · have h2 : ¬ p ≤ θi - beta P := by intro h; linarith
      rw [ite_eq_left h1, ite_eq_right h2, max_eq_right (show θi - p - beta P ≤ 0 by linarith),
        min_eq_left (show θi - p + beta P ≤ 0 by linarith)]
      ring
    · rw [ite_eq_right h1]
      push Not at h1
      rw [min_eq_right (show 0 ≤ θi - p + beta P by linarith)]
      by_cases h2 : p ≤ θi - beta P
      · rw [ite_eq_left h2, max_eq_left (show 0 ≤ θi - p - beta P by linarith)]
        ring
      · rw [ite_eq_right h2]
        push Not at h2
        rw [max_eq_right (show θi - p - beta P ≤ 0 by linarith)]
        ring
  unfold Delta ratio
  rw [hbr]
  ring

/-- Almost every price used in an integral is inside `(θ_L, θ_H)` and away from the kinks. -/
lemma ae_good : ∀ᵐ p ∂volume, p ∈ uIoc (-P.θ) P.θ → p ∈ Ioo (-P.θ) P.θ ∧ p ∉ K P := by
  have hc : (insert P.θ (K P)).Countable := (K_countable P).insert _
  filter_upwards [hc.ae_notMem volume] with p hp h
  rw [uIoc_of_le (by linarith [P.θ_pos])] at h
  simp only [mem_insert_iff, not_or] at hp
  exact ⟨⟨h.1, lt_of_le_of_ne h.2 hp.1⟩, hp.2⟩

lemma Delta_on {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (m : ℝ) :
    Delta P m p = w P (m - p) * D P m p := by
  rw [Delta_eq, D, G_eq P (σU_pos P) (ratio_pos P) m hp, G_eq P P.σI_pos one_pos m hp,
    XI_eq P hp, F, F, one_mul]

lemma fI_on {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) (m : ℝ) :
    fI P m p = G' P P.σI 1 m p := by
  rw [fI, G', deriv_XI P hp hK, XI_eq P hp, one_mul, mul_one]

lemma fU_on {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) (m : ℝ) :
    fU P m p = G' P P.σU (ratio P) m p := by
  rw [fU, G', deriv_XI P hp hK, XI_eq P hp, ratio]

lemma integrandA_on {p : ℝ} (hp : p ∈ Ioo (-P.θ) P.θ) (hK : p ∉ K P) (m : ℝ) :
    integrandA P m p
      = w P (m - p) * D P m p * (G' P P.σI 1 m p - G' P P.σU (ratio P) m p) := by
  rw [← fI_on P hp hK, ← fU_on P hp hK, ← Delta_on P hp]
  unfold integrandA fI fU
  ring

lemma state_high : ∫ p in (-P.θ)..P.θ, integrandA P P.θ p < 0 := by
  have hdk := mul_pos P.d_pos (κ_pos P)
  have hw := continuous_w P
  have h := key P (m := P.θ) (μ := P.d * P.κ * alpha P) (C := P.d * P.κ * (alpha P + 2))
    P.θ_pos.ne' (mul_pos hdk (alpha_pos P)) (fun p => w P (P.θ - p))
    (fun p => -w' P (P.θ - p)) (by fun_prop) (fun p hp => hasDerivAt_w_minus P hp.1 hp.2)
    ((measurable_w' P).comp (measurable_const.sub measurable_id)).neg
    (fun p => by
      rw [abs_neg, abs_of_nonneg (w'_nonneg P _)]; exact w'_upper P _)
    (fun p => neg_le_neg (w'_lower P _))
  refine lt_of_eq_of_lt (intervalIntegral.integral_congr_ae ?_) h
  filter_upwards [ae_good P] with p hp hmem
  exact integrandA_on P (hp hmem).1 (hp hmem).2 _

lemma state_low : ∫ p in (-P.θ)..P.θ, integrandA P (-P.θ) p < 0 := by
  have hdk := mul_pos P.d_pos (κ_pos P)
  have hw := continuous_w P
  have h := key P (m := -P.θ) (μ := P.d * P.κ * alpha P) (C := P.d * P.κ * (alpha P + 2))
    (neg_ne_zero.2 P.θ_pos.ne') (mul_pos hdk (alpha_pos P)) (fun p => -w P (P.θ + p))
    (fun p => -w' P (P.θ + p)) (by fun_prop)
    (fun p hp => (hasDerivAt_w_plus P hp.1 hp.2).neg)
    ((measurable_w' P).comp (measurable_const.add measurable_id)).neg
    (fun p => by
      rw [abs_neg, abs_of_nonneg (w'_nonneg P _)]; exact w'_upper P _)
    (fun p => neg_le_neg (w'_lower P _))
  refine lt_of_eq_of_lt (intervalIntegral.integral_congr_ae ?_) h
  filter_upwards [ae_good P] with p hp hmem
  have e : w P (-P.θ - p) = -w P (P.θ + p) := by
    rw [← w_neg]; congr 1; ring
  rw [integrandA_on P (hp hmem).1 (hp hmem).2, e]

/-! ### The results -/

/-- **`A < 0` always holds**: information acquisition is a strategic substitute for every
admissible contract, noise demand limit and signal precision. -/
theorem A_neg : A P < 0 := by
  have h1 := state_high P
  have h2 := state_low P
  unfold A
  linarith

/-- With the limits exactly as typeset the number has the opposite sign: it is `-A`. -/
theorem A_printed_eq : A_printed P = -A P := by
  unfold A_printed A
  rw [intervalIntegral.integral_symm (-P.θ) P.θ,
    intervalIntegral.integral_symm (a := -P.θ) (b := P.θ)]
  ring

/-- `fI` and `fU` are probability densities on the set of prices `(θ_L, θ_H)`. -/
theorem densities_integrate_to_one (m : ℝ) :
    (∫ p in Ioo (-P.θ) P.θ, fI P m p) = 1 ∧ (∫ p in Ioo (-P.θ) P.θ, fU P m p) = 1 := by
  have hle : -P.θ ≤ P.θ := by linarith [P.θ_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle]
  constructor
  · rw [← integral_G' P P.σI_pos one_pos m]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_good P] with p hp hmem
    exact fI_on P (hp hmem).1 (hp hmem).2 _
  · rw [← integral_G' P (σU_pos P) (ratio_pos P) m]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_good P] with p hp hmem
    exact fU_on P (hp hmem).1 (hp hmem).2 _

/-- The expected gain from information is `μ A + B` (Theorem 2.2's equation), with `A` and `B`
integrated from `θ_L` to `θ_H`. -/
theorem gain_eq (μ : ℝ) : gain P μ = μ * A P + B P := by
  have hle : -P.θ ≤ P.θ := by linarith [P.θ_pos]
  have hu : uIcc (-P.θ) P.θ = Icc (-P.θ) P.θ := uIcc_of_le hle
  have hw := continuous_w P
  have one : ∀ m : ℝ,
      (∫ p in Ioo (-P.θ) P.θ, Delta P m p * (μ * fI P m p + (1 - μ) * fU P m p))
        = μ * (∫ p in (-P.θ)..P.θ, integrandA P m p) + ∫ p in (-P.θ)..P.θ, integrandB P m p := by
    intro m
    have hc : ContinuousOn (fun p => w P (m - p) * D P m p) (uIcc (-P.θ) P.θ) := by
      rw [hu]
      exact (hw.comp (continuous_const.sub continuous_id)).continuousOn.mul (continuousOn_D P m)
    have iI := (integrable_G' P P.σI_pos one_pos m).continuousOn_mul hc
    have iU := (integrable_G' P (σU_pos P) (ratio_pos P) m).continuousOn_mul hc
    have eA : (∫ p in (-P.θ)..P.θ, integrandA P m p)
        = (∫ p in (-P.θ)..P.θ, w P (m - p) * D P m p * G' P P.σI 1 m p)
          - ∫ p in (-P.θ)..P.θ, w P (m - p) * D P m p * G' P P.σU (ratio P) m p := by
      rw [← intervalIntegral.integral_sub iI iU]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_good P] with p hp hmem
      rw [integrandA_on P (hp hmem).1 (hp hmem).2]
      ring
    have eB : (∫ p in (-P.θ)..P.θ, integrandB P m p)
        = ∫ p in (-P.θ)..P.θ, w P (m - p) * D P m p * G' P P.σU (ratio P) m p := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_good P] with p hp hmem
      rw [← Delta_on P (hp hmem).1, ← fU_on P (hp hmem).1 (hp hmem).2]
      unfold integrandB fU
      ring
    have eG : (∫ p in (-P.θ)..P.θ, Delta P m p * (μ * fI P m p + (1 - μ) * fU P m p))
        = μ * (∫ p in (-P.θ)..P.θ, w P (m - p) * D P m p * G' P P.σI 1 m p)
          + (1 - μ) * ∫ p in (-P.θ)..P.θ, w P (m - p) * D P m p * G' P P.σU (ratio P) m p := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (iI.const_mul _) (iU.const_mul _)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_good P] with p hp hmem
      rw [Delta_on P (hp hmem).1, fI_on P (hp hmem).1 (hp hmem).2,
        fU_on P (hp hmem).1 (hp hmem).2]
      ring
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle, eG, eA, eB]
    ring
  unfold gain A B
  rw [one, one]
  ring

/-- The assumptions can be met. -/
example : Par :=
  { θ := 1, a := 1, d := 1, c := 2, κ := 2, σI := 1, σU := 2,
    θ_pos := by norm_num, a_pos := by norm_num, d_pos := by norm_num,
    one_lt_c := by norm_num, leverage := by norm_num, σI_pos := by norm_num,
    σI_lt_σU := by norm_num }

#print axioms A_neg
#print axioms A_printed_eq
#print axioms densities_integrate_to_one
#print axioms gain_eq

end

end MalamudPetrov
