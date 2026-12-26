import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The plan of Kyle, Obizhaeva and Wang (2018) beats every plan under the budget rule (A20)

One trader, belief `P`, information `𝓕`. Time is the real line; only `t ≥ 0` matters, and a
process may be continued before time 0 by its value at time 0.
`∫⁻` is the Lebesgue integral of a nonnegative function (it may be infinite), and `P⁻[X|𝓕 t]`
is the conditional mean of a nonnegative `X` (it may be infinite, it is never set to 0).

What is assumed: the model and the plan of the paper as given processes, and FACTS 1 to 5 in
`Market`, all about processes of the model. Nothing is assumed about a competing plan beyond
measurability, its accounts and the budget rule.

How the proof goes. No stochastic integral is used: `∫ S dN` is written by parts, since
`S = ∫ x`. In place of stopping times it uses that `exp(a ∫ S dN - (a²σ²/2) ∫ e^{-rs} S² ds)` has
conditional mean at most one (`exp_bound`), and in place of Jensen's inequality the tangent line
of the logarithm (`neg_part_le`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace KOWV

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `N` moves on `[0,T]` like the integral `σ ∫ e^{-r s} dB_s` of a fixed function against a
Brownian motion of the filtration: the step from `s` to `t` is independent of what is known at `s`
and is normal with mean 0 and variance `σ² ∫_s^t e^{-2ru} du`. -/
def DiscountedNoise (μ : Measure Ω) (𝓕 : Filtration ℝ mΩ) (r σ T : ℝ) (N : ℝ → Ω → ℝ) : Prop :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
    Indep (𝓕 s) (MeasurableSpace.comap (fun ω => N t ω - N s ω) inferInstance) μ ∧
    μ.map (fun ω => N t ω - N s ω) =
      gaussianReal 0 (Real.toNNReal
        (σ ^ 2 * ((Real.exp (-(2 * r * s)) - Real.exp (-(2 * r * t))) / (2 * r))))

/-- The money and share accounts of a plan `(c, x)` along one path `ω`, for a trader who starts with
`S0` shares and money `M0`, faces the price `p + lam S + kap x`, and receives the dividend `D`. -/
structure Accounts (r lam kap S0 M0 : ℝ) (D p c x S M : ℝ → ℝ) : Prop where
  /-- consumption is integrable on bounded intervals -/
  c_int : ∀ t, 0 ≤ t → IntervalIntegrable c volume 0 t
  /-- the trading rate is square integrable on bounded intervals -/
  x_sq : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => x s ^ 2) volume 0 t
  /-- `dS = x dt` -/
  S_eq : ∀ t, 0 ≤ t → S t = S0 + ∫ s in (0:ℝ)..t, x s
  /-- the money account has continuous paths (it is an integral) -/
  M_cont : ContinuousOn M (Ici 0)
  /-- `dM = (r M + S D - c - (p + lam S + kap x) x) dt` -/
  M_eq : ∀ t, 0 ≤ t →
    M t = M0 + ∫ s in (0:ℝ)..t, (r * M s + S s * D s - c s - (p s + lam * S s + kap * x s) * x s)

/-- The market in which the trader acts and the plan of the paper. The fields up to `cs_eq` are the
model; the five fields after it are the facts taken over, all on processes of the model. -/
structure Market (P : Measure Ω) (𝓕 : Filtration ℝ mΩ) where
  /-- interest rate, time preference, risk aversion, the two price impacts -/
  (r ρ A lam kap : ℝ)
  r_pos : 0 < r
  ρ_pos : 0 < ρ
  A_pos : 0 < A
  lam_pos : 0 < lam
  kap_pos : 0 < kap
  /-- starting shares and money -/
  (S0 M0 : ℝ)
  /-- `D` is all that one share pays the trader per unit of time, and `h = (h1, h2, h3)` are the
  signals. In the model of Conjecture 1, `D` is the dividend, `h1 = H_n`, `h2 = H_{-n}` and `h3 = 0`.
  With private values (Conjecture 2), `D` is the whole flow: the dividend plus the private benefit
  `π_J H^J`, and `h3 = H^J`. -/
  (D h1 h2 h3 : ℝ → Ω → ℝ)
  D_adapted : Adapted 𝓕 D
  h1_adapted : Adapted 𝓕 h1
  h2_adapted : Adapted 𝓕 h2
  h3_adapted : Adapted 𝓕 h3
  D_cont : ∀ ω, Continuous fun t => D t ω
  h1_cont : ∀ ω, Continuous fun t => h1 t ω
  h2_cont : ∀ ω, Continuous fun t => h2 t ω
  h3_cont : ∀ ω, Continuous fun t => h3 t ω
  /-- `kD = 1/(r + α_D)`, the common coefficient of `D` in the price and in the value of a share;
  the coefficients of the signals in the price intercept `p` and in the value `F` of a share.
  With private values `p3 = - π_J / (r + α_D)`, so that the price does not contain `H^J`. -/
  (kD p1 p2 p3 f1 f2 f3 : ℝ)
  /-- the plan of the paper: consumption, trading rate, shares, money -/
  (cs xs Ss Ms : ℝ → Ω → ℝ)
  Ss_adapted : Adapted 𝓕 Ss
  Ms_adapted : Adapted 𝓕 Ms
  Ss_cont : ∀ ω, Continuous fun t => Ss t ω
  Ms_cont : ∀ ω, Continuous fun t => Ms t ω
  star_accounts : ∀ ω, Accounts r lam kap S0 M0 (fun t => D t ω)
    (fun t => kD * D t ω + p1 * h1 t ω + p2 * h2 t ω + p3 * h3 t ω)
    (fun t => cs t ω) (fun t => xs t ω) (fun t => Ss t ω) (fun t => Ms t ω)
  /-- the trading rate `x*` is linear in the shares held and the signals, (A41) -/
  (x0 x1 x2 x3 : ℝ)
  xs_eq : ∀ t ω, xs t ω = x0 * Ss t ω + x1 * h1 t ω + x2 * h2 t ω + x3 * h3 t ω
  /-- consumption `c*` is `r (M* + kD S* D)` plus a quadratic form in `(S*, h)` plus a constant:
  the first order condition for the value function (A37), with `ψ_SD = - r A kD` -/
  (b0 b11 b12 b13 b14 b22 b23 b24 b33 b34 b44 : ℝ)
  cs_eq : ∀ t ω, cs t ω = r * (Ms t ω + kD * Ss t ω * D t ω) + b0 + b11 * Ss t ω ^ 2
    + b12 * Ss t ω * h1 t ω + b13 * Ss t ω * h2 t ω + b14 * Ss t ω * h3 t ω
    + b22 * h1 t ω ^ 2 + b23 * h1 t ω * h2 t ω + b24 * h1 t ω * h3 t ω
    + b33 * h2 t ω ^ 2 + b34 * h2 t ω * h3 t ω + b44 * h3 t ω ^ 2
  /-- FACT 1. The discounted marginal utility along the plan of the paper is `e^{-rt}` times a
  positive martingale `Z` with `Z_0 = 1`. True because the value function solves the Bellman
  equation and `Z` is a Girsanov density with a drift of linear growth. -/
  (Z : ℝ → Ω → ℝ) (ζ0 : ℝ)
  Z_mart : Martingale Z 𝓕 P
  Z_pos : ∀ t ω, 0 < Z t ω
  Z_zero : ∀ ω, Z 0 ω = 1
  Z_cont : ∀ ω, Continuous fun t => Z t ω
  ζ0_pos : 0 < ζ0
  Z_eq : ∀ t, 0 ≤ t → ∀ ω,
    Real.exp (-(ρ * t) - A * cs t ω) = ζ0 * Real.exp (-(r * t)) * Z t ω
  /-- FACT 2. `e^{-rt} F_t + ∫_0^t e^{-rs} D_s ds`, the value of a share with its past dividends, is
  a Brownian integral of `σ e^{-rs}` under `P`. True because `F` is the expected discounted dividend
  and `D, h` solve a linear equation with constant coefficients: `dF = (r F - D) dt + σ dB`. -/
  (σF : ℝ)
  F_noise : ∀ T, DiscountedNoise P 𝓕 r σF T fun t ω =>
    Real.exp (-(r * t)) * (kD * D t ω + f1 * h1 t ω + f2 * h2 t ω + f3 * h3 t ω)
      + ∫ s in (0:ℝ)..t, Real.exp (-(r * s)) * D s ω
  /-- FACT 3. For `q* = p + lam S* + 2 kap x*` the same holds for
  `e^{-rt} q*_t + ∫_0^t e^{-rs} (D_s - lam x*_s) ds` under the measure with density `Z_T` on
  `[0,T]`. True by Girsanov's theorem: under it `dq* = (r q* - D + lam x*) dt + ν dB`. -/
  (ν : ℝ)
  q_noise : ∀ T, 0 ≤ T →
    DiscountedNoise (P.withDensity fun ω => ENNReal.ofReal (Z T ω)) 𝓕 r ν T fun t ω =>
      Real.exp (-(r * t)) * (kD * D t ω + p1 * h1 t ω + p2 * h2 t ω + p3 * h3 t ω
        + lam * Ss t ω + 2 * kap * xs t ω)
        + ∫ s in (0:ℝ)..t, Real.exp (-(r * s)) * (D s ω - lam * xs s ω)
  /-- FACT 4. The signals are stable under `P`: their later second moment, given what is known now,
  is at most a constant times one plus their present square. -/
  (Kh : ℝ)
  h_stable : ∀ t s, 0 ≤ t → t ≤ s →
    P⁻[fun ω => ENNReal.ofReal (h1 s ω ^ 2 + h2 s ω ^ 2 + h3 s ω ^ 2) | 𝓕 t]
      ≤ᵐ[P] fun ω => ENNReal.ofReal (Kh * (1 + h1 t ω ^ 2 + h2 t ω ^ 2 + h3 t ω ^ 2))
  /-- FACT 5. Under the measure with density `Z` the state `(S*, h)` grows in mean square more slowly
  than `e^{rT}`. True because it solves a linear equation whose matrix has eigenvalues with real part
  below `r/2` (Lemma 1; this is the only place where `Q ≤ 0` enters). -/
  growth : Tendsto (fun T => ENNReal.ofReal (Real.exp (-(r * T))) *
    ∫⁻ ω, ENNReal.ofReal (Z T ω * (Ss T ω ^ 2 + h1 T ω ^ 2 + h2 T ω ^ 2 + h3 T ω ^ 2)) ∂P) atTop (𝓝 0)

variable {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}

/-- the price intercept `p` -/
def Market.p (m : Market P 𝓕) (t : ℝ) (ω : Ω) : ℝ :=
  m.kD * m.D t ω + m.p1 * m.h1 t ω + m.p2 * m.h2 t ω + m.p3 * m.h3 t ω

/-- the value `F` of one share -/
def Market.F (m : Market P 𝓕) (t : ℝ) (ω : Ω) : ℝ :=
  m.kD * m.D t ω + m.f1 * m.h1 t ω + m.f2 * m.h2 t ω + m.f3 * m.h3 t ω

/-- The budget rule (A20): for every `t`, almost surely,
`liminf_{T → ∞} E_t[e^{-r(T-t)} (M_T + S_T F_T)] ≥ 0`.
With `X = e^{-r(T-t)} (M_T + S_T F_T)`, the conditional mean of `X` is the conditional mean of its
positive part minus that of its negative part, each allowed to be infinite; "liminf at least 0" says
that for each `ε > 0` the second is at most the first plus `ε`, for all late `T`.
Two choices, both in favour of the plan, so that no plan of the paper is left out: `T` runs through
whole numbers only (the rule for all real `T` implies this one), and where both parts have infinite
mean, so that `E_t X` has no meaning, the plan is let through. Nothing is asked to be integrable. -/
def Market.Budget (m : Market P 𝓕) (S M : ℝ → Ω → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (P⁻[fun ω' => ENNReal.ofReal
        (-(Real.exp (-(m.r * (n - t))) * (M n ω' + S n ω' * m.F n ω'))) | 𝓕 t]) ω
    ≤ (P⁻[fun ω' => ENNReal.ofReal
        (Real.exp (-(m.r * (n - t))) * (M n ω' + S n ω' * m.F n ω')) | 𝓕 t]) ω + ENNReal.ofReal ε

/-- A plan: consumption `c` and trading rate `x`, measurable and adapted, with accounts `S`, `M` that
obey the equations of the paper almost surely, and with the budget rule (A20). That `S` and `M` are
adapted follows from the equations and is written down for convenience. -/
structure Market.Plan (m : Market P 𝓕) (c x S M : ℝ → Ω → ℝ) : Prop where
  c_meas : Measurable (Function.uncurry c)
  x_meas : Measurable (Function.uncurry x)
  c_adapted : Adapted 𝓕 c
  x_adapted : Adapted 𝓕 x
  S_adapted : Adapted 𝓕 S
  M_adapted : Adapted 𝓕 M
  accounts : ∀ᵐ ω ∂P, Accounts m.r m.lam m.kap m.S0 m.M0 (fun t => m.D t ω) (fun t => m.p t ω)
    (fun t => c t ω) (fun t => x t ω) (fun t => S t ω) (fun t => M t ω)
  budget : m.Budget S M

/-- The payoff `E ∫_0^∞ e^{-ρ s} (-e^{-A c_s}) ds`, a number in `[-∞, 0]`. -/
def Market.payoff (m : Market P 𝓕) (c : ℝ → Ω → ℝ) : EReal :=
  -((∫⁻ ω, (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω))) ∂P :
    ℝ≥0∞) : EReal)

end KOWV

namespace KOWV

set_option maxHeartbeats 600000

/-! ## Lemmas -/

/-- `f` is on `[s,t]` the integral of `u` from its value at `s`. -/
structure Prim (s t : ℝ) (f u : ℝ → ℝ) : Prop where
  int : IntervalIntegrable u volume s t
  eq : ∀ y ∈ Icc s t, f y = f s + ∫ z in s..y, u z

lemma Prim.congr {s t : ℝ} (hst : s ≤ t) {f u v : ℝ → ℝ} (h : Prim s t f u)
    (huv : ∀ y ∈ Icc s t, u y = v y) : Prim s t f v := by
  refine ⟨h.int.congr ?_, fun y hy => ?_⟩
  · intro z hz
    rw [uIoc_of_le hst] at hz
    exact huv z ⟨hz.1.le, hz.2⟩
  · rw [h.eq y hy]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hy.1] at hz
    exact huv z ⟨hz.1, hz.2.trans hy.2⟩

lemma Prim.sub_left {s t : ℝ} {f u : ℝ → ℝ} (h : Prim s t f u) {y : ℝ} (hy : y ∈ Icc s t) :
    IntervalIntegrable u volume s y :=
  h.int.mono_set (by
    rw [uIcc_of_le hy.1, uIcc_of_le (hy.1.trans hy.2)]; exact Icc_subset_Icc le_rfl hy.2)

lemma Prim.continuousOn {s t : ℝ} (hst : s ≤ t) {f u : ℝ → ℝ} (h : Prim s t f u) :
    ContinuousOn f (Icc s t) := by
  have h1 : ContinuousOn (fun y => f s + ∫ z in s..y, u z) (Icc s t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := u) (a := s) (b := t)
      (by rw [uIcc_of_le hst]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).1 h.int)
    rw [uIcc_of_le hst] at this
    exact continuousOn_const.add this
  exact h1.congr h.eq

lemma Prim.mul {s t : ℝ} (hst : s ≤ t) {f g u v : ℝ → ℝ} (hf : Prim s t f u) (hg : Prim s t g v) :
    Prim s t (fun y => f y * g y) (fun y => u y * g y + f y * v y) := by
  have hcf := hf.continuousOn hst
  have hcg := hg.continuousOn hst
  have hint : IntervalIntegrable (fun y => u y * g y + f y * v y) volume s t := by
    refine (hf.int.mul_continuousOn ?_).add (hg.int.continuousOn_mul ?_)
    · rwa [uIcc_of_le hst]
    · rwa [uIcc_of_le hst]
  refine ⟨hint, fun y hy => ?_⟩
  have hiu := hf.sub_left hy
  have hiv := hg.sub_left hy
  set F : ℝ → ℝ := fun y => f s + ∫ z in s..y, u z
  set G : ℝ → ℝ := fun y => g s + ∫ z in s..y, v z
  have cst : ∀ c : ℝ, AbsolutelyContinuousOnInterval (fun _ : ℝ => c) s y := fun c =>
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval F s y :=
    (cst (f s)).fun_add (hiu.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
  have hG : AbsolutelyContinuousOnInterval G s y :=
    (cst (g s)).fun_add (hiv.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by simp))
  have key := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hF hG
  have h1 : ∫ z in s..y, deriv F z * G z + F z * deriv G z = ∫ z in s..y, u z * g z + f z * v z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hiu.ae_hasDerivAt_integral, hiv.ae_hasDerivAt_integral] with z h1 h2 hz
    have hz' : z ∈ uIcc s y := uIoc_subset_uIcc hz
    have d1 : deriv F z = u z := ((h1 hz' s (by simp)).const_add (f s)).deriv
    have d2 : deriv G z = v z := ((h2 hz' s (by simp)).const_add (g s)).deriv
    rw [uIcc_of_le hy.1] at hz'
    have e1 : F z = f z := (hf.eq z ⟨hz'.1, hz'.2.trans hy.2⟩).symm
    have e2 : G z = g z := (hg.eq z ⟨hz'.1, hz'.2.trans hy.2⟩).symm
    rw [d1, d2, e1, e2]
  rw [h1] at key
  have e1 : F y = f y := (hf.eq y hy).symm
  have e2 : G y = g y := (hg.eq y hy).symm
  have e3 : F s = f s := by simp [F]
  have e4 : G s = g s := by simp [G]
  rw [e1, e2, e3, e4] at key
  linarith

lemma Prim.add {s t : ℝ} {f g u v : ℝ → ℝ} (hf : Prim s t f u) (hg : Prim s t g v) :
    Prim s t (fun y => f y + g y) (fun y => u y + v y) := by
  refine ⟨hf.int.add hg.int, fun y hy => ?_⟩
  rw [intervalIntegral.integral_add (hf.sub_left hy) (hg.sub_left hy), hf.eq y hy, hg.eq y hy]
  ring

lemma Prim.const_mul {s t : ℝ} {f u : ℝ → ℝ} (c : ℝ) (hf : Prim s t f u) :
    Prim s t (fun y => c * f y) (fun y => c * u y) := by
  refine ⟨hf.int.const_mul c, fun y hy => ?_⟩
  rw [intervalIntegral.integral_const_mul, hf.eq y hy]
  ring

lemma prim_exp (r s t : ℝ) :
    Prim s t (fun y => Real.exp (-(r * y))) (fun y => -r * Real.exp (-(r * y))) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-(r * y))) (-r * Real.exp (-(r * y))) y := by
    intro y
    have := (((hasDerivAt_id y).const_mul r).neg).exp
    simpa [mul_comm] using this
  have hc : Continuous fun y => -r * Real.exp (-(r * y)) := by fun_prop
  refine ⟨hc.intervalIntegrable _ _, fun y _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  ring

/-- a function given by an integral from 0 is given by the integral from any later date -/
lemma Prim.of_zero {f u : ℝ → ℝ} {c : ℝ} (hi : ∀ t, 0 ≤ t → IntervalIntegrable u volume 0 t)
    (he : ∀ t, 0 ≤ t → f t = c + ∫ z in (0:ℝ)..t, u z) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Prim s t f u := by
  refine ⟨(hi s hs).symm.trans (hi t (hs.trans hst)), fun y hy => ?_⟩
  have hy0 : 0 ≤ y := hs.trans hy.1
  rw [he y hy0, he s hs, ← intervalIntegral.integral_add_adjacent_intervals (hi s hs)
    ((hi s hs).symm.trans (hi y hy0))]
  ring

/-- The pathwise identity: money, shares and their value along one path. `R = e^{-r·} q + J`
carries the noise; `k` is all money spent beyond interest and dividend `E`. -/
lemma path_identity {s T r l : ℝ} (hsT : s ≤ T) {S x M q E k J : ℝ → ℝ}
    (hq : ContinuousOn q (Icc s T))
    (hS : Prim s T S x) (hM : Prim s T M (fun y => r * M y + S y * E y - k y))
    (hJ : Prim s T J (fun y => Real.exp (-(r * y)) * E y)) :
    Real.exp (-(r * T)) * (M T + q T * S T + l / 2 * S T ^ 2)
      - Real.exp (-(r * s)) * (M s + q s * S s + l / 2 * S s ^ 2)
    = ((Real.exp (-(r * T)) * q T + J T) * S T - (Real.exp (-(r * s)) * q s + J s) * S s
        - ∫ y in s..T, x y * (Real.exp (-(r * y)) * q y + J y))
      + ∫ y in s..T, Real.exp (-(r * y)) *
          (-k y + q y * x y + l * (S y * x y) - r * l / 2 * S y ^ 2) := by
  have h1 := (prim_exp r s T).mul hsT hM
  have h2 := (hS.mul hsT hJ).const_mul (-1)
  have h3 := ((prim_exp r s T).mul hsT (hS.mul hsT hS)).const_mul (l / 2)
  have h := ((h1.add h2).add h3)
  have hexp : ContinuousOn (fun y => Real.exp (-(r * y))) (Icc s T) := by fun_prop
  have hJc := hJ.continuousOn hsT
  have hix : IntervalIntegrable (fun y => x y * (Real.exp (-(r * y)) * q y + J y)) volume s T :=
    hS.int.mul_continuousOn (by rw [uIcc_of_le hsT]; exact (hexp.mul hq).add hJc)
  have e := h.eq T ⟨hsT, le_rfl⟩
  have e2 : (∫ y in s..T, Real.exp (-(r * y)) *
      (-k y + q y * x y + l * (S y * x y) - r * l / 2 * S y ^ 2))
      = (∫ y in s..T, (-r * Real.exp (-(r * y)) * M y
          + Real.exp (-(r * y)) * (r * M y + S y * E y - k y)
          + -1 * (x y * J y + S y * (Real.exp (-(r * y)) * E y))
          + l / 2 * (-r * Real.exp (-(r * y)) * (S y * S y)
            + Real.exp (-(r * y)) * (x y * S y + S y * x y))))
        + ∫ y in s..T, x y * (Real.exp (-(r * y)) * q y + J y) := by
    rw [← intervalIntegral.integral_add h.int hix]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  linear_combination e - e2

/-- One step: a normal increment independent of the past, times a known number, has exponential
mean one after the usual correction. -/
lemma gauss_step {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {H : Ω → ℝ≥0∞} {X Y : Ω → ℝ} {v : NNReal}
    (hH : Measurable[m] H) (hX : Measurable[m] X) (hY : Measurable Y)
    (hind : Indep m (MeasurableSpace.comap Y inferInstance) μ)
    (hlaw : μ.map Y = gaussianReal 0 v) :
    ∫⁻ ω, H ω * ENNReal.ofReal (Real.exp (X ω * Y ω - v * X ω ^ 2 / 2)) ∂μ = ∫⁻ ω, H ω ∂μ := by
  have hHX : Measurable[m] fun ω => (H ω, X ω) := hH.prodMk hX
  have hHX' : Measurable fun ω => (H ω, X ω) := hHX.mono hm le_rfl
  have hi : IndepFun (fun ω => (H ω, X ω)) Y μ :=
    indep_of_indep_of_le_left hind hHX.comap_le
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hHX'.aemeasurable hY.aemeasurable).1 hi
  let g : (ℝ≥0∞ × ℝ) × ℝ → ℝ≥0∞ := fun z =>
    z.1.1 * ENNReal.ofReal (Real.exp (z.1.2 * z.2 - v * z.1.2 ^ 2 / 2))
  have hg : Measurable g := by
    apply Measurable.mul
    · fun_prop
    · fun_prop
  have e1 : ∫⁻ ω, H ω * ENNReal.ofReal (Real.exp (X ω * Y ω - v * X ω ^ 2 / 2)) ∂μ
      = ∫⁻ z, g z ∂(μ.map fun ω => ((H ω, X ω), Y ω)) := by
    rw [lintegral_map hg (hHX'.prodMk hY)]
  rw [e1, hprod, hlaw, lintegral_prod _ hg.aemeasurable]
  have inner : ∀ x : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp (x * y - v * x ^ 2 / 2)) ∂(gaussianReal 0 v)
      = 1 := by
    intro x
    have h1 : ∀ y : ℝ, Real.exp (x * y - v * x ^ 2 / 2)
        = Real.exp (x * y) * Real.exp (-(v * x ^ 2 / 2)) := by
      intro y; rw [← Real.exp_add]; ring_nf
    have h2 : Integrable (fun y => Real.exp (x * y - v * x ^ 2 / 2)) (gaussianReal 0 v) := by
      simp_rw [h1]
      exact (integrable_exp_mul_gaussianReal x).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun y => (Real.exp_pos _).le)]
    simp_rw [h1]
    rw [integral_mul_const]
    have h3 : ∫ y, Real.exp (x * y) ∂(gaussianReal 0 v) = Real.exp (v * x ^ 2 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) x
      simpa [mgf] using this
    rw [h3, ← Real.exp_add]
    simp
  have e2 : ∀ a : ℝ≥0∞ × ℝ, ∫⁻ y, g (a, y) ∂(gaussianReal 0 v) = a.1 := by
    intro a
    simp only [g]
    rw [lintegral_const_mul _ (by fun_prop), inner, mul_one]
  simp_rw [e2]
  rw [lintegral_map measurable_fst hHX']

/-- weighted averages of a continuous function at nearby points converge -/
lemma near_tendsto {s T : ℝ} (hsT : s ≤ T) {w G : ℝ → ℝ} (hw : IntervalIntegrable w volume s T)
    (hG : Continuous G) {φ : ℕ → ℝ → ℝ} (hφm : ∀ n, Measurable (φ n))
    (hφ : ∀ n u, u ∈ Ioc s T → |φ n u - u| ≤ (T - s) / (n + 1)) :
    Tendsto (fun n => ∫ u in s..T, w u * G (φ n u)) atTop (𝓝 (∫ u in s..T, w u * G u)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s - (T - s)) (b := T + (T - s))).exists_bound_of_continuousOn
    hG.continuousOn
  have hz : Tendsto (fun n : ℕ => (T - s) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    by simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T - s)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun u => |w u| * C)
  · refine Eventually.of_forall fun n => ?_
    rw [uIoc_of_le hsT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).1 hw).aestronglyMeasurable.mul
      (hG.measurable.comp (hφm n)).aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le hsT] at hu
    have h1 := abs_le.1 (hφ n u hu)
    have h2 : (T - s) / ((n : ℝ) + 1) ≤ T - s := by
      apply div_le_self (by linarith)
      have : (0:ℝ) ≤ n := n.cast_nonneg
      linarith
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨by linarith [hu.1], by linarith [hu.2]⟩) (abs_nonneg _)
  · exact hw.abs.mul_const C
  · refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le hsT] at hu
    refine Tendsto.const_mul _ ((hG.tendsto u).comp ?_)
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hφ n u hu) hz

/-- right end of the cell of `u` in the partition of `(s,T]` into `n+1` equal cells -/
def cellR (s δ : ℝ) (u : ℝ) : ℝ := s + (⌈(u - s) / δ⌉₊ : ℝ) * δ

lemma cellR_eq {s δ u : ℝ} (hδ : 0 < δ) {i : ℕ} (hu : u ∈ Ioc (s + i * δ) (s + (i + 1 : ℕ) * δ)) :
    cellR s δ u = s + (i + 1 : ℕ) * δ := by
  have : ⌈(u - s) / δ⌉₊ = i + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    constructor
    · rw [lt_div_iff₀ hδ]; simp; linarith [hu.1]
    · rw [div_le_iff₀ hδ]; linarith [hu.2]
  rw [cellR, this]

lemma cellR_near {s δ u : ℝ} (hδ : 0 < δ) (hu : s < u) : u ≤ cellR s δ u ∧ cellR s δ u ≤ u + δ := by
  have h0 : 0 < (u - s) / δ := div_pos (by linarith) hδ
  have h1 := Nat.le_ceil ((u - s) / δ)
  have h2 := (Nat.ceil_lt_add_one h0.le).le
  have e : (u - s) / δ * δ = u - s := by field_simp
  unfold cellR
  constructor
  · nlinarith
  · nlinarith

lemma cellR_meas (s δ : ℝ) : Measurable (cellR s δ) := by
  unfold cellR
  have : Measurable fun u : ℝ => ⌈(u - s) / δ⌉₊ := Nat.measurable_ceil.comp (by fun_prop)
  have h2 : Measurable fun u : ℝ => ((⌈(u - s) / δ⌉₊ : ℕ) : ℝ) := measurable_from_top.comp this
  exact (h2.mul_const δ).const_add s

/-- sum over cells as an integral of a function that is constant on cells -/
lemma sum_cells {s δ : ℝ} (hδ : 0 < δ) (n : ℕ) {w : ℝ → ℝ} (g : ℝ → ℝ)
    (hw : IntervalIntegrable w volume s (s + (n:ℕ) * δ)) :
    ∑ i ∈ Finset.range n, (∫ u in (s + i * δ)..(s + (i + 1 : ℕ) * δ), w u) * g (s + (i + 1 : ℕ) * δ)
      = ∫ u in s..(s + (n:ℕ) * δ), w u * g (cellR s δ u) := by
  have e : ∀ i : ℕ, (∫ u in (s + i * δ)..(s + (i + 1 : ℕ) * δ), w u) * g (s + (i + 1 : ℕ) * δ)
      = ∫ u in (s + i * δ)..(s + (i + 1 : ℕ) * δ), w u * g (cellR s δ u) := by
    intro i
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun u hu => ?_
    rw [uIoc_of_le (by push_cast; nlinarith)] at hu
    beta_reduce
    rw [cellR_eq hδ hu]
  have hii : ∀ i < n, IntervalIntegrable (fun u => w u * g (cellR s δ u)) volume
      (s + (i:ℕ) * δ) (s + (i + 1 : ℕ) * δ) := by
    intro i hi
    have hi1 : ((i:ℝ) + 1) ≤ n := by exact_mod_cast hi
    have hi0 : (0:ℝ) ≤ i := i.cast_nonneg
    have : IntervalIntegrable w volume (s + (i:ℕ) * δ) (s + (i + 1 : ℕ) * δ) := by
      apply hw.mono_set
      rw [uIcc_of_le (by push_cast; nlinarith), uIcc_of_le (by nlinarith)]
      apply Icc_subset_Icc
      · nlinarith
      · push_cast; nlinarith
    refine (this.mul_const (g (s + (i + 1 : ℕ) * δ))).congr ?_
    intro u hu
    rw [uIoc_of_le (by push_cast; nlinarith)] at hu
    beta_reduce
    rw [cellR_eq hδ hu]
  simp_rw [e]
  have := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun u => w u * g (cellR s δ u)) (a := fun i : ℕ => s + (i:ℝ) * δ) (n := n) hii
  simpa using this

/-- the sum that approximates `∫ S dN` from `s` to `T` in `n+1` cells -/
def rsum (s T : ℝ) (n : ℕ) (a _V : ℝ) (S N : ℝ → ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (a * S (s + i * ((T - s) / (n + 1))) *
    (N (s + (i + 1 : ℕ) * ((T - s) / (n + 1))) - N (s + i * ((T - s) / (n + 1))))
    - v i * (a * S (s + i * ((T - s) / (n + 1)))) ^ 2 / 2)

/-- the variance of a step of discounted noise -/
def stepVar (r σ s t : ℝ) : NNReal :=
  Real.toNNReal (σ ^ 2 * ((Real.exp (-(2 * r * s)) - Real.exp (-(2 * r * t))) / (2 * r)))

lemma stepVar_le {r σ s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hst : s ≤ t) :
    (stepVar r σ s t : ℝ) ≤ σ ^ 2 * (Real.exp (-(r * s)) * (t - s)) := by
  have h1 : Real.exp (-(2 * r * s)) - Real.exp (-(2 * r * t))
      ≤ Real.exp (-(2 * r * s)) * (2 * r * (t - s)) := by
    have e : Real.exp (-(2 * r * t)) = Real.exp (-(2 * r * s)) * Real.exp (-(2 * r * (t - s))) := by
      rw [← Real.exp_add]; ring_nf
    have := Real.add_one_le_exp (-(2 * r * (t - s)))
    rw [e]
    nlinarith [Real.exp_pos (-(2 * r * s))]
  have h2 : (Real.exp (-(2 * r * s)) - Real.exp (-(2 * r * t))) / (2 * r)
      ≤ Real.exp (-(2 * r * s)) * (t - s) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h3 : Real.exp (-(2 * r * s)) ≤ Real.exp (-(r * s)) := by
    apply Real.exp_le_exp.2; nlinarith [mul_nonneg hr.le hs]
  have h4 : 0 ≤ t - s := by linarith
  have h5 := mul_le_mul_of_nonneg_right h3 h4
  unfold stepVar
  rw [Real.coe_toNNReal']
  refine max_le (mul_le_mul_of_nonneg_left (h2.trans h5) (sq_nonneg _)) ?_
  positivity

/-- the exponential of the sums has mean one, given the past -/
lemma rsum_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝓕 : Filtration ℝ mΩ} {r σ s T a : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) {N S : ℝ → Ω → ℝ}
    (hN : DiscountedNoise μ 𝓕 r σ T N) (hNa : ∀ t, 0 ≤ t → Measurable[𝓕 t] (N t))
    (hNt : ∀ t, Measurable (N t)) (hSa : Adapted 𝓕 S)
    {G : Ω → ℝ≥0∞} (hG : Measurable[𝓕 s] G) (n : ℕ) (k : ℕ) (hk : k ≤ n + 1) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (rsum s T n a 0 (fun t => S t ω) (fun t => N t ω)
      (fun i => stepVar r σ (s + i * ((T - s) / (n + 1))) (s + (i + 1 : ℕ) * ((T - s) / (n + 1)))) k)) ∂μ
      = ∫⁻ ω, G ω ∂μ := by
  induction k with
  | zero => simp [rsum]
  | succ k ih =>
    rw [← ih (by omega)]
    set δ := (T - s) / ((n:ℝ) + 1) with hδ
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hn.le
    have hnδ : ((n:ℝ) + 1) * δ = T - s := by rw [hδ]; field_simp
    have hk' : ((k:ℝ) + 1) ≤ (n:ℝ) + 1 := by exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k := k.cast_nonneg
    have t0 : 0 ≤ s + k * δ := by positivity
    have t1 : s + k * δ ≤ s + (k + 1 : ℕ) * δ := by push_cast; nlinarith
    have t2 : s + (k + 1 : ℕ) * δ ≤ T := by push_cast; nlinarith
    obtain ⟨hi, hl⟩ := hN _ _ t0 t1 t2
    have hmono : ∀ i : ℕ, i ≤ k → 𝓕 (s + i * δ) ≤ 𝓕 (s + k * δ) := by
      intro i hi
      apply 𝓕.mono
      have : (i:ℝ) ≤ k := by exact_mod_cast hi
      nlinarith
    have hSm : ∀ i : ℕ, i ≤ k → Measurable[𝓕 (s + k * δ)] (S (s + i * δ)) := fun i hi =>
      (hSa _).mono (hmono i hi) le_rfl
    have hNm : ∀ i : ℕ, i ≤ k → Measurable[𝓕 (s + k * δ)] (N (s + i * δ)) := fun i hi =>
      (hNa _ (by positivity)).mono (hmono i hi) le_rfl
    have hsum : Measurable[𝓕 (s + k * δ)] fun ω => rsum s T n a 0 (fun t => S t ω) (fun t => N t ω)
        (fun i => stepVar r σ (s + i * δ) (s + (i + 1 : ℕ) * δ)) k := by
      unfold rsum
      apply Finset.measurable_sum
      intro i hi
      have hik := Finset.mem_range.1 hi
      have a1 := hSm i hik.le
      have a2 := hNm i hik.le
      have a3 := hNm (i + 1) hik
      exact ((a1.const_mul a).mul (a3.sub a2)).sub
        ((((a1.const_mul a).pow_const 2).const_mul _).div_const 2)
    have hH : Measurable[𝓕 (s + k * δ)] fun ω => G ω * ENNReal.ofReal (Real.exp
        (rsum s T n a 0 (fun t => S t ω) (fun t => N t ω)
        (fun i => stepVar r σ (s + i * δ) (s + (i + 1 : ℕ) * δ)) k)) := by
      refine Measurable.mul (hG.mono (𝓕.mono (by nlinarith)) le_rfl) ?_
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hsum)
    have hY : Measurable fun ω => N (s + (k + 1 : ℕ) * δ) ω - N (s + k * δ) ω :=
      (hNt _).sub (hNt _)
    have hXm : Measurable[𝓕 (s + k * δ)] fun ω => a * S (s + k * δ) ω := (hSm k le_rfl).const_mul a
    have step := gauss_step (𝓕.le (s + k * δ)) hH hXm hY hi hl
    rw [← step]
    apply lintegral_congr
    intro ω
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    unfold rsum
    rw [Finset.sum_range_succ]
    rfl

/-- the sums converge along a path to the integral by parts, minus half the correction -/
lemma rsum_limit {r σ s T a : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsT : s < T) {S N x : ℝ → ℝ}
    (hNc : Continuous N) (hSc : Continuous S) (hS : Prim s T S x) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (a * (N T * S T - N s * S s - ∫ y in s..T, x y * N y)
        - a ^ 2 * σ ^ 2 / 2 * ∫ y in s..T, Real.exp (-(r * y)) * S y ^ 2)) ∧
      ∀ n, b n ≤ rsum s T n a 0 S N (fun i => stepVar r σ (s + i * ((T - s) / (n + 1)))
        (s + (i + 1 : ℕ) * ((T - s) / (n + 1)))) (n + 1) := by
  have hz : ∀ n : ℕ, (0:ℝ) < (n:ℝ) + 1 := fun n => by positivity
  have hd : ∀ n : ℕ, 0 < (T - s) / ((n:ℝ) + 1) := fun n => div_pos (by linarith) (hz n)
  have hend : ∀ n : ℕ, s + ((n + 1 : ℕ):ℝ) * ((T - s) / ((n:ℝ) + 1)) = T := fun n => by
    have := hz n
    push_cast; field_simp; ring
  have hE : Continuous fun y => Real.exp (-(r * y)) * S y ^ 2 := by fun_prop
  let R : ℕ → ℝ → ℝ := fun n u => cellR s ((T - s) / (n + 1)) u
  have hR1 : ∀ n, Measurable (R n) := fun n => cellR_meas _ _
  have hR2 : ∀ n u, u ∈ Ioc s T → |R n u - u| ≤ (T - s) / (n + 1) := by
    intro n u hu
    have := cellR_near (hd n) hu.1
    rw [abs_le]; constructor <;> simp only [R] <;> linarith [hd n]
  have hL2 : ∀ n u, u ∈ Ioc s T → |(R n u - (T - s) / (n + 1)) - u| ≤ (T - s) / (n + 1) := by
    intro n u hu
    have := cellR_near (hd n) hu.1
    rw [abs_le]; constructor <;> simp only [R] <;> linarith [hd n]
  have l1 := near_tendsto hsT.le hS.int hNc hR1 hR2
  have l2 := near_tendsto hsT.le (w := fun _ => (1:ℝ)) intervalIntegrable_const hE
    (fun n => (hR1 n).sub_const _) hL2
  refine ⟨fun n => a * (N T * S T - N s * S s - ∫ u in s..T, x u * N (R n u))
      - a ^ 2 * σ ^ 2 / 2 * ∫ u in s..T, 1 * (Real.exp (-(r * (R n u - (T - s) / (n + 1))))
        * S (R n u - (T - s) / (n + 1)) ^ 2), ?_, ?_⟩
  · have := ((l1.const_sub (N T * S T - N s * S s)).const_mul a).sub (l2.const_mul (a ^ 2 * σ ^ 2 / 2))
    simpa using this
  · intro n
    set δ := (T - s) / ((n:ℝ) + 1) with hδ
    have hδ0 : 0 < δ := hd n
    have c1 := sum_cells (w := x) hδ0 (n + 1) N (by rw [hend n]; exact hS.int)
    have c2 := sum_cells (s := s) (w := fun _ => (1:ℝ)) hδ0 (n + 1)
      (fun u => Real.exp (-(r * (u - δ))) * S (u - δ) ^ 2) intervalIntegrable_const
    rw [hend n] at c1 c2
    have ht : ∀ i ∈ Finset.range (n + 1), s ≤ s + i * δ ∧ s + (i + 1 : ℕ) * δ ≤ T ∧
        s + (i:ℕ) * δ ≤ s + (i + 1 : ℕ) * δ := by
      intro i hi
      have h1 : ((i:ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Finset.mem_range.1 hi
      have h2 : (0:ℝ) ≤ i := i.cast_nonneg
      refine ⟨by nlinarith, ?_, by push_cast; nlinarith⟩
      have := hend n
      rw [← hδ] at this
      rw [← this]; push_cast at h1 ⊢; nlinarith
    have c3 : ∀ i ∈ Finset.range (n + 1), (∫ u in (s + i * δ)..(s + (i + 1 : ℕ) * δ), x u)
        = S (s + (i + 1 : ℕ) * δ) - S (s + i * δ) := by
      intro i hi
      obtain ⟨h1, h2, h3⟩ := ht i hi
      have hA : s + (i:ℕ) * δ ∈ Icc s T := ⟨h1, h3.trans h2⟩
      have hB : s + (i + 1 : ℕ) * δ ∈ Icc s T := ⟨h1.trans h3, h2⟩
      have ea := hS.eq _ hA
      have eb := hS.eq _ hB
      rw [← intervalIntegral.integral_add_adjacent_intervals (hS.sub_left hA)
        ((hS.sub_left hA).symm.trans (hS.sub_left hB))] at eb
      linarith
    have tel : ∑ i ∈ Finset.range (n + 1), (N (s + (i + 1 : ℕ) * δ) * S (s + (i + 1 : ℕ) * δ)
        - N (s + (i : ℕ) * δ) * S (s + (i : ℕ) * δ)) = N T * S T - N s * S s := by
      rw [Finset.sum_range_sub (fun i : ℕ => N (s + (i : ℕ) * δ) * S (s + (i : ℕ) * δ)), hend n]
      simp
    simp only [R]
    rw [← hδ, ← c1, ← c2, ← tel, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    unfold rsum
    apply Finset.sum_le_sum
    intro i hi
    rw [c3 i hi]
    obtain ⟨h1, h2, h3⟩ := ht i hi
    have hv := stepVar_le (σ := σ) hr (hs.trans h1) h3
    have e1 : (∫ _ in (s + i * δ)..(s + (i + 1 : ℕ) * δ), (1:ℝ)) = δ := by
      rw [intervalIntegral.integral_const]; push_cast; simp; ring
    have e2 : s + (i + 1 : ℕ) * δ - δ = s + i * δ := by push_cast; ring
    have e3 : s + (i + 1 : ℕ) * δ - (s + i * δ) = δ := by push_cast; ring
    rw [e1, e2]
    rw [e3] at hv
    have := mul_le_mul_of_nonneg_right hv (show 0 ≤ (a * S (s + i * δ)) ^ 2 / 2 by positivity)
    nlinarith [this]

/-- The exponential bound: for shares `S = ∫ x` that are known when they are held,
`exp(a ∫ S dN - (a²σ²/2) ∫ e^{-ru} S² du)` has conditional mean at most one. -/
lemma exp_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝓕 : Filtration ℝ mΩ} {r σ s T a : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hsT : s ≤ T)
    {N S x : ℝ → Ω → ℝ}
    (hN : DiscountedNoise μ 𝓕 r σ T N) (hNa : ∀ t, 0 ≤ t → Measurable[𝓕 t] (N t))
    (hNt : ∀ t, Measurable (N t)) (hSa : Adapted 𝓕 S)
    (hNc : ∀ ω, Continuous fun t => N t ω)
    (hS : ∀ᵐ ω ∂μ, Prim s T (fun t => S t ω) (fun t => x t ω))
    {G : Ω → ℝ≥0∞} (hG : Measurable[𝓕 s] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (a * (N T ω * S T ω - N s ω * S s ω
        - ∫ y in s..T, x y ω * N y ω)
        - a ^ 2 * σ ^ 2 / 2 * ∫ y in s..T, Real.exp (-(r * y)) * S y ω ^ 2)) ∂μ
      ≤ ∫⁻ ω, G ω ∂μ := by
  rcases hsT.eq_or_lt with rfl | hlt
  · apply le_of_eq
    simp
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => G ω * ENNReal.ofReal (Real.exp (rsum s T n a 0
    (fun t => S t ω) (fun t => N t ω) (fun i => stepVar r σ (s + i * ((T - s) / (n + 1)))
      (s + (i + 1 : ℕ) * ((T - s) / (n + 1)))) (n + 1)))
  have hf : ∀ n, ∫⁻ ω, f n ω ∂μ = ∫⁻ ω, G ω ∂μ := fun n =>
    rsum_exp hs hsT hN hNa hNt hSa hG n (n + 1) le_rfl
  have hfm : ∀ n, Measurable (f n) := by
    intro n
    have a1 : ∀ t, Measurable (S t) := fun t => (hSa t).mono (𝓕.le _) le_rfl
    have a2 := hNt
    refine Measurable.mul (hG.mono (𝓕.le _) le_rfl) ?_
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    unfold rsum
    apply Finset.measurable_sum
    intro i _
    exact (((a1 _).const_mul a).mul ((a2 _).sub (a2 _))).sub
        (((((a1 _).const_mul a).pow_const 2).const_mul _).div_const 2)
  calc _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hS] with ω hω
        have hco := hω.continuousOn hsT
        let S' : ℝ → ℝ := IccExtend hsT (fun y : Icc s T => S y ω)
        have hS'c : Continuous S' := (continuousOn_iff_continuous_domRestrict.1 hco).Icc_extend'
        have hS'e : ∀ y ∈ Icc s T, S' y = S y ω := fun y hy => IccExtend_of_mem hsT _ hy
        have hS' : Prim s T S' (fun t => x t ω) := ⟨hω.int, fun y hy => by
          rw [hS'e y hy, hS'e s ⟨le_rfl, hsT⟩]; exact hω.eq y hy⟩
        obtain ⟨b, hb, hble⟩ := rsum_limit (a := a) (σ := σ) hr hs hlt (hNc ω) hS'c hS'
        rw [hS'e s ⟨le_rfl, hsT⟩, hS'e T ⟨hsT, le_rfl⟩] at hb
        have ei : (∫ y in s..T, Real.exp (-(r * y)) * S' y ^ 2)
            = ∫ y in s..T, Real.exp (-(r * y)) * S y ω ^ 2 := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hsT] at hy
          simp only [hS'e y hy]
        rw [ei] at hb
        have hlim : Tendsto (fun n => G ω * ENNReal.ofReal (Real.exp (b n))) atTop
            (𝓝 (G ω * ENNReal.ofReal (Real.exp (a * (N T ω * S T ω - N s ω * S s ω
              - ∫ y in s..T, x y ω * N y ω)
              - a ^ 2 * σ ^ 2 / 2 * ∫ y in s..T, Real.exp (-(r * y)) * S y ω ^ 2)))) := by
          refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
            ((Real.continuous_exp.tendsto _).comp hb)) (Or.inl ?_)
          simp [Real.exp_pos]
        rw [← hlim.liminf_eq]
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        simp only [f]
        gcongr
        refine (hble n).trans (le_of_eq ?_)
        unfold rsum
        apply Finset.sum_congr rfl
        intro i hi
        have h1 : ((i:ℝ) + 1) ≤ (n:ℝ) + 1 := by exact_mod_cast Finset.mem_range.1 hi
        have h2 : (0:ℝ) ≤ i := i.cast_nonneg
        have hz : (0:ℝ) < (n:ℝ) + 1 := by positivity
        have hd : 0 < (T - s) / ((n:ℝ) + 1) := div_pos (by linarith) hz
        have h3 : ((n:ℝ) + 1) * ((T - s) / ((n:ℝ) + 1)) = T - s := by field_simp
        rw [hS'e (s + i * ((T - s) / (n + 1))) ⟨by nlinarith, by nlinarith⟩]
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂μ) atTop := lintegral_liminf_le hfm
    _ = ∫⁻ ω, G ω ∂μ := by simp [hf]

lemma ii_mulc {s t : ℝ} (hst : s ≤ t) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume s t)
    (hg : ContinuousOn g (Icc s t)) : IntervalIntegrable (fun y => g y * f y) volume s t :=
  hf.continuousOn_mul (by rwa [uIcc_of_le hst])

lemma ii_cont {s t : ℝ} (hst : s ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc s t)) : IntervalIntegrable g volume s t :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hst])

/-- The budget along one path (Lemma 3 of the text before means are taken). -/
lemma path_low {t T r lam kap th : ℝ} (htT : t ≤ T) (hkap : 0 < kap)
    (hth : th ≤ lam / 2) (hth2 : r * th + 2 * th ^ 2 / kap ≤ 3 * r * lam / 8)
    {S x M F p D c J : ℝ → ℝ}
    (hF : ContinuousOn F (Icc t T)) (hp : ContinuousOn p (Icc t T))
    (hc : IntervalIntegrable c volume t T) (hx2 : IntervalIntegrable (fun y => x y ^ 2) volume t T)
    (hS : Prim t T S x)
    (hM : Prim t T M (fun y => r * M y + S y * D y - c y - (p y + lam * S y + kap * x y) * x y))
    (hJ : Prim t T J (fun y => Real.exp (-(r * y)) * D y)) :
    Real.exp (-(r * T)) * (M T + S T * F T) ≤
      Real.exp (-(r * t)) * (M t + S t * F t + (lam / 2 - th) * S t ^ 2)
      + (∫ y in t..T, Real.exp (-(r * y)) * (max (-c y) 0 + (F y - p y) ^ 2 / (2 * kap)))
      + (((Real.exp (-(r * T)) * F T + J T) * S T - (Real.exp (-(r * t)) * F t + J t) * S t
        - ∫ y in t..T, x y * (Real.exp (-(r * y)) * F y + J y))
        - r * lam / 8 * ∫ y in t..T, Real.exp (-(r * y)) * S y ^ 2) := by
  have hM' : Prim t T M (fun y => r * M y + S y * D y - (c y + (p y + lam * S y + kap * x y) * x y)) :=
    hM.congr htT (fun y _ => by ring)
  have id := path_identity (l := lam - 2 * th) htT hF hS hM' hJ
  have hSc := hS.continuousOn htT
  have he : ContinuousOn (fun y => Real.exp (-(r * y))) (Icc t T) := by fun_prop
  have i1 : IntervalIntegrable (fun y => Real.exp (-(r * y)) *
      (-(c y + (p y + lam * S y + kap * x y) * x y) + F y * x y + (lam - 2 * th) * (S y * x y)
        - r * (lam - 2 * th) / 2 * S y ^ 2)) volume t T := by
    apply ii_mulc htT _ he
    have a1 := ii_mulc htT hS.int ((hF.sub hp).sub (hSc.const_mul (2 * th)))
    have a2 := ii_cont htT ((hSc.pow 2).const_mul (r * (lam - 2 * th) / 2))
    refine (((a1.sub hc).sub (hx2.const_mul kap)).sub a2).congr ?_
    intro y _
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have i2 : IntervalIntegrable (fun y => Real.exp (-(r * y)) *
      (max (-c y) 0 + (F y - p y) ^ 2 / (2 * kap))) volume t T := by
    apply ii_mulc htT _ he
    refine IntervalIntegrable.add ?_ (ii_cont htT (((hF.sub hp).pow 2).div_const _))
    refine ((hc.abs.sub hc).div_const 2).congr ?_
    intro y _
    beta_reduce
    rcases le_total 0 (c y) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  have i3 : IntervalIntegrable (fun y => Real.exp (-(r * y)) * S y ^ 2) volume t T :=
    ii_cont htT (he.mul (hSc.pow 2))
  have mono := intervalIntegral.integral_mono_on htT i1 (i2.sub (i3.const_mul (r * lam / 8)))
    (fun y _ => by
      have hpos := Real.exp_pos (-(r * y))
      have b1 : (F y - p y) * x y ≤ kap / 2 * x y ^ 2 + (F y - p y) ^ 2 / (2 * kap) := by
        have : 0 ≤ (kap * x y - (F y - p y)) ^ 2 / (2 * kap) := by positivity
        have e : (kap * x y - (F y - p y)) ^ 2 / (2 * kap)
          = kap / 2 * x y ^ 2 + (F y - p y) ^ 2 / (2 * kap) - (F y - p y) * x y := by
          field_simp; ring
        linarith
      have b2 : -(2 * th * S y * x y) ≤ kap / 2 * x y ^ 2 + 2 * th ^ 2 / kap * S y ^ 2 := by
        have : 0 ≤ (kap * x y + 2 * th * S y) ^ 2 / (2 * kap) := by positivity
        have e : (kap * x y + 2 * th * S y) ^ 2 / (2 * kap)
          = kap / 2 * x y ^ 2 + 2 * th ^ 2 / kap * S y ^ 2 + 2 * th * S y * x y := by
          field_simp; ring
        linarith
      have b3 : -c y ≤ max (-c y) 0 := le_max_left _ _
      have b4 := mul_le_mul_of_nonneg_right hth2 (sq_nonneg (S y))
      have key : (-(c y + (p y + lam * S y + kap * x y) * x y) + F y * x y
          + (lam - 2 * th) * (S y * x y) - r * (lam - 2 * th) / 2 * S y ^ 2)
          ≤ (max (-c y) 0 + (F y - p y) ^ 2 / (2 * kap)) - r * lam / 8 * S y ^ 2 := by
        nlinarith
      have := mul_le_mul_of_nonneg_left key hpos.le
      linarith)
  rw [intervalIntegral.integral_sub i2 (i3.const_mul _), intervalIntegral.integral_const_mul] at mono
  have hT : 0 ≤ Real.exp (-(r * T)) * ((lam / 2 - th) * S T ^ 2) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) (sq_nonneg _))
  nlinarith

/-- The comparison of a plan with the plan of the paper along one path (the identity (id) of the
text, with the squares of `δx` dropped). -/
lemma path_compare {T r lam kap : ℝ} (hT : 0 ≤ T) (hkap : 0 < kap)
    {S x M c S' x' M' c' p D J : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 T)) (hx' : ContinuousOn x' (Icc 0 T))
    (hc : IntervalIntegrable c volume 0 T) (hc' : IntervalIntegrable c' volume 0 T)
    (hx2 : IntervalIntegrable (fun y => x y ^ 2) volume 0 T)
    (hS : Prim 0 T S x) (hS' : Prim 0 T S' x')
    (hM : Prim 0 T M (fun y => r * M y + S y * D y - c y - (p y + lam * S y + kap * x y) * x y))
    (hM' : Prim 0 T M' (fun y => r * M' y + S' y * D y - c' y - (p y + lam * S' y + kap * x' y) * x' y))
    (hJ : Prim 0 T J (fun y => Real.exp (-(r * y)) * (D y - lam * x' y)))
    (hS0 : S 0 = S' 0) (hM0 : M 0 = M' 0) :
    (∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (c y - c' y))
      + Real.exp (-(r * T)) * ((M T - M' T) + (p T + lam * S' T + 2 * kap * x' T) * (S T - S' T)
          + lam / 2 * (S T - S' T) ^ 2)
    ≤ ((Real.exp (-(r * T)) * (p T + lam * S' T + 2 * kap * x' T) + J T) * (S T - S' T)
        - (Real.exp (-(r * 0)) * (p 0 + lam * S' 0 + 2 * kap * x' 0) + J 0) * (S 0 - S' 0)
        - ∫ y in (0:ℝ)..T, (x y - x' y) *
            (Real.exp (-(r * y)) * (p y + lam * S' y + 2 * kap * x' y) + J y))
        - r * lam / 2 * ∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (S y - S' y) ^ 2 := by
  have hSc := hS.continuousOn hT
  have hSc' := hS'.continuousOn hT
  have hq : ContinuousOn (fun y => p y + lam * S' y + 2 * kap * x' y) (Icc 0 T) :=
    (hp.add (hSc'.const_mul _)).add (hx'.const_mul _)
  have dS : Prim 0 T (fun y => S y - S' y) (fun y => x y - x' y) := by
    have := hS.add (hS'.const_mul (-1))
    refine ⟨(this.int.congr fun y _ => by ring), fun y hy => ?_⟩
    have h := this.eq y hy
    have e : (∫ z in (0:ℝ)..y, x z - x' z) = ∫ z in (0:ℝ)..y, x z + -1 * x' z :=
      intervalIntegral.integral_congr fun z _ => by ring
    rw [e]; linarith
  have dM : Prim 0 T (fun y => M y - M' y) (fun y => r * (M y - M' y) + (S y - S' y) *
      (D y - lam * x' y) - (c y - c' y + (p y + lam * S' y + 2 * kap * x' y) * (x y - x' y)
        + kap * (x y - x' y) ^ 2 + lam * ((S y - S' y) * (x y - x' y)))) := by
    have := (hM.add (hM'.const_mul (-1))).congr hT (v := fun y => r * (M y - M' y) + (S y - S' y) *
      (D y - lam * x' y) - (c y - c' y + (p y + lam * S' y + 2 * kap * x' y) * (x y - x' y)
        + kap * (x y - x' y) ^ 2 + lam * ((S y - S' y) * (x y - x' y)))) (fun y _ => by ring)
    refine ⟨this.int, fun y hy => ?_⟩
    have h := this.eq y hy
    linarith
  have id := path_identity (l := lam) hT hq dS dM hJ
  have he : ContinuousOn (fun y => Real.exp (-(r * y))) (Icc 0 T) := by fun_prop
  have hxd : IntervalIntegrable (fun y => (x y - x' y) ^ 2) volume 0 T := by
    have a1 := ii_mulc hT hS.int (hx'.const_mul 2)
    refine ((hx2.sub a1).add (ii_cont hT (hx'.pow 2))).congr ?_
    intro y _
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
    ring
  have i0 : IntervalIntegrable (fun y => Real.exp (-(r * y)) * (c y - c' y)) volume 0 T :=
    ii_mulc hT (hc.sub hc') he
  have i0n : IntervalIntegrable (fun y => -(Real.exp (-(r * y)) * (c y - c' y))) volume 0 T := i0.neg
  have i3 : IntervalIntegrable (fun y => Real.exp (-(r * y)) * (S y - S' y) ^ 2) volume 0 T :=
    ii_cont hT (he.mul ((hSc.sub hSc').pow 2))
  have i4 : IntervalIntegrable (fun y => Real.exp (-(r * y)) * (kap * (x y - x' y) ^ 2)) volume 0 T :=
    ii_mulc hT (hxd.const_mul kap) he
  have e : (∫ y in (0:ℝ)..T, Real.exp (-(r * y)) *
      (-(c y - c' y + (p y + lam * S' y + 2 * kap * x' y) * (x y - x' y)
        + kap * (x y - x' y) ^ 2 + lam * ((S y - S' y) * (x y - x' y)))
        + (p y + lam * S' y + 2 * kap * x' y) * (x y - x' y)
        + lam * ((S y - S' y) * (x y - x' y)) - r * lam / 2 * (S y - S' y) ^ 2))
      = -(∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (c y - c' y))
        - (∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (kap * (x y - x' y) ^ 2))
        - r * lam / 2 * ∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (S y - S' y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_sub i0n i4,
      ← intervalIntegral.integral_sub (i0n.sub i4) (i3.const_mul _)]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have pos : 0 ≤ ∫ y in (0:ℝ)..T, Real.exp (-(r * y)) * (kap * (x y - x' y) ^ 2) :=
    intervalIntegral.integral_nonneg hT fun y _ => by positivity
  rw [e, hS0, hM0] at id
  rw [hS0]
  simp only [sub_self, mul_zero] at id ⊢
  nlinarith

/-- tangent line of the logarithm, used in place of Jensen's inequality -/
lemma neg_part_le {A c z : ℝ} (hA : 0 ≤ A) :
    A * max (-c) 0 ≤ (1 + Real.exp (-(A * c))) * Real.exp z - 1 - z := by
  have h1 : A * max (-c) 0 + z + 1 ≤ Real.exp (A * max (-c) 0 + z) := Real.add_one_le_exp _
  have h2 : Real.exp (A * max (-c) 0) ≤ 1 + Real.exp (-(A * c)) := by
    rcases le_total (-c) 0 with h | h
    · rw [max_eq_right h, mul_zero, Real.exp_zero]; linarith [Real.exp_pos (-(A * c))]
    · rw [max_eq_left h, mul_neg]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos z).le
  rw [Real.exp_add] at h1
  linarith

/-- the constant that makes the quadratic form in the lower bound nonnegative -/
lemma quad_const (th l0 l1 l2 l3 a0 a11 a12 a13 a14 a22 a23 a24 a33 a34 a44 : ℝ) (hth : 0 < th) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X s u v w : ℝ,
      0 ≤ th * X ^ 2 + X * (l0 * s + l1 * u + l2 * v + l3 * w)
        + (a0 + a11 * s ^ 2 + a12 * (s * u) + a13 * (s * v) + a14 * (s * w) + a22 * u ^ 2
          + a23 * (u * v) + a24 * (u * w) + a33 * v ^ 2 + a34 * (v * w) + a44 * w ^ 2)
        + K * (1 + s ^ 2 + u ^ 2 + v ^ 2 + w ^ 2) := by
  refine ⟨(l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (4 * th) + (|a0| + |a11| + |a12| + |a13| + |a14|
    + |a22| + |a23| + |a24| + |a33| + |a34| + |a44|), by positivity, fun X s u v w => ?_⟩
  set L := l0 * s + l1 * u + l2 * v + l3 * w with hL
  set R := 1 + s ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 with hR
  have h1 : 0 ≤ th * X ^ 2 + X * L + L ^ 2 / (4 * th) := by
    have : th * X ^ 2 + X * L + L ^ 2 / (4 * th) = (2 * th * X + L) ^ 2 / (4 * th) := by
      field_simp; ring
    rw [this]; positivity
  have h2 : L ^ 2 / (4 * th) ≤ (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) / (4 * th) * R := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e : (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) * R - L ^ 2 = l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2
        + (l0 * u - l1 * s) ^ 2 + (l0 * v - l2 * s) ^ 2 + (l0 * w - l3 * s) ^ 2
        + (l1 * v - l2 * u) ^ 2 + (l1 * w - l3 * u) ^ 2 + (l2 * w - l3 * v) ^ 2 := by
      rw [hL, hR]; ring
    have : 0 ≤ (l0 ^ 2 + l1 ^ 2 + l2 ^ 2 + l3 ^ 2) * R - L ^ 2 := by rw [e]; positivity
    linarith
  have b : ∀ a z : ℝ, |z| ≤ R → -(|a| * R) ≤ a * z := by
    intro a z hz
    have := mul_le_mul_of_nonneg_left hz (abs_nonneg a)
    have h3 := neg_abs_le (a * z)
    rw [abs_mul] at h3
    linarith
  have ab : ∀ z z' : ℝ, |z * z'| ≤ z ^ 2 + z' ^ 2 := fun z z' =>
    abs_le.2 ⟨by nlinarith [sq_nonneg (z + z')], by nlinarith [sq_nonneg (z - z')]⟩
  have s1 := sq_nonneg s
  have s2 := sq_nonneg u
  have s3 := sq_nonneg v
  have s4 := sq_nonneg w
  have c0 := b a0 1 (by rw [abs_one]; linarith)
  have c1 := b a11 (s ^ 2) (by rw [abs_of_nonneg s1]; linarith)
  have c2 := b a12 (s * u) ((ab _ _).trans (by linarith))
  have c3 := b a13 (s * v) ((ab _ _).trans (by linarith))
  have c4 := b a14 (s * w) ((ab _ _).trans (by linarith))
  have c5 := b a22 (u ^ 2) (by rw [abs_of_nonneg s2]; linarith)
  have c6 := b a23 (u * v) ((ab _ _).trans (by linarith))
  have c7 := b a24 (u * w) ((ab _ _).trans (by linarith))
  have c8 := b a33 (v ^ 2) (by rw [abs_of_nonneg s3]; linarith)
  have c9 := b a34 (v * w) ((ab _ _).trans (by linarith))
  have c10 := b a44 (w ^ 2) (by rw [abs_of_nonneg s4]; linarith)
  linarith

/-- from the exponential to the linear bound -/
lemma exp_lin {a σ ε Λ U : ℝ} (ha : 0 < a) (hσ : a * σ ^ 2 / 2 ≤ ε) (hU : 0 ≤ U) :
    Λ - ε * U + 1 / a ≤ 1 / a * Real.exp (a * Λ - a ^ 2 * σ ^ 2 / 2 * U) := by
  have h1 := Real.add_one_le_exp (a * Λ - a ^ 2 * σ ^ 2 / 2 * U)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / a)
  have h3 : 1 / a * (a * Λ - a ^ 2 * σ ^ 2 / 2 * U + 1) = Λ - a * σ ^ 2 / 2 * U + 1 / a := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_right hσ hU
  linarith

/-- a rate `a` that suits `exp_lin` -/
lemma exists_rate (σ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ a * σ ^ 2 / 2 ≤ ε := by
  refine ⟨2 * ε / (σ ^ 2 + 1), by positivity, ?_⟩
  have : 2 * ε / (σ ^ 2 + 1) * σ ^ 2 / 2 = ε * (σ ^ 2 / (σ ^ 2 + 1)) := by field_simp
  rw [this]
  have h : σ ^ 2 / (σ ^ 2 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  nlinarith

section cond
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- a known factor can be moved out of the conditional mean, under the integral -/
lemma lintegral_mul_condLExp (hm : m ≤ mΩ) {G X : Ω → ℝ≥0∞} (hG : Measurable[m] G)
    (hX : Measurable X) : ∫⁻ ω, G ω * P⁻[X|m] ω ∂P = ∫⁻ ω, G ω * X ω ∂P := by
  have h : (P.withDensity P⁻[X|m]).trim hm = (P.withDensity X).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
      withDensity_apply _ (hm s hs), setLIntegral_condLExp hm P X hs]
  have hG' : Measurable G := hG.mono hm le_rfl
  have e1 := lintegral_withDensity_eq_lintegral_mul P (measurable_condLExp' m P X) hG'
  have e2 := lintegral_withDensity_eq_lintegral_mul P hX hG'
  have e3 := lintegral_trim (μ := P.withDensity P⁻[X|m]) hm hG
  have e4 := lintegral_trim (μ := P.withDensity X) hm hG
  rw [h] at e3
  simp only [Pi.mul_apply] at e1 e2
  calc _ = ∫⁻ ω, P⁻[X|m] ω * G ω ∂P := by simp_rw [mul_comm]
    _ = ∫⁻ ω, X ω * G ω ∂P := by rw [← e1, ← e3, e4, e2]
    _ = _ := by simp_rw [mul_comm]

lemma condLExp_mul_left (hm : m ≤ mΩ) {G X : Ω → ℝ≥0∞} (hG : Measurable[m] G)
    (hX : Measurable X) : P⁻[fun ω => G ω * X ω|m] =ᵐ[P] fun ω => G ω * P⁻[X|m] ω := by
  refine (ae_eq_condLExp hm P _ (hG.mul (measurable_condLExp m P X)) fun s hs => ?_).symm
  have := lintegral_mul_condLExp (P := P) hm (hG.indicator hs) hX
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  convert this using 2 <;> · ext ω; by_cases h : ω ∈ s <;> simp [h]

lemma condLExp_le_of (hm : m ≤ mΩ) {X U : Ω → ℝ≥0∞} (hU : Measurable[m] U)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, U ω ∂P) :
    P⁻[X|m] ≤ᵐ[P] U := by
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim hm) (measurable_condLExp m P X)
  intro s hs _
  rw [setLIntegral_condLExp_trim hm P X hs, setLIntegral_trim hm hU hs]
  exact h s hs

/-- conditional means and integrals over time, for a bound that holds at every date -/
lemma condLExp_lintegral_le (hm : m ≤ mΩ) {t : ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {f : ℝ → Ω → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) {U : Ω → ℝ≥0∞} (hU : Measurable[m] U)
    (h : ∀ s, t ≤ s → P⁻[f s|m] ≤ᵐ[P] U) :
    P⁻[fun ω => ∫⁻ s in Ioi t, w s * f s ω|m] ≤ᵐ[P] fun ω => (∫⁻ s in Ioi t, w s) * U ω := by
  refine condLExp_le_of hm (hU.const_mul _) fun A hA => ?_
  have hsw : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) => w s * f s ω) :=
    (hw.comp measurable_snd).mul (hf.comp measurable_swap)
  rw [lintegral_lintegral_swap hsw.aemeasurable,
    lintegral_const_mul _ (hU.mono hm le_rfl), ← lintegral_mul_const _ hw]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have hfs : Measurable (f s) := hf.comp measurable_prodMk_left
  rw [lintegral_const_mul _ hfs]
  refine mul_le_mul_right ?_ (w s)
  rw [← setLIntegral_condLExp hm P (f s) hA]
  exact lintegral_mono_ae (ae_restrict_of_ae (h s (le_of_lt hs)))

/-- The budget rule with a pathwise bound `W ≤ B + C + X`, where `X` has conditional exponential mean
at most one: the known part and the conditional mean of `C` cover the loss. -/
lemma budget_bound (hm : m ≤ mΩ) {W V : ℕ → Ω → ℝ} {B : Ω → ℝ} {C : Ω → ℝ≥0∞} {α : ℝ}
    (hα : 0 ≤ α) (hW : ∀ n, Measurable (W n)) (hB : Measurable[m] B) (hC : Measurable C)
    (hV0 : ∀ n ω, 0 ≤ V n ω)
    (hV : ∀ᶠ n in atTop, P⁻[fun ω => ENNReal.ofReal (V n ω)|m] ≤ᵐ[P] fun _ => 1)
    (hpath : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∃ c : ℝ, 0 ≤ c ∧ ENNReal.ofReal c ≤ C ω ∧
      W n ω + α ≤ B ω + c + α * V n ω)
    (hbud : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P⁻[fun ω' => ENNReal.ofReal (-(W n ω'))|m]) ω
        ≤ (P⁻[fun ω' => ENNReal.ofReal (W n ω')|m]) ω + ENNReal.ofReal ε) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (-(B ω)) ≤ ENNReal.ofReal (B ω) + P⁻[C|m] ω := by
  have hB' : Measurable B := hB.mono hm le_rfl
  have hBp : Measurable[m] fun ω => ENNReal.ofReal (B ω) := ENNReal.measurable_ofReal.comp hB
  have hBn : Measurable[m] fun ω => ENNReal.ofReal (-(B ω)) := ENNReal.measurable_ofReal.comp hB.neg
  let a : ℝ≥0∞ := ENNReal.ofReal α
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  -- the two inequalities between conditional means at one late date
  have key : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      (P⁻[fun ω' => ENNReal.ofReal (W n ω')|m]) ω + (ENNReal.ofReal (-(B ω)) + a)
        ≤ (P⁻[fun ω' => ENNReal.ofReal (-(W n ω'))|m]) ω + (ENNReal.ofReal (B ω) + (P⁻[C|m] ω + a)) ∧
      (P⁻[fun ω' => ENNReal.ofReal (W n ω')|m]) ω ≤ ENNReal.ofReal (B ω) + (P⁻[C|m] ω + a) := by
    filter_upwards [hV, hpath] with n hVn hpn
    let Wp : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (W n ω)
    let Wn : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (-(W n ω))
    let Vn : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (V n ω)
    let Bp : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (B ω)
    let Bn : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (-(B ω)) + a
    have mWn : Measurable Wn := (hW n).neg.ennreal_ofReal
    have mBp : Measurable Bp := hB'.ennreal_ofReal
    have p1 : Wp + Bn ≤ᵐ[P] Wn + (Bp + (C + a • Vn)) := by
      filter_upwards [hpn] with ω ⟨c, hc0, hcC, hle⟩
      have hv := hV0 n ω
      have e : Wp ω + Bn ω = ENNReal.ofReal (max (W n ω) 0 + (max (-(B ω)) 0 + α)) := by
        rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity),
          ENNReal.ofReal_add (le_max_right _ _) hα]
        simp [Wp, Bn, a, ENNReal.ofReal_max]
      have e' : ENNReal.ofReal (max (-(W n ω)) 0 + (max (B ω) 0 + (c + α * V n ω)))
          = Wn ω + (Bp ω + (ENNReal.ofReal c + a * Vn ω)) := by
        rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity),
          ENNReal.ofReal_add (le_max_right _ _) (by positivity),
          ENNReal.ofReal_add hc0 (by positivity), ENNReal.ofReal_mul hα]
        simp [Wn, Bp, a, Vn, ENNReal.ofReal_max]
      show Wp ω + Bn ω ≤ Wn ω + (Bp ω + (C ω + a * Vn ω))
      calc _ ≤ Wn ω + (Bp ω + (ENNReal.ofReal c + a * Vn ω)) := by
            rw [e, ← e']
            apply ENNReal.ofReal_le_ofReal
            rcases le_total (W n ω) 0 with h1 | h1 <;> rcases le_total (B ω) 0 with h2 | h2 <;>
              simp only [max_eq_left, max_eq_right, h1, h2, neg_nonneg, Left.neg_nonpos_iff] <;> linarith
        _ ≤ _ := by gcongr
    have p2 : Wp ≤ᵐ[P] Bp + (C + a • Vn) := by
      filter_upwards [hpn] with ω ⟨c, hc0, hcC, hle⟩
      have hv := hV0 n ω
      show ENNReal.ofReal (W n ω) ≤ Bp ω + (C ω + a * Vn ω)
      calc _ ≤ ENNReal.ofReal (max (B ω) 0 + (c + α * V n ω)) := by
            apply ENNReal.ofReal_le_ofReal
            linarith [le_max_left (B ω) 0]
        _ = Bp ω + (ENNReal.ofReal c + a * Vn ω) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (by positivity),
              ENNReal.ofReal_add hc0 (by positivity), ENNReal.ofReal_mul hα]
            simp [Bp, a, Vn, ENNReal.ofReal_max]
        _ ≤ _ := by gcongr
    have q1 := condLExp_mono (mΩ := m) p1
    have q2 := condLExp_mono (mΩ := m) p2
    have r1 := condLExp_add_le (P := P) (mΩ := m) Wp Bn
    have r2 := condLExp_add_left (P := P) (mΩ := m) (Bp + (C + a • Vn)) mWn.aemeasurable
    have r3 := condLExp_add_left (P := P) (mΩ := m) (C + a • Vn) mBp.aemeasurable
    have r4 := condLExp_add_left (P := P) (mΩ := m) (a • Vn) hC.aemeasurable
    have r5 := condLExp_smul' (P := P) (mΩ := m) Vn ha
    have r6 : P⁻[Bn|m] = Bn := condLExp_eq_self hm P (hBn.add_const a)
    have r7 : P⁻[Bp|m] = Bp := condLExp_eq_self hm P hBp
    filter_upwards [q1, q2, r1, r2, r3, r4, r5, hVn] with ω q1 q2 r1 r2 r3 r4 r5 hv
    rw [r7] at r3
    rw [r6] at r1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at r1 r2 r3 r4 r5
    have hR : (P⁻[Bp + (C + a • Vn)|m]) ω ≤ Bp ω + (P⁻[C|m] ω + a) := by
      rw [r3, r4, r5]
      gcongr
      calc a * _ ≤ a * 1 := by gcongr
        _ = a := mul_one a
    refine ⟨?_, q2.trans hR⟩
    calc _ ≤ _ := r1
      _ ≤ _ := q1
      _ = _ := r2
      _ ≤ _ := by gcongr
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  have hall : ∀ᵐ ω ∂P, ∀ n, N ≤ n → _ := ae_all_iff.2 fun n => by
    by_cases h : N ≤ n
    · filter_upwards [hN n h] with ω hω _ using hω
    · exact Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [hall, hbud] with ω h1 h2
  by_cases hCt : P⁻[C|m] ω = ∞
  · simp [hCt]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (h2 ε (by exact_mod_cast hε))
  obtain ⟨k1, k2⟩ := h1 (max N N') (le_max_left _ _)
  have k3 := hN' (max N N') (le_max_right _ _)
  set wp := (P⁻[fun ω' => ENNReal.ofReal (W (max N N') ω')|m]) ω
  set wn := (P⁻[fun ω' => ENNReal.ofReal (-(W (max N N') ω'))|m]) ω
  have hwp : wp ≠ ∞ := ne_top_of_le_ne_top (by finiteness) k2
  have k4 : wp + (ENNReal.ofReal (-(B ω)) + a)
      ≤ wp + ((ENNReal.ofReal (B ω) + P⁻[C|m] ω + ε) + a) := by
    calc _ ≤ _ := k1
      _ ≤ (wp + ENNReal.ofReal ε) + (ENNReal.ofReal (B ω) + (P⁻[C|m] ω + a)) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_coe_nnreal]; ring
  exact (ENNReal.add_le_add_iff_right ha).1 ((ENNReal.add_le_add_iff_left hwp).1 k4)

end cond

/-- `∫_t^∞ e^{-b(s-t)} ds = 1/b` -/
lemma lintegral_exp_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(b * (s - t)))) = ENNReal.ofReal (1 / b) := by
  have e : ∀ s, Real.exp (-(b * (s - t))) = Real.exp (b * t) * Real.exp (-b * s) := by
    intro s; rw [← Real.exp_add]; ring_nf
  have hi : IntegrableOn (fun s => Real.exp (-(b * (s - t)))) (Ioi t) := by
    simp_rw [e]
    exact (integrableOn_exp_mul_Ioi (by linarith) t).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun s => (Real.exp_pos _).le)]
  congr 1
  simp_rw [e]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  have : Real.exp (b * t) * Real.exp (-b * t) = 1 := by rw [← Real.exp_add]; simp
  calc _ = (Real.exp (b * t) * Real.exp (-b * t)) / b := by field_simp
    _ = 1 / b := by rw [this]

/-- the positive part has the larger integral -/
lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le

/-- an integral over time of a continuous adapted process is known at its last date -/
lemma measurable_primitive {Ω : Type*} {m : MeasurableSpace Ω} {D : ℝ → Ω → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ ω, Continuous fun s => D s ω) (hD : ∀ s, s ≤ t → Measurable (D s)) :
    Measurable fun ω => ∫ s in (0:ℝ)..t, D s ω := by
  have h1 : Measurable (Function.uncurry fun s ω => D (min s t) ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).comp (by fun_prop))
      (fun s => hD _ (min_le_right _ _))
  have h2 : (fun ω => ∫ s in (0:ℝ)..t, D s ω) = fun ω => ∫ s in Ioc 0 t, D (min s t) ω := by
    ext ω
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => by simp [min_eq_left hs.2]
  rw [h2]
  exact ((h1.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable

/-- a plan's accounts are integrals from any date on -/
lemma Accounts.prims {r lam kap S0 M0 : ℝ} {D p c x S M : ℝ → ℝ}
    (h : Accounts r lam kap S0 M0 D p c x S M) (hx : Measurable x) (hD : Continuous D)
    (hp : Continuous p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Prim s t S x ∧
    Prim s t M (fun y => r * M y + S y * D y - c y - (p y + lam * S y + kap * x y) * x y) ∧
    IntervalIntegrable c volume s t ∧ IntervalIntegrable (fun y => x y ^ 2) volume s t := by
  have hxi : ∀ t, 0 ≤ t → IntervalIntegrable x volume 0 t := by
    intro t ht
    refine ((h.x_sq t ht).add (intervalIntegrable_const (c := (1:ℝ)))).mono_fun'
      hx.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    simp only [Real.norm_eq_abs]
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (x y + 1), sq_nonneg (x y)],
      by nlinarith [sq_nonneg (x y - 1), sq_nonneg (x y)]⟩
  have hSp : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → Prim s t S x := fun hs hst =>
    Prim.of_zero hxi h.S_eq hs hst
  have hMi : ∀ t, 0 ≤ t → IntervalIntegrable
      (fun y => r * M y + S y * D y - c y - (p y + lam * S y + kap * x y) * x y) volume 0 t := by
    intro t ht
    have hSc := (hSp le_rfl ht).continuousOn ht
    have hMc : ContinuousOn M (Icc 0 t) := h.M_cont.mono fun y hy => hy.1
    have a1 := ii_cont ht ((hMc.const_mul r).add (hSc.mul hD.continuousOn))
    have a2 := ii_mulc ht (hxi t ht) (hp.continuousOn.add (hSc.const_mul lam))
    refine (((a1.sub (h.c_int t ht)).sub a2).sub ((h.x_sq t ht).const_mul kap)).congr ?_
    intro y _
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  exact ⟨hSp hs hst, Prim.of_zero hMi h.M_eq hs hst,
    (h.c_int s hs).symm.trans (h.c_int t (hs.trans hst)),
    (h.x_sq s hs).symm.trans (h.x_sq t (hs.trans hst))⟩

section meas
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}

lemma joint {D : ℝ → Ω → ℝ} (hD : Adapted 𝓕 D) (hc : ∀ ω, Continuous fun t => D t ω) :
    Measurable (Function.uncurry D) :=
  measurable_uncurry_of_continuous_of_measurable hc fun t => (hD t).mono (𝓕.le t) le_rfl

lemma prim_int {f : ℝ → ℝ} (hf : Continuous f) (s t : ℝ) :
    Prim s t (fun y => ∫ z in (0:ℝ)..y, f z) f := by
  refine ⟨hf.intervalIntegrable _ _, fun y _ => ?_⟩
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]

variable (m : Market P 𝓕)

lemma Market.F_cont (ω : Ω) : Continuous fun t => m.F t ω := by
  have h0 := m.D_cont ω
  have h1 := m.h1_cont ω
  have h2 := m.h2_cont ω
  have h3 := m.h3_cont ω
  unfold Market.F
  fun_prop

lemma Market.p_cont (ω : Ω) : Continuous fun t => m.p t ω := by
  have h0 := m.D_cont ω
  have h1 := m.h1_cont ω
  have h2 := m.h2_cont ω
  have h3 := m.h3_cont ω
  unfold Market.p
  fun_prop

lemma Market.xs_cont (ω : Ω) : Continuous fun t => m.xs t ω := by
  have h0 := m.Ss_cont ω
  have h1 := m.h1_cont ω
  have h2 := m.h2_cont ω
  have h3 := m.h3_cont ω
  simp_rw [m.xs_eq]
  fun_prop

lemma Market.F_adapted : Adapted 𝓕 m.F := fun t => by
  have h0 := m.D_adapted t
  have h1 := m.h1_adapted t
  have h2 := m.h2_adapted t
  have h3 := m.h3_adapted t
  exact (((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)).add (h3.const_mul _)

lemma Market.p_adapted : Adapted 𝓕 m.p := fun t => by
  have h0 := m.D_adapted t
  have h1 := m.h1_adapted t
  have h2 := m.h2_adapted t
  have h3 := m.h3_adapted t
  exact (((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)).add (h3.const_mul _)

lemma Market.xs_adapted : Adapted 𝓕 m.xs := fun t => by
  have h0 := m.Ss_adapted t
  have h1 := m.h1_adapted t
  have h2 := m.h2_adapted t
  have h3 := m.h3_adapted t
  have e : m.xs t = fun ω => m.x0 * m.Ss t ω + m.x1 * m.h1 t ω + m.x2 * m.h2 t ω
    + m.x3 * m.h3 t ω := funext fun ω => m.xs_eq t ω
  rw [e]
  exact (((h0.const_mul _).add (h1.const_mul _)).add (h2.const_mul _)).add (h3.const_mul _)

lemma Market.cs_cont (ω : Ω) : Continuous fun t => m.cs t ω := by
  have h0 := m.D_cont ω
  have h1 := m.h1_cont ω
  have h2 := m.h2_cont ω
  have h3 := m.h3_cont ω
  have h4 := m.Ss_cont ω
  have h5 := m.Ms_cont ω
  simp_rw [m.cs_eq]
  fun_prop

/-- `c*` is known: it is a function of `Z` -/
lemma Market.cs_adapted : ∀ t, 0 ≤ t → Measurable[𝓕 t] (m.cs t) := fun t ht => by
  have hz : Measurable[𝓕 t] (m.Z t) := (m.Z_mart.stronglyAdapted t).measurable
  have e : m.cs t = fun ω =>
      (-(m.ρ * t) - Real.log (m.ζ0 * Real.exp (-(m.r * t)) * m.Z t ω)) / m.A := by
    ext ω
    rw [← m.Z_eq t ht ω, Real.log_exp]
    have := m.A_pos.ne'
    field_simp
    ring
  rw [e]
  exact ((Real.measurable_log.comp (hz.const_mul _)).const_sub _).div_const _

/-- `c*` in logarithms -/
lemma Market.log_Z {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    Real.log (m.Z t ω) + (m.ρ - m.r) * t = -(m.A * m.cs t ω) - Real.log m.ζ0 := by
  have h := congrArg Real.log (m.Z_eq t ht ω)
  rw [Real.log_exp, Real.log_mul (by have := m.ζ0_pos; positivity) (m.Z_pos t ω).ne',
    Real.log_mul m.ζ0_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

end meas

section low
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}

/-- the discounted disutility after `t`, with one added to the exponential -/
def Market.Y (m : Market P 𝓕) (c : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(m.ρ * s)) * (1 + Real.exp (-(m.A * c s ω))))

lemma Market.Y_meas (m : Market P 𝓕) {c : ℝ → Ω → ℝ} (hc : Measurable (Function.uncurry c)) (t : ℝ) :
    Measurable (m.Y c t) := by
  have h1 : Measurable fun z : Ω × ℝ => c z.2 z.1 := hc.comp measurable_swap
  have : Measurable fun z : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (-(m.ρ * z.2)) * (1 + Real.exp (-(m.A * c z.2 z.1)))) := by
    fun_prop
  exact this.lintegral_prod_right'

/-- The pointwise bound behind the finite-date form of the budget rule. -/
lemma tail_point {r ρ A c Z t s g2 Kg H : ℝ} (hr : 0 < r) (hA : 0 < A) (hZ : 0 < Z) (hts : t < s)
    (hg : g2 ≤ Kg * H) :
    Real.exp (-(r * (s - t))) * (max (-c) 0 + g2)
        + Real.exp (-(r * (s - t))) * (max (-(Real.log Z + (ρ - r) * t)) 0 / A)
      ≤ Real.exp (r * t) / Z / A * (Real.exp (-(ρ * s)) * (1 + Real.exp (-(A * c))))
        + Real.exp (-(r * (s - t))) * (max (Real.log Z + (ρ - r) * t) 0 / A)
        + Real.exp (-(r / 2 * (s - t))) * (2 * |ρ - r| / r / A)
        + Real.exp (-(r * (s - t))) * Kg * H := by
  set L := Real.log Z + (ρ - r) * t with hL
  set e := Real.exp (-(r * (s - t))) with he
  have he0 : 0 < e := Real.exp_pos _
  have h1 := neg_part_le (A := A) (c := c) (z := (r - ρ) * s - Real.log Z) hA.le
  have h2 : e * Real.exp ((r - ρ) * s - Real.log Z) = Real.exp (r * t) / Z * Real.exp (-(ρ * s)) := by
    rw [Real.exp_sub, Real.exp_log hZ, he, mul_div_assoc', ← Real.exp_add, div_mul_eq_mul_div,
      ← Real.exp_add]
    ring_nf
  have h3 : -((r - ρ) * s - Real.log Z) ≤ L + |ρ - r| * (s - t) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self (ρ - r)) (by linarith : 0 ≤ s - t)
    rw [hL]; linarith
  have h4 : e * (|ρ - r| * (s - t)) ≤ Real.exp (-(r / 2 * (s - t))) * (2 * |ρ - r| / r) := by
    have a1 : r / 2 * (s - t) ≤ Real.exp (r / 2 * (s - t)) := by
      linarith [Real.add_one_le_exp (r / 2 * (s - t))]
    have a2 : e * Real.exp (r / 2 * (s - t)) = Real.exp (-(r / 2 * (s - t))) := by
      rw [he, ← Real.exp_add]; ring_nf
    have a3 := mul_le_mul_of_nonneg_left a1 he0.le
    rw [a2] at a3
    have a4 := mul_le_mul_of_nonneg_right a3 (by positivity : 0 ≤ 2 * |ρ - r| / r)
    calc _ = e * (r / 2 * (s - t)) * (2 * |ρ - r| / r) := by field_simp
      _ ≤ _ := a4
  have h5 : max L 0 - max (-L) 0 = L := by
    rcases le_total L 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have h6 : e * (A * max (-c) 0) ≤ Real.exp (r * t) / Z * (Real.exp (-(ρ * s))
      * (1 + Real.exp (-(A * c)))) + e * L + Real.exp (-(r / 2 * (s - t))) * (2 * |ρ - r| / r) := by
    have b1 := mul_le_mul_of_nonneg_left (h1.trans (by linarith :
      (1 + Real.exp (-(A * c))) * Real.exp ((r - ρ) * s - Real.log Z) - 1
        - ((r - ρ) * s - Real.log Z)
      ≤ (1 + Real.exp (-(A * c))) * Real.exp ((r - ρ) * s - Real.log Z) + (L + |ρ - r| * (s - t))))
      he0.le
    have b2 : e * ((1 + Real.exp (-(A * c))) * Real.exp ((r - ρ) * s - Real.log Z))
        = Real.exp (r * t) / Z * (Real.exp (-(ρ * s)) * (1 + Real.exp (-(A * c)))) := by
      calc _ = (e * Real.exp ((r - ρ) * s - Real.log Z)) * (1 + Real.exp (-(A * c))) := by ring
        _ = _ := by rw [h2]; ring
    rw [mul_add, b2, mul_add] at b1
    linarith
  have h7 := mul_le_mul_of_nonneg_left hg he0.le
  have h8 := div_le_div_of_nonneg_right h6 hA.le
  have h9 : e * (A * max (-c) 0) / A = e * max (-c) 0 := by field_simp
  rw [h9] at h8
  have h10 : e * L / A = e * (max L 0 / A) - e * (max (-L) 0 / A) := by
    rw [← mul_sub, ← sub_div, h5, mul_div_assoc]
  have h11 : (Real.exp (r * t) / Z * (Real.exp (-(ρ * s)) * (1 + Real.exp (-(A * c)))) + e * L
      + Real.exp (-(r / 2 * (s - t))) * (2 * |ρ - r| / r)) / A
      = Real.exp (r * t) / Z / A * (Real.exp (-(ρ * s)) * (1 + Real.exp (-(A * c)))) + e * L / A
        + Real.exp (-(r / 2 * (s - t))) * (2 * |ρ - r| / r / A) := by ring
  rw [h11, h10] at h8
  linarith

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 3200000 in
/-- What the budget rule gives at a finite date (Lemma 3 of the text). -/
theorem Market.low (m : Market P 𝓕) {c x S M : ℝ → Ω → ℝ} (hp : m.Plan c x S M)
    (hfin : ∫⁻ ω, m.Y c 0 ω ∂P ≠ ∞) :
    ∃ K th : ℝ, 0 < th ∧ ∀ t, 0 ≤ t → ∀ᵐ ω ∂P,
      0 ≤ M t ω + S t ω * m.F t ω + (m.lam / 2 - th) * S t ω ^ 2
        + K * (1 + (m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2))
        + Real.exp (m.r * t) / m.Z t ω / m.A * (P⁻[m.Y c t | 𝓕 t] ω).toReal
        + (Real.log (m.Z t ω) + (m.ρ - m.r) * t) / m.A / m.r := by
  have hr := m.r_pos
  have hA := m.A_pos
  have hlam := m.lam_pos
  have hkap := m.kap_pos
  let g1 := m.f1 - m.p1
  let g2 := m.f2 - m.p2
  let g3 := m.f3 - m.p3
  let Kg := (g1 ^ 2 + g2 ^ 2 + g3 ^ 2) / (2 * m.kap)
  have hKg : 0 ≤ Kg := by positivity
  let H : ℝ → Ω → ℝ := fun s ω => m.h1 s ω ^ 2 + m.h2 s ω ^ 2 + m.h3 s ω ^ 2
  have hH0 : ∀ s ω, 0 ≤ H s ω := fun s ω => by positivity
  have hg : ∀ s ω, (m.F s ω - m.p s ω) ^ 2 / (2 * m.kap) ≤ Kg * H s ω := by
    intro s ω
    have e : m.F s ω - m.p s ω = g1 * m.h1 s ω + g2 * m.h2 s ω + g3 * m.h3 s ω := by
      simp only [Market.F, Market.p, g1, g2, g3]; ring
    rw [e, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (g1 * m.h2 s ω - g2 * m.h1 s ω), sq_nonneg (g1 * m.h3 s ω - g3 * m.h1 s ω),
      sq_nonneg (g2 * m.h3 s ω - g3 * m.h2 s ω)]
  -- the constants
  let th := min (m.lam / 8) (m.r * m.kap / 2)
  have hth0 : 0 < th := lt_min (by positivity) (by positivity)
  have hth1 : th ≤ m.lam / 8 := min_le_left _ _
  have hth2 : m.r * th + 2 * th ^ 2 / m.kap ≤ 3 * m.r * m.lam / 8 := by
    have a1 : th ≤ m.r * m.kap / 2 := min_le_right _ _
    have a2 : 2 * th ^ 2 / m.kap ≤ m.r * th := by
      rw [div_le_iff₀ hkap]; nlinarith
    nlinarith
  obtain ⟨a, ha, haε⟩ := exists_rate m.σF (show 0 < m.r * m.lam / 8 by positivity)
  let k3 := 2 * |m.ρ - m.r| / m.r / m.A * (1 / (m.r / 2))
  have hk3 : 0 ≤ k3 := by positivity
  refine ⟨k3 + Kg / m.r * |m.Kh|, th, hth0, fun t ht => ?_⟩
  -- measurability
  have jc : Measurable fun z : Ω × ℝ => c z.2 z.1 := hp.c_meas.comp measurable_swap
  have jF : Measurable fun z : Ω × ℝ => m.F z.2 z.1 :=
    (joint m.F_adapted m.F_cont).comp measurable_swap
  have jp : Measurable fun z : Ω × ℝ => m.p z.2 z.1 :=
    (joint m.p_adapted m.p_cont).comp measurable_swap
  have jH : Measurable (Function.uncurry fun s ω => ENNReal.ofReal (H s ω)) := by
    have a1 := joint m.h1_adapted m.h1_cont
    have a2 := joint m.h2_adapted m.h2_cont
    have a3 := joint m.h3_adapted m.h3_cont
    exact (((a1.pow_const 2).add (a2.pow_const 2)).add (a3.pow_const 2)).ennreal_ofReal
  let C : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(m.r * (s - t)))
    * (max (-(c s ω)) 0 + (m.F s ω - m.p s ω) ^ 2 / (2 * m.kap)))
  have hC : Measurable C := by
    have : Measurable fun z : Ω × ℝ => ENNReal.ofReal (Real.exp (-(m.r * (z.2 - t)))
      * (max (-(c z.2 z.1)) 0 + (m.F z.2 z.1 - m.p z.2 z.1) ^ 2 / (2 * m.kap))) :=
      ((by fun_prop : Measurable fun z : Ω × ℝ => Real.exp (-(m.r * (z.2 - t)))).mul
        ((jc.neg.max measurable_const).add (((jF.sub jp).pow_const 2).div_const _))).ennreal_ofReal
    exact this.lintegral_prod_right'
  let B : Ω → ℝ := fun ω => M t ω + S t ω * m.F t ω + (m.lam / 2 - th) * S t ω ^ 2
  have hB : Measurable[𝓕 t] B := by
    have a1 := hp.M_adapted t
    have a2 := hp.S_adapted t
    have a3 := m.F_adapted t
    exact (a1.add (a2.mul a3)).add ((a2.pow_const 2).const_mul _)
  -- the noise
  let N : ℝ → Ω → ℝ := fun t ω =>
    Real.exp (-(m.r * t)) * m.F t ω + ∫ s in (0:ℝ)..t, Real.exp (-(m.r * s)) * m.D s ω
  have hDc : ∀ ω, Continuous fun s => Real.exp (-(m.r * s)) * m.D s ω := fun ω => by
    have := m.D_cont ω
    fun_prop
  have hNa : ∀ u, 0 ≤ u → Measurable[𝓕 u] (N u) := by
    intro u hu
    refine ((m.F_adapted u).const_mul _).add (measurable_primitive hu hDc fun s hs => ?_)
    exact ((m.D_adapted s).mono (𝓕.mono hs) le_rfl).const_mul _
  have hNt : ∀ u, Measurable (N u) := by
    intro u
    have a1 : Measurable fun z : Ω × ℝ => Real.exp (-(m.r * z.2)) * m.D z.2 z.1 := by
      have : Measurable fun z : Ω × ℝ => m.D z.2 z.1 :=
        (joint m.D_adapted m.D_cont).comp measurable_swap
      fun_prop
    have a2 : Measurable fun ω => ∫ s in (0:ℝ)..u, Real.exp (-(m.r * s)) * m.D s ω := by
      simp only [intervalIntegral]
      exact (a1.stronglyMeasurable.integral_prod_right').measurable.sub
        (a1.stronglyMeasurable.integral_prod_right').measurable
    exact (((m.F_adapted u).mono (𝓕.le u) le_rfl).const_mul _).add a2
  have hNc : ∀ ω, Continuous fun u => N u ω := fun ω => by
    have h1 := m.F_cont ω
    have h2 : Continuous fun u => ∫ s in (0:ℝ)..u, Real.exp (-(m.r * s)) * m.D s ω :=
      intervalIntegral.continuous_primitive (fun a b => (hDc ω).intervalIntegrable a b) 0
    exact (by fun_prop : Continuous fun u => Real.exp (-(m.r * u)) * m.F u ω).add h2
  let Λ : ℕ → Ω → ℝ := fun n ω => N n ω * S n ω - N t ω * S t ω - ∫ y in t..(n:ℝ), x y ω * N y ω
  let U : ℕ → Ω → ℝ := fun n ω => ∫ y in t..(n:ℝ), Real.exp (-(m.r * y)) * S y ω ^ 2
  let V : ℕ → Ω → ℝ := fun n ω => Real.exp (a * Λ n ω - a ^ 2 * m.σF ^ 2 / 2 * U n ω)
  let W : ℕ → Ω → ℝ := fun n ω => Real.exp (-(m.r * (n - t))) * (M n ω + S n ω * m.F n ω)
  have hlate : ∀ᶠ n : ℕ in atTop, t ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop t
  have hprims : ∀ᵐ ω ∂P, ∀ n : ℕ, t ≤ n →
      Prim t n (fun y => S y ω) (fun y => x y ω) ∧
      Prim t n (fun y => M y ω) (fun y => m.r * M y ω + S y ω * m.D y ω - c y ω
        - (m.p y ω + m.lam * S y ω + m.kap * x y ω) * x y ω) ∧
      IntervalIntegrable (fun y => c y ω) volume t n ∧
      IntervalIntegrable (fun y => x y ω ^ 2) volume t n := by
    filter_upwards [hp.accounts] with ω hω n hn
    exact hω.prims (hp.x_meas.comp measurable_prodMk_right) (m.D_cont ω) (m.p_cont ω) ht hn
  have main := budget_bound (P := P) (𝓕.le t) (W := W) (V := V) (B := B) (C := C)
    (α := Real.exp (m.r * t) * (1 / a)) (by positivity)
    (fun n => by
      have a1 := (hp.M_adapted n).mono (𝓕.le _) le_rfl
      have a2 := (hp.S_adapted n).mono (𝓕.le _) le_rfl
      have a3 := (m.F_adapted n).mono (𝓕.le _) le_rfl
      exact (a1.add (a2.mul a3)).const_mul _)
    hB hC (fun n ω => (Real.exp_pos _).le)
    (by
      filter_upwards [hlate] with n hn
      refine condLExp_le_of (𝓕.le t) measurable_const fun s hs => ?_
      have hb := exp_bound (a := a) hr ht hn (m.F_noise n) hNa hNt hp.S_adapted hNc
        (hprims.mono fun ω h => (h n hn).1) (G := s.indicator fun _ => 1)
        (measurable_const.indicator hs)
      rw [← lintegral_indicator (𝓕.le t s hs), ← lintegral_indicator (𝓕.le t s hs)]
      refine le_trans (le_of_eq ?_) hb
      apply lintegral_congr
      intro ω
      by_cases h : ω ∈ s
      · simp only [Set.indicator_of_mem h, one_mul]; rfl
      · simp [Set.indicator_of_notMem h])
    (by
      filter_upwards [hlate] with n hn
      filter_upwards [hprims] with ω hω
      obtain ⟨q1, q2, q3, q4⟩ := hω n hn
      have hlow := path_low (r := m.r) (th := th) hn hkap (by linarith) hth2
        (m.F_cont ω).continuousOn (m.p_cont ω).continuousOn q3 q4 q1 q2 (prim_int (hDc ω) t n)
      have hU : 0 ≤ U n ω := intervalIntegral.integral_nonneg hn fun y _ => by positivity
      have hlin := exp_lin (Λ := Λ n ω) ha haε hU
      have hSc := q1.continuousOn hn
      have ig : IntervalIntegrable (fun y => Real.exp (-(m.r * (y - t))) * (max (-(c y ω)) 0
          + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap))) volume t n := by
        apply ii_mulc hn _ (by fun_prop)
        have b1 := m.F_cont ω
        have b2 := m.p_cont ω
        refine IntervalIntegrable.add ?_ (Continuous.intervalIntegrable (by fun_prop) _ _)
        refine ((q3.abs.sub q3).div_const 2).congr ?_
        intro y _
        beta_reduce
        rcases le_total 0 (c y ω) with h | h
        · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
      refine ⟨∫ y in t..(n:ℝ), Real.exp (-(m.r * (y - t))) * (max (-(c y ω)) 0
          + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap)),
        intervalIntegral.integral_nonneg hn fun y _ => by positivity, ?_, ?_⟩
      · rw [intervalIntegral.integral_of_le hn]
        refine (ofReal_integral_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 ig)).trans ?_
        exact lintegral_mono_set Ioc_subset_Ioi_self
      · have e1 : (∫ y in t..(n:ℝ), Real.exp (-(m.r * (y - t))) * (max (-(c y ω)) 0
            + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap)))
            = Real.exp (m.r * t) * ∫ y in t..(n:ℝ), Real.exp (-(m.r * y)) * (max (-(c y ω)) 0
            + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap)) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro y _
          beta_reduce
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
        have e2 : Real.exp (-(m.r * (n - t))) = Real.exp (m.r * t) * Real.exp (-(m.r * n)) := by
          rw [← Real.exp_add]; ring_nf
        have e3 : Real.exp (m.r * t) * Real.exp (-(m.r * t)) = 1 := by
          rw [← Real.exp_add]; simp
        have h := mul_le_mul_of_nonneg_left
          (show Real.exp (-(m.r * n)) * (M n ω + S n ω * m.F n ω) + 1 / a ≤
            Real.exp (-(m.r * t)) * B ω + (∫ y in t..(n:ℝ), Real.exp (-(m.r * y))
              * (max (-(c y ω)) 0 + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap))) + 1 / a * V n ω by
            simp only [Λ, U, V, N, B] at hlin ⊢
            linarith) (Real.exp_pos (m.r * t)).le
        rw [e1]
        simp only [W]
        rw [e2]
        calc _ = Real.exp (m.r * t) * (Real.exp (-(m.r * n)) * (M n ω + S n ω * m.F n ω) + 1 / a) := by
              ring
          _ ≤ _ := h
          _ = (Real.exp (m.r * t) * Real.exp (-(m.r * t))) * B ω + Real.exp (m.r * t)
              * (∫ y in t..(n:ℝ), Real.exp (-(m.r * y))
              * (max (-(c y ω)) 0 + (m.F y ω - m.p y ω) ^ 2 / (2 * m.kap)))
              + Real.exp (m.r * t) * (1 / a) * V n ω := by ring
          _ = _ := by rw [e3, one_mul])
    (hp.budget t ht)
  -- the conditional mean of `C`
  let L : Ω → ℝ := fun ω => Real.log (m.Z t ω) + (m.ρ - m.r) * t
  have hZm : Measurable[𝓕 t] (m.Z t) := (m.Z_mart.stronglyAdapted t).measurable
  have hLm : Measurable[𝓕 t] L := (Real.measurable_log.comp hZm).add_const _
  let G : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (m.r * t) / m.Z t ω / m.A)
  have hGm : Measurable[𝓕 t] G := ENNReal.measurable_ofReal.comp ((hZm.const_div _).div_const _)
  let Ln : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (max (-(L ω)) 0 / m.A / m.r)
  let Lp : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (max (L ω) 0 / m.A / m.r + k3)
  have hLn : Measurable[𝓕 t] Ln :=
    ENNReal.measurable_ofReal.comp (((hLm.neg.max measurable_const).div_const _).div_const _)
  have hLp : Measurable[𝓕 t] Lp :=
    ENNReal.measurable_ofReal.comp
      ((((hLm.max measurable_const).div_const _).div_const _).add_const _)
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-(m.r * (s - t))) * Kg)
  have hw : Measurable w := by fun_prop
  let C2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Ioi t, w s * ENNReal.ofReal (H s ω)
  have hC2 : Measurable C2 := by
    have : Measurable fun z : Ω × ℝ => w z.2 * ENNReal.ofReal (H z.2 z.1) :=
      (hw.comp measurable_snd).mul (jH.comp measurable_swap)
    exact this.lintegral_prod_right'
  have tail : ∀ {b k : ℝ}, 0 < b → 0 ≤ k →
      ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(b * (s - t))) * k) = ENNReal.ofReal (k * (1 / b)) := by
    intro b k hb hk
    simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const _ (by fun_prop), lintegral_exp_tail hb, ← ENNReal.ofReal_mul (by positivity),
      mul_comm]
  have hpt : ∀ ω, C ω + Ln ω ≤ G ω * m.Y c t ω + (Lp ω + C2 ω) := by
    intro ω
    have cω : Measurable fun s => c s ω := hp.c_meas.comp measurable_prodMk_right
    have Hω : Measurable fun s => ENNReal.ofReal (H s ω) := jH.comp measurable_prodMk_right
    have hZ := m.Z_pos t ω
    have e1 : Ln ω = ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(m.r * (s - t)))
        * (max (-(L ω)) 0 / m.A)) := by
      rw [tail hr (by positivity)]
      simp only [Ln]; congr 1; ring
    have e2 : Lp ω = (∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(m.r * (s - t)))
        * (max (L ω) 0 / m.A))) + ∫⁻ s in Ioi t, ENNReal.ofReal (Real.exp (-(m.r / 2 * (s - t)))
        * (2 * |m.ρ - m.r| / m.r / m.A)) := by
      rw [tail hr (by positivity), tail (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [Lp, k3]; congr 1; ring
    have e3 : G ω * m.Y c t ω = ∫⁻ s in Ioi t, G ω * ENNReal.ofReal (Real.exp (-(m.ρ * s))
        * (1 + Real.exp (-(m.A * c s ω)))) := by
      rw [lintegral_const_mul _ (by fun_prop)]; rfl
    rw [e1, e2, e3]
    simp only [C, C2]
    rw [← lintegral_add_right _ (by fun_prop), ← lintegral_add_left (by fun_prop),
      ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
    have hts : t < s := hs
    have := tail_point (ρ := m.ρ) (c := c s ω) hr hA hZ hts (hg s ω)
    have hHs := hH0 s ω
    simp only [G, w]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hYm := m.Y_meas hp.c_meas t
  have c1 := condLExp_mono (P := P) (mΩ := 𝓕 t) (X := C + Ln)
    (Y := (fun ω => G ω * m.Y c t ω) + (Lp + C2)) (Eventually.of_forall hpt)
  have hGm' : Measurable G := hGm.mono (𝓕.le t) le_rfl
  have c2 := condLExp_add_le (P := P) (mΩ := 𝓕 t) C Ln
  have c3 := condLExp_add_left (P := P) (mΩ := 𝓕 t) (X := fun ω => G ω * m.Y c t ω) (Lp + C2)
    (hGm'.mul hYm).aemeasurable
  have c4 := condLExp_add_left (P := P) (mΩ := 𝓕 t) (X := Lp) C2
    (hLp.mono (𝓕.le t) le_rfl).aemeasurable
  have c5 := condLExp_mul_left (P := P) (𝓕.le t) hGm hYm
  have c6 : P⁻[Ln|𝓕 t] = Ln := condLExp_eq_self (𝓕.le t) P hLn
  have c7 : P⁻[Lp|𝓕 t] = Lp := condLExp_eq_self (𝓕.le t) P hLp
  have hUm : Measurable[𝓕 t] fun ω => ENNReal.ofReal (m.Kh * (1 + m.h1 t ω ^ 2 + m.h2 t ω ^ 2
      + m.h3 t ω ^ 2)) := by
    have a1 := (m.h1_adapted t).pow_const 2
    have a2 := (m.h2_adapted t).pow_const 2
    have a3 := (m.h3_adapted t).pow_const 2
    exact ENNReal.measurable_ofReal.comp ((((a1.const_add 1).add a2).add a3).const_mul _)
  have c8 := condLExp_lintegral_le (P := P) (𝓕.le t) hw jH hUm (fun s hs => m.h_stable t s ht hs)
  have hYfin : ∀ᵐ ω ∂P, P⁻[m.Y c t|𝓕 t] ω ≠ ∞ := by
    apply condLExp_ne_top
    refine ne_top_of_le_ne_top hfin (lintegral_mono fun ω => ?_)
    exact lintegral_mono_set (Ioi_subset_Ioi ht)
  filter_upwards [main, c1, c2, c3, c4, c5, c8, hYfin] with ω h0 h1 h2 h3 h4 h5 h8 hY
  rw [c6] at h2
  rw [c7] at h4
  simp only [Pi.add_apply] at h1 h2 h3 h4
  have ew : ∫⁻ s in Ioi t, w s = ENNReal.ofReal (Kg * (1 / m.r)) := tail hr hKg
  rw [ew] at h8
  have hZ := m.Z_pos t ω
  have hHt := hH0 t ω
  set y := (P⁻[m.Y c t|𝓕 t] ω).toReal with hy
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hYy : P⁻[m.Y c t|𝓕 t] ω = ENNReal.ofReal y := (ENNReal.ofReal_toReal hY).symm
  have h8' : P⁻[C2|𝓕 t] ω ≤ ENNReal.ofReal (Kg / m.r * |m.Kh| * (1 + H t ω)) := by
    refine h8.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : m.Kh * (1 + m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2) ≤ |m.Kh| * (1 + H t ω) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self m.Kh) (by positivity : 0 ≤ 1 + H t ω)
      simp only [H] at this ⊢
      linarith
    calc _ ≤ Kg * (1 / m.r) * (|m.Kh| * (1 + H t ω)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have fin : ENNReal.ofReal (max (-(B ω)) 0 + max (-(L ω)) 0 / m.A / m.r)
      ≤ ENNReal.ofReal (max (B ω) 0 + (Real.exp (m.r * t) / m.Z t ω / m.A * y
        + ((max (L ω) 0 / m.A / m.r + k3) + Kg / m.r * |m.Kh| * (1 + H t ω)))) := by
    have p1 : 0 ≤ max (L ω) 0 / m.A / m.r := by positivity
    have p2 : 0 ≤ max (-(L ω)) 0 / m.A / m.r := by positivity
    rw [ENNReal.ofReal_add (le_max_right _ _) p2, ENNReal.ofReal_add (le_max_right _ _) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (p := max (L ω) 0 / m.A / m.r + k3) (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp (m.r * t) / m.Z t ω / m.A), ← hYy]
    have om : ∀ z : ℝ, ENNReal.ofReal (max z 0) = ENNReal.ofReal z := fun z => by
      simp [ENNReal.ofReal_max]
    rw [om, om]
    calc _ ≤ (ENNReal.ofReal (B ω) + P⁻[C|𝓕 t] ω) + Ln ω := by
          refine add_le_add h0 (le_of_eq ?_)
          rfl
      _ = ENNReal.ofReal (B ω) + (P⁻[C|𝓕 t] ω + Ln ω) := by ring
      _ ≤ ENNReal.ofReal (B ω) + (G ω * P⁻[m.Y c t|𝓕 t] ω + (Lp ω + P⁻[C2|𝓕 t] ω)) := by
          refine add_le_add le_rfl ((h2.trans h1).trans (le_of_eq ?_))
          rw [h3, h4, h5]
      _ ≤ _ := add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl h8'))
  have p1 : 0 ≤ max (L ω) 0 / m.A / m.r := by positivity
  have fin' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 fin
  have s1 : ∀ z : ℝ, max z 0 - max (-z) 0 = z := by
    intro z
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have s2 := s1 (B ω)
  have s3 : max (L ω) 0 / m.A / m.r - max (-(L ω)) 0 / m.A / m.r = L ω / m.A / m.r := by
    rw [← sub_div, ← sub_div, s1]
  have s4 : k3 ≤ k3 * (1 + H t ω) := by nlinarith
  simp only [B, L, H] at *
  linarith
end low

section final
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}

/-- for a known factor the martingale can be read at an earlier date -/
lemma lintegral_mart [IsProbabilityMeasure P] {Z : ℝ → Ω → ℝ} (hZ : Martingale Z 𝓕 P)
    (h0 : ∀ t ω, 0 < Z t ω) {s t : ℝ} (hst : s ≤ t) {G : Ω → ℝ≥0∞} (hG : Measurable[𝓕 s] G) :
    ∫⁻ ω, ENNReal.ofReal (Z t ω) * G ω ∂P = ∫⁻ ω, ENNReal.ofReal (Z s ω) * G ω ∂P := by
  have hm : ∀ u, Measurable fun ω => ENNReal.ofReal (Z u ω) := fun u =>
    (((hZ.stronglyAdapted u).measurable).mono (𝓕.le u) le_rfl).ennreal_ofReal
  have hG' : Measurable G := hG.mono (𝓕.le s) le_rfl
  have h : (P.withDensity fun ω => ENNReal.ofReal (Z t ω)).trim (𝓕.le s)
      = (P.withDensity fun ω => ENNReal.ofReal (Z s ω)).trim (𝓕.le s) := by
    refine @Measure.ext _ (𝓕 s) _ _ fun A hA => ?_
    rw [trim_measurableSet_eq _ hA, trim_measurableSet_eq _ hA, withDensity_apply _ (𝓕.le s A hA),
      withDensity_apply _ (𝓕.le s A hA),
      ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable t).integrableOn
        (Eventually.of_forall fun ω => (h0 t ω).le),
      ← ofReal_integral_eq_lintegral_ofReal (hZ.integrable s).integrableOn
        (Eventually.of_forall fun ω => (h0 s ω).le), hZ.setIntegral_eq hst hA]
  have e1 := lintegral_withDensity_eq_lintegral_mul P (hm t) hG'
  have e2 := lintegral_withDensity_eq_lintegral_mul P (hm s) hG'
  have e3 := lintegral_trim (μ := P.withDensity fun ω => ENNReal.ofReal (Z t ω)) (𝓕.le s) hG
  have e4 := lintegral_trim (μ := P.withDensity fun ω => ENNReal.ofReal (Z s ω)) (𝓕.le s) hG
  rw [h] at e3
  simp only [Pi.mul_apply] at e1 e2
  rw [← e1, ← e2, ← e3, e4]

variable [IsProbabilityMeasure P] (m : Market P 𝓕)

lemma Market.Z_mean {t : ℝ} (ht : 0 ≤ t) : ∫⁻ ω, ENNReal.ofReal (m.Z t ω) ∂P = 1 := by
  have := lintegral_mart m.Z_mart m.Z_pos ht (G := fun _ => 1) measurable_const
  simpa [m.Z_zero] using this

lemma Market.Z_meas (t : ℝ) : Measurable (m.Z t) :=
  ((m.Z_mart.stronglyAdapted t).measurable).mono (𝓕.le t) le_rfl

/-- the cost of the plan of the paper is `ζ0 / r` -/
lemma Market.star_cost :
    ∫⁻ ω, (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * m.cs s ω))) ∂P
      = ENNReal.ofReal (m.ζ0 * (1 / m.r)) := by
  have hζ := m.ζ0_pos
  have jZ : Measurable (Function.uncurry m.Z) :=
    measurable_uncurry_of_continuous_of_measurable m.Z_cont m.Z_meas
  have h1 : ∀ ω, ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * m.cs s ω))
      = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (m.ζ0 * Real.exp (-(m.r * s))) * ENNReal.ofReal (m.Z s ω) := by
    intro ω
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [m.Z_eq s (le_of_lt hs) ω, ENNReal.ofReal_mul (by positivity)]
  simp_rw [h1]
  have jm : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
      ENNReal.ofReal (m.ζ0 * Real.exp (-(m.r * s))) * ENNReal.ofReal (m.Z s ω)) :=
    Measurable.mul (by fun_prop : Measurable fun z : Ω × ℝ =>
      ENNReal.ofReal (m.ζ0 * Real.exp (-(m.r * z.2)))) (jZ.comp measurable_swap).ennreal_ofReal
  rw [lintegral_lintegral_swap jm.aemeasurable]
  have h2 : ∫⁻ s in Ioi (0:ℝ), ∫⁻ ω, ENNReal.ofReal (m.ζ0 * Real.exp (-(m.r * s)))
      * ENNReal.ofReal (m.Z s ω) ∂P
      = ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal m.ζ0 * ENNReal.ofReal (Real.exp (-(m.r * (s - 0)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    beta_reduce
    rw [lintegral_const_mul _ (m.Z_meas s).ennreal_ofReal, m.Z_mean (le_of_lt hs), mul_one, sub_zero,
      ENNReal.ofReal_mul hζ.le]
  rw [h2, lintegral_const_mul _ (by fun_prop), lintegral_exp_tail m.r_pos, ← ENNReal.ofReal_mul hζ.le]

/-- the tail of the disutility vanishes -/
lemma Market.Y_tendsto {c : ℝ → Ω → ℝ} (hc : Measurable (Function.uncurry c))
    (hfin : ∫⁻ ω, m.Y c 0 ω ∂P ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ ω, m.Y c n ω ∂P) atTop (𝓝 0) := by
  have h1 : Measurable fun z : Ω × ℝ => c z.2 z.1 := hc.comp measurable_swap
  have jm : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
      ENNReal.ofReal (Real.exp (-(m.ρ * s)) * (1 + Real.exp (-(m.A * c s ω))))) := by
    have : Measurable fun z : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (-(m.ρ * z.2)) * (1 + Real.exp (-(m.A * c z.2 z.1)))) := by
      fun_prop
    exact this
  let φ : ℝ → ℝ≥0∞ := fun s =>
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(m.ρ * s)) * (1 + Real.exp (-(m.A * c s ω)))) ∂P
  let ν := volume.withDensity φ
  have hν : ∀ t : ℝ, ∫⁻ ω, m.Y c t ω ∂P = ν (Ioi t) := by
    intro t
    rw [withDensity_apply _ measurableSet_Ioi]
    exact lintegral_lintegral_swap jm.aemeasurable
  simp_rw [hν]
  rw [hν 0] at hfin
  have hanti : Antitone fun n : ℕ => Ioi (n:ℝ) := fun a b h =>
    Ioi_subset_Ioi (by exact_mod_cast h)
  have := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Ioi (n:ℝ))
    (fun n => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, by simpa using hfin⟩
  have he : ⋂ n : ℕ, Ioi (n:ℝ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge y
  rwa [he, measure_empty] at this

/-- The lower bound for `δM + q* δS + (lam/2) δS²` at a finite date, as algebra. -/
lemma Market.lower (m : Market P 𝓕) (K : ℝ) {th : ℝ} (hth : 0 < th) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ t ω (S M : ℝ) (y : ℝ), 0 ≤ t →
      0 ≤ M + S * m.F t ω + (m.lam / 2 - th) * S ^ 2
        + K * (1 + (m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2)) + y
        + (Real.log (m.Z t ω) + (m.ρ - m.r) * t) / m.A / m.r →
      -((M - m.Ms t ω) + (m.p t ω + m.lam * m.Ss t ω + 2 * m.kap * m.xs t ω) * (S - m.Ss t ω)
          + m.lam / 2 * (S - m.Ss t ω) ^ 2)
        ≤ K2 * (1 + (m.Ss t ω ^ 2 + m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2)) + y := by
  have hr := m.r_pos
  have hA := m.A_pos
  obtain ⟨K', hK', hq⟩ := quad_const th (2 * m.kap * m.x0) (m.p1 + 2 * m.kap * m.x1 - m.f1)
    (m.p2 + 2 * m.kap * m.x2 - m.f2) (m.p3 + 2 * m.kap * m.x3 - m.f3)
    (m.b0 / m.r + Real.log m.ζ0 / m.A / m.r) (m.b11 / m.r - m.lam / 2 - 2 * m.kap * m.x0)
    (m.b12 / m.r - (m.p1 + 2 * m.kap * m.x1)) (m.b13 / m.r - (m.p2 + 2 * m.kap * m.x2))
    (m.b14 / m.r - (m.p3 + 2 * m.kap * m.x3)) (m.b22 / m.r) (m.b23 / m.r) (m.b24 / m.r)
    (m.b33 / m.r) (m.b34 / m.r) (m.b44 / m.r) hth
  refine ⟨K' + |K|, by positivity, fun t ω S M y ht hlow => ?_⟩
  have h1 := hq S (m.Ss t ω) (m.h1 t ω) (m.h2 t ω) (m.h3 t ω)
  rw [m.log_Z ht ω] at hlow
  have e1 : (-(m.A * m.cs t ω) - Real.log m.ζ0) / m.A / m.r
      = -(m.Ms t ω + m.kD * m.Ss t ω * m.D t ω) - (m.b0 / m.r + Real.log m.ζ0 / m.A / m.r
        + m.b11 / m.r * m.Ss t ω ^ 2 + m.b12 / m.r * (m.Ss t ω * m.h1 t ω)
        + m.b13 / m.r * (m.Ss t ω * m.h2 t ω) + m.b14 / m.r * (m.Ss t ω * m.h3 t ω)
        + m.b22 / m.r * m.h1 t ω ^ 2 + m.b23 / m.r * (m.h1 t ω * m.h2 t ω)
        + m.b24 / m.r * (m.h1 t ω * m.h3 t ω) + m.b33 / m.r * m.h2 t ω ^ 2
        + m.b34 / m.r * (m.h2 t ω * m.h3 t ω) + m.b44 / m.r * m.h3 t ω ^ 2) := by
    rw [m.cs_eq]
    field_simp
    ring
  rw [e1] at hlow
  have h2 : K * (1 + (m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2))
      ≤ |K| * (1 + (m.Ss t ω ^ 2 + m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2)) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg K))
    linarith [sq_nonneg (m.Ss t ω)]
  rw [m.xs_eq]
  simp only [Market.F, Market.p] at hlow ⊢
  linarith

end final

section final2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma meas_primitive {E : ℝ → Ω → ℝ} (h : Measurable (Function.uncurry E)) (u : ℝ) :
    Measurable fun ω => ∫ s in (0:ℝ)..u, E s ω := by
  have a1 : Measurable fun z : Ω × ℝ => E z.2 z.1 := h.comp measurable_swap
  simp only [intervalIntegral]
  exact (a1.stronglyMeasurable.integral_prod_right').measurable.sub
    (a1.stronglyMeasurable.integral_prod_right').measurable

/-- the marginal value of a share, `q* = p + lam S* + 2 kap x*` -/
def Market.q (m : Market P 𝓕) (t : ℝ) (ω : Ω) : ℝ :=
  m.p t ω + m.lam * m.Ss t ω + 2 * m.kap * m.xs t ω

/-- the discounted flow that belongs to `q*` -/
def Market.E (m : Market P 𝓕) (s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.r * s)) * (m.D s ω - m.lam * m.xs s ω)

/-- the noise in `q*` -/
def Market.N (m : Market P 𝓕) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(m.r * t)) * m.q t ω + ∫ s in (0:ℝ)..t, m.E s ω

/-- `∫_0^n δS dN`, by parts -/
def Market.lamInt (m : Market P 𝓕) (x S : ℝ → Ω → ℝ) (n : ℝ) (ω : Ω) : ℝ :=
  m.N n ω * (S n ω - m.Ss n ω) - m.N 0 ω * (S 0 ω - m.Ss 0 ω)
    - ∫ y in (0:ℝ)..n, (x y ω - m.xs y ω) * m.N y ω

/-- `∫_0^n e^{-rs} δS² ds` -/
def Market.sqInt (m : Market P 𝓕) (S : ℝ → Ω → ℝ) (n : ℝ) (ω : Ω) : ℝ :=
  ∫ y in (0:ℝ)..n, Real.exp (-(m.r * y)) * (S y ω - m.Ss y ω) ^ 2

lemma Market.E_cont (m : Market P 𝓕) (ω : Ω) : Continuous fun s => m.E s ω := by
  have h1 := m.D_cont ω
  have h3 := m.xs_cont ω
  unfold Market.E
  fun_prop

/-- the exponential bound for `∫ δS dN` under the measure with density `Z` -/
lemma Market.V_mean (m : Market P 𝓕) {c x S M : ℝ → Ω → ℝ} (hp : m.Plan c x S M) (a : ℝ) {n : ℝ}
    (hn : 0 ≤ n) :
    ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (Real.exp (a * m.lamInt x S n ω
      - a ^ 2 * m.ν ^ 2 / 2 * m.sqInt S n ω)) ∂P ≤ 1 := by
  have hr := m.r_pos
  have hqa : Adapted 𝓕 m.q := fun t =>
    ((m.p_adapted t).add ((m.Ss_adapted t).const_mul _)).add ((m.xs_adapted t).const_mul _)
  have hqc : ∀ ω, Continuous fun t => m.q t ω := fun ω => by
    have h1 := m.p_cont ω
    have h2 := m.Ss_cont ω
    have h3 := m.xs_cont ω
    unfold Market.q
    fun_prop
  have hEc := m.E_cont
  have hEa : Adapted 𝓕 m.E := fun s =>
    ((m.D_adapted s).sub ((m.xs_adapted s).const_mul _)).const_mul _
  have hNa : ∀ u, 0 ≤ u → Measurable[𝓕 u] (m.N u) := fun u hu =>
    ((hqa u).const_mul _).add (measurable_primitive (D := m.E) hu hEc fun s hs =>
      (hEa s).mono (𝓕.mono hs) le_rfl)
  have hNt : ∀ u, Measurable (m.N u) := by
    intro u
    have a2 : Measurable fun ω => ∫ s in (0:ℝ)..u, m.E s ω := meas_primitive (joint (D := m.E) hEa hEc) u
    exact (((hqa u).mono (𝓕.le u) le_rfl).const_mul _).add a2
  have hNc : ∀ ω, Continuous fun u => m.N u ω := fun ω => by
    have h1 := hqc ω
    have h2 : Continuous fun u => ∫ s in (0:ℝ)..u, m.E s ω :=
      intervalIntegral.continuous_primitive (fun a b => (hEc ω).intervalIntegrable a b) 0
    exact (by fun_prop : Continuous fun u => Real.exp (-(m.r * u)) * m.q u ω).add h2
  let dS : ℝ → Ω → ℝ := fun t ω => S t ω - m.Ss t ω
  have hdSa : Adapted 𝓕 dS := fun t => (hp.S_adapted t).sub (m.Ss_adapted t)
  have mZ : Measurable fun ω => ENNReal.ofReal (m.Z n ω) := (m.Z_meas n).ennreal_ofReal
  -- the paths of the plan and of the plan of the paper
  have hstar := fun ω => (m.star_accounts ω).prims (m.xs_cont ω).measurable (m.D_cont ω)
    (m.p_cont ω) le_rfl hn
  have hplan : ∀ᵐ ω ∂P, Accounts m.r m.lam m.kap m.S0 m.M0 (fun t => m.D t ω) (fun t => m.p t ω)
      (fun t => c t ω) (fun t => x t ω) (fun t => S t ω) (fun t => M t ω) := hp.accounts
  have hdprim : ∀ᵐ ω ∂P, Prim 0 n (fun t => dS t ω) (fun t => x t ω - m.xs t ω) := by
    filter_upwards [hplan] with ω hω
    obtain ⟨q1, -⟩ := hω.prims (hp.x_meas.comp measurable_prodMk_right) (m.D_cont ω) (m.p_cont ω)
      le_rfl hn
    obtain ⟨q1', -⟩ := hstar ω
    have := q1.add (q1'.const_mul (-1))
    refine ⟨(this.int.congr fun y _ => by ring), fun y hy => ?_⟩
    have h := this.eq y hy
    have e : (∫ z in (0:ℝ)..y, x z ω - m.xs z ω) = ∫ z in (0:ℝ)..y, x z ω + -1 * m.xs z ω :=
      intervalIntegral.integral_congr fun z _ => by ring
    simp only [dS]
    rw [e]; linarith
  let Q := P.withDensity fun ω => ENNReal.ofReal (m.Z n ω)
  have hQ : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, m.Z_mean hn]⟩
  have hb := exp_bound (μ := Q) (𝓕 := 𝓕) (N := m.N) (S := dS) (x := fun t ω => x t ω - m.xs t ω)
    (a := a) hr le_rfl hn (m.q_noise n hn) hNa hNt hdSa hNc
    ((withDensity_absolutelyContinuous P _).ae_le hdprim) (G := fun _ => 1) measurable_const
  rw [lintegral_one, measure_univ, lintegral_withDensity_eq_lintegral_mul_non_measurable _ mZ
    (Eventually.of_forall fun ω => ENNReal.ofReal_lt_top)] at hb
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) hb
  simp only [Pi.mul_apply, one_mul]
  rfl

end final2

section final3
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
variable [IsProbabilityMeasure P]

/-- The comparison along one path, at a finite date. -/
lemma Market.path_ineq (m : Market P 𝓕) {c x S M : ℝ → Ω → ℝ} (hp : m.Plan c x S M) {K th K2 a : ℝ}
    (hK2 : 0 ≤ K2) (ha : 0 < a) (haε : a * m.ν ^ 2 / 2 ≤ m.r * m.lam / 2) {n : ℝ} (hn : 0 ≤ n)
    {y : Ω → ℝ} (hy0 : ∀ ω, 0 ≤ y ω)
    (hlow : ∀ᵐ ω ∂P, 0 ≤ M n ω + S n ω * m.F n ω + (m.lam / 2 - th) * S n ω ^ 2
        + K * (1 + (m.h1 n ω ^ 2 + m.h2 n ω ^ 2 + m.h3 n ω ^ 2))
        + Real.exp (m.r * n) / m.Z n ω / m.A * y ω
        + (Real.log (m.Z n ω) + (m.ρ - m.r) * n) / m.A / m.r)
    (hlower : ∀ t ω (S M : ℝ) (y : ℝ), 0 ≤ t →
      0 ≤ M + S * m.F t ω + (m.lam / 2 - th) * S ^ 2
        + K * (1 + (m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2)) + y
        + (Real.log (m.Z t ω) + (m.ρ - m.r) * t) / m.A / m.r →
      -((M - m.Ms t ω) + (m.p t ω + m.lam * m.Ss t ω + 2 * m.kap * m.xs t ω) * (S - m.Ss t ω)
          + m.lam / 2 * (S - m.Ss t ω) ^ 2)
        ≤ K2 * (1 + (m.Ss t ω ^ 2 + m.h1 t ω ^ 2 + m.h2 t ω ^ 2 + m.h3 t ω ^ 2)) + y) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (∫ s in (0:ℝ)..n, Real.exp (-(m.r * s)))
        + ENNReal.ofReal (m.A * (1 / a))
      ≤ (∫⁻ s in Ioc (0:ℝ) n,
          ENNReal.ofReal (Real.exp (-(m.r * s)) * Real.exp (-(m.A * (c s ω - m.cs s ω)))))
        + (ENNReal.ofReal (m.A * K2 * Real.exp (-(m.r * n)) * (1 +
            (m.Ss n ω ^ 2 + m.h1 n ω ^ 2 + m.h2 n ω ^ 2 + m.h3 n ω ^ 2)))
        + (ENNReal.ofReal (y ω / m.Z n ω) + ENNReal.ofReal (m.A * (1 / a)) *
            ENNReal.ofReal (Real.exp (a * m.lamInt x S n ω - a ^ 2 * m.ν ^ 2 / 2 * m.sqInt S n ω)))) := by
  have hr := m.r_pos
  have hA := m.A_pos
  have hlam := m.lam_pos
  have hkap := m.kap_pos
  let I : ℝ := ∫ s in (0:ℝ)..n, Real.exp (-(m.r * s))
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hn fun y _ => (Real.exp_pos _).le
  let Λ : Ω → ℝ := fun ω => m.lamInt x S n ω
  let U : Ω → ℝ := fun ω => m.sqInt S n ω
  let V : Ω → ℝ := fun ω => Real.exp (a * Λ ω - a ^ 2 * m.ν ^ 2 / 2 * U ω)
  let H : Ω → ℝ := fun ω => m.Ss n ω ^ 2 + m.h1 n ω ^ 2 + m.h2 n ω ^ 2 + m.h3 n ω ^ 2
  let en : ℝ := Real.exp (-(m.r * n))
  let g : ℝ → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal (Real.exp (-(m.r * s)) * Real.exp (-(m.A * (c s ω - m.cs s ω))))
  filter_upwards [hp.accounts, hlow] with ω hω hl
  have hZ := m.Z_pos n ω
  have hH : 0 ≤ H ω := by positivity
  have hy : 0 ≤ y ω := hy0 ω
  obtain ⟨q1, q2, q3, q4⟩ := hω.prims (hp.x_meas.comp measurable_prodMk_right) (m.D_cont ω)
    (m.p_cont ω) le_rfl hn
  obtain ⟨s1, s2, s3, s4⟩ := (m.star_accounts ω).prims (m.xs_cont ω).measurable (m.D_cont ω)
    (m.p_cont ω) le_rfl hn
  have hS0 : S 0 ω = m.Ss 0 ω := by
    have h1 := hω.S_eq 0 le_rfl
    have h2 := (m.star_accounts ω).S_eq 0 le_rfl
    simp only [intervalIntegral.integral_same] at h1 h2
    rw [h1, h2]
  have hM0 : M 0 ω = m.Ms 0 ω := by
    have h1 := hω.M_eq 0 le_rfl
    have h2 := (m.star_accounts ω).M_eq 0 le_rfl
    simp only [intervalIntegral.integral_same] at h1 h2
    rw [h1, h2]
  have hcmp := path_compare (r := m.r) hn hkap (m.p_cont ω).continuousOn (m.xs_cont ω).continuousOn
    q3 s3 q4 q1 s1 q2 s2 (prim_int (m.E_cont ω) 0 n) hS0 hM0
  have hU : 0 ≤ U ω := intervalIntegral.integral_nonneg hn fun y _ => by positivity
  have hlin := exp_lin (Λ := Λ ω) ha haε hU
  have hB := hlower n ω (S n ω) (M n ω) (Real.exp (m.r * n) / m.Z n ω / m.A * y ω) hn hl
  have hB' := mul_le_mul_of_nonneg_left hB (Real.exp_pos (-(m.r * n))).le
  have e1 : en * Real.exp (m.r * n) = 1 := by simp only [en]; rw [← Real.exp_add]; simp
  have e2 : en * (K2 * (1 + H ω) + Real.exp (m.r * n) / m.Z n ω / m.A * y ω)
      = K2 * en * (1 + H ω) + y ω / m.Z n ω / m.A := by
    calc _ = K2 * en * (1 + H ω) + (en * Real.exp (m.r * n)) * (y ω / m.Z n ω / m.A) := by ring
      _ = _ := by rw [e1, one_mul]
  have i1 : IntervalIntegrable (fun s => Real.exp (-(m.r * s)) * (c s ω - m.cs s ω)) volume 0 n :=
    ii_mulc hn (q3.sub s3) (by fun_prop)
  have i2 : IntervalIntegrable (fun s => Real.exp (-(m.r * s))) volume 0 n :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 := i2.sub (i1.const_mul m.A)
  have hg : ENNReal.ofReal (I - m.A * ∫ s in (0:ℝ)..n, Real.exp (-(m.r * s)) * (c s ω - m.cs s ω))
      ≤ ∫⁻ s in Ioc (0:ℝ) n, g s ω := by
    have h1 := ofReal_integral_le ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn).1 i3)
    rw [← intervalIntegral.integral_of_le hn] at h1
    have h2 := intervalIntegral.integral_sub i2 (i1.const_mul m.A)
    rw [intervalIntegral.integral_const_mul] at h2
    simp only [I]
    rw [← h2]
    refine h1.trans (lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_)
    have h3 := Real.add_one_le_exp (-(m.A * (c s ω - m.cs s ω)))
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(m.r * s))).le
    linarith
  set Δ := ∫ s in (0:ℝ)..n, Real.exp (-(m.r * s)) * (c s ω - m.cs s ω) with hΔ
  have key : Δ + 1 / a ≤ K2 * en * (1 + H ω) + y ω / m.Z n ω / m.A + 1 / a * V ω := by
    rw [← e2]
    simp only [Λ, U, V, H, en, Market.lamInt, Market.sqInt, Market.N, Market.q] at hlin hcmp hB' ⊢
    linarith
  have key2 : I + m.A * (1 / a) ≤ (I - m.A * Δ) + (m.A * K2 * en * (1 + H ω)
      + (y ω / m.Z n ω + m.A * (1 / a) * V ω)) := by
    have h1 := mul_le_mul_of_nonneg_left key hA.le
    have h2 : m.A * (K2 * en * (1 + H ω) + y ω / m.Z n ω / m.A + 1 / a * V ω)
        = m.A * K2 * en * (1 + H ω) + (y ω / m.Z n ω + m.A * (1 / a) * V ω) := by
      field_simp
      ring
    rw [h2] at h1
    linarith
  have hV0 : 0 ≤ V ω := (Real.exp_pos _).le
  have hen : 0 ≤ en := (Real.exp_pos _).le
  show ENNReal.ofReal I + ENNReal.ofReal (m.A * (1 / a)) ≤ (∫⁻ s in Ioc (0:ℝ) n, g s ω)
    + (ENNReal.ofReal (m.A * K2 * en * (1 + H ω)) + (ENNReal.ofReal (y ω / m.Z n ω)
    + ENNReal.ofReal (m.A * (1 / a)) * ENNReal.ofReal (V ω)))
  rw [← ENNReal.ofReal_add hI (by positivity)]
  refine (ENNReal.ofReal_le_ofReal key2).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_add (p := m.A * K2 * en * (1 + H ω)) (by positivity) (by positivity),
    ENNReal.ofReal_add (p := y ω / m.Z n ω) (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := m.A * (1 / a)) (by positivity)]
  gcongr

end final3

section final4
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ mΩ}
variable [IsProbabilityMeasure P]

set_option maxHeartbeats 3200000 in
/-- The comparison at a finite date. -/
theorem Market.finite_date (m : Market P 𝓕) {c x S M : ℝ → Ω → ℝ} (hp : m.Plan c x S M)
    (hfin : ∫⁻ ω, m.Y c 0 ω ∂P ≠ ∞) :
    ∃ K2 : ℝ, ∀ n : ℕ,
      ENNReal.ofReal (∫ s in (0:ℝ)..n, Real.exp (-(m.r * s)))
        ≤ ENNReal.ofReal (1 / m.ζ0)
            * ∫⁻ ω, (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω))) ∂P
          + ENNReal.ofReal K2 * (ENNReal.ofReal (Real.exp (-(m.r * n))) * (1 +
              ∫⁻ ω, ENNReal.ofReal (m.Z n ω * (m.Ss n ω ^ 2 + m.h1 n ω ^ 2 + m.h2 n ω ^ 2
                + m.h3 n ω ^ 2)) ∂P))
          + ∫⁻ ω, m.Y c n ω ∂P := by
  have hr := m.r_pos
  have hA := m.A_pos
  have hlam := m.lam_pos
  have hkap := m.kap_pos
  have hζ := m.ζ0_pos
  obtain ⟨K, th, hth, hlow⟩ := m.low hp hfin
  obtain ⟨K2, hK2, hlower⟩ := m.lower K hth
  obtain ⟨a, ha, haε⟩ := exists_rate m.ν (show 0 < m.r * m.lam / 2 by positivity)
  refine ⟨m.A * K2, fun n => ?_⟩
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  let V : Ω → ℝ := fun ω => Real.exp (a * m.lamInt x S n ω - a ^ 2 * m.ν ^ 2 / 2 * m.sqInt S n ω)
  have mZ : Measurable fun ω => ENNReal.ofReal (m.Z n ω) := (m.Z_meas n).ennreal_ofReal
  have hV : ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (V ω) ∂P ≤ 1 := m.V_mean hp a hn
  -- the inequality along one path
  let I : ℝ := ∫ s in (0:ℝ)..n, Real.exp (-(m.r * s))
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hn fun y _ => (Real.exp_pos _).le
  let g : ℝ → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal (Real.exp (-(m.r * s)) * Real.exp (-(m.A * (c s ω - m.cs s ω))))
  let H : Ω → ℝ := fun ω => m.Ss n ω ^ 2 + m.h1 n ω ^ 2 + m.h2 n ω ^ 2 + m.h3 n ω ^ 2
  let en : ℝ := Real.exp (-(m.r * n))
  let y : Ω → ℝ := fun ω => (P⁻[m.Y c n | 𝓕 n] ω).toReal
  have hpath : ∀ᵐ ω ∂P, ENNReal.ofReal I + ENNReal.ofReal (m.A * (1 / a))
      ≤ (∫⁻ s in Ioc (0:ℝ) n, g s ω) + (ENNReal.ofReal (m.A * K2 * en * (1 + H ω))
        + (ENNReal.ofReal (y ω / m.Z n ω) + ENNReal.ofReal (m.A * (1 / a)) * ENNReal.ofReal (V ω))) := by
    exact m.path_ineq hp hK2 ha haε hn (fun ω => ENNReal.toReal_nonneg) (hlow n hn) hlower
  -- integrate against the density
  have jc : Measurable fun z : Ω × ℝ => c z.2 z.1 := hp.c_meas.comp measurable_swap
  have jcs : Measurable fun z : Ω × ℝ => m.cs z.2 z.1 := by
    have : Measurable (Function.uncurry m.cs) := by
      refine measurable_uncurry_of_continuous_of_measurable m.cs_cont fun t => ?_
      have a0 := (m.D_adapted t).mono (𝓕.le t) le_rfl
      have a1 := (m.h1_adapted t).mono (𝓕.le t) le_rfl
      have a2 := (m.h2_adapted t).mono (𝓕.le t) le_rfl
      have a3 := (m.h3_adapted t).mono (𝓕.le t) le_rfl
      have a4 := (m.Ss_adapted t).mono (𝓕.le t) le_rfl
      have a5 := (m.Ms_adapted t).mono (𝓕.le t) le_rfl
      have e : m.cs t = _ := funext fun ω => m.cs_eq t ω
      rw [e]
      fun_prop
    exact this.comp measurable_swap
  have jg : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) => g s ω) :=
    ((by fun_prop : Measurable fun z : Ω × ℝ => Real.exp (-(m.r * z.2))).mul
      (Real.measurable_exp.comp ((jc.sub jcs).const_mul m.A).neg)).ennreal_ofReal
  have mG : Measurable fun ω => ∫⁻ s in Ioc (0:ℝ) n, g s ω := jg.lintegral_prod_right'
  have mH : Measurable H := by
    have a1 := (m.h1_adapted n).mono (𝓕.le n) le_rfl
    have a2 := (m.h2_adapted n).mono (𝓕.le n) le_rfl
    have a3 := (m.h3_adapted n).mono (𝓕.le n) le_rfl
    have a4 := (m.Ss_adapted n).mono (𝓕.le n) le_rfl
    exact (((a4.pow_const 2).add (a1.pow_const 2)).add (a2.pow_const 2)).add (a3.pow_const 2)
  have my : Measurable y := (measurable_condLExp' (𝓕 n) P (m.Y c n)).ennreal_toReal
  have hint : ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * (ENNReal.ofReal I + ENNReal.ofReal (m.A * (1 / a))) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (m.Z n ω) * (∫⁻ s in Ioc (0:ℝ) n, g s ω) ∂P)
        + ((∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (m.A * K2 * en * (1 + H ω)) ∂P)
        + ((∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (y ω / m.Z n ω) ∂P)
        + ∫⁻ ω, ENNReal.ofReal (m.A * (1 / a)) * (ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (V ω)) ∂P)) := by
    have m0 : Measurable fun ω => ENNReal.ofReal (m.Z n ω) * ∫⁻ s in Ioc (0:ℝ) n, g s ω := mZ.mul mG
    have m1 : Measurable fun ω => ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (m.A * K2 * en * (1 + H ω)) :=
      mZ.mul ((mH.const_add 1).const_mul _).ennreal_ofReal
    have m2 : Measurable fun ω => ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (y ω / m.Z n ω) :=
      mZ.mul (my.div (m.Z_meas n)).ennreal_ofReal
    rw [← lintegral_add_left m2, ← lintegral_add_left m1, ← lintegral_add_left m0]
    apply lintegral_mono_ae
    filter_upwards [hpath] with ω hω
    refine (mul_le_mul_right hω _).trans (le_of_eq ?_)
    ring
  rw [lintegral_mul_const _ mZ, m.Z_mean hn, one_mul] at hint
  -- the four terms
  have t1 : ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * (∫⁻ s in Ioc (0:ℝ) n, g s ω) ∂P
      ≤ ENNReal.ofReal (1 / m.ζ0)
        * ∫⁻ ω, (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω))) ∂P := by
    have jm : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) => ENNReal.ofReal (m.Z n ω) * g s ω) :=
      (mZ.comp measurable_fst).mul jg
    have jf : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
        ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω))) :=
      (Real.measurable_exp.comp ((by fun_prop : Measurable fun z : Ω × ℝ => -(m.ρ * z.2)).sub
        (jc.const_mul m.A))).ennreal_ofReal
    have f1 : ∀ ω, ENNReal.ofReal (m.Z n ω) * ∫⁻ s in Ioc (0:ℝ) n, g s ω
        = ∫⁻ s in Ioc (0:ℝ) n, ENNReal.ofReal (m.Z n ω) * g s ω := fun ω =>
      (lintegral_const_mul _ (jg.comp measurable_prodMk_left)).symm
    simp_rw [f1]
    rw [lintegral_lintegral_swap jm.aemeasurable, lintegral_lintegral_swap jf.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (le_of_eq ?_) (lintegral_mono_set
      (show Ioc (0:ℝ) n ⊆ Ioi 0 from fun s hs => hs.1))
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have gm : Measurable[𝓕 s] (g s) := by
      have a1 := hp.c_adapted s
      have a2 := m.cs_adapted s hs.1.le
      exact ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp ((a1.sub a2).const_mul m.A).neg).const_mul _)
    beta_reduce
    rw [lintegral_mart m.Z_mart m.Z_pos hs.2 gm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    have hZ := m.Z_pos s ω
    simp only [g]
    rw [← ENNReal.ofReal_mul hZ.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 := m.Z_eq s hs.1.le ω
    have h2 : Real.exp (-(m.ρ * s) - m.A * c s ω) = Real.exp (-(m.ρ * s) - m.A * m.cs s ω)
        * Real.exp (-(m.A * (c s ω - m.cs s ω))) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2, h1]
    field_simp
  have t2 : ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (m.A * K2 * en * (1 + H ω)) ∂P
      = ENNReal.ofReal (m.A * K2) * (ENNReal.ofReal en * (1 +
          ∫⁻ ω, ENNReal.ofReal (m.Z n ω * H ω) ∂P)) := by
    have hen : 0 ≤ en := (Real.exp_pos _).le
    rw [← m.Z_mean hn, ← lintegral_add_left mZ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    have hZ := m.Z_pos n ω
    have hH : 0 ≤ H ω := by positivity
    rw [← ENNReal.ofReal_add hZ.le (by positivity), ← ENNReal.ofReal_mul hen,
      ← ENNReal.ofReal_mul hZ.le, ← ENNReal.ofReal_mul (p := m.A * K2) (by positivity)]
    congr 1; ring
  have t3 : ∫⁻ ω, ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (y ω / m.Z n ω) ∂P
      ≤ ∫⁻ ω, m.Y c n ω ∂P := by
    rw [← lintegral_condLExp (𝓕.le n) P (m.Y c n)]
    refine lintegral_mono fun ω => ?_
    have hZ := m.Z_pos n ω
    rw [← ENNReal.ofReal_mul hZ.le, mul_div_cancel₀ _ hZ.ne']
    exact ENNReal.ofReal_toReal_le
  have t4 : ∫⁻ ω, ENNReal.ofReal (m.A * (1 / a)) * (ENNReal.ofReal (m.Z n ω) * ENNReal.ofReal (V ω)) ∂P
      ≤ ENNReal.ofReal (m.A * (1 / a)) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (mul_le_mul_right hV _).trans (le_of_eq (mul_one _))
  rw [t2] at hint
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (m.A * (1 / a))) ENNReal.ofReal_ne_top).1 ?_
  refine hint.trans ?_
  calc _ ≤ _ := add_le_add t1 (add_le_add le_rfl (add_le_add t3 t4))
    _ = _ := by simp only [H, en]; ring

end final4

/-- No plan under (A20) has a higher payoff than the plan of the paper. -/
theorem plan_of_paper_is_best {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ mΩ} [IsProbabilityMeasure P] (m : Market P 𝓕) {c x S M : ℝ → Ω → ℝ}
    (hp : m.Plan c x S M) : m.payoff c ≤ m.payoff m.cs := by
  have hr := m.r_pos
  have hζ := m.ζ0_pos
  unfold Market.payoff
  rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff, m.star_cost]
  set J := ∫⁻ ω, (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω))) ∂P with hJ
  by_cases hJt : J = ∞
  · rw [hJt]; exact le_top
  have hfin : ∫⁻ ω, m.Y c 0 ω ∂P ≠ ∞ := by
    have h1 : Measurable fun z : Ω × ℝ => c z.2 z.1 := hp.c_meas.comp measurable_swap
    have h2 : ∀ ω, m.Y c 0 ω = (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * (s - 0)))))
        + ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-(m.ρ * s) - m.A * c s ω)) := by
      intro ω
      rw [← lintegral_add_left (by fun_prop)]
      refine lintegral_congr fun s => ?_
      rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, mul_add, ← Real.exp_add,
        mul_one, sub_zero, sub_eq_add_neg]
    simp_rw [h2]
    rw [lintegral_add_left measurable_const, lintegral_exp_tail m.ρ_pos, lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hJt⟩
  obtain ⟨K2, hK⟩ := m.finite_date hp hfin
  have l1 : Tendsto (fun n : ℕ => ENNReal.ofReal (∫ s in (0:ℝ)..n, Real.exp (-(m.r * s)))) atTop
      (𝓝 (ENNReal.ofReal (1 / m.r))) := by
    have hi : IntegrableOn (fun s => Real.exp (-(m.r * s))) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (by linarith : -m.r < 0) 0
    have h := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_natCast_atTop_atTop (ι := ℕ)
    have e : ∫ s in Ioi (0:ℝ), Real.exp (-(m.r * s)) = 1 / m.r := by
      have := integral_exp_mul_Ioi (by linarith : -m.r < 0) 0
      simp only [neg_mul] at this
      rw [this]; simp
    rw [e] at h
    exact ENNReal.tendsto_ofReal h
  have l0 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(m.r * n)))) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => Real.exp (-(m.r * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr)
    simpa using ENNReal.tendsto_ofReal h
  have l2 := m.growth.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have l3 := m.Y_tendsto hp.c_meas hfin
  have l4 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / m.ζ0) * J
      + ENNReal.ofReal K2 * (ENNReal.ofReal (Real.exp (-(m.r * n))) * (1 +
              ∫⁻ ω, ENNReal.ofReal (m.Z n ω * (m.Ss n ω ^ 2 + m.h1 n ω ^ 2 + m.h2 n ω ^ 2
                + m.h3 n ω ^ 2)) ∂P))
          + ∫⁻ ω, m.Y c n ω ∂P) atTop (𝓝 (ENNReal.ofReal (1 / m.ζ0) * J)) := by
    have h := ((tendsto_const_nhds (x := ENNReal.ofReal (1 / m.ζ0) * J)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K2) (l0.add l2)
        (Or.inr ENNReal.ofReal_ne_top))).add l3
    simp only [add_zero, mul_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp]
    ring
  have l5 := le_of_tendsto_of_tendsto' l1 l4 hK
  calc ENNReal.ofReal (m.ζ0 * (1 / m.r)) = ENNReal.ofReal m.ζ0 * ENNReal.ofReal (1 / m.r) :=
        ENNReal.ofReal_mul hζ.le
    _ ≤ ENNReal.ofReal m.ζ0 * (ENNReal.ofReal (1 / m.ζ0) * J) := mul_le_mul_right l5 _
    _ = J := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hζ.le, mul_one_div_cancel hζ.ne', ENNReal.ofReal_one,
          one_mul]

/-- The assumptions do not contradict each other: the market in which nothing happens has them. -/
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration ℝ mΩ) : Nonempty (Market P 𝓕) := by
  have hnoise : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℝ),
      DiscountedNoise μ 𝓕 1 0 T fun _ _ => 0 := by
    intro μ _ T s t _ _ _
    refine ⟨?_, ?_⟩
    · have : MeasurableSpace.comap (fun _ : Ω => (0:ℝ) - 0) inferInstance = ⊥ := by
        simp [MeasurableSpace.comap_const]
      rw [this]
      exact indep_bot_right _
    · simp [Measure.map_const]
  exact ⟨{
    r := 1, ρ := 1, A := 1, lam := 1, kap := 1
    r_pos := one_pos, ρ_pos := one_pos, A_pos := one_pos, lam_pos := one_pos, kap_pos := one_pos
    S0 := 0, M0 := 0
    D := fun _ _ => 0, h1 := fun _ _ => 0, h2 := fun _ _ => 0, h3 := fun _ _ => 0
    D_adapted := fun _ => measurable_const, h1_adapted := fun _ => measurable_const
    h2_adapted := fun _ => measurable_const, h3_adapted := fun _ => measurable_const
    D_cont := fun _ => continuous_const, h1_cont := fun _ => continuous_const
    h2_cont := fun _ => continuous_const, h3_cont := fun _ => continuous_const
    kD := 0, p1 := 0, p2 := 0, p3 := 0, f1 := 0, f2 := 0, f3 := 0
    cs := fun _ _ => 0, xs := fun _ _ => 0, Ss := fun _ _ => 0, Ms := fun _ _ => 0
    Ss_adapted := fun _ => measurable_const, Ms_adapted := fun _ => measurable_const
    Ss_cont := fun _ => continuous_const, Ms_cont := fun _ => continuous_const
    star_accounts := fun _ => ⟨by simp, by simp, by simp, continuousOn_const, by simp⟩
    x0 := 0, x1 := 0, x2 := 0, x3 := 0, xs_eq := by simp
    b0 := 0, b11 := 0, b12 := 0, b13 := 0, b14 := 0, b22 := 0, b23 := 0, b24 := 0, b33 := 0
    b34 := 0, b44 := 0, cs_eq := by simp
    Z := fun _ _ => 1, ζ0 := 1, Z_mart := martingale_const 𝓕 P 1
    Z_pos := fun _ _ => one_pos, Z_zero := fun _ => rfl, Z_cont := fun _ => continuous_const
    ζ0_pos := one_pos, Z_eq := by simp
    σF := 0, F_noise := fun T => by simpa using hnoise P T
    ν := 0, q_noise := fun T _ => by simpa using hnoise P T
    Kh := 0, h_stable := fun t s _ _ => by
      have h := condLExp_const (𝓕.le t) P 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        ENNReal.ofReal_zero, zero_mul]
      rw [h]
    growth := by simp }⟩

end KOWV

#print axioms KOWV.plan_of_paper_is_best
