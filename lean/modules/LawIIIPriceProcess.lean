/-
LawIIIPriceProcess.lean

Law III (one lot, `n` symmetric insiders, discrete auctions): the root equation
`(n+1) r - 1 = q r^{3/2} (1 + (n-1) r)` derived from a price process.

Nothing downstream of equilibrium is assumed:
* the price rule is the conditional expectation of the gap given order flow
  (the competitive market maker's zero-profit condition), and the projection
  coefficient is derived from it (§1);
* the continuation value is the discounted series of expected profits of the
  price process, and its quadratic form is derived (§2);
* a stationary equilibrium is: zero-profit price rule at every date, plus no
  profitable one-shot deviation against that series (§3);
* the root equation is necessary and sufficient (§3), and at a root the
  profile is optimal against all adapted deviations over every horizon (§4).

Restrictions that are part of the definition: symmetric linear profile and a
constant variance ratio `r` (stationarity is not derived here).
-/
import Mathlib

noncomputable section

namespace LawIIIPriceProcess

open MeasureTheory ProbabilityTheory Real Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-! ## §1  Zero-profit price rule at one auction -/

/-- Aggregate order flow when `n` insiders use intensity `β`. -/
def flow (n β : ℝ) (w u : Ω → ℝ) : Ω → ℝ := fun ω => n * β * w ω + u ω

/-- Competitive market maker: the price revision `lam * y` is the conditional
expectation of the gap `w = v - p` given the order flow `y`. -/
def ZeroProfit (P : Measure Ω) (lam : ℝ) (w y : Ω → ℝ) : Prop :=
  (fun ω => lam * y ω) =ᵐ[P] P[w | MeasurableSpace.comap y inferInstance]

omit [IsProbabilityMeasure P] in
/-- Second moment of `a X + b Z` for orthogonal `X`, `Z`. -/
lemma integral_lin_mul {X Z : Ω → ℝ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (hXZ : ∫ ω, X ω * Z ω ∂P = 0) (a b c d : ℝ) :
    ∫ ω, (a * X ω + b * Z ω) * (c * X ω + d * Z ω) ∂P
      = a * c * ∫ ω, X ω ^ 2 ∂P + b * d * ∫ ω, Z ω ^ 2 ∂P := by
  have h1 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have h2 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  have h3 : Integrable (fun ω => X ω * Z ω) P := hX.integrable_mul hZ
  have e : (fun ω => (a * X ω + b * Z ω) * (c * X ω + d * Z ω))
      = fun ω => a * c * X ω ^ 2 + b * d * Z ω ^ 2 + (a * d + b * c) * (X ω * Z ω) := by
    funext ω; ring
  rw [e, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, hXZ]
  · ring
  · exact h1.const_mul _
  · exact h2.const_mul _
  · exact (h1.const_mul _).add (h2.const_mul _)
  · exact h3.const_mul _

/-- The zero-profit condition forces the projection coefficient. -/
theorem lambda_of_zeroProfit {n β lam Sig s : ℝ} {w u : Ω → ℝ}
    (hwm : Measurable w) (hum : Measurable u)
    (hw : MemLp w 2 P) (hu : MemLp u 2 P)
    (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hSig : ∫ ω, w ω ^ 2 ∂P = Sig) (hs : ∫ ω, u ω ^ 2 ∂P = s ^ 2)
    (hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0)
    (h : ZeroProfit P lam w (flow n β w u)) :
    lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2) := by
  set y := flow n β w u with hy
  have hym : Measurable y := (hwm.const_mul _).add hum
  have hyL : MemLp y 2 P := (hw.const_mul _).add hu
  have hle : MeasurableSpace.comap y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hym.comap_le
  have hwi : Integrable w P := hw.integrable one_le_two
  have hyw : Integrable (y * w) P := hyL.integrable_mul hw
  have hysm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] y :=
    (comap_measurable y).stronglyMeasurable
  have pull := condExp_mul_of_stronglyMeasurable_left hysm hyw hwi
  have key : ∫ ω, y ω * w ω ∂P = ∫ ω, y ω * (lam * y ω) ∂P := by
    calc ∫ ω, y ω * w ω ∂P
        = ∫ ω, (P[y * w | MeasurableSpace.comap y inferInstance]) ω ∂P :=
          (integral_condExp hle).symm
      _ = ∫ ω, y ω * (lam * y ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [pull, h] with ω h1 h2
          rw [h1, Pi.mul_apply, ← h2]
  have l : ∫ ω, y ω * w ω ∂P = n * β * Sig := by
    have := integral_lin_mul hw hu hwu (n * β) 1 1 0
    rw [hSig, hs] at this
    have e : (fun ω => y ω * w ω)
        = fun ω => (n * β * w ω + 1 * u ω) * (1 * w ω + 0 * u ω) := by
      funext ω; show (n * β * w ω + u ω) * w ω = _; ring
    rw [e, this]; ring
  have r : ∫ ω, y ω * (lam * y ω) ∂P = lam * (n ^ 2 * β ^ 2 * Sig + s ^ 2) := by
    have := integral_lin_mul hw hu hwu (n * β) 1 (lam * (n * β)) lam
    rw [hSig, hs] at this
    have e : (fun ω => y ω * (lam * y ω))
        = fun ω => (n * β * w ω + 1 * u ω) * (lam * (n * β) * w ω + lam * u ω) := by
      funext ω; show (n * β * w ω + u ω) * (lam * (n * β * w ω + u ω)) = _; ring
    rw [e, this]; ring
  rw [eq_div_iff hD, ← r, ← key, l]

/-- Converse, so the definition is not vacuous: for independent centred Gaussian
gap and noise, the projection coefficient does satisfy zero profit. -/
theorem zeroProfit_of_gaussian {n β lam Sig s : ℝ} {w u : Ω → ℝ}
    (hwm : Measurable w) (hum : Measurable u)
    (hwg : HasGaussianLaw w P) (hug : HasGaussianLaw u P) (hind : IndepFun w u P)
    (hw0 : ∫ ω, w ω ∂P = 0) (hu0 : ∫ ω, u ω ∂P = 0)
    (hSig : ∫ ω, w ω ^ 2 ∂P = Sig) (hs : ∫ ω, u ω ^ 2 ∂P = s ^ 2)
    (hD : n ^ 2 * β ^ 2 * Sig + s ^ 2 ≠ 0)
    (hlam : lam = n * β * Sig / (n ^ 2 * β ^ 2 * Sig + s ^ 2)) :
    ZeroProfit P lam w (flow n β w u) := by
  set y := flow n β w u with hy
  set e : Ω → ℝ := fun ω => w ω - lam * y ω with he
  have hw : MemLp w 2 P := hwg.memLp_two
  have hu : MemLp u 2 P := hug.memLp_two
  have hwi : Integrable w P := hw.integrable one_le_two
  have hui : Integrable u P := hu.integrable one_le_two
  have hym : Measurable y := (hwm.const_mul _).add hum
  have hem : Measurable e := hwm.sub (hym.const_mul _)
  have hyL : MemLp y 2 P := (hw.const_mul _).add hu
  have heL : MemLp e 2 P := hw.sub (hyL.const_mul _)
  have hwu : ∫ ω, w ω * u ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hw.aestronglyMeasurable hu.aestronglyMeasurable, hw0, zero_mul]
  have hjoint : HasGaussianLaw (fun ω => (w ω, u ω)) P := hind.hasGaussianLaw hwg hug
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (((1 - lam * (n * β)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        - lam • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (((n * β) • ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hey : HasGaussianLaw (fun ω => (e ω, y ω)) P := by
    have h := hjoint.map_fun L
    have eq : (fun ω => L (w ω, u ω)) = fun ω => (e ω, y ω) := by
      funext ω
      refine Prod.ext ?_ ?_
      · simp [L, he, hy, flow]; ring
      · simp [L, hy, flow]
    rwa [eq] at h
  have hEy : ∫ ω, y ω ∂P = 0 := by
    have : y = fun ω => n * β * w ω + u ω := rfl
    rw [this, integral_add (hwi.const_mul _) hui, integral_const_mul, hw0, hu0]; ring
  have hEe : ∫ ω, e ω ∂P = 0 := by
    rw [he, integral_sub hwi ((hyL.integrable one_le_two).const_mul _),
      integral_const_mul, hw0, hEy]; ring
  have horth : ∫ ω, e ω * y ω ∂P = 0 := by
    have := integral_lin_mul hw hu hwu (1 - lam * (n * β)) (-lam) (n * β) 1
    rw [hSig, hs] at this
    have eq : (fun ω => e ω * y ω)
        = fun ω => ((1 - lam * (n * β)) * w ω + -lam * u ω) * (n * β * w ω + 1 * u ω) := by
      funext ω
      show (w ω - lam * (n * β * w ω + u ω)) * (n * β * w ω + u ω) = _; ring
    rw [eq, this]
    have : lam * (n ^ 2 * β ^ 2 * Sig + s ^ 2) = n * β * Sig := by
      rw [hlam]; field_simp
    linear_combination -this
  have hcov : cov[e, y; P] = 0 := by
    rw [covariance_eq_sub heL hyL, hEe, hEy]
    simpa using horth
  have hindep : IndepFun e y P := hey.indepFun_of_covariance_eq_zero hcov
  have hce : P[e | MeasurableSpace.comap y inferInstance] =ᵐ[P] fun _ => ∫ ω, e ω ∂P :=
    condExp_indep_eq hem.comap_le hym.comap_le
      (comap_measurable e).stronglyMeasurable hindep
  have hysm : StronglyMeasurable[MeasurableSpace.comap y inferInstance] (fun ω => lam * y ω) :=
    ((comap_measurable y).const_mul lam).stronglyMeasurable
  have hlyi : Integrable (fun ω => lam * y ω) P := (hyL.integrable one_le_two).const_mul _
  have hself : P[(fun ω => lam * y ω) | MeasurableSpace.comap y inferInstance]
      = fun ω => lam * y ω := condExp_of_stronglyMeasurable hym.comap_le hysm hlyi
  have hsplit : w = e + fun ω => lam * y ω := by
    funext ω; simp [he]
  have hadd := condExp_add (heL.integrable one_le_two) hlyi
    (MeasurableSpace.comap y inferInstance)
  rw [← hsplit, hself] at hadd
  unfold ZeroProfit
  filter_upwards [hadd, hce] with ω h1 h2
  rw [h1, Pi.add_apply, h2, hEe]; ring

/-! ## §2  Continuation value from the price process

Stationary profile: variance ratio `r`, `b = lam_t β_t = (1-r)/n`,
`lam_t = lam0 (√r)^t`, `β_t = b / lam_t`, noise s.d. `s` per auction. -/

structure Econ where
  n : ℝ
  q : ℝ
  s : ℝ
  r : ℝ
  lam0 : ℝ
  hn : 0 < n
  hq0 : 0 < q
  hq1 : q < 1
  hs : 0 < s
  hr0 : 0 < r
  hr1 : r < 1
  hlam0 : 0 < lam0

variable (E : Econ)

namespace Econ

def b : ℝ := (1 - E.r) / E.n
def lam (t : ℕ) : ℝ := E.lam0 * √E.r ^ t
def β (t : ℕ) : ℝ := E.b / E.lam t
/-- Gap multiplier left after the rivals' orders. -/
def d : ℝ := E.r + E.b

lemma sq_pos' : 0 < √E.r := Real.sqrt_pos.mpr E.hr0
lemma sq_sq : √E.r ^ 2 = E.r := Real.sq_sqrt E.hr0.le
lemma sq_lt_one : √E.r < 1 := by
  rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt E.hr0.le E.hr1
lemma b_pos : 0 < E.b := div_pos (by linarith [E.hr1]) E.hn
lemma lam_pos (t : ℕ) : 0 < E.lam t := mul_pos E.hlam0 (pow_pos E.sq_pos' t)
lemma β_pos (t : ℕ) : 0 < E.β t := div_pos E.b_pos (E.lam_pos t)
lemma lam_mul_β (t : ℕ) : E.lam t * E.β t = E.b := by
  unfold β; have := (E.lam_pos t).ne'; field_simp

/-- Second moment of the gap `j` auctions after date `t`, starting at gap `w`,
when every insider follows the profile. -/
def m (E : Econ) (t : ℕ) (w : ℝ) : ℕ → ℝ
  | 0 => w ^ 2
  | j + 1 => E.r ^ 2 * m E t w j + E.lam (t + j) ^ 2 * E.s ^ 2

lemma lam_add_sq (t j : ℕ) : E.lam (t + j) ^ 2 = E.lam t ^ 2 * E.r ^ j := by
  unfold lam
  rw [pow_add]
  have h : (√E.r ^ j) ^ 2 = E.r ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, E.sq_sq]
  linear_combination E.lam0 ^ 2 * (√E.r ^ t) ^ 2 * h

lemma m_closed (t : ℕ) (w : ℝ) (j : ℕ) :
    E.m t w j = (E.r ^ 2) ^ j * w ^ 2
      + E.lam t ^ 2 * E.s ^ 2 / (E.r * (1 - E.r)) * (E.r ^ j - (E.r ^ 2) ^ j) := by
  have h1 : E.r ≠ 0 := E.hr0.ne'
  have h2 : 1 - E.r ≠ 0 := by have := E.hr1; linarith
  induction j with
  | zero => simp [m]
  | succ j ih =>
    simp only [m]
    rw [ih, E.lam_add_sq]
    field_simp
    ring

/-- Discounted expected profit of one insider at the `j`-th auction after `t`:
order `β_{t+j} w_j` times the post-trade gap, whose conditional mean is `r w_j`. -/
def term (t : ℕ) (w : ℝ) (j : ℕ) : ℝ := E.q ^ j * (E.β (t + j) * E.r * E.m t w j)

/-- Continuation value: the series of those profits. -/
def V (t : ℕ) (w : ℝ) : ℝ := ∑' j, E.term t w j

def H (t : ℕ) : ℝ := E.β t * E.r / (1 - E.q * √E.r ^ 3)

def C (t : ℕ) : ℝ :=
  E.β t * E.r * (E.lam t ^ 2 * E.s ^ 2 / (E.r * (1 - E.r)))
    * ((1 - E.q * √E.r)⁻¹ - (1 - E.q * √E.r ^ 3)⁻¹)

lemma qx_lt : E.q * √E.r < 1 := by
  nlinarith [E.hq1, E.hq0, E.sq_lt_one, E.sq_pos']
lemma qx3_lt : E.q * √E.r ^ 3 < 1 := by
  have h3 : √E.r ^ 3 ≤ 1 := pow_le_one₀ E.sq_pos'.le E.sq_lt_one.le
  nlinarith [E.hq1, E.hq0, pow_pos E.sq_pos' 3]

lemma term_eq (t : ℕ) (w : ℝ) (j : ℕ) :
    E.term t w j
      = E.β t * E.r * w ^ 2 * (E.q * √E.r ^ 3) ^ j
        + E.β t * E.r * (E.lam t ^ 2 * E.s ^ 2 / (E.r * (1 - E.r)))
          * ((E.q * √E.r) ^ j - (E.q * √E.r ^ 3) ^ j) := by
  have hx : √E.r ≠ 0 := E.sq_pos'.ne'
  have hl : E.lam t ≠ 0 := (E.lam_pos t).ne'
  have hβ : E.β (t + j) = E.β t / √E.r ^ j := by
    unfold β lam
    rw [pow_add]; field_simp
  have h2 : E.r ^ j = √E.r ^ j * √E.r ^ j := by
    rw [← mul_pow, ← sq, E.sq_sq]
  have h4 : (E.r ^ 2) ^ j = √E.r ^ j * (√E.r ^ 3) ^ j := by
    rw [← mul_pow]; congr 1
    rw [show √E.r * √E.r ^ 3 = (√E.r ^ 2) ^ 2 by ring, E.sq_sq]
  have hxj : √E.r ^ j ≠ 0 := pow_ne_zero _ hx
  unfold term
  have h5 : E.r ≠ 0 := E.hr0.ne'
  have h6 : 1 - E.r ≠ 0 := by have := E.hr1; linarith
  rw [E.m_closed, hβ, h4, h2, mul_pow, mul_pow]
  field_simp

/-- The series converges and is the quadratic `H_t w² + C_t`. -/
theorem V_hasSum (t : ℕ) (w : ℝ) : HasSum (E.term t w) (E.H t * w ^ 2 + E.C t) := by
  have h1 := hasSum_geometric_of_lt_one
    (mul_nonneg E.hq0.le E.sq_pos'.le) E.qx_lt
  have h3 := hasSum_geometric_of_lt_one
    (mul_nonneg E.hq0.le (pow_nonneg E.sq_pos'.le 3)) E.qx3_lt
  have h := (h3.mul_left (E.β t * E.r * w ^ 2)).add
    ((h1.sub h3).mul_left
      (E.β t * E.r * (E.lam t ^ 2 * E.s ^ 2 / (E.r * (1 - E.r)))))
  have e : E.term t w = fun j => E.β t * E.r * w ^ 2 * (E.q * √E.r ^ 3) ^ j
      + E.β t * E.r * (E.lam t ^ 2 * E.s ^ 2 / (E.r * (1 - E.r)))
        * ((E.q * √E.r) ^ j - (E.q * √E.r ^ 3) ^ j) := funext (E.term_eq t w)
  rw [e]
  convert h using 1
  unfold H C; ring

theorem V_eq (t : ℕ) (w : ℝ) : E.V t w = E.H t * w ^ 2 + E.C t := (E.V_hasSum t w).tsum_eq

lemma m_nonneg (t : ℕ) (w : ℝ) (j : ℕ) : 0 ≤ E.m t w j := by
  induction j with
  | zero => exact sq_nonneg w
  | succ j ih => simp only [m]; positivity

theorem V_nonneg (t : ℕ) (w : ℝ) : 0 ≤ E.V t w :=
  tsum_nonneg fun j => by
    have := (E.β_pos (t + j)).le
    have := E.m_nonneg t w j
    have := E.hr0.le
    have := E.hq0.le
    unfold term; positivity

/-! ## §3  One-shot deviations and the root equation -/

/-- Value of ordering `y` at date `t` and gap `w` and then following the profile,
as an expectation over the current noise `u`. -/
def Q (P : Measure Ω) (u : Ω → ℝ) (t : ℕ) (w y : ℝ) : ℝ :=
  ∫ ω, (y * (E.d * w - E.lam t * y - E.lam t * u ω)
    + E.q * E.V (t + 1) (E.d * w - E.lam t * y - E.lam t * u ω)) ∂P

/-- Closed form of the deviation value. -/
def Jc (t : ℕ) (w y : ℝ) : ℝ :=
  y * (E.d * w - E.lam t * y)
    + E.q * (E.H (t + 1) * ((E.d * w - E.lam t * y) ^ 2 + E.lam t ^ 2 * E.s ^ 2)
      + E.C (t + 1))

structure Noise (P : Measure Ω) (u : Ω → ℝ) : Prop where
  memLp : MemLp u 2 P
  mean : ∫ ω, u ω ∂P = 0
  var : ∫ ω, u ω ^ 2 ∂P = E.s ^ 2

theorem Q_eq {u : Ω → ℝ} (hu : E.Noise P u) (t : ℕ) (w y : ℝ) :
    E.Q P u t w y = E.Jc t w y := by
  set g := E.d * w - E.lam t * y with hg
  have hui : Integrable u P := hu.memLp.integrable one_le_two
  have hu2 : Integrable (fun ω => u ω ^ 2) P := hu.memLp.integrable_sq
  have e : (fun ω => y * (g - E.lam t * u ω) + E.q * E.V (t + 1) (g - E.lam t * u ω))
      = fun ω => (y * g + E.q * (E.H (t + 1) * g ^ 2 + E.C (t + 1)))
        + (-(y * E.lam t) - 2 * E.q * E.H (t + 1) * g * E.lam t) * u ω
        + E.q * E.H (t + 1) * E.lam t ^ 2 * u ω ^ 2 := by
    funext ω; rw [E.V_eq]; ring
  unfold Q Jc
  rw [← hg, e, integral_add, integral_add, integral_const, integral_const_mul,
    integral_const_mul, hu.mean, hu.var]
  · simp; ring
  · exact integrable_const _
  · exact hui.const_mul _
  · exact (integrable_const _).add (hui.const_mul _)
  · exact hu2.const_mul _

/-- Bellman equation, derived from the series. -/
theorem bellman (t : ℕ) (w : ℝ) : E.Jc t w (E.β t * w) = E.V t w := by
  have hb := E.lam_mul_β t
  have hg : E.d * w - E.lam t * (E.β t * w) = E.r * w := by
    rw [← mul_assoc, hb]; unfold d; ring
  have hsum := (E.V_hasSum t w).summable.tsum_eq_zero_add
  have hrec : ∀ j, E.term t w (j + 1)
      = E.q * (E.term (t + 1) (E.r * w) j
          + E.q ^ j * (E.β (t + 1 + j) * E.r
              * ((E.r ^ 2) ^ j * (E.lam t ^ 2 * E.s ^ 2)))) := by
    intro j
    have hm : E.m t w (j + 1)
        = E.m (t + 1) (E.r * w) j + (E.r ^ 2) ^ j * (E.lam t ^ 2 * E.s ^ 2) := by
      induction j with
      | zero => simp [m]; ring
      | succ j ih =>
        change E.r ^ 2 * E.m t w (j + 1) + E.lam (t + (j + 1)) ^ 2 * E.s ^ 2
          = (E.r ^ 2 * E.m (t + 1) (E.r * w) j + E.lam (t + 1 + j) ^ 2 * E.s ^ 2) + _
        rw [ih, show t + (j + 1) = t + 1 + j by omega]; ring
    unfold term
    rw [hm, show t + (j + 1) = t + 1 + j by omega]; ring
  have hshift : E.term (t + 1) (E.r * w) = fun j => E.term (t + 1) (E.r * w) j := rfl
  have hadd : ∀ j, E.term (t + 1) (E.r * w) j
        + E.q ^ j * (E.β (t + 1 + j) * E.r * ((E.r ^ 2) ^ j * (E.lam t ^ 2 * E.s ^ 2)))
      = E.term (t + 1) (E.r * w) j
        + (E.term (t + 1) (E.lam t * E.s) j - E.term (t + 1) 0 j) := by
    intro j
    congr 1
    unfold term
    rw [E.m_closed, E.m_closed]; ring
  have htail : ∑' j, E.term t w (j + 1)
      = E.q * (E.H (t + 1) * ((E.r * w) ^ 2 + E.lam t ^ 2 * E.s ^ 2) + E.C (t + 1)) := by
    simp_rw [hrec, hadd]
    rw [tsum_mul_left]
    have h := ((E.V_hasSum (t + 1) (E.r * w)).add
      ((E.V_hasSum (t + 1) (E.lam t * E.s)).sub (E.V_hasSum (t + 1) 0))).tsum_eq
    rw [h]; ring
  have h0 : E.term t w 0 = E.β t * E.r * w ^ 2 := by simp [term, m]
  unfold Jc V
  rw [hg, hsum, h0, htail]; ring

/-- Curvature `A = lam_t q H_{t+1}`, the same at every date. -/
def Acurv : ℝ := E.q * E.b * √E.r / (1 - E.q * √E.r ^ 3)

lemma lam_qH (t : ℕ) : E.lam t * (E.q * E.H (t + 1)) = E.Acurv := by
  have hx := E.sq_pos'.ne'
  have hl : E.lam0 ≠ 0 := E.hlam0.ne'
  have hd : 1 - E.q * √E.r ^ 3 ≠ 0 := by have := E.qx3_lt; linarith
  have hr : E.r = √E.r ^ 2 := E.sq_sq.symm
  unfold H Acurv β lam
  generalize √E.r = x at *
  rw [hr, pow_succ]
  field_simp

/-- Exact expansion of the deviation value around the profile order. -/
lemma Jc_expand (t : ℕ) (w h : ℝ) :
    E.Jc t w (E.β t * w + h) - E.Jc t w (E.β t * w)
      = h * (w * (E.r - E.b - 2 * E.Acurv * E.r))
        - E.lam t * (1 - E.Acurv) * h ^ 2 := by
  have hb := E.lam_mul_β t
  have hA := E.lam_qH t
  have hg : E.d * w - E.lam t * (E.β t * w) = E.r * w := by
    rw [← mul_assoc, hb]; unfold d; ring
  have hg' : E.d * w - E.lam t * (E.β t * w + h) = E.r * w - E.lam t * h := by
    rw [mul_add, ← sub_sub, hg]
  unfold Jc
  rw [hg, hg']
  linear_combination
    (-(h * w)) * hb + (-2 * E.r * w * h + E.lam t * h ^ 2) * hA

/-- No profitable one-shot deviation at any date, gap or order. -/
def OneShotOptimal (P : Measure Ω) (u : ℕ → Ω → ℝ) : Prop :=
  ∀ (t : ℕ) (w y : ℝ), E.Q P (u t) t w y ≤ E.Q P (u t) t w (E.β t * w)

theorem oneShot_iff_foc {u : ℕ → Ω → ℝ} (hu : ∀ t, E.Noise P (u t)) :
    E.OneShotOptimal P u ↔ E.r - E.b = 2 * E.Acurv * E.r ∧ E.Acurv ≤ 1 := by
  constructor
  · intro h
    have key : ∀ y, E.Jc 0 1 (E.β 0 * 1 + y) - E.Jc 0 1 (E.β 0 * 1) ≤ 0 := by
      intro y
      have := h 0 1 (E.β 0 * 1 + y)
      rw [E.Q_eq (hu 0), E.Q_eq (hu 0)] at this
      linarith
    set k := E.r - E.b - 2 * E.Acurv * E.r with hk
    set c := E.lam 0 * (1 - E.Acurv) with hc
    have key' : ∀ y, y * k - c * y ^ 2 ≤ 0 := by
      intro y
      have := key y
      rwa [E.Jc_expand, one_mul] at this
    have hk0 : k = 0 := by
      by_contra hne
      have hpos : 0 < |c| + 1 := by positivity
      have h1 := key' (k / (|c| + 1))
      have e : k / (|c| + 1) * k - c * (k / (|c| + 1)) ^ 2
          = k ^ 2 * (|c| + 1 - c) / (|c| + 1) ^ 2 := by field_simp
      rw [e] at h1
      have : 0 < k ^ 2 * (|c| + 1 - c) / (|c| + 1) ^ 2 :=
        div_pos (mul_pos (by positivity) (by linarith [le_abs_self c])) (by positivity)
      linarith
    refine ⟨by linarith, ?_⟩
    have h1 := key' 1
    rw [hk0] at h1
    have : 0 ≤ E.lam 0 * (1 - E.Acurv) := by rw [← hc]; linarith
    have := nonneg_of_mul_nonneg_right this (E.lam_pos 0)
    linarith
  · rintro ⟨hfoc, hA⟩ t w y
    rw [E.Q_eq (hu t), E.Q_eq (hu t)]
    have h := E.Jc_expand t w (y - E.β t * w)
    rw [add_sub_cancel] at h
    have h0 : E.r - E.b - 2 * E.Acurv * E.r = 0 := by linarith
    rw [h0] at h
    have : 0 ≤ E.lam t * (1 - E.Acurv) * (y - E.β t * w) ^ 2 :=
      mul_nonneg (mul_nonneg (E.lam_pos t).le (by linarith)) (sq_nonneg _)
    linarith

/-- The first-order condition is the root equation. -/
lemma foc_iff_root :
    E.r - E.b = 2 * E.Acurv * E.r ↔
      (E.n + 1) * E.r - 1 = E.q * (E.r * √E.r) * (1 + (E.n - 1) * E.r) := by
  have hd : 1 - E.q * √E.r ^ 3 ≠ 0 := by have := E.qx3_lt; linarith
  have hn := E.hn.ne'
  have h3 : √E.r ^ 3 = E.r * √E.r := by rw [pow_succ, E.sq_sq]
  have key : (E.r - E.b - 2 * E.Acurv * E.r) * (E.n * (1 - E.q * √E.r ^ 3))
      = (E.n + 1) * E.r - 1 - E.q * (E.r * √E.r) * (1 + (E.n - 1) * E.r) := by
    have hA : E.Acurv * (1 - E.q * √E.r ^ 3) = E.q * E.b * √E.r := by
      unfold Acurv; field_simp
    have hbn : E.b * E.n = 1 - E.r := by unfold b; field_simp
    linear_combination (-2 * E.r * E.n) * hA
      + (-(1 - E.q * √E.r ^ 3) - 2 * E.r * E.q * √E.r) * hbn
      + (E.q * (1 - E.r - E.n * E.r)) * h3
  have hne : E.n * (1 - E.q * √E.r ^ 3) ≠ 0 := mul_ne_zero hn hd
  constructor
  · intro h
    have : E.r - E.b - 2 * E.Acurv * E.r = 0 := by linarith
    rw [this, zero_mul] at key; linarith
  · intro h
    have : (E.r - E.b - 2 * E.Acurv * E.r) * (E.n * (1 - E.q * √E.r ^ 3)) = 0 := by
      rw [key]; linarith
    have := (mul_eq_zero.mp this).resolve_right hne
    linarith

lemma Acurv_le_one_of_foc (h : E.r - E.b = 2 * E.Acurv * E.r) : E.Acurv ≤ 1 := by
  have := E.b_pos
  have := E.hr0
  nlinarith

/-- **Law III from one-shot optimality against the derived continuation value.** -/
theorem oneShot_iff_root {u : ℕ → Ω → ℝ} (hu : ∀ t, E.Noise P (u t)) :
    E.OneShotOptimal P u ↔
      (E.n + 1) * E.r - 1 = E.q * E.r ^ ((3 : ℝ) / 2) * (1 + (E.n - 1) * E.r) := by
  have h32 : E.r ^ ((3 : ℝ) / 2) = E.r * √E.r := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add E.hr0, Real.rpow_one]
  rw [h32, E.oneShot_iff_foc hu, ← E.foc_iff_root]
  exact ⟨And.left, fun h => ⟨h, E.Acurv_le_one_of_foc h⟩⟩

/-! ## §4  All adapted deviations, every horizon -/

/-- A deviation: the insider's gap process `w` and orders `y`. The current noise
is independent of the current gap and order (orders precede the draw). -/
structure Deviation (P : Measure Ω) (u : ℕ → Ω → ℝ) (w0 : ℝ) where
  w : ℕ → Ω → ℝ
  y : ℕ → Ω → ℝ
  init : ∀ ω, w 0 ω = w0
  step : ∀ t ω, w (t + 1) ω = E.d * w t ω - E.lam t * y t ω - E.lam t * u t ω
  wLp : ∀ t, MemLp (w t) 2 P
  yLp : ∀ t, MemLp (y t) 2 P
  indep : ∀ t, IndepFun (fun ω => (w t ω, y t ω)) (u t) P

lemma step_ineq {u : ℕ → Ω → ℝ} (hu : ∀ t, E.Noise P (u t)) {w0 : ℝ}
    (D : E.Deviation P u w0)
    (hfoc : E.r - E.b = 2 * E.Acurv * E.r) (t : ℕ) :
    ∫ ω, D.y t ω * D.w (t + 1) ω ∂P + E.q * ∫ ω, E.V (t + 1) (D.w (t + 1) ω) ∂P
      ≤ ∫ ω, E.V t (D.w t ω) ∂P := by
  set X : Ω → ℝ := fun ω => E.d * D.w t ω - E.lam t * D.y t ω with hX
  have hXL : MemLp X 2 P := ((D.wLp t).const_mul _).sub ((D.yLp t).const_mul _)
  have hyL := D.yLp t
  have huL := (hu t).memLp
  have hXu : IndepFun X (u t) P :=
    (D.indep t).comp (φ := fun p : ℝ × ℝ => E.d * p.1 - E.lam t * p.2) (ψ := id)
      (by fun_prop) measurable_id
  have hyu : IndepFun (D.y t) (u t) P :=
    (D.indep t).comp (φ := fun p : ℝ × ℝ => p.2) (ψ := id) measurable_snd measurable_id
  have iXu : ∫ ω, X ω * u t ω ∂P = 0 := by
    rw [hXu.integral_fun_mul_eq_mul_integral hXL.aestronglyMeasurable huL.aestronglyMeasurable, (hu t).mean, mul_zero]
  have iyu : ∫ ω, D.y t ω * u t ω ∂P = 0 := by
    rw [hyu.integral_fun_mul_eq_mul_integral hyL.aestronglyMeasurable huL.aestronglyMeasurable, (hu t).mean, mul_zero]
  have hw1 : ∀ ω, D.w (t + 1) ω = X ω - E.lam t * u t ω := fun ω => D.step t ω
  have iyX : Integrable (fun ω => D.y t ω * X ω) P := hyL.integrable_mul hXL
  have iyu' : Integrable (fun ω => D.y t ω * u t ω) P := hyL.integrable_mul huL
  have iXu' : Integrable (fun ω => X ω * u t ω) P := hXL.integrable_mul huL
  have iX2 : Integrable (fun ω => X ω ^ 2) P := hXL.integrable_sq
  have iu2 : Integrable (fun ω => u t ω ^ 2) P := huL.integrable_sq
  have g : ∫ ω, D.y t ω * D.w (t + 1) ω ∂P = ∫ ω, D.y t ω * X ω ∂P := by
    have e : (fun ω => D.y t ω * D.w (t + 1) ω)
        = fun ω => D.y t ω * X ω - E.lam t * (D.y t ω * u t ω) := by
      funext ω; rw [hw1]; ring
    rw [e, integral_sub iyX (iyu'.const_mul _), integral_const_mul, iyu]; ring
  have v1 : ∫ ω, E.V (t + 1) (D.w (t + 1) ω) ∂P
      = E.H (t + 1) * (∫ ω, X ω ^ 2 ∂P + E.lam t ^ 2 * E.s ^ 2) + E.C (t + 1) := by
    have e : (fun ω => E.V (t + 1) (D.w (t + 1) ω))
        = fun ω => E.H (t + 1) * X ω ^ 2 + E.H (t + 1) * E.lam t ^ 2 * u t ω ^ 2
          - 2 * E.H (t + 1) * E.lam t * (X ω * u t ω) + E.C (t + 1) := by
      funext ω; rw [E.V_eq, hw1]; ring
    have j1 : Integrable (fun ω => E.H (t + 1) * X ω ^ 2) P := iX2.const_mul _
    have j2 : Integrable (fun ω => E.H (t + 1) * E.lam t ^ 2 * u t ω ^ 2) P :=
      iu2.const_mul _
    have j3 : Integrable (fun ω => 2 * E.H (t + 1) * E.lam t * (X ω * u t ω)) P :=
      iXu'.const_mul _
    have j12 := j1.add j2
    have j123 := j12.sub j3
    rw [e]
    rw [integral_add (by exact j123) (integrable_const _), integral_sub (by exact j12) j3,
      integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
      iXu, (hu t).var]
    simp; ring
  have v0 : ∫ ω, E.V t (D.w t ω) ∂P = E.H t * ∫ ω, D.w t ω ^ 2 ∂P + E.C t := by
    simp_rw [E.V_eq]
    rw [integral_add ((D.wLp t).integrable_sq.const_mul _) (integrable_const _),
      integral_const_mul]
    simp
  have iV : Integrable (fun ω => E.V t (D.w t ω)) P := by
    simp_rw [E.V_eq]
    exact ((D.wLp t).integrable_sq.const_mul _).add (integrable_const _)
  have lhs : ∫ ω, D.y t ω * D.w (t + 1) ω ∂P + E.q * ∫ ω, E.V (t + 1) (D.w (t + 1) ω) ∂P
      = ∫ ω, E.Jc t (D.w t ω) (D.y t ω) ∂P := by
    rw [g, v1]
    have e : (fun ω => E.Jc t (D.w t ω) (D.y t ω))
        = fun ω => D.y t ω * X ω + (E.q * E.H (t + 1) * X ω ^ 2
          + E.q * (E.H (t + 1) * (E.lam t ^ 2 * E.s ^ 2) + E.C (t + 1))) := by
      funext ω; simp only [Jc, hX]; ring
    have k1 : Integrable (fun ω => E.q * E.H (t + 1) * X ω ^ 2) P := iX2.const_mul _
    have k2 := k1.add (integrable_const (μ := P)
      (E.q * (E.H (t + 1) * (E.lam t ^ 2 * E.s ^ 2) + E.C (t + 1))))
    rw [e, integral_add iyX (by exact k2), integral_add k1 (integrable_const _),
      integral_const_mul]
    simp; ring
  rw [lhs]
  have hle : ∀ ω, E.Jc t (D.w t ω) (D.y t ω) ≤ E.V t (D.w t ω) := by
    intro ω
    rw [← E.bellman]
    have h := E.Jc_expand t (D.w t ω) (D.y t ω - E.β t * D.w t ω)
    rw [add_sub_cancel] at h
    have h0 : E.r - E.b - 2 * E.Acurv * E.r = 0 := by linarith
    rw [h0] at h
    have : 0 ≤ E.lam t * (1 - E.Acurv) * (D.y t ω - E.β t * D.w t ω) ^ 2 :=
      mul_nonneg (mul_nonneg (E.lam_pos t).le
        (by linarith [E.Acurv_le_one_of_foc hfoc])) (sq_nonneg _)
    linarith
  refine integral_mono ?_ iV hle
  have e : (fun ω => E.Jc t (D.w t ω) (D.y t ω))
      = fun ω => D.y t ω * X ω + (E.q * E.H (t + 1) * X ω ^ 2
        + E.q * (E.H (t + 1) * (E.lam t ^ 2 * E.s ^ 2) + E.C (t + 1))) := by
    funext ω; simp only [Jc, hX]; ring
  rw [e]
  exact iyX.add ((iX2.const_mul _).add (integrable_const _))

/-- The second-moment recursion used in `m` is that of the price process: when the
insider follows the profile, `E w_{t+1}² = r² E w_t² + lam_t² s²`. -/
theorem onPath_moment {u : ℕ → Ω → ℝ} (hu : ∀ t, E.Noise P (u t)) {w0 : ℝ}
    (D : E.Deviation P u w0) (hy : ∀ t ω, D.y t ω = E.β t * D.w t ω) (t : ℕ) :
    ∫ ω, D.w (t + 1) ω ^ 2 ∂P
      = E.r ^ 2 * ∫ ω, D.w t ω ^ 2 ∂P + E.lam t ^ 2 * E.s ^ 2 := by
  have hstep : ∀ ω, D.w (t + 1) ω = E.r * D.w t ω - E.lam t * u t ω := by
    intro ω
    rw [D.step, hy, ← mul_assoc (E.lam t), E.lam_mul_β]; unfold d; ring
  have hwu : IndepFun (D.w t) (u t) P :=
    (D.indep t).comp (φ := fun p : ℝ × ℝ => p.1) (ψ := id) measurable_fst measurable_id
  have hw := D.wLp t
  have huL := (hu t).memLp
  have i0 : ∫ ω, D.w t ω * u t ω ∂P = 0 := by
    rw [hwu.integral_fun_mul_eq_mul_integral hw.aestronglyMeasurable
      huL.aestronglyMeasurable, (hu t).mean, mul_zero]
  have j1 : Integrable (fun ω => E.r ^ 2 * D.w t ω ^ 2) P := hw.integrable_sq.const_mul _
  have j2 : Integrable (fun ω => E.lam t ^ 2 * u t ω ^ 2) P := huL.integrable_sq.const_mul _
  have j3 : Integrable (fun ω => 2 * E.r * E.lam t * (D.w t ω * u t ω)) P :=
    (show Integrable (fun ω => D.w t ω * u t ω) P from hw.integrable_mul huL).const_mul _
  have j12 := j1.add j2
  have e : (fun ω => D.w (t + 1) ω ^ 2) = fun ω => E.r ^ 2 * D.w t ω ^ 2
      + E.lam t ^ 2 * u t ω ^ 2 - 2 * E.r * E.lam t * (D.w t ω * u t ω) := by
    funext ω; rw [hstep]; ring
  rw [e, integral_sub (by exact j12) j3, integral_add j1 j2, integral_const_mul,
    integral_const_mul, integral_const_mul, i0, (hu t).var]
  ring

/-- At a root, every adapted square-integrable deviation earns, over every finite
horizon, at most the value of the profile. -/
theorem all_deviations_le {u : ℕ → Ω → ℝ} (hu : ∀ t, E.Noise P (u t)) {w0 : ℝ}
    (D : E.Deviation P u w0)
    (hroot : (E.n + 1) * E.r - 1 = E.q * (E.r * √E.r) * (1 + (E.n - 1) * E.r)) (T : ℕ) :
    ∑ t ∈ Finset.range T, E.q ^ t * ∫ ω, D.y t ω * D.w (t + 1) ω ∂P ≤ E.V 0 w0 := by
  have hfoc := E.foc_iff_root.mpr hroot
  have key : ∀ T, ∑ t ∈ Finset.range T, E.q ^ t * ∫ ω, D.y t ω * D.w (t + 1) ω ∂P
      + E.q ^ T * ∫ ω, E.V T (D.w T ω) ∂P ≤ E.V 0 w0 := by
    intro T
    induction T with
    | zero => simp [D.init]
    | succ T ih =>
      have h := mul_le_mul_of_nonneg_left (E.step_ineq hu D hfoc T)
        (pow_nonneg E.hq0.le T)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith
  have h0 : 0 ≤ E.q ^ T * ∫ ω, E.V T (D.w T ω) ∂P :=
    mul_nonneg (pow_nonneg E.hq0.le T) (integral_nonneg fun ω => E.V_nonneg _ _)
  linarith [key T]

end Econ

/-! ## §5  Headline: price process to root equation -/

/-- With the zero-profit price rule at date 0 (gap variance `Sig0`), the initial
impact satisfies the identity `s² lam0² = r (1-r) Sig0`. So the stationary
profile is consistent with a competitive market maker. -/
theorem initial_impact (E : Econ) {Sig0 : ℝ} {w u : Ω → ℝ}
    (hwm : Measurable w) (hum : Measurable u)
    (hw : MemLp w 2 P) (hu : MemLp u 2 P) (hwu : ∫ ω, w ω * u ω ∂P = 0)
    (hSig : ∫ ω, w ω ^ 2 ∂P = Sig0) (hs : ∫ ω, u ω ^ 2 ∂P = E.s ^ 2)
    (h : ZeroProfit P (E.lam 0) w (flow E.n (E.β 0) w u)) :
    E.s ^ 2 * E.lam0 ^ 2 = E.r * (1 - E.r) * Sig0 := by
  have hSig0 : 0 ≤ Sig0 := by rw [← hSig]; exact integral_nonneg fun _ => sq_nonneg _
  have hs2 := pow_pos E.hs 2
  have hD : E.n ^ 2 * E.β 0 ^ 2 * Sig0 + E.s ^ 2 ≠ 0 := by
    have : 0 ≤ E.n ^ 2 * E.β 0 ^ 2 * Sig0 := by positivity
    linarith
  have hl := lambda_of_zeroProfit hwm hum hw hu hwu hSig hs hD h
  have h0 : E.lam 0 = E.lam0 := by simp [Econ.lam]
  have hβ : E.β 0 = (1 - E.r) / E.n / E.lam0 := by unfold Econ.β Econ.b; rw [h0]
  have hn := E.hn.ne'
  have hl0 := E.hlam0.ne'
  rw [eq_div_iff hD, h0, hβ] at hl
  field_simp at hl
  have h1 : (1 - E.r) ≠ 0 := by have := E.hr1; linarith
  linear_combination hl

/-- At every date the profile's `lam t` is the projection coefficient at gap
variance `Sig0 r^t`, and that variance is what the price process produces. So the
zero-profit rule holds at all dates (for Gaussians by `zeroProfit_of_gaussian`). -/
theorem lam_is_projection (E : Econ) {Sig0 : ℝ}
    (h0 : E.s ^ 2 * E.lam0 ^ 2 = E.r * (1 - E.r) * Sig0) (t : ℕ) :
    E.lam t = E.n * E.β t * (Sig0 * E.r ^ t)
        / (E.n ^ 2 * E.β t ^ 2 * (Sig0 * E.r ^ t) + E.s ^ 2)
      ∧ E.r ^ 2 * (Sig0 * E.r ^ t) + E.lam t ^ 2 * E.s ^ 2 = Sig0 * E.r ^ (t + 1) := by
  have hn := E.hn.ne'
  have hl := (E.lam_pos t).ne'
  have himp : E.s ^ 2 * E.lam t ^ 2 = E.r * (1 - E.r) * (Sig0 * E.r ^ t) := by
    have e := E.lam_add_sq 0 t
    rw [Nat.zero_add] at e
    have z : E.lam 0 = E.lam0 := by simp [Econ.lam]
    rw [e, z]; linear_combination E.r ^ t * h0
  have h1 : (1 - E.r) ≠ 0 := by have := E.hr1; linarith
  have hb : E.n * E.β t = (1 - E.r) / E.lam t := by unfold Econ.β Econ.b; field_simp
  have key : E.n ^ 2 * E.β t ^ 2 * (Sig0 * E.r ^ t) + E.s ^ 2
      = (1 - E.r) * (Sig0 * E.r ^ t) / E.lam t ^ 2 := by
    have : E.n ^ 2 * E.β t ^ 2 = (E.n * E.β t) ^ 2 := by ring
    rw [this, hb]; field_simp
    linear_combination himp
  have hS : Sig0 * E.r ^ t ≠ 0 := by
    intro hc; rw [hc, mul_zero] at himp
    exact absurd himp (mul_pos (pow_pos E.hs 2) (pow_pos (E.lam_pos t) 2)).ne'
  refine ⟨?_, ?_⟩
  · rw [key, hb]; field_simp; exact (div_self hS).symm
  · rw [pow_succ]; linear_combination himp

/-- The root equation has a solution in `(1/(n+1), 1)` (so equilibria exist). -/
theorem exists_root {n q : ℝ} (hn : 0 < n) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ r ∈ Set.Ioo (1 / (n + 1)) 1,
      (n + 1) * r - 1 = q * (r * √r) * (1 + (n - 1) * r) := by
  set f : ℝ → ℝ := fun r => (n + 1) * r - 1 - q * (r * √r) * (1 + (n - 1) * r)
  have hab : 1 / (n + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hf : ContinuousOn f (Set.Icc (1 / (n + 1)) 1) := by
    refine Continuous.continuousOn ?_
    simp only [f]; fun_prop
  have ha : f (1 / (n + 1)) < 0 := by
    have hx : (0 : ℝ) < 1 / (n + 1) := by positivity
    have h1 : (n + 1) * (1 / (n + 1)) = 1 := by field_simp
    have h2 : 0 < 1 + (n - 1) * (1 / (n + 1)) := by
      have : 1 + (n - 1) * (1 / (n + 1)) = 2 * n / (n + 1) := by field_simp; ring
      rw [this]; positivity
    have h3 : 0 < q * (1 / (n + 1) * √(1 / (n + 1))) * (1 + (n - 1) * (1 / (n + 1))) :=
      mul_pos (mul_pos hq0 (mul_pos hx (Real.sqrt_pos.mpr hx))) h2
    simp only [f]; linarith
  have hb : 0 < f 1 := by
    have : f 1 = n * (1 - q) := by simp only [f, Real.sqrt_one]; ring
    rw [this]; exact mul_pos hn (by linarith)
  obtain ⟨r, hr, h0⟩ := intermediate_value_Ioo hab hf (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨ha, hb⟩)
  refine ⟨r, hr, ?_⟩
  simp only [f] at h0; linarith

end LawIIIPriceProcess

end

#print axioms LawIIIPriceProcess.lambda_of_zeroProfit
#print axioms LawIIIPriceProcess.zeroProfit_of_gaussian
#print axioms LawIIIPriceProcess.initial_impact
#print axioms LawIIIPriceProcess.Econ.V_hasSum
#print axioms LawIIIPriceProcess.Econ.bellman
#print axioms LawIIIPriceProcess.Econ.Q_eq
#print axioms LawIIIPriceProcess.Econ.oneShot_iff_root
#print axioms LawIIIPriceProcess.Econ.all_deviations_le
#print axioms LawIIIPriceProcess.lam_is_projection
#print axioms LawIIIPriceProcess.exists_root
#print axioms LawIIIPriceProcess.Econ.onPath_moment
