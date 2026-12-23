/-
LawIVPriceProcess.lean

Law IV (rented capacity): the equilibrium conditions derived from a
discrete-time price process with period `h`, in the limit `h → 0`.

  value      mu' = rho mu + eta,   rho = 1 - a h,   Var eta = S h
  order flow y   = h B e + sigma sqrt(h) xi,        e = mu - p
  price      p'  = rho (p + lam y),  lam y = E[e | y]   (zero profit)

Derived here (not assumed):
  §1  the discrete zero-profit coefficient and stationary filter, and their limit:
      `S - 2 a V = B² V² / sigma²`, `lam = B V / sigma²` (the consistency of
      `lam = c(V)/sigma²`, `lam B = q(V)`);
  §2  the gap variance after a deviation to slope `z` against the frozen rule,
      from the variance recursion, and its limit `D / (2 (d + l z))`;
      the per-unit-time payoff and its limit;
  §3  in a symmetric profile that is a best response in (slope, capacity):
      `V > 2k`, the first-order equation, the slope, the capacity and the profit.
-/
import Mathlib

noncomputable section

namespace LawIVPriceProcess

open MeasureTheory ProbabilityTheory Real Filter Topology

/-! ## §1  Zero-profit filter of the price process -/

section Projection

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Zero profit of the market maker in one period forces the projection
coefficient `lam = B V / (h B² V + σ²)`. `e` is the gap, `ξ` standardised noise. -/
theorem lambda_of_zeroProfit {h B V σ lam : ℝ} {e ξ : Ω → ℝ}
    (hem : Measurable e) (hξm : Measurable ξ)
    (he : MemLp e 2 P) (hξ : MemLp ξ 2 P) (horth : ∫ ω, e ω * ξ ω ∂P = 0)
    (hV : ∫ ω, e ω ^ 2 ∂P = V) (h1 : ∫ ω, ξ ω ^ 2 ∂P = 1)
    (hh : 0 < h) (hD : h * B ^ 2 * V + σ ^ 2 ≠ 0)
    (hzp : (fun ω => lam * (h * B * e ω + σ * √h * ξ ω)) =ᵐ[P]
      P[e | MeasurableSpace.comap (fun ω => h * B * e ω + σ * √h * ξ ω) inferInstance]) :
    lam = B * V / (h * B ^ 2 * V + σ ^ 2) := by
  set y : Ω → ℝ := fun ω => h * B * e ω + σ * √h * ξ ω with hy
  have hym : Measurable y := (hem.const_mul _).add (hξm.const_mul _)
  have hyL : MemLp y 2 P := (he.const_mul _).add (hξ.const_mul _)
  have hle : MeasurableSpace.comap y inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hym.comap_le
  have hyw : Integrable (y * e) P := hyL.integrable_mul he
  have pull := condExp_mul_of_stronglyMeasurable_left
    (comap_measurable y).stronglyMeasurable hyw (he.integrable one_le_two)
  have key : ∫ ω, y ω * e ω ∂P = ∫ ω, y ω * (lam * y ω) ∂P := by
    calc ∫ ω, y ω * e ω ∂P
        = ∫ ω, (P[y * e | MeasurableSpace.comap y inferInstance]) ω ∂P :=
          (integral_condExp hle).symm
      _ = ∫ ω, y ω * (lam * y ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [pull, hzp] with ω h1 h2
          rw [h1, Pi.mul_apply, ← h2]
  have i1 : Integrable (fun ω => e ω ^ 2) P := he.integrable_sq
  have i2 : Integrable (fun ω => ξ ω ^ 2) P := hξ.integrable_sq
  have i3 : Integrable (fun ω => e ω * ξ ω) P := he.integrable_mul hξ
  have l : ∫ ω, y ω * e ω ∂P = h * B * V := by
    have eq : (fun ω => y ω * e ω)
        = fun ω => h * B * e ω ^ 2 + σ * √h * (e ω * ξ ω) := by
      funext ω; simp only [hy]; ring
    rw [eq, integral_add (i1.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul, hV, horth]
    ring
  have r : ∫ ω, y ω * (lam * y ω) ∂P = lam * (h * (h * B ^ 2 * V + σ ^ 2)) := by
    have eq : (fun ω => y ω * (lam * y ω))
        = fun ω => lam * (h * B) ^ 2 * e ω ^ 2 + lam * (σ * √h) ^ 2 * ξ ω ^ 2
          + 2 * lam * (h * B) * (σ * √h) * (e ω * ξ ω) := by
      funext ω; simp only [hy]; ring
    have j1 := i1.const_mul (lam * (h * B) ^ 2)
    have j2 := i2.const_mul (lam * (σ * √h) ^ 2)
    have j3 := i3.const_mul (2 * lam * (h * B) * (σ * √h))
    have j12 := j1.add j2
    rw [eq, integral_add (by exact j12) j3, integral_add j1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul, hV, h1, horth]
    have hs : √h ^ 2 = h := sq_sqrt hh.le
    linear_combination (lam * σ ^ 2) * hs
  rw [l, r] at key
  rw [eq_div_iff hD]
  exact mul_left_cancel₀ hh.ne' (by linear_combination -key)

end Projection

/-- Discrete stationary filter: the gap variance `V` reproduces itself,
`V = ρ² (1 - lam h B) V + S h`, with the zero-profit `lam`. -/
def Stationary (S a σ h B V : ℝ) : Prop :=
  V = (1 - a * h) ^ 2 * (1 - B * V / (h * B ^ 2 * V + σ ^ 2) * h * B) * V + S * h

/-- **Limit of the stationary filter.** -/
theorem filter_limit {S a σ B V : ℝ} {hs Bs Vs : ℕ → ℝ} (hσ : 0 < σ)
    (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0))
    (hB : Tendsto Bs atTop (𝓝 B)) (hV : Tendsto Vs atTop (𝓝 V)) (hV0 : ∀ n, 0 ≤ Vs n)
    (hst : ∀ n, Stationary S a σ (hs n) (Bs n) (Vs n)) :
    S - 2 * a * V = B ^ 2 * V ^ 2 / σ ^ 2 ∧
      Tendsto (fun n => Bs n * Vs n / (hs n * Bs n ^ 2 * Vs n + σ ^ 2)) atTop
        (𝓝 (B * V / σ ^ 2)) := by
  have hD : ∀ n, 0 < hs n * Bs n ^ 2 * Vs n + σ ^ 2 := fun n => by
    have := hV0 n
    have := (hpos n).le
    have := pow_pos hσ 2
    positivity
  have eqn : ∀ n, Bs n ^ 2 * Vs n ^ 2 + σ ^ 2 * (2 * a - a ^ 2 * hs n) * Vs n
      - S * (hs n * Bs n ^ 2 * Vs n + σ ^ 2) = 0 := by
    intro n
    have h := hst n
    unfold Stationary at h
    have hne := (hD n).ne'
    have h2 : Vs n * (hs n * Bs n ^ 2 * Vs n + σ ^ 2)
        = (1 - a * hs n) ^ 2 * σ ^ 2 * Vs n
          + S * hs n * (hs n * Bs n ^ 2 * Vs n + σ ^ 2) := by
      have e : 1 - Bs n * Vs n / (hs n * Bs n ^ 2 * Vs n + σ ^ 2) * hs n * Bs n
          = σ ^ 2 / (hs n * Bs n ^ 2 * Vs n + σ ^ 2) := by
        have c : Bs n * Vs n / (hs n * Bs n ^ 2 * Vs n + σ ^ 2) * hs n * Bs n
            * (hs n * Bs n ^ 2 * Vs n + σ ^ 2) = Bs n * Vs n * hs n * Bs n := by
          field_simp
          exact mul_div_cancel_right₀ _ (by convert hne using 1; ring)
        rw [eq_div_iff hne, sub_mul, one_mul, c]; ring
      rw [e] at h
      calc Vs n * (hs n * Bs n ^ 2 * Vs n + σ ^ 2)
          = ((1 - a * hs n) ^ 2 * (σ ^ 2 / (hs n * Bs n ^ 2 * Vs n + σ ^ 2)) * Vs n
              + S * hs n) * (hs n * Bs n ^ 2 * Vs n + σ ^ 2) := by rw [← h]
        _ = _ := by field_simp
    have h3 : hs n * (Bs n ^ 2 * Vs n ^ 2 + σ ^ 2 * (2 * a - a ^ 2 * hs n) * Vs n
        - S * (hs n * Bs n ^ 2 * Vs n + σ ^ 2)) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left (hpos n).ne'
  have lim : Tendsto (fun n => Bs n ^ 2 * Vs n ^ 2 + σ ^ 2 * (2 * a - a ^ 2 * hs n) * Vs n
      - S * (hs n * Bs n ^ 2 * Vs n + σ ^ 2)) atTop
      (𝓝 (B ^ 2 * V ^ 2 + σ ^ 2 * (2 * a - a ^ 2 * 0) * V - S * (0 * B ^ 2 * V + σ ^ 2))) :=
    (((hB.pow 2).mul (hV.pow 2)).add
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul h0))).mul hV)).sub
      (tendsto_const_nhds.mul (((h0.mul (hB.pow 2)).mul hV).add tendsto_const_nhds))
  simp_rw [eqn] at lim
  have z := tendsto_nhds_unique lim tendsto_const_nhds
  constructor
  · rw [eq_div_iff (pow_pos hσ 2).ne']; linear_combination -z
  · have := (hB.mul hV).div (((h0.mul (hB.pow 2)).mul hV).add_const (σ ^ 2))
      (by simpa using (pow_pos hσ 2).ne')
    simpa [Pi.div_def] using this

/-! ## §2  Deviation against the frozen price rule -/

/-- Variance recursion of the gap when total slope is `W` and the price rule is `l`:
`e' = ρ (1 - l h W) e - ρ l σ √h ξ + η`. -/
def Urec (S a σ h l W U : ℝ) : ℝ :=
  ((1 - a * h) * (1 - l * h * W)) ^ 2 * U + ((1 - a * h) ^ 2 * l ^ 2 * σ ^ 2 * h + S * h)

/-- `Urec` is the second moment of the gap after one period of the price process:
`eta` (value shock) and `xi` (noise) are orthogonal to the gap and to each other. -/
theorem Urec_of_process {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S a σ h l W U : ℝ} {e ξ η : Ω → ℝ} (hh : 0 ≤ h)
    (he : MemLp e 2 P) (hξ : MemLp ξ 2 P) (hη : MemLp η 2 P)
    (o1 : ∫ ω, e ω * ξ ω ∂P = 0) (o2 : ∫ ω, e ω * η ω ∂P = 0)
    (o3 : ∫ ω, ξ ω * η ω ∂P = 0)
    (hU : ∫ ω, e ω ^ 2 ∂P = U) (h1 : ∫ ω, ξ ω ^ 2 ∂P = 1)
    (h2 : ∫ ω, η ω ^ 2 ∂P = S * h) :
    ∫ ω, ((1 - a * h) * (e ω - l * (h * W * e ω + σ * √h * ξ ω)) + η ω) ^ 2 ∂P
      = Urec S a σ h l W U := by
  set c1 := (1 - a * h) * (1 - l * h * W) with hc1
  set c2 := -((1 - a * h) * l * σ * √h) with hc2
  have j1 : Integrable (fun ω => c1 ^ 2 * e ω ^ 2) P := he.integrable_sq.const_mul _
  have j2 : Integrable (fun ω => c2 ^ 2 * ξ ω ^ 2) P := hξ.integrable_sq.const_mul _
  have j3 : Integrable (fun ω => η ω ^ 2) P := hη.integrable_sq
  have j4 : Integrable (fun ω => 2 * c1 * c2 * (e ω * ξ ω)) P :=
    (show Integrable (fun ω => e ω * ξ ω) P from he.integrable_mul hξ).const_mul _
  have j5 : Integrable (fun ω => 2 * c1 * (e ω * η ω)) P :=
    (show Integrable (fun ω => e ω * η ω) P from he.integrable_mul hη).const_mul _
  have j6 : Integrable (fun ω => 2 * c2 * (ξ ω * η ω)) P :=
    (show Integrable (fun ω => ξ ω * η ω) P from hξ.integrable_mul hη).const_mul _
  have k2 := j1.add j2
  have k3 := k2.add j3
  have k4 := k3.add j4
  have k5 := k4.add j5
  have eq : (fun ω => ((1 - a * h) * (e ω - l * (h * W * e ω + σ * √h * ξ ω)) + η ω) ^ 2)
      = fun ω => c1 ^ 2 * e ω ^ 2 + c2 ^ 2 * ξ ω ^ 2 + η ω ^ 2
        + 2 * c1 * c2 * (e ω * ξ ω) + 2 * c1 * (e ω * η ω) + 2 * c2 * (ξ ω * η ω) := by
    funext ω; simp only [hc1, hc2]; ring
  rw [eq, integral_add (by exact k5) j6, integral_add (by exact k4) j5,
    integral_add (by exact k3) j4, integral_add (by exact k2) j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hU, h1, h2, o1, o2, o3]
  have hs : √h ^ 2 = h := sq_sqrt hh
  unfold Urec
  simp only [hc1, hc2]
  linear_combination ((1 - a * h) ^ 2 * l ^ 2 * σ ^ 2) * hs

/-- Fixed point of the recursion. -/
def Ustar (S a σ h l W : ℝ) : ℝ :=
  ((1 - a * h) ^ 2 * l ^ 2 * σ ^ 2 * h + S * h) / (1 - ((1 - a * h) * (1 - l * h * W)) ^ 2)

/-- From any start the deviation variance converges to `Ustar`. -/
theorem Urec_tendsto {S a σ h l W U0 : ℝ} (hm : |(1 - a * h) * (1 - l * h * W)| < 1) :
    Tendsto (fun n => (Urec S a σ h l W)^[n] U0) atTop (𝓝 (Ustar S a σ h l W)) := by
  set m := (1 - a * h) * (1 - l * h * W) with hm_def
  have hm2 : m ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) hm two_ne_zero
  have hne : 1 - m ^ 2 ≠ 0 := by linarith
  have it : ∀ n, (Urec S a σ h l W)^[n] U0
      = (m ^ 2) ^ n * (U0 - Ustar S a σ h l W) + Ustar S a σ h l W := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold Urec Ustar
      rw [← hm_def]
      field_simp
      ring
  simp_rw [it]
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg m) hm2).mul_const
    (U0 - Ustar S a σ h l W)
  simpa using this.add_const (Ustar S a σ h l W)

/-- **Limit of the deviation variance**: `Ustar → (S + l² σ²) / (2 (a + l W))`. -/
theorem Ustar_limit {S a σ l W : ℝ} {hs ls : ℕ → ℝ} (hpos : ∀ n, 0 < hs n)
    (h0 : Tendsto hs atTop (𝓝 0)) (hl : Tendsto ls atTop (𝓝 l)) (hw : a + l * W ≠ 0) :
    Tendsto (fun n => Ustar S a σ (hs n) (ls n) W) atTop
      (𝓝 ((S + l ^ 2 * σ ^ 2) / (2 * (a + l * W)))) := by
  set N : ℕ → ℝ := fun n => (1 - a * hs n) ^ 2 * ls n ^ 2 * σ ^ 2 + S with hN
  set M : ℕ → ℝ := fun n =>
    (a + ls n * W - a * ls n * W * hs n) * (2 - hs n * (a + ls n * W - a * ls n * W * hs n))
    with hM
  have e : ∀ n, Ustar S a σ (hs n) (ls n) W = N n / M n := by
    intro n
    have d : 1 - ((1 - a * hs n) * (1 - ls n * hs n * W)) ^ 2 = hs n * M n := by
      simp only [hM]; ring
    have nn : (1 - a * hs n) ^ 2 * ls n ^ 2 * σ ^ 2 * hs n + S * hs n = hs n * N n := by
      simp only [hN]; ring
    unfold Ustar
    rw [d, nn, mul_div_mul_left _ _ (hpos n).ne']
  simp_rw [e]
  have one : Tendsto (fun n => 1 - a * hs n) atTop (𝓝 (1 - a * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
  have limN : Tendsto N atTop (𝓝 (S + l ^ 2 * σ ^ 2)) := by
    have := (((one.pow 2).mul (hl.pow 2)).mul_const (σ ^ 2)).add_const S
    simpa [hN, add_comm] using this
  have inner : Tendsto (fun n => a + ls n * W - a * ls n * W * hs n) atTop (𝓝 (a + l * W)) := by
    have := ((hl.mul_const W).const_add a).sub (((hl.const_mul a).mul_const W).mul h0)
    simpa using this
  have limM : Tendsto M atTop (𝓝 (2 * (a + l * W))) := by
    have := inner.mul ((h0.mul inner).const_sub 2)
    simpa [hM, mul_comm] using this
  exact limN.div limM (mul_ne_zero two_ne_zero hw)

/-- Expected profit per unit time in the discrete model of an insider with slope `z`
and capacity `T`: order `h z e`, price move `lam y` (total slope `W`), execution
cost `x² / (2T)` per unit time, rent `k T`. The bracket is the conditional mean
post-trade gap times the order. -/
def payh (k h z T l W U : ℝ) : ℝ :=
  ((h * z) * ((1 - l * h * W) * U)) / h - (h * z) ^ 2 * U / (2 * T * h) / h - k * T

/-- Continuous-time payoff. -/
def payT (k z T U : ℝ) : ℝ := z * U - z ^ 2 * U / (2 * T) - k * T

theorem payh_limit {k z T l W U : ℝ} {hs ls Us : ℕ → ℝ} (hpos : ∀ n, 0 < hs n)
    (h0 : Tendsto hs atTop (𝓝 0)) (hl : Tendsto ls atTop (𝓝 l))
    (hU : Tendsto Us atTop (𝓝 U)) :
    Tendsto (fun n => payh k (hs n) z T (ls n) W (Us n)) atTop (𝓝 (payT k z T U)) := by
  have e : ∀ n, payh k (hs n) z T (ls n) W (Us n)
      = z * ((1 - ls n * hs n * W) * Us n) - z ^ 2 * Us n / (2 * T) - k * T := by
    intro n
    have := (hpos n).ne'
    unfold payh; field_simp
  simp_rw [e]
  have := (((((hl.mul h0).mul_const W).const_sub 1).mul hU).const_mul z).sub
    ((hU.const_mul (z ^ 2)).div_const (2 * T)) |>.sub_const (k * T)
  simpa [payT] using this

/-! ## §3  Best response in slope and capacity; symmetric equilibrium -/

/-- Limit deviation variance. -/
def Udev (d D l z : ℝ) : ℝ := D / (2 * (d + l * z))

/-- `(z, T)` maximises the limit payoff among stable slopes `y ≥ 0` and capacities
`T' > 0`, against the frozen rule `l` and the rivals (`d = a + l · rivals`). -/
def IsBR (d D l k z T : ℝ) : Prop :=
  0 < z ∧ 0 < T ∧ 0 < d + l * z ∧
    ∀ y T', 0 ≤ y → 0 < T' → 0 < d + l * y →
      payT k y T' (Udev d D l y) ≤ payT k z T (Udev d D l z)

/-- The capacity of a best response is `z √(U/(2k))`, and the reduced payoff
`y (U - √(2kU))` is maximal at `z`. -/
lemma br_reduce {d D l k z T : ℝ} (hk : 0 < k) (hD : 0 < D) (h : IsBR d D l k z T) :
    T = z * √(Udev d D l z / (2 * k)) ∧
      ∀ y, 0 < y → 0 < d + l * y →
        y * (Udev d D l y - √(2 * k * Udev d D l y))
          ≤ z * (Udev d D l z - √(2 * k * Udev d D l z)) := by
  obtain ⟨hz, hT, hw, hbr⟩ := h
  have hU : ∀ y, 0 < d + l * y → 0 < Udev d D l y := fun y hy =>
    div_pos hD (by positivity)
  have loss : ∀ y T' U : ℝ, 0 < U → 0 < T' →
      y * (U - √(2 * k * U)) - payT k y T' U
        = (y * √U - √(2 * k) * T') ^ 2 / (2 * T') := by
    intro y T' U hU0 hT'
    have h1 : √U ^ 2 = U := sq_sqrt hU0.le
    have h2 : √(2 * k) ^ 2 = 2 * k := sq_sqrt (by positivity)
    unfold payT
    rw [sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * k)]
    field_simp
    linear_combination (-(y ^ 2)) * h1 - T' ^ 2 * h2
  have opt : ∀ y U : ℝ, 0 < y → 0 < U →
      0 < y * √(U / (2 * k)) ∧
        payT k y (y * √(U / (2 * k))) U = y * (U - √(2 * k * U)) := by
    intro y U hy hU0
    have hpos : 0 < y * √(U / (2 * k)) := mul_pos hy (sqrt_pos.2 (by positivity))
    refine ⟨hpos, ?_⟩
    have hl := loss y _ U hU0 hpos
    have z0 : y * √U - √(2 * k) * (y * √(U / (2 * k))) = 0 := by
      have h2 : √(2 * k) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      rw [sqrt_div hU0.le]
      field_simp
      ring
    rw [z0] at hl
    simp at hl
    linarith
  have hUz := hU z hw
  obtain ⟨hT0, hval⟩ := opt z _ hz hUz
  have h1 := hbr z _ hz.le hT0 hw
  rw [hval] at h1
  have h2 := loss z T _ hUz hT
  have h3 : (z * √(Udev d D l z) - √(2 * k) * T) ^ 2 / (2 * T) = 0 := by
    have : 0 ≤ (z * √(Udev d D l z) - √(2 * k) * T) ^ 2 / (2 * T) := by positivity
    linarith
  have h4 : z * √(Udev d D l z) - √(2 * k) * T = 0 := by
    have := (div_eq_zero_iff.mp h3).resolve_right (by positivity)
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have hTeq : T = z * √(Udev d D l z / (2 * k)) := by
    have h5 : √(2 * k) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    rw [sqrt_div hUz.le]
    field_simp
    linear_combination -h4
  refine ⟨hTeq, fun y hy hwy => ?_⟩
  obtain ⟨hTy, hvy⟩ := opt y _ hy (hU y hwy)
  have := hbr y _ hy.le hTy hwy
  rw [hvy] at this
  have e : payT k z T (Udev d D l z)
      = z * (Udev d D l z - √(2 * k * Udev d D l z)) := by
    rw [hTeq, hval]
  linarith

/-- First-order condition of the best response. -/
theorem br_foc {d D l k z T : ℝ} (hk : 0 < k) (hD : 0 < D) (h : IsBR d D l k z T) :
    (Udev d D l z - √(2 * k * Udev d D l z))
      = z * l / (d + l * z) * (Udev d D l z - √(2 * k * Udev d D l z) / 2) := by
  have hred := (br_reduce hk hD h).2
  obtain ⟨hz, -, hw, -⟩ := h
  set U := Udev d D l z with hUz
  have hU : 0 < U := div_pos hD (by positivity)
  have hsU : √(2 * k * U) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have dw : HasDerivAt (fun y => 2 * (d + l * y)) (2 * l) z := by
    simpa using (((hasDerivAt_id z).const_mul l).const_add d).const_mul 2
  have dU : HasDerivAt (fun y => Udev d D l y) (-U * l / (d + l * z)) z := by
    have := (hasDerivAt_const z D).div dw (by positivity)
    refine this.congr_deriv ?_
    rw [hUz]; unfold Udev
    have := hw.ne'
    field_simp
    ring
  have dR : HasDerivAt (fun y => √(2 * k * Udev d D l y))
      (2 * k * (-U * l / (d + l * z)) / (2 * √(2 * k * U))) z :=
    (dU.const_mul (2 * k)).sqrt (by rw [← hUz]; positivity)
  have df := (hasDerivAt_id z).mul (dU.sub dR)
  have hmax : IsLocalMax (fun y => y * (Udev d D l y - √(2 * k * Udev d D l y))) z := by
    have c : ContinuousAt (fun y => d + l * y) z := by fun_prop
    filter_upwards [eventually_gt_nhds hz, c.eventually (eventually_gt_nhds hw)] with y hy hwy
    exact hred y hy hwy
  have zero := hmax.hasDerivAt_eq_zero df
  simp only [id, Pi.sub_apply, one_mul] at zero
  rw [← hUz] at zero
  have hsq : √(2 * k * U) ^ 2 = 2 * k * U := sq_sqrt (by positivity)
  have e : 2 * k * (-U * l / (d + l * z)) / (2 * √(2 * k * U))
      = -(√(2 * k * U)) * l / (d + l * z) / 2 := by
    have := hw.ne'
    field_simp
    linear_combination l * hsq
  rw [e] at zero
  linear_combination zero

/-- **Symmetric equilibrium of the limit economy.** `l = B V/σ²` and
`S - 2aV = B²V²/σ²` are the outputs of `filter_limit`; `B = N b`; `(b, T)` is a
best response to the frozen rule and the other `N - 1` insiders. -/
structure IsEquil (S a σ k : ℝ) (N : ℕ) (b T V l : ℝ) : Prop where
  Vpos : 0 < V
  filt : S - 2 * a * V = ((N : ℝ) * b) ^ 2 * V ^ 2 / σ ^ 2
  price : l = (N : ℝ) * b * V / σ ^ 2
  br : IsBR (a + l * (((N : ℝ) - 1) * b)) (S + l ^ 2 * σ ^ 2) l k b T

/-- Every consequence used downstream: `V > 2k`, the scalar equation, slope,
price impact, capacity and profit. -/
theorem equil_conditions {S a σ k b T V l : ℝ} {N : ℕ} (ha : 0 ≤ a) (hk : 0 < k)
    (hσ : 0 < σ) (hN : 0 < N) (h : IsEquil S a σ k N b T V l) :
    2 * k < V ∧ 0 < S - 2 * a * V
    ∧ (√(V / (2 * k)) - 1) * (2 * (N * a + (N - 1) * ((S - 2 * a * V) / V)))
        = (S - 2 * a * V) / V
    ∧ l = σ * √(S - 2 * a * V) / σ ^ 2
    ∧ b = σ * √(S - 2 * a * V) / (N * V)
    ∧ T = b * √(V / (2 * k))
    ∧ payT k b T V = b * (V - √(2 * k * V)) := by
  obtain ⟨hV, hfilt, hprice, hbr⟩ := h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb : 0 < b := hbr.1
  have hs2 : 0 < σ ^ 2 := pow_pos hσ 2
  have hl : 0 < l := by rw [hprice]; positivity
  set A := S - 2 * a * V with hA_def
  have hA : 0 < A := by rw [hfilt]; positivity
  set q := A / V with hq_def
  have hq : 0 < q := div_pos hA hV
  have haq : 0 < a + q := by linarith
  have hlB : l * ((N : ℝ) * b) = q := by
    rw [hq_def, hfilt, hprice]; field_simp
  have hlA : l ^ 2 * σ ^ 2 = A := by
    rw [hfilt, hprice]; field_simp
  have hw : a + l * (((N : ℝ) - 1) * b) + l * b = a + q := by
    rw [← hlB]; ring
  have hD : S + l ^ 2 * σ ^ 2 = 2 * V * (a + q) := by
    rw [hlA, hq_def, hA_def]; field_simp; ring
  have hDpos : 0 < S + l ^ 2 * σ ^ 2 := by rw [hD]; positivity
  have hU : Udev (a + l * (((N : ℝ) - 1) * b)) (S + l ^ 2 * σ ^ 2) l b = V := by
    unfold Udev; rw [hw, hD]; field_simp
  have hred := br_reduce hk hDpos hbr
  have hfoc := br_foc hk hDpos hbr
  rw [hU, hw] at hfoc
  set s := √(V / (2 * k)) with hs_def
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have hs2V : s ^ 2 = V / (2 * k) := sq_sqrt (by positivity)
  have hR : √(2 * k * V) = V / s := by
    have : 2 * k * V = (V / s) ^ 2 := by
      rw [div_pow, hs2V]; field_simp
    rw [this, sqrt_sq (by positivity)]
  have hlb : b * l = q / N := by
    rw [← hlB]; field_simp
  rw [hR, hlb] at hfoc
  have hE : (s - 1) * (2 * (N * a + (N - 1) * q)) = q := by
    have h1 : (s - 1) * (a + q) = q / N * (s - 1 / 2) := by
      have h0 := hfoc
      field_simp at h0 ⊢
      linear_combination h0
    have h2 : (s - 1) * (a + q) * N = q * (s - 1 / 2) := by
      rw [h1]; field_simp
    linear_combination 2 * h2
  have hs1 : 1 < s := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hc : 0 ≤ 2 * (N * a + (N - 1) * q) :=
      mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hNr.le ha)
        (mul_nonneg (by linarith) hq.le))
    by_contra hcon
    have : (s - 1) * (2 * (N * a + (N - 1) * q)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.mp hcon]) hc
    linarith
  have h2k : 2 * k < V := by
    have : 1 < s ^ 2 := one_lt_pow₀ hs1 two_ne_zero
    rw [hs2V, one_lt_div (by positivity)] at this
    exact this
  have hlc : l = σ * √A / σ ^ 2 := by
    have : √A = l * σ := by
      rw [← hlA, ← mul_pow, sqrt_sq (by positivity)]
    rw [this]; field_simp
  have hbc : b = σ * √A / (N * V) := by
    have h1 : σ * √A = l * σ ^ 2 := by
      have := hlc
      rw [eq_div_iff hs2.ne'] at this
      linear_combination -this
    rw [h1, eq_div_iff (by positivity)]
    have h2 : l * ((N : ℝ) * b) * V = A := by rw [hlB, hq_def]; field_simp
    rw [← hlA] at h2
    exact mul_left_cancel₀ hl.ne' (by linear_combination h2)
  have hT : T = b * s := by
    rw [hred.1, hU]
  refine ⟨h2k, hA, hE, hlc, hbc, hT, ?_⟩
  rw [hT, hR]
  have hk2 : k = V / (2 * s ^ 2) := by
    rw [hs2V]; field_simp
  unfold payT
  rw [hk2]; field_simp; ring

/-! ## §4  Non-vacuity of the discrete filter -/

/-- For every `h > 0` and `B > 0` with `S > 0` there is a positive stationary gap
variance with `a h ≠ 1`. -/
theorem exists_stationary {S a σ h B : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hh : 0 < h)
    (hB : 0 < B) : ∃ V, 0 < V ∧ Stationary S a σ h B V := by
  set p := B ^ 2 with hp
  have hp0 : 0 < p := pow_pos hB 2
  set β := σ ^ 2 * (2 * a - a ^ 2 * h) - S * h * p with hβ
  set γ := S * σ ^ 2 with hγ
  have hγ0 : 0 < γ := mul_pos hS (pow_pos hσ 2)
  set Δ := √(β ^ 2 + 4 * p * γ) with hΔ
  have hΔ2 : Δ ^ 2 = β ^ 2 + 4 * p * γ := sq_sqrt (by positivity)
  have hlt : β < Δ := by
    have : |β| < Δ := by
      rw [hΔ, ← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hp0 hγ0])
    exact lt_of_le_of_lt (le_abs_self _) this
  set V := (-β + Δ) / (2 * p) with hV
  have hV0 : 0 < V := div_pos (by linarith) (by positivity)
  refine ⟨V, hV0, ?_⟩
  have root : p * V ^ 2 + β * V - γ = 0 := by
    rw [hV]; field_simp; linear_combination hΔ2
  have hD : 0 < h * B ^ 2 * V + σ ^ 2 := by
    have := pow_pos hσ 2
    positivity
  unfold Stationary
  have e : 1 - B * V / (h * B ^ 2 * V + σ ^ 2) * h * B = σ ^ 2 / (h * B ^ 2 * V + σ ^ 2) := by
    have := hD.ne'
    field_simp; ring
  rw [e]
  have := hD.ne'
  field_simp
  rw [hβ, hγ] at root
  linear_combination h * root

end LawIVPriceProcess

end

#print axioms LawIVPriceProcess.lambda_of_zeroProfit
#print axioms LawIVPriceProcess.filter_limit
#print axioms LawIVPriceProcess.Urec_tendsto
#print axioms LawIVPriceProcess.Ustar_limit
#print axioms LawIVPriceProcess.payh_limit
#print axioms LawIVPriceProcess.br_foc
#print axioms LawIVPriceProcess.equil_conditions
#print axioms LawIVPriceProcess.exists_stationary
#print axioms LawIVPriceProcess.Urec_of_process
