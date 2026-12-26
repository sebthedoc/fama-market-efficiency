import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open MeasureTheory Filter Topology Set

namespace ForwardValue

/-- What Itô's formula gives for every weak solution of `dY = σ(Y) dβ`, `Y₀ = y`, that is
continuous and nonnegative: for every twice continuously differentiable `φ` that vanishes outside
some `[a,b]` with `0 < a`, `E φ(Y_t) = φ(y) + E ∫₀ᵗ ½ σ(Y_s)² φ''(Y_s) ds`. -/
structure Solves (σ : ℝ → ℝ) (y : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : ℝ → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ t, Measurable (Y t)
  cont : ∀ ω, Continuous fun t => Y t ω
  nonneg : ∀ t ω, 0 ≤ Y t ω
  start : ∀ ω, Y 0 ω = y
  ito : ∀ (φ φ' φ'' : ℝ → ℝ) (a b : ℝ), 0 < a → (∀ x, HasDerivAt φ (φ' x) x) →
    (∀ x, HasDerivAt φ' (φ'' x) x) → Continuous φ'' → (∀ x, x ∉ Icc a b → φ x = 0) →
    ∀ t, 0 ≤ t → ∫ ω, φ (Y t ω) ∂P
      = φ y + ∫ s in (0 : ℝ)..t, ∫ ω, σ (Y s ω) ^ 2 / 2 * φ'' (Y s ω) ∂P

/-! ### The test function on a band -/

lemma hasDerivAt_pos_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (max 0 u) ^ (n + 2)) ((n + 2 : ℝ) * (max 0 u) ^ (n + 1)) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [max_eq_left h.le]
    have : (fun u : ℝ => (max 0 u) ^ (n + 2)) =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [max_eq_left (le_of_lt hx)]; simp
    simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq this
  · subst h
    have h1 : HasDerivWithinAt (fun u : ℝ => (max 0 u) ^ (n + 2)) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun x hx => by rw [max_eq_left hx]; simp) (by simp)
    have h2 : HasDerivWithinAt (fun u : ℝ => (max 0 u) ^ (n + 2)) 0 (Ici 0) 0 := by
      have := ((hasDerivAt_pow (n + 2) (0 : ℝ)).hasDerivWithinAt (s := Ici 0))
      simp at this
      exact this.congr (fun x hx => by rw [max_eq_right hx]) (by simp)
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have : (fun u : ℝ => (max 0 u) ^ (n + 2)) =ᶠ[𝓝 u] fun u => u ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [max_eq_right (le_of_lt hx)]
    rw [max_eq_right h.le]
    have h3 := (hasDerivAt_pow (n + 2) u).congr_of_eventuallyEq this
    convert h3 using 1
    push_cast; simp

def par (N x : ℝ) : ℝ := (x - N) * (2 * N - x)
def ph (N x : ℝ) : ℝ := (max 0 (par N x)) ^ 3
def ph1 (N x : ℝ) : ℝ := 3 * (max 0 (par N x)) ^ 2 * (3 * N - 2 * x)
def ph2 (N x : ℝ) : ℝ :=
  6 * (max 0 (par N x)) * (3 * N - 2 * x) ^ 2 - 6 * (max 0 (par N x)) ^ 2

lemma par_deriv (N x : ℝ) : HasDerivAt (par N) (3 * N - 2 * x) x := by
  have := ((hasDerivAt_id x).sub_const N).mul ((hasDerivAt_id x).const_sub (2 * N))
  refine this.congr_deriv ?_
  simp; ring

lemma ph_deriv (N x : ℝ) : HasDerivAt (ph N) (ph1 N x) x := by
  have := (hasDerivAt_pos_pow 1 (par N x)).comp x (par_deriv N x)
  refine this.congr_deriv ?_
  unfold ph1; push_cast; ring

lemma ph1_deriv (N x : ℝ) : HasDerivAt (ph1 N) (ph2 N x) x := by
  have h1 := ((hasDerivAt_pos_pow 0 (par N x)).comp x (par_deriv N x)).const_mul 3
  have h2 : HasDerivAt (fun x : ℝ => 3 * N - 2 * x) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub (3 * N)
  refine (h1.mul h2).congr_deriv ?_
  unfold ph2; simp; ring

lemma par_cont (N : ℝ) : Continuous (par N) := by unfold par; fun_prop

lemma ph_cont (N : ℝ) : Continuous (ph N) :=
  (continuous_const.max (par_cont N)).pow 3

lemma ph2_cont (N : ℝ) : Continuous (ph2 N) := by
  have := par_cont N
  unfold ph2; fun_prop

lemma par_nonpos {N x : ℝ} (hN : 0 < N) (hx : x ∉ Icc N (2 * N)) : par N x ≤ 0 := by
  unfold par
  by_cases h : N ≤ x
  · have : 2 * N < x := by by_contra h'; exact hx ⟨h, not_lt.mp h'⟩
    nlinarith
  · rw [not_le] at h; nlinarith

lemma ph_zero {N x : ℝ} (hN : 0 < N) (hx : x ∉ Icc N (2 * N)) : ph N x = 0 := by
  unfold ph; rw [max_eq_left (par_nonpos hN hx)]; simp

lemma ph2_zero {N x : ℝ} (hN : 0 < N) (hx : x ∉ Icc N (2 * N)) : ph2 N x = 0 := by
  unfold ph2; rw [max_eq_left (par_nonpos hN hx)]; simp

lemma ph_nonneg (N x : ℝ) : 0 ≤ ph N x := by unfold ph; positivity

lemma ph_le {N x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) : ph N x ≤ (N ^ 2 / 4) ^ 3 / N * x := by
  by_cases h : x ∈ Icc N (2 * N)
  · have h1 : max 0 (par N x) ≤ N ^ 2 / 4 := by
      apply max_le (by positivity)
      unfold par; nlinarith [sq_nonneg (2 * x - 3 * N)]
    have h2 : ph N x ≤ (N ^ 2 / 4) ^ 3 := pow_le_pow_left₀ (le_max_left _ _) h1 3
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hN]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  · rw [ph_zero hN h]; positivity

lemma ph_mid {N : ℝ} : ph N (3 / 2 * N) = (N ^ 2 / 4) ^ 3 := by
  unfold ph par
  rw [max_eq_right (by nlinarith [sq_nonneg N])]; ring

/-- On the band the second derivative is at least `-38/N²` times the function. -/
lemma ph2_ge {N : ℝ} (hN : 0 < N) (x : ℝ) : -(38 / N ^ 2) * ph N x ≤ ph2 N x := by
  unfold ph ph2
  rcases le_total (par N x) 0 with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]
    have e : (3 * N - 2 * x) ^ 2 = N ^ 2 - 4 * par N x := by unfold par; ring
    rw [e]
    set u := par N x
    have hN2 : 0 < N ^ 2 := by positivity
    have key : 0 ≤ u * (6 * (N ^ 2) ^ 2 - 30 * u * N ^ 2 + 38 * u ^ 2) := by
      apply mul_nonneg h
      nlinarith [sq_nonneg (76 * u - 30 * N ^ 2), sq_nonneg (N ^ 2)]
    have : 6 * u * (N ^ 2 - 4 * u) - 6 * u ^ 2 - -(38 / N ^ 2) * u ^ 3
        = u * (6 * (N ^ 2) ^ 2 - 30 * u * N ^ 2 + 38 * u ^ 2) / N ^ 2 := by
      field_simp; ring
    have h3 := div_nonneg key hN2.le
    linarith [this ▸ h3]

/-! ### Waiting on a band -/

lemma gronwall_low {m h : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T) (hc : Continuous h)
    (hm : ∀ t, 0 ≤ t → m t = m 0 + ∫ s in (0 : ℝ)..t, h s)
    (hl : ∀ t, 0 ≤ t → -c * m t ≤ h t) : Real.exp (-c * T) * m 0 ≤ m T := by
  let M : ℝ → ℝ := fun t => m 0 + ∫ s in (0 : ℝ)..t, h s
  have hM : ∀ t, HasDerivAt M (h t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add _
  let G : ℝ → ℝ := fun t => Real.exp (c * t) * M t
  have hG : ∀ t, HasDerivAt G (Real.exp (c * t) * c * M t + Real.exp (c * t) * h t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    exact h1.mul (hM t)
  have mono : MonotoneOn G (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t _ => (hG t).continuousAt.continuousWithinAt)
      (fun t _ => (hG t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hG t).deriv]
    have h2 := hl t ht.1.le
    rw [hm t ht.1.le] at h2
    have h3 : 0 ≤ Real.exp (c * t) * (c * M t + h t) :=
      mul_nonneg (Real.exp_pos _).le (by change -c * M t ≤ h t at h2; linarith)
    linarith
  have h4 := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  have h5 : G 0 = m 0 := by simp [G, M]
  have h6 : M T = m T := (hm T hT).symm
  rw [h5] at h4
  change m 0 ≤ Real.exp (c * T) * M T at h4
  rw [h6] at h4
  calc Real.exp (-c * T) * m 0 ≤ Real.exp (-c * T) * (Real.exp (c * T) * m T) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ = m T := by rw [← mul_assoc, ← Real.exp_add]; simp

/-- If `σ² ≤ L N²` on `[N, 2N]`, then from the middle of the band the expected price at `T` is at
least `N exp(-19 L T)`, for every solution. -/
lemma band {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Ioi 0)) {N L : ℝ} (hN : 0 < N)
    (hL : ∀ x ∈ Icc N (2 * N), σ x ^ 2 ≤ L * N ^ 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ}
    (hY : Solves σ (3 / 2 * N) P Y) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (N * Real.exp (-(19 * L) * T)) ≤ ∫⁻ ω, ENNReal.ofReal (Y T ω) ∂P := by
  have := hY.prob
  let g : ℝ → ℝ := fun x => σ x ^ 2 / 2 * ph2 N x
  have gcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : 0 < x
    · exact (((hσ.continuousAt (Ioi_mem_nhds hx)).pow 2).div_const 2).mul (ph2_cont N).continuousAt
    · have : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (show x < N by linarith)] with z hz
        have : z ∉ Icc N (2 * N) := fun h => absurd h.1 (not_le.mpr hz)
        simp [g, ph2_zero hN this]
      exact (continuousAt_const).congr this.symm
  have bdd : ∀ {f : ℝ → ℝ}, Continuous f → (∀ x, x ∉ Icc N (2 * N) → f x = 0) →
      ∃ C, ∀ x, ‖f x‖ ≤ C := by
    intro f hf h0
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc N (2 * N)) hf.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases h : x ∈ Icc N (2 * N)
    · exact (hC x h).trans (le_max_left _ _)
    · rw [h0 x h]; simp
  obtain ⟨Cg, hCg⟩ := bdd gcont (fun x hx => by simp [g, ph2_zero hN hx])
  obtain ⟨Cp, hCp⟩ := bdd (ph_cont N) (fun x hx => ph_zero hN hx)
  have ig : ∀ t, Integrable (fun ω => g (Y t ω)) P := fun t =>
    Integrable.of_bound (gcont.measurable.comp (hY.meas t)).aestronglyMeasurable Cg
      (Eventually.of_forall fun ω => hCg _)
  have ip : ∀ t, Integrable (fun ω => ph N (Y t ω)) P := fun t =>
    Integrable.of_bound ((ph_cont N).measurable.comp (hY.meas t)).aestronglyMeasurable Cp
      (Eventually.of_forall fun ω => hCp _)
  have hcont : Continuous fun s => ∫ ω, g (Y s ω) ∂P :=
    continuous_of_dominated (bound := fun _ => Cg)
      (fun s => (gcont.measurable.comp (hY.meas s)).aestronglyMeasurable)
      (fun s => Eventually.of_forall fun ω => hCg _) (integrable_const _)
      (Eventually.of_forall fun ω => gcont.comp (hY.cont ω))
  have h0 : ∫ ω, ph N (Y 0 ω) ∂P = ph N (3 / 2 * N) := by simp [hY.start]
  have low := gronwall_low (m := fun t => ∫ ω, ph N (Y t ω) ∂P) (c := 19 * L) hT hcont
    (fun t ht => by
      rw [h0]
      exact hY.ito (ph N) (ph1 N) (ph2 N) N (2 * N) hN (ph_deriv N) (ph1_deriv N) (ph2_cont N)
        (fun x hx => ph_zero hN hx) t ht)
    (fun t _ => by
      rw [← integral_const_mul]
      refine integral_mono ((ip t).const_mul _) (ig t) fun ω => ?_
      show -(19 * L) * ph N (Y t ω) ≤ σ (Y t ω) ^ 2 / 2 * ph2 N (Y t ω)
      by_cases h : Y t ω ∈ Icc N (2 * N)
      · have a1 := ph2_ge hN (Y t ω)
        have a2 := hL _ h
        have a3 := ph_nonneg N (Y t ω)
        have hN2 : 0 < N ^ 2 := by positivity
        calc -(19 * L) * ph N (Y t ω)
            = -(L * N ^ 2 / 2 * (38 / N ^ 2 * ph N (Y t ω))) := by field_simp; ring
          _ ≤ -(σ (Y t ω) ^ 2 / 2 * (38 / N ^ 2 * ph N (Y t ω))) := by
              apply neg_le_neg
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = σ (Y t ω) ^ 2 / 2 * (-(38 / N ^ 2) * ph N (Y t ω)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
      · rw [ph_zero hN h, ph2_zero hN h]; simp)
  rw [h0, ph_mid] at low
  have hK : (0 : ℝ) < (N ^ 2 / 4) ^ 3 / N := by positivity
  have up : ENNReal.ofReal (∫ ω, ph N (Y T ω) ∂P)
      ≤ ENNReal.ofReal ((N ^ 2 / 4) ^ 3 / N) * ∫⁻ ω, ENNReal.ofReal (Y T ω) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal (ip T) (Eventually.of_forall fun ω => ph_nonneg _ _),
      ← lintegral_const_mul _ (hY.meas T).ennreal_ofReal]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_mul hK.le]
    exact ENNReal.ofReal_le_ofReal (ph_le hN (hY.nonneg T ω))
  have e : Real.exp (-(19 * L) * T) * (N ^ 2 / 4) ^ 3
      = (N ^ 2 / 4) ^ 3 / N * (N * Real.exp (-(19 * L) * T)) := by field_simp
  have := (ENNReal.ofReal_le_ofReal low).trans up
  rw [e, ENNReal.ofReal_mul hK.le] at this
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hK) ENNReal.ofReal_ne_top).mp this

/-! ### The volatility -/

noncomputable def B (k : ℕ) : ℝ := 2 ^ (4 ^ k)
noncomputable def tent (k : ℕ) (y : ℝ) : ℝ := max 0 (min 1 (2 - 2 * |y / B k - 3 / 2|))
noncomputable def term (k : ℕ) (y : ℝ) : ℝ := (1 / 2) ^ k / B k * tent k y
/-- `w(y) = y / σ(y)²`. -/
noncomputable def w (y : ℝ) : ℝ := (y ^ 2)⁻¹ + ∑' k, term k y
noncomputable def vol (y : ℝ) : ℝ := √(y / w y)

lemma B_ge (k : ℕ) : (1 : ℝ) ≤ B k := one_le_pow₀ (by norm_num)
lemma B_pos (k : ℕ) : 0 < B k := lt_of_lt_of_le one_pos (B_ge k)
lemma tent_nonneg (k y) : 0 ≤ tent k y := le_max_left _ _
lemma tent_le (k y) : tent k y ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma term_nonneg (k y) : 0 ≤ term k y :=
  mul_nonneg (div_nonneg (by positivity) (B_pos k).le) (tent_nonneg k y)

lemma term_le (k y) : term k y ≤ (1 / 2 : ℝ) ^ k := by
  unfold term
  have h1 : (1 / 2 : ℝ) ^ k / B k ≤ (1 / 2) ^ k := div_le_self (by positivity) (B_ge k)
  calc _ ≤ (1 / 2 : ℝ) ^ k / B k * 1 :=
        mul_le_mul_of_nonneg_left (tent_le k y) (div_nonneg (by positivity) (B_pos k).le)
    _ ≤ _ := by linarith

lemma geo : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma term_summable (y) : Summable fun k => term k y :=
  Summable.of_nonneg_of_le (fun k => term_nonneg k y) (fun k => term_le k y) geo

lemma tent_lip (k x y) : |tent k x - tent k y| ≤ 2 * |x - y| := by
  unfold tent
  have h1 := abs_max_sub_max_le_abs (min 1 (2 - 2 * |x / B k - 3 / 2|))
    (min 1 (2 - 2 * |y / B k - 3 / 2|)) 0
  rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at h1
  have h2 := abs_min_sub_min_le_max 1 (2 - 2 * |x / B k - 3 / 2|) 1 (2 - 2 * |y / B k - 3 / 2|)
  have h3 : |(2 - 2 * |x / B k - 3 / 2|) - (2 - 2 * |y / B k - 3 / 2|)| ≤ 2 * |x - y| := by
    have a := abs_abs_sub_abs_le_abs_sub (y / B k - 3 / 2) (x / B k - 3 / 2)
    have b : |(y / B k - 3 / 2) - (x / B k - 3 / 2)| ≤ |x - y| := by
      have : (y / B k - 3 / 2) - (x / B k - 3 / 2) = (y - x) / B k := by ring
      rw [this, abs_div, abs_of_pos (B_pos k), abs_sub_comm]
      exact div_le_self (abs_nonneg _) (B_ge k)
    have c : (2 - 2 * |x / B k - 3 / 2|) - (2 - 2 * |y / B k - 3 / 2|)
        = 2 * (|y / B k - 3 / 2| - |x / B k - 3 / 2|) := by ring
    rw [c, abs_mul, abs_two]; linarith
  refine h1.trans (h2.trans (max_le (by simp) h3))

lemma sum_lip (x y) : |∑' k, term k x - ∑' k, term k y| ≤ 4 * |x - y| := by
  rw [← (term_summable x).tsum_sub (term_summable y)]
  have hb : ∀ k, |term k x - term k y| ≤ (1 / 2 : ℝ) ^ k * (2 * |x - y|) := by
    intro k
    unfold term
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg (by positivity) (B_pos k).le)]
    exact mul_le_mul (div_le_self (by positivity) (B_ge k)) (tent_lip k x y) (abs_nonneg _)
      (by positivity)
  have hs := geo.mul_right (2 * |x - y|)
  have := tsum_of_norm_bounded (f := fun k => term k x - term k y) hs.hasSum hb
  rw [tsum_mul_right, tsum_geometric_two] at this
  rw [Real.norm_eq_abs] at this
  linarith

lemma w_pos {y : ℝ} (hy : 0 < y) : 0 < w y := by
  have : 0 ≤ ∑' k, term k y := tsum_nonneg fun k => term_nonneg k y
  unfold w; positivity

lemma vol_sq {y : ℝ} (hy : 0 < y) : vol y ^ 2 = y / w y :=
  Real.sq_sqrt (div_pos hy (w_pos hy)).le

lemma vol_pos {y : ℝ} (hy : 0 < y) : 0 < vol y := Real.sqrt_pos.mpr (div_pos hy (w_pos hy))

/-- `σ` is Lipschitz on every `[a,b]` with `0 < a`. -/
lemma vol_lip (a b : ℝ) (ha : 0 < a) :
    ∃ C, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |vol x - vol y| ≤ C * |x - y| := by
  -- `σ² = y³ / (1 + y² S(y))`, bounded away from zero on `[a,b]`
  by_cases hab : a ≤ b
  swap
  · exact ⟨0, fun x hx => absurd (hx.1.trans hx.2) hab⟩
  have hb : 0 < b := ha.trans_le hab
  let S : ℝ → ℝ := fun y => ∑' k, term k y
  have S0 : ∀ y, 0 ≤ S y := fun y => tsum_nonneg fun k => term_nonneg k y
  have S2 : ∀ y, S y ≤ 2 := fun y => by
    have := (term_summable y).tsum_le_tsum (fun k => term_le k y) geo
    rwa [tsum_geometric_two] at this
  have form : ∀ y, 0 < y → vol y ^ 2 = y ^ 3 / (1 + y ^ 2 * S y) := fun y hy => by
    rw [vol_sq hy]
    have h1 : w y = (1 + y ^ 2 * S y) / y ^ 2 := by
      show (y ^ 2)⁻¹ + S y = _
      field_simp
    have := S0 y
    rw [h1]; field_simp
  let c : ℝ := √(a ^ 3 / (1 + b ^ 2 * 2))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have low : ∀ y ∈ Icc a b, c ≤ vol y := fun y hy => by
    have hy0 := ha.trans_le hy.1
    rw [← Real.sqrt_sq (vol_pos hy0).le, form y hy0]
    apply Real.sqrt_le_sqrt
    have := S0 y
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ ha.le hy.1 3) (by positivity)
    have h1 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    nlinarith [S2 y, sq_nonneg b]
  let K : ℝ := 3 * b ^ 2 + 2 * (b ^ 4) + 4 * b ^ 5
  refine ⟨K / (2 * c), fun x hx y hy => ?_⟩
  have hx0 := ha.trans_le hx.1
  have hy0 := ha.trans_le hy.1
  have sqd : |vol x ^ 2 - vol y ^ 2| ≤ K * |x - y| := by
    rw [form x hx0, form y hy0]
    have hX : 1 ≤ 1 + x ^ 2 * S x := by nlinarith [mul_nonneg (sq_nonneg x) (S0 x)]
    have hZ : 1 ≤ 1 + y ^ 2 * S y := by nlinarith [mul_nonneg (sq_nonneg y) (S0 y)]
    have num : x ^ 3 / (1 + x ^ 2 * S x) - y ^ 3 / (1 + y ^ 2 * S y)
        = ((x - y) * (x ^ 2 + x * y + y ^ 2) + x ^ 2 * y ^ 2 * ((x - y) * S y)
            + x ^ 2 * y ^ 2 * (y * (S y - S x)))
          / ((1 + x ^ 2 * S x) * (1 + y ^ 2 * S y)) := by
      rw [div_sub_div _ _ (by linarith) (by linarith)]
      congr 1; ring
    rw [num, abs_div, abs_of_pos (a := (1 + x ^ 2 * S x) * (1 + y ^ 2 * S y)) (by positivity)]
    refine (div_le_self (abs_nonneg _) (by nlinarith)).trans ?_
    have hxb : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx0.le hx.2 2
    have hyb : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
    have hxy : x * y ≤ b ^ 2 := by nlinarith [hx.2, hy.2]
    have hq : x ^ 2 * y ^ 2 ≤ b ^ 4 := by
      calc x ^ 2 * y ^ 2 ≤ b ^ 2 * b ^ 2 := mul_le_mul hxb hyb (by positivity) (by positivity)
        _ = b ^ 4 := by ring
    have t1 : |(x - y) * (x ^ 2 + x * y + y ^ 2)| ≤ 3 * b ^ 2 * |x - y| := by
      rw [abs_mul, abs_of_pos (a := x ^ 2 + x * y + y ^ 2) (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have t2 : |x ^ 2 * y ^ 2 * ((x - y) * S y)| ≤ 2 * b ^ 4 * |x - y| := by
      rw [abs_mul, abs_of_pos (a := x ^ 2 * y ^ 2) (by positivity), abs_mul, abs_of_nonneg (S0 y)]
      calc _ ≤ b ^ 4 * (|x - y| * 2) := mul_le_mul hq
            (mul_le_mul_of_nonneg_left (S2 y) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (S0 y)) (by positivity)
        _ = _ := by ring
    have t3 : |x ^ 2 * y ^ 2 * (y * (S y - S x))| ≤ 4 * b ^ 5 * |x - y| := by
      rw [abs_mul, abs_of_pos (a := x ^ 2 * y ^ 2) (by positivity), abs_mul, abs_of_pos hy0]
      have l := sum_lip y x
      rw [abs_sub_comm y x] at l
      calc _ ≤ b ^ 4 * (b * (4 * |x - y|)) := mul_le_mul hq
            (mul_le_mul hy.2 l (abs_nonneg _) hb.le) (by positivity) (by positivity)
        _ = _ := by ring
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((x - y) * (x ^ 2 + x * y + y ^ 2)) (x ^ 2 * y ^ 2 * ((x - y) * S y))
    show _ ≤ (3 * b ^ 2 + 2 * (b ^ 4) + 4 * b ^ 5) * |x - y|
    linarith
  have fac : vol x ^ 2 - vol y ^ 2 = (vol x - vol y) * (vol x + vol y) := by ring
  rw [fac, abs_mul] at sqd
  have hsum : 2 * c ≤ |vol x + vol y| := by
    rw [abs_of_pos (add_pos (vol_pos hx0) (vol_pos hy0))]; linarith [low x hx, low y hy]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans sqd

lemma vol_cont : ContinuousOn vol (Ioi 0) := by
  intro x hx
  have hx : 0 < x := hx
  obtain ⟨C, hC⟩ := vol_lip (x / 2) (2 * x) (by linarith)
  have hC' : LipschitzOnWith (Real.toNNReal C) vol (Icc (x / 2) (2 * x)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, Real.dist_eq]
      exact (hC a ha b hb).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (abs_nonneg _))
  exact (hC'.continuousOn.continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

/-! ### Infinity is an entrance boundary: `∫₁^∞ y/σ(y)² dy < ∞` -/

lemma tent_cont (k) : Continuous (tent k) := by unfold tent; fun_prop
lemma term_cont (k) : Continuous (term k) := continuous_const.mul (tent_cont k)

lemma term_lint (k) : ∫⁻ y, ENNReal.ofReal (term k y) ≤ ENNReal.ofReal (3 * (1 / 2) ^ k) := by
  have hB := B_pos k
  have hle : ∀ y, ENNReal.ofReal (term k y)
      ≤ (Icc 0 (3 * B k)).indicator (fun _ => ENNReal.ofReal ((1 / 2) ^ k / B k)) y := by
    intro y
    by_cases h : y ∈ Icc 0 (3 * B k)
    · rw [indicator_of_mem h]
      apply ENNReal.ofReal_le_ofReal
      unfold term
      exact mul_le_of_le_one_right (div_nonneg (by positivity) hB.le) (tent_le k y)
    · rw [indicator_of_notMem h]
      have h2 : 1 ≤ |y / B k - 3 / 2| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · have : y / B k < 0 := div_neg_of_neg_of_pos h hB
          rw [abs_of_neg (by linarith)]; linarith
        · have : 3 < y / B k := by rwa [lt_div_iff₀ hB]
          rw [abs_of_pos (by linarith)]; linarith
      have : tent k y = 0 := by
        unfold tent
        exact max_eq_left ((min_le_right _ _).trans (by linarith))
      simp [term, this]
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (div_nonneg (by positivity) hB.le)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq; field_simp; ring

lemma vol_int : IntegrableOn (fun y => y / vol y ^ 2) (Ioi 1) := by
  have h1 : IntegrableOn (fun y : ℝ => (y ^ 2)⁻¹) (Ioi 1) := by
    have := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := (1 : ℝ)) one_pos
    refine this.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy : (0 : ℝ) < y := lt_trans one_pos hy
    show y ^ (-2 : ℝ) = (y ^ 2)⁻¹
    rw [Real.rpow_neg hy.le]; norm_cast
  have h2 : Integrable (fun y => ∑' k, term k y) := by
    have hS : Continuous fun y => ∑' k, term k y :=
      continuous_tsum term_cont geo fun k y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg k y)]; exact term_le k y
    refine ⟨hS.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun y => tsum_nonneg fun k => term_nonneg k y)]
    calc ∫⁻ y, ENNReal.ofReal (∑' k, term k y) = ∫⁻ y, ∑' k, ENNReal.ofReal (term k y) := by
          congr 1; ext y
          exact ENNReal.ofReal_tsum_of_nonneg (fun k => term_nonneg k y) (term_summable y)
      _ = ∑' k, ∫⁻ y, ENNReal.ofReal (term k y) :=
          lintegral_tsum fun k => (term_cont k).measurable.ennreal_ofReal.aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (3 * (1 / 2) ^ k) := tsum_le_tsum term_lint
      _ = ENNReal.ofReal (∑' k : ℕ, 3 * (1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (geo.mul_left 3)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  refine (h1.add h2.integrableOn).congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy : (0 : ℝ) < y := lt_trans one_pos hy
  have := w_pos hy
  show w y = y / vol y ^ 2
  rw [vol_sq hy]; field_simp

/-- On the band `[B k, 2 B k]` the volatility is held down. -/
lemma vol_band (k) : ∀ x ∈ Icc (B k) (2 * B k), vol x ^ 2 ≤ (2 * 2 ^ k) * B k ^ 2 := by
  intro x hx
  have hB := B_pos k
  have hx0 : 0 < x := hB.trans_le hx.1
  have ht : tent k x = 1 := by
    unfold tent
    have a1 : 1 ≤ x / B k := by rw [le_div_iff₀ hB]; linarith [hx.1]
    have a2 : x / B k ≤ 2 := by rw [div_le_iff₀ hB]; exact hx.2
    have : |x / B k - 3 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    rw [min_eq_left (by linarith)]; norm_num
  have h1 : (1 / 2 : ℝ) ^ k / B k ≤ w x := by
    have := (term_summable x).le_tsum k (fun j _ => term_nonneg j x)
    have h2 : term k x = (1 / 2 : ℝ) ^ k / B k := by unfold term; rw [ht, mul_one]
    unfold w
    have : 0 ≤ (x ^ 2)⁻¹ := by positivity
    linarith
  rw [vol_sq hx0]
  calc x / w x ≤ (2 * B k) / ((1 / 2 : ℝ) ^ k / B k) :=
        div_le_div₀ (by positivity) hx.2 (by positivity) h1
    _ = _ := by rw [one_div, inv_pow]; field_simp

lemma grow (T : ℝ) : Tendsto (fun k => B k * Real.exp (-(19 * (2 * 2 ^ k)) * T)) atTop atTop := by
  have e : ∀ k, B k * Real.exp (-(19 * (2 * 2 ^ k)) * T)
      = Real.exp (2 ^ k * (2 ^ k * Real.log 2 - 38 * T)) := by
    intro k
    have : B k = Real.exp (4 ^ k * Real.log 2) := by
      unfold B
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos]
      norm_cast
    rw [this, ← Real.exp_add]
    congr 1
    have : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [this]; ring
  simp_rw [e]
  have p : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  apply Real.tendsto_exp_atTop.comp
  apply p.atTop_mul_atTop₀
  exact tendsto_atTop_add_const_right _ _ (p.atTop_mul_const (Real.log_pos (by norm_num)))

/-- **The forward value at infinity can be infinite.** There is a volatility `σ`, positive and
locally Lipschitz on `(0,∞)`, with `∫₁^∞ y/σ(y)² dy < ∞` (so the price is a strict local
martingale), such that at every date `T > 0` the expected price is unbounded in the starting
price: for every bound `C` there is a start `y` from which every solution has `E_y[Y_T] ≥ C`. -/
theorem forward_value_infinite :
    ∃ σ : ℝ → ℝ, (∀ y, 0 < y → 0 < σ y) ∧
      (∀ a b, 0 < a → ∃ C, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |σ x - σ y| ≤ C * |x - y|) ∧
      IntegrableOn (fun y => y / σ y ^ 2) (Ioi 1) ∧
      ∀ T, 0 < T → ∀ C : ℝ, ∃ y, 0 < y ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ → Ω → ℝ),
          Solves σ y P Y → ENNReal.ofReal C ≤ ∫⁻ ω, ENNReal.ofReal (Y T ω) ∂P := by
  refine ⟨vol, fun y hy => vol_pos hy, vol_lip, vol_int, fun T hT C => ?_⟩
  obtain ⟨k, hk⟩ := ((grow T).eventually_ge_atTop C).exists
  refine ⟨3 / 2 * B k, by have := B_pos k; positivity, fun Ω _ P Y hY => ?_⟩
  exact (ENNReal.ofReal_le_ofReal hk).trans (band vol_cont (B_pos k) (vol_band k) hY hT.le)

end ForwardValue

#print axioms ForwardValue.forward_value_infinite
