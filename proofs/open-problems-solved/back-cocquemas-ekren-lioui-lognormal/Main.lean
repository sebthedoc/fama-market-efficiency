import Mathlib

/-!
K. Back, F. Cocquemas, I. Ekren and A. Lioui, "Optimal Transport and Risk Aversion in Kyle's Model
of Informed Trading", arXiv:2006.09518v3, PDF p. 39: "we have been unable to verify that the
non-truncated model satisfies the assumptions of Theorem 4.1."  It does not.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BCEL

/-- A path that stands at `2H` at time `s` and stays near on average makes the integral large. -/
theorem path_bound {b : ℝ → ℝ} (hb : Continuous b) {l s H : ℝ} (hl : 0 < l) (hs : 0 < s)
    (h1 : 2 * H ≤ b s) (h2 : |∫ t in s..(2*s), (b t - b s)| ≤ s * H) :
    s * Real.exp (l * H) ≤ ∫ t in (0:ℝ)..(3*s), Real.exp (l * b t) := by
  have ce : Continuous fun t => Real.exp (l * b t) := by fun_prop
  have i1 : ∫ t in s..(2*s), Real.exp (l * b t) ≤ ∫ t in (0:ℝ)..(3*s), Real.exp (l * b t) := by
    apply intervalIntegral.integral_mono_interval hs.le (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    · exact ce.intervalIntegrable _ _
  refine le_trans ?_ i1
  have i2 : ∫ t in s..(2*s), Real.exp (l*H) * ((1 + l*(b s - H)) + l * (b t - b s)) ≤
      ∫ t in s..(2*s), Real.exp (l * b t) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact ce.intervalIntegrable _ _
    · intro t _
      have e : Real.exp (l * b t) = Real.exp (l*H) * Real.exp (l*(b t - H)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have := Real.add_one_le_exp (l*(b t - H))
      linarith
  refine le_trans ?_ i2
  have cb : IntervalIntegrable (fun t => b t - b s) volume s (2*s) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by simp) (cb.const_mul l),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have h3 := (abs_le.1 h2).1
  rw [mul_comm s]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have h4 := mul_le_mul_of_nonneg_left h3 hl.le
  have h5 := mul_nonneg (mul_nonneg hs.le hl.le) (sub_nonneg.2 h1)
  simp only [smul_eq_mul]
  linarith

/-- A lower bound for the mass a centred normal law gives to an interval of length one. -/
theorem gaussian_Icc {v : ℝ≥0} (hv : v ≠ 0) {x R : ℝ} (h1 : -R ≤ x) (h2 : x + 1 ≤ R) :
    ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(R^2) / (2*v))) ≤
      gaussianReal 0 v (Icc x (x+1)) := by
  rw [gaussianReal_apply 0 hv]
  have hv' : (0:ℝ) < v := by positivity
  calc _ = ∫⁻ _y in Icc x (x+1),
        ENNReal.ofReal ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(R^2) / (2*v))) := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro y hy
      unfold gaussianPDF
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal_def]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (y - 0)^2 ≤ R^2 := by
        rw [sub_zero]; exact sq_le_sq' (by linarith [hy.1]) (by linarith [hy.2])
      linarith

/-- Mean absolute value of a centred normal variable: a rough bound. -/
theorem gaussian_abs (v : ℝ≥0) :
    ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 v) ≤ ENNReal.ofReal (1 + v) := by
  have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have i2 : Integrable (fun x : ℝ => x^2) (gaussianReal 0 v) := h2.integrable_sq
  have i1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := h2.integrable (by norm_num)
  have e2 : ∫ x, x^2 ∂(gaussianReal 0 v) = v := by
    have := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_sub h2] at this
    simpa using this
  rw [← ofReal_integral_norm_eq_lintegral_eNorm i1]
  apply ENNReal.ofReal_le_ofReal
  calc ∫ x, ‖x‖ ∂(gaussianReal 0 v) ≤ ∫ x, (1 + x^2) ∂(gaussianReal 0 v) := by
        apply integral_mono i1.norm ((integrable_const 1).add i2)
        intro x
        show ‖x‖ ≤ 1 + x^2
        rw [Real.norm_eq_abs]
        nlinarith [sq_nonneg (|x| - 1), sq_abs x, abs_nonneg x]
    _ = 1 + v := by rw [integral_add (integrable_const 1) i2, e2]; simp

/-- Double exponential growth beats the Gaussian cost. -/
theorem growth {c l s k : ℝ} (hc : 0 < c) (hl : 0 < l) (hs : 0 < s) (hk : 0 < k) (M H₀ : ℝ) :
    ∃ H, H₀ ≤ H ∧ M ≤ k * Real.exp (c * (s * Real.exp (l*H)) - (3*H+2)^2 / s) := by
  have t1 : Tendsto (fun H : ℝ => Real.exp (l*H) / H^2) atTop atTop := by
    have := tendsto_exp_mul_div_rpow_atTop 2 l hl
    refine this.congr' ?_
    filter_upwards with H; norm_num
  have t2 : Tendsto (fun H : ℝ => H) atTop atTop := tendsto_id
  obtain ⟨H, h1, h2, h3, h4⟩ := ((t1.eventually_ge_atTop ((25/s + 1)/(c*s))).and
    ((t2.eventually_ge_atTop H₀).and ((t2.eventually_ge_atTop 1).and
      (t2.eventually_ge_atTop (M/k))))).exists
  refine ⟨H, h2, ?_⟩
  have hH2 : 0 < H^2 := by positivity
  rw [div_le_div_iff₀ (by positivity) hH2] at h1
  have h5 : (3*H+2)^2/s ≤ 25/s*H^2 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  have h6 : H ≤ c * (s * Real.exp (l*H)) - (3*H+2)^2 / s := by nlinarith
  have h7 : M/k ≤ Real.exp (c * (s * Real.exp (l*H)) - (3*H+2)^2 / s) := by
    linarith [Real.add_one_le_exp (c * (s * Real.exp (l*H)) - (3*H+2)^2 / s)]
  rw [div_le_iff₀ hk] at h7
  linarith

end BCEL

namespace BCEL

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- First and last condition: `B_s - B_0` in `[2H, 2H+1]`, `B_{3s} - B_{2s}` in
`[-(3H+2), -(3H+2)+1]`. -/
def ends (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (H : ℝ) : Set Ω :=
  {ω | B s ω - B 0 ω ∈ Icc (2*H) (2*H+1)} ∩
    {ω | B (3*s) ω - B (2*s) ω ∈ Icc (-(3*H+2)) (-(3*H+2)+1)}

theorem ends_meas (hm : ∀ t, Measurable (B t)) (s : ℝ≥0) (H : ℝ) :
    MeasurableSet (ends B s H) :=
  (((hm s).sub (hm 0)) measurableSet_Icc).inter (((hm (3*s)).sub (hm (2*s))) measurableSet_Icc)

omit [IsProbabilityMeasure P] in
theorem indep_mid (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {s t : ℝ≥0}
    (h1 : s ≤ t) (h2 : t ≤ 2*s) :
    IndepFun (fun ω => (B s ω - B 0 ω, B (3*s) ω - B (2*s) ω)) (fun ω => B t ω - B s ω) P := by
  have mono : Monotone (![0, s, t, 2*s, 3*s] : Fin 5 → ℝ≥0) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact zero_le
    · exact h1
    · exact h2
    · show 2*s ≤ 3*s
      gcongr; norm_num
  have h := hB.hasIndepIncrements 4 ![0, s, t, 2*s, 3*s] mono
  exact h.indepFun_prodMk (fun i => (hm _).sub (hm _)) 0 3 1 (by decide) (by decide)

omit [IsProbabilityMeasure P] in
/-- The middle increment under the two end conditions. -/
theorem mid_lintegral (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {s t : ℝ≥0}
    (h1 : s ≤ t) (h2 : t ≤ 2*s) (H : ℝ) :
    ∫⁻ ω in ends B s H, ‖B t ω - B s ω‖ₑ ∂P ≤ P (ends B s H) * ENNReal.ofReal (1 + s) := by
  have hi := indep_mid hB hm h1 h2
  let S : Set (ℝ × ℝ) := Icc (2*H) (2*H+1) ×ˢ Icc (-(3*H+2)) (-(3*H+2)+1)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hf : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have hg : Measurable (fun x : ℝ => ‖x‖ₑ) := measurable_eNorm
  have hi' := hi.comp hf hg
  have hme := ends_meas hm s H
  have e1 : ∀ ω, (S.indicator (fun _ => (1:ℝ≥0∞)) ∘
      fun ω => (B s ω - B 0 ω, B (3*s) ω - B (2*s) ω)) ω = (ends B s H).indicator 1 ω := by
    intro ω
    have hiff : ((B s ω - B 0 ω, B (3*s) ω - B (2*s) ω) ∈ S) ↔ ω ∈ ends B s H := Iff.rfl
    show S.indicator (fun _ => (1:ℝ≥0∞)) (B s ω - B 0 ω, B (3*s) ω - B (2*s) ω) = _
    by_cases h : ω ∈ ends B s H
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hiff.1 h'))]
  have e2 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((hf.comp
      (((hm s).sub (hm 0)).prodMk ((hm (3*s)).sub (hm (2*s))))).aemeasurable)
    ((hg.comp ((hm t).sub (hm s))).aemeasurable) hi'
  have e3 : ∫⁻ ω in ends B s H, ‖B t ω - B s ω‖ₑ ∂P =
      ∫⁻ ω, (ends B s H).indicator 1 ω * ‖B t ω - B s ω‖ₑ ∂P := by
    rw [← lintegral_indicator hme]
    apply lintegral_congr
    intro ω
    by_cases h : ω ∈ ends B s H <;> simp [h]
  have e4 : ∫⁻ ω, ‖B t ω - B s ω‖ₑ ∂P ≤ ENNReal.ofReal (1 + s) := by
    have hl := hB.hasLaw_sub t s
    have : ∫⁻ ω, ‖B t ω - B s ω‖ₑ ∂P = ∫⁻ x, ‖x‖ₑ ∂(gaussianReal 0 (nndist t.1 s.1)) := by
      rw [← hl.map_eq, lintegral_map measurable_eNorm ((hm t).sub (hm s))]; rfl
    rw [this]
    refine (gaussian_abs _).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1' : (s:ℝ) ≤ t := h1
    have h2' : (t:ℝ) ≤ 2*s := by exact_mod_cast h2
    have : ((nndist t.1 s.1 : ℝ≥0) : ℝ) = |(t:ℝ) - s| := by rw [coe_nndist, Real.dist_eq]; rfl
    rw [this, abs_of_nonneg (by linarith)]; linarith
  rw [e3]
  calc _ = ∫⁻ ω, (S.indicator (fun _ => (1:ℝ≥0∞)) ∘
      fun ω => (B s ω - B 0 ω, B (3*s) ω - B (2*s) ω)) ω * ((fun x : ℝ => ‖x‖ₑ) ∘
        fun ω => B t ω - B s ω) ω ∂P := by
        apply lintegral_congr; intro ω; rw [e1]; rfl
    _ = (∫⁻ ω, (ends B s H).indicator 1 ω ∂P) * ∫⁻ ω, ‖B t ω - B s ω‖ₑ ∂P := by
        exact e2.trans (congrArg (· * _) (lintegral_congr e1))
    _ ≤ _ := by
        rw [lintegral_indicator_one hme]; gcongr

omit [IsProbabilityMeasure P] in
/-- The mass of the two end conditions. -/
theorem ends_mass (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t)) {s : ℝ≥0}
    (hs : 0 < s) {H : ℝ} (hH : 0 ≤ H) :
    ENNReal.ofReal (((√(2 * Real.pi * s))⁻¹)^2 * Real.exp (-((3*H+2)^2 / s))) ≤
      P (ends B s H) := by
  have mono : Monotone (![0, s, 2*s, 3*s] : Fin 4 → ℝ≥0) := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    · exact zero_le
    · show s ≤ 2*s
      exact le_mul_of_one_le_left zero_le (by norm_num)
    · show 2*s ≤ 3*s
      gcongr; norm_num
  have h := hB.hasIndepIncrements 3 ![0, s, 2*s, 3*s] mono
  have hi : IndepFun (fun ω => B s ω - B 0 ω) (fun ω => B (3*s) ω - B (2*s) ω) P :=
    h.indepFun (i := 0) (j := 2) (by decide)
  have e := hi.measure_inter_preimage_eq_mul (Icc (2*H) (2*H+1))
    (Icc (-(3*H+2)) (-(3*H+2)+1)) measurableSet_Icc measurableSet_Icc
  have l1 := hB.hasLaw_sub s 0
  have l2 := hB.hasLaw_sub (3*s) (2*s)
  have n1 : nndist s.1 (0:ℝ≥0).1 = s := by
    apply NNReal.eq; rw [coe_nndist, Real.dist_eq]; simp
  have n2 : nndist (3*s : ℝ≥0).1 (2*s : ℝ≥0).1 = s := by
    apply NNReal.eq; rw [coe_nndist, Real.dist_eq]
    have : ((3*s : ℝ≥0) : ℝ) - ((2*s : ℝ≥0) : ℝ) = s := by push_cast; ring
    show |((3*s : ℝ≥0) : ℝ) - ((2*s : ℝ≥0) : ℝ)| = s
    rw [this]; exact abs_of_nonneg (NNReal.coe_nonneg s)
  rw [n1] at l1
  rw [n2] at l2
  have p1 : P ((fun ω => B s ω - B 0 ω) ⁻¹' Icc (2*H) (2*H+1)) =
      gaussianReal 0 s (Icc (2*H) (2*H+1)) := by
    rw [← l1.map_eq, Measure.map_apply ((hm s).sub (hm 0)) measurableSet_Icc]; rfl
  have p2 : P ((fun ω => B (3*s) ω - B (2*s) ω) ⁻¹' Icc (-(3*H+2)) (-(3*H+2)+1)) =
      gaussianReal 0 s (Icc (-(3*H+2)) (-(3*H+2)+1)) := by
    rw [← l2.map_eq, Measure.map_apply ((hm (3*s)).sub (hm (2*s))) measurableSet_Icc]; rfl
  have g1 := gaussian_Icc hs.ne' (x := 2*H) (R := 3*H+2) (by linarith) (by linarith)
  have g2 := gaussian_Icc hs.ne' (x := -(3*H+2)) (R := 3*H+2) (le_refl _) (by linarith)
  have : P (ends B s H) = _ := e
  rw [this, p1, p2]
  refine le_trans (le_of_eq ?_) (mul_le_mul' g1 g2)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have : Real.exp (-((3*H+2)^2 / s)) =
      Real.exp (-((3*H+2)^2) / (2*s)) * Real.exp (-((3*H+2)^2) / (2*s)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [this]; ring

/-- The good event: ends fixed, and in the middle third the path stays near `B_s`. -/
def good (B : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (H : ℝ) : Set Ω :=
  ends B s H ∩ {ω | |∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B s ω)| ≤ s * H} ∩
    {ω | |B (2*s) ω - B s ω| ≤ H}

theorem joint_meas (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (s : ℝ≥0) : Measurable fun q : ℝ × Ω => B q.1.toNNReal q.2 - B s q.2 := by
  have := measurable_uncurry_of_continuous_of_measurable hc hm
  exact (this.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).sub
    ((hm s).comp measurable_snd)

theorem avg_meas (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (s : ℝ≥0) :
    Measurable fun ω => ∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B s ω) := by
  have hle : (s:ℝ) ≤ 2*s := by linarith [NNReal.coe_nonneg s]
  have : (fun ω => ∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B s ω)) =
      fun ω => ∫ t in Ioc (s:ℝ) (2*s), (B t.toNNReal ω - B s ω) :=
    funext fun ω => intervalIntegral.integral_of_le hle
  rw [this]
  have h2 : StronglyMeasurable fun q : Ω × ℝ => B q.2.toNNReal q.1 - B s q.1 :=
    ((joint_meas hm hc s).comp measurable_swap).stronglyMeasurable
  exact h2.integral_prod_right'.measurable

theorem good_meas (hm : ∀ t, Measurable (B t)) (hc : ∀ ω, Continuous fun t => B t ω)
    (s : ℝ≥0) (H : ℝ) : MeasurableSet (good B s H) :=
  ((ends_meas hm s H).inter
    (measurableSet_le (measurable_norm.comp (avg_meas hm hc s)) measurable_const)).inter
    (measurableSet_le (measurable_norm.comp ((hm (2*s)).sub (hm s))) measurable_const)

/-- For large `H` the good event has at least half the mass of its end conditions. -/
theorem good_mass (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : 0 < s) {H : ℝ}
    (hH : 4 * (1 + (s:ℝ)) ≤ H) :
    P (ends B s H) ≤ 2 * P (good B s H) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hH0 : 0 < H := by linarith
  have hme := ends_meas hm s H
  have hu := joint_meas hm hc s
  set p := P (ends B s H) with hp
  have hpf : p ≠ ∞ := measure_ne_top _ _
  set V : Ω → ℝ := fun ω => ∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B s ω) with hV
  have hVe : ∀ ω, V ω = ∫ t in Ioc (s:ℝ) (2*s), (B t.toNNReal ω - B s ω) := fun ω =>
    intervalIntegral.integral_of_le (by linarith)
  have hVm : Measurable V := avg_meas hm hc s
  -- Markov for the time average
  have b1 : ∫⁻ ω in ends B s H, ‖V ω‖ₑ ∂P ≤ ENNReal.ofReal s * (p * ENNReal.ofReal (1+s)) := by
    calc _ ≤ ∫⁻ ω in ends B s H, (∫⁻ t in Ioc (s:ℝ) (2*s), ‖B t.toNNReal ω - B s ω‖ₑ ∂volume) ∂P := by
          apply lintegral_mono; intro ω
          show ‖V ω‖ₑ ≤ _
          rw [hVe]; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t in Ioc (s:ℝ) (2*s), (∫⁻ ω in ends B s H, ‖B t.toNNReal ω - B s ω‖ₑ ∂P) ∂volume := by
          apply lintegral_lintegral_swap
          exact (measurable_eNorm.comp (hu.comp measurable_swap)).aemeasurable
      _ ≤ ∫⁻ _t in Ioc (s:ℝ) (2*s), p * ENNReal.ofReal (1+s) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          apply mid_lintegral hB hm
          · exact NNReal.le_toNNReal_of_coe_le ht.1.le
          · rw [Real.toNNReal_le_iff_le_coe]; exact_mod_cast ht.2
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm]; congr 2; ring
  have b2 := mid_lintegral hB hm (s := s) (t := 2*s)
    (le_mul_of_one_le_left zero_le (by norm_num)) le_rfl H
  have m1 : P (ends B s H ∩ {ω | ENNReal.ofReal (s*H) ≤ ‖V ω‖ₑ}) ≤ p/4 := by
    have h := meas_ge_le_lintegral_div (μ := P.restrict (ends B s H)) (f := fun ω => ‖V ω‖ₑ)
      (measurable_eNorm.comp hVm).aemeasurable
      (ε := ENNReal.ofReal (s*H)) (ENNReal.ofReal_pos.2 (mul_pos hs' hH0)).ne' ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' hme, inter_comm] at h
    refine h.trans ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (mul_pos hs' hH0)).ne' ENNReal.ofReal_ne_top]
    refine b1.trans ?_
    have : p/4 * ENNReal.ofReal (s*H) = p * ENNReal.ofReal (s*H/4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      simp only [ENNReal.ofReal_ofNat]; ring
    rw [this, mul_left_comm, ← ENNReal.ofReal_mul hs'.le]
    gcongr
    nlinarith
  have m2 : P (ends B s H ∩ {ω | ENNReal.ofReal H ≤ ‖B (2*s) ω - B s ω‖ₑ}) ≤ p/4 := by
    have h := meas_ge_le_lintegral_div (μ := P.restrict (ends B s H))
      (f := fun ω => ‖B (2*s) ω - B s ω‖ₑ)
      (measurable_eNorm.comp ((hm (2*s)).sub (hm s))).aemeasurable
      (ε := ENNReal.ofReal H) (ENNReal.ofReal_pos.2 hH0).ne' ENNReal.ofReal_ne_top
    rw [Measure.restrict_apply' hme, inter_comm] at h
    refine h.trans ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hH0).ne' ENNReal.ofReal_ne_top]
    refine b2.trans ?_
    have : p/4 * ENNReal.ofReal H = p * ENNReal.ofReal (H/4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      simp only [ENNReal.ofReal_ofNat]; ring
    rw [this]
    gcongr
    linarith
  have cover : ends B s H ⊆ good B s H ∪
      ((ends B s H ∩ {ω | ENNReal.ofReal (s*H) ≤ ‖V ω‖ₑ}) ∪
        (ends B s H ∩ {ω | ENNReal.ofReal H ≤ ‖B (2*s) ω - B s ω‖ₑ})) := by
    intro ω h
    by_cases h1 : |V ω| ≤ s*H
    · by_cases h2 : |B (2*s) ω - B s ω| ≤ H
      · exact Or.inl ⟨⟨h, h1⟩, h2⟩
      · refine Or.inr (Or.inr ⟨h, ?_⟩)
        show ENNReal.ofReal H ≤ ‖B (2*s) ω - B s ω‖ₑ
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (not_le.1 h2).le
    · refine Or.inr (Or.inl ⟨h, ?_⟩)
      show ENNReal.ofReal (s*H) ≤ ‖V ω‖ₑ
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (not_le.1 h1).le
  have total : p ≤ P (good B s H) + p/2 := by
    calc p ≤ _ := measure_mono cover
      _ ≤ P (good B s H) + (p/4 + p/4) := by
          refine (measure_union_le _ _).trans ?_
          gcongr
          exact (measure_union_le _ _).trans (add_le_add m1 m2)
      _ = _ := by
          congr 1
          rw [← ENNReal.add_div, ← two_mul, show (4:ℝ≥0∞) = 2*2 by norm_num,
            ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  have half : p/2 ≤ P (good B s H) := by
    have h3 : p/2 + p/2 ≤ P (good B s H) + p/2 := by rwa [ENNReal.add_halves]
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hpf (by norm_num))).1 h3
  calc p = 2 * (p/2) := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    _ ≤ _ := by gcongr

end BCEL

namespace BCEL

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ}

/-- `exp (c ∫ e^{l B})` has infinite mean, even on the event that the path ends below zero. -/
theorem exp_functional_top (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) {s : ℝ≥0} (hs : 0 < s) {c l : ℝ} (hc0 : 0 < c)
    (hl : 0 < l) :
    ∫⁻ ω, {ω | B (3*s) ω ≤ 0}.indicator (fun ω => ENNReal.ofReal
      (Real.exp (c * ∫ t in (0:ℝ)..(3*s), Real.exp (l * B t.toNNReal ω)))) ω ∂P = ∞ := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  have hk : 0 < (1/2) * ((√(2 * Real.pi * s))⁻¹)^2 := by positivity
  obtain ⟨H, h1, h2⟩ := growth hc0 hl hs' hk r (4 * (1 + (s:ℝ)))
  have hH0 : 0 ≤ H := by linarith
  have m1 := ends_mass hB hm hs hH0
  have m2 := good_mass hB hm hc hs h1
  set F := Real.exp (c * (s * Real.exp (l*H))) with hF
  have hFp : 0 < F := Real.exp_pos _
  have lower : ENNReal.ofReal F * P (good B s H) ≤
      ∫⁻ ω, {ω | B (3*s) ω ≤ 0}.indicator (fun ω => ENNReal.ofReal
      (Real.exp (c * ∫ t in (0:ℝ)..(3*s), Real.exp (l * B t.toNNReal ω)))) ω ∂P := by
    rw [← lintegral_indicator_const (good_meas hm hc s H)]
    apply lintegral_mono_ae
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0
    by_cases hg : ω ∈ good B s H
    · obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hg
      have g1' : B s ω - B 0 ω ∈ Icc (2*H) (2*H+1) := g1
      have g2' : B (3*s) ω - B (2*s) ω ∈ Icc (-(3*H+2)) (-(3*H+2)+1) := g2
      have g3' : |∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B s ω)| ≤ s * H := g3
      have g4' : |B (2*s) ω - B s ω| ≤ H := g4
      have h0' : B 0 ω = 0 := h0
      rw [h0', sub_zero] at g1'
      have hneg : B (3*s) ω ≤ 0 := by
        linarith [g1'.2, g2'.2, (abs_le.1 g4').2]
      rw [indicator_of_mem (show ω ∈ good B s H from ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩),
        indicator_of_mem (show ω ∈ {ω | B (3*s) ω ≤ 0} from hneg)]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hc0.le
      have es : B (s:ℝ).toNNReal ω = B s ω := by rw [Real.toNNReal_coe]
      apply path_bound (b := fun t => B t.toNNReal ω)
        ((hc ω).comp continuous_real_toNNReal) hl hs'
      · show 2*H ≤ B (s:ℝ).toNNReal ω
        rw [es]; exact g1'.1
      · show |∫ t in (s:ℝ)..(2*s), (B t.toNNReal ω - B (s:ℝ).toNNReal ω)| ≤ s * H
        rw [es]; exact g3'
    · rw [indicator_of_notMem hg]; exact zero_le
  refine le_trans ?_ lower
  have half : ENNReal.ofReal (1/2) * P (ends B s H) ≤ P (good B s H) := by
    calc _ ≤ ENNReal.ofReal (1/2) * (2 * P (good B s H)) := by gcongr
      _ = _ := by
        rw [← mul_assoc, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  calc (r:ℝ≥0∞) = ENNReal.ofReal r := by simp
    _ ≤ ENNReal.ofReal (F * ((1/2) * (((√(2 * Real.pi * s))⁻¹)^2 *
          Real.exp (-((3*H+2)^2 / s))))) := by
        apply ENNReal.ofReal_le_ofReal
        refine h2.trans (le_of_eq ?_)
        rw [hF, sub_eq_add_neg, Real.exp_add]; ring
    _ = ENNReal.ofReal F * (ENNReal.ofReal (1/2) * ENNReal.ofReal (((√(2 * Real.pi * s))⁻¹)^2 *
          Real.exp (-((3*H+2)^2 / s)))) := by
        rw [ENNReal.ofReal_mul hFp.le, ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal F * P (good B s H) := by
        gcongr
        exact le_trans (by gcongr) half

/-- `λ = σ_v / (√T σ_z)`. -/
noncomputable def lam (T σz σv : ℝ) : ℝ := σv / (√T * σz)

/-- The potential `Γ(t, y)` of the lognormal model without truncation, as printed on PDF p. 39. -/
noncomputable def Gam (T σz σv m t y : ℝ) : ℝ :=
  1 / lam T σz σv * Real.exp (m + lam T σz σv * y + (T - t) * σv^2 / (2*T))
    - Real.exp (m + σv^2/2) / lam T σz σv

/-- The random variable `χ̃` of (4.4), one asset, `Σ = σ_z²`, as a function of the path `z`. -/
noncomputable def chi (T σz σv m α β : ℝ) (z : ℝ → ℝ) : ℝ :=
  Real.exp (-α * (z T - β) * deriv (Gam T σz σv m T) (z T) + α * Gam T σz σv m T (z T)
    + α * (σz^2 * ∫ t in (0:ℝ)..T, deriv (deriv (Gam T σz σv m t)) (z t)))

section
variable {T σz σv : ℝ} (hT : 0 < T) (hz : 0 < σz) (hv : 0 < σv)
include hT hz hv

theorem lam_pos : 0 < lam T σz σv := by unfold lam; positivity

theorem deriv_Gam (m t : ℝ) : deriv (Gam T σz σv m t) =
    fun y => Real.exp (m + lam T σz σv * y + (T - t) * σv^2 / (2*T)) := by
  have hl := lam_pos hT hz hv
  funext y
  have h : HasDerivAt (fun y => m + lam T σz σv * y + (T - t) * σv^2 / (2*T)) (lam T σz σv) y := by
    have := (((hasDerivAt_id' y).const_mul (lam T σz σv)).const_add m).add_const
      ((T - t) * σv^2 / (2*T))
    rwa [mul_one] at this
  have h2 := (h.exp.const_mul (1 / lam T σz σv)).sub_const (Real.exp (m + σv^2/2) / lam T σz σv)
  have h3 : deriv (Gam T σz σv m t) y = _ := h2.deriv
  rw [h3]; field_simp

theorem deriv2_Gam (m t y : ℝ) : deriv (deriv (Gam T σz σv m t)) y =
    lam T σz σv * Real.exp (m + lam T σz σv * y + (T - t) * σv^2 / (2*T)) := by
  rw [deriv_Gam hT hz hv]
  have h : HasDerivAt (fun y => m + lam T σz σv * y + (T - t) * σv^2 / (2*T)) (lam T σz σv) y := by
    have := (((hasDerivAt_id' y).const_mul (lam T σz σv)).const_add m).add_const
      ((T - t) * σv^2 / (2*T))
    rwa [mul_one] at this
  rw [h.exp.deriv]; ring

/-- Where the path ends at or below zero, `χ̃` is at least a constant times the functional of
`exp_functional_top`. -/
theorem chi_lower {m α β : ℝ} (hα : 0 < α) {z : ℝ → ℝ} (hzc : Continuous z) (hzT : z T ≤ 0) :
    Real.exp (-(α * |β| * Real.exp m) - α * (Real.exp (m + σv^2/2) / lam T σz σv)) *
      Real.exp (α * (σz^2 * (lam T σz σv * Real.exp m)) *
        ∫ t in (0:ℝ)..T, Real.exp (lam T σz σv * z t)) ≤ chi T σz σv m α β z := by
  have hl := lam_pos hT hz hv
  unfold chi
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have e1 : deriv (Gam T σz σv m T) (z T) = Real.exp (m + lam T σz σv * z T) := by
    rw [deriv_Gam hT hz hv]; simp
  have e2 : Gam T σz σv m T (z T) = 1 / lam T σz σv * Real.exp (m + lam T σz σv * z T)
      - Real.exp (m + σv^2/2) / lam T σz σv := by unfold Gam; simp
  rw [e1, e2]
  have e3 : Real.exp (m + lam T σz σv * z T) ≤ Real.exp m :=
    Real.exp_le_exp.2 (by linarith [mul_nonpos_of_nonneg_of_nonpos hl.le hzT])
  have i1 : lam T σz σv * Real.exp m * ∫ t in (0:ℝ)..T, Real.exp (lam T σz σv * z t) ≤
      ∫ t in (0:ℝ)..T, deriv (deriv (Gam T σz σv m t)) (z t) := by
    rw [← intervalIntegral.integral_const_mul]
    have : (fun t => deriv (deriv (Gam T σz σv m t)) (z t)) = fun t =>
      lam T σz σv * Real.exp (m + lam T σz σv * z t + (T - t) * σv^2 / (2*T)) :=
      funext fun t => deriv2_Gam hT hz hv m t (z t)
    rw [this]
    apply intervalIntegral.integral_mono_on hT.le
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro t ht
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hl.le
      apply Real.exp_le_exp.2
      have : 0 ≤ (T - t) * σv^2 / (2*T) :=
        div_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (by linarith)
      linarith
  have i2 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ α * σz^2)
  have i3 : 0 ≤ α * (-(z T)) * Real.exp (m + lam T σz σv * z T) :=
    mul_nonneg (mul_nonneg hα.le (by linarith)) (Real.exp_pos _).le
  have i4 : -(α * |β| * Real.exp m) ≤ α * β * Real.exp (m + lam T σz σv * z T) := by
    have a1 := mul_le_mul_of_nonneg_left e3 (by positivity : 0 ≤ α * |β|)
    have a2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_abs_le β) hα.le) (Real.exp_pos (m + lam T σz σv * z T)).le
    linarith
  have i5 : 0 ≤ α * (1 / lam T σz σv * Real.exp (m + lam T σz σv * z T)) := by positivity
  linarith

end

/-- **`χ̃` has infinite mean** in the lognormal model without truncation, for all parameters.
`B` is a standard Brownian motion with continuous paths (the coordinate process on path space, as
in the paper) and the noise trades are `Z = σ_z B`. -/
theorem chi_mean_top (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) {T σz σv α : ℝ} (hT : 0 < T) (hz : 0 < σz)
    (hv : 0 < σv) (hα : 0 < α) (m β : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (chi T σz σv m α β (fun t => σz * B t.toNNReal ω)) ∂P = ∞ := by
  have hl := lam_pos hT hz hv
  obtain ⟨s, hsT⟩ : ∃ s : ℝ≥0, (3:ℝ) * s = T := ⟨⟨T/3, by positivity⟩, by show 3*(T/3) = T; ring⟩
  have hs : 0 < s := by
    have : (0:ℝ) < s := by linarith
    exact_mod_cast this
  have hTs : T.toNNReal = 3*s := by
    rw [← hsT, Real.toNNReal_mul (by norm_num), Real.toNNReal_coe]; norm_num
  have top := exp_functional_top hB hm hc hs (c := α * (σz^2 * (lam T σz σv * Real.exp m)))
    (l := lam T σz σv * σz) (by positivity) (by positivity)
  set K := Real.exp (-(α * |β| * Real.exp m) - α * (Real.exp (m + σv^2/2) / lam T σz σv)) with hK
  have hKp : 0 < K := Real.exp_pos _
  rw [eq_top_iff]
  calc ∞ = ENNReal.ofReal K * ∞ := by
        rw [ENNReal.mul_top (by simpa using hKp)]
    _ = _ := by rw [← top]
    _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
        apply lintegral_mono
        intro ω
        by_cases h : B (3*s) ω ≤ 0
        · show _ * _ ≤ _
          rw [indicator_of_mem (show ω ∈ {ω | B (3*s) ω ≤ 0} from h), ← ENNReal.ofReal_mul hKp.le]
          apply ENNReal.ofReal_le_ofReal
          have := chi_lower hT hz hv (m := m) (β := β) hα (z := fun t => σz * B t.toNNReal ω)
            (((hc ω).comp continuous_real_toNNReal).const_mul σz |>.congr fun _ => rfl)
            (by show σz * B T.toNNReal ω ≤ 0
                rw [hTs]; exact mul_nonpos_of_nonneg_of_nonpos hz.le h)
          refine le_trans (le_of_eq ?_) this
          rw [hsT, hK]
          simp only [mul_assoc]
        · show _ * _ ≤ _
          rw [indicator_of_notMem (show ω ∉ {ω | B (3*s) ω ≤ 0} from h), mul_zero]
          exact zero_le

/-- The first two conditions of Assumption 4.1: `χ̃²` and `χ̃⁻¹` have finite means. -/
def Assumption41 (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (T σz σv m α β : ℝ) : Prop :=
  Integrable (fun ω => (chi T σz σv m α β (fun t => σz * B t.toNNReal ω))^2) P ∧
  Integrable (fun ω => (chi T σz σv m α β (fun t => σz * B t.toNNReal ω))⁻¹) P

/-- **Assumption 4.1 fails for the lognormal model without truncation**, for all parameters. -/
theorem assumption41_fails (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) {T σz σv α : ℝ} (hT : 0 < T) (hz : 0 < σz)
    (hv : 0 < σv) (hα : 0 < α) (m β : ℝ) : ¬ Assumption41 P B T σz σv m α β := by
  rintro ⟨h, -⟩
  have top := chi_mean_top hB hm hc hT hz hv hα m β
  have h2 := h.lintegral_lt_top
  have : ∫⁻ ω, ENNReal.ofReal (chi T σz σv m α β (fun t => σz * B t.toNNReal ω)) ∂P ≤
      1 + ∫⁻ ω, ENNReal.ofReal ((chi T σz σv m α β (fun t => σz * B t.toNNReal ω))^2) ∂P := by
    calc _ ≤ ∫⁻ ω, (1 + ENNReal.ofReal
          ((chi T σz σv m α β (fun t => σz * B t.toNNReal ω))^2)) ∂P := by
          apply lintegral_mono; intro ω
          show ENNReal.ofReal _ ≤ 1 + ENNReal.ofReal _
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          generalize chi T σz σv m α β (fun t => σz * B t.toNNReal ω) = x
          nlinarith [sq_nonneg (x - 1), sq_nonneg x]
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  rw [top, top_le_iff] at this
  exact (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, h2⟩).ne this

/-- The mean that normalises the density `ξ̃ = χ̃ / E[χ̃]` does not exist. -/
theorem chi_not_integrable (hB : IsPreBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω) {T σz σv α : ℝ} (hT : 0 < T) (hz : 0 < σz)
    (hv : 0 < σv) (hα : 0 < α) (m β : ℝ) :
    ¬ Integrable (fun ω => chi T σz σv m α β (fun t => σz * B t.toNNReal ω)) P := fun h =>
  h.lintegral_lt_top.ne (chi_mean_top hB hm hc hT hz hv hα m β)

/-- The value is lognormal under the risk-neutral law: `log Γ'(Z_T)` is normal `(m, σ_v²)`. -/
theorem value_lognormal (hB : IsPreBrownianReal B P) {T σz σv : ℝ} (hT : 0 < T) (hz : 0 < σz)
    (hv : 0 < σv) (m : ℝ) :
    HasLaw (fun ω => Real.log (deriv (Gam T σz σv m T) (σz * B T.toNNReal ω)))
      (gaussianReal m (NNReal.mk (σv^2) (sq_nonneg _))) P := by
  have h := gaussianReal_const_add (gaussianReal_const_mul (hB.hasLaw_eval T.toNNReal) (σv/√T)) m
  have e : (fun ω => Real.log (deriv (Gam T σz σv m T) (σz * B T.toNNReal ω))) =
      fun ω => m + σv/√T * B T.toNNReal ω := by
    funext ω
    rw [deriv_Gam hT hz hv, Real.log_exp]
    unfold lam
    have : √T ≠ 0 := (Real.sqrt_pos.2 hT).ne'
    field_simp; ring
  have hq : NNReal.mk (σv^2) (sq_nonneg _) = NNReal.mk ((σv/√T)^2) (sq_nonneg _) * T.toNNReal := by
    apply NNReal.eq
    show σv^2 = (σv/√T)^2 * (T.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hT.le, div_pow, Real.sq_sqrt hT.le]; field_simp
  rw [show σv/√T * 0 + m = m by ring] at h
  rw [e, hq]
  exact h

end BCEL

#print axioms BCEL.chi_mean_top
#print axioms BCEL.assumption41_fails
#print axioms BCEL.chi_not_integrable
#print axioms BCEL.value_lognormal
