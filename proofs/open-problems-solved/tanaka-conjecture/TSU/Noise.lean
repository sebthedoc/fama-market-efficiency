import TSU.Gauss
import TSUM.Defs

/-!
# Layer (c1): increments of the source are Gaussian and independent of the past (2.1)

From the integral equation alone: for `0 ≤ s ≤ t` the variable `X_t - e^{A(t-s)} X_s` has law
`N(0, Q_{t-s})` and is independent of `F_s`. It is the limit of the sums
`∑ e^{A(t-u_{k+1})} B (W_{u_{k+1}} - W_{u_k})` over finer and finer grids of `[s, t]`.
-/

open MeasureTheory ProbabilityTheory Real Matrix Set Filter TSUM
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace TSU

variable {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem norm_act_le (M : Mat n) (x : Vec n) : ‖act M x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [act_eq_clm]; exact ContinuousLinearMap.le_opNorm _ _

theorem act_add (M : Mat n) (x y : Vec n) : act M (x + y) = act M x + act M y := by
  simp [act_eq_clm]
theorem act_sub (M : Mat n) (x y : Vec n) : act M (x - y) = act M x - act M y := by
  simp [act_eq_clm]
theorem act_smul (M : Mat n) (c : ℝ) (x : Vec n) : act M (c • x) = c • act M x := by
  simp [act_eq_clm]
theorem act_mul (M N : Mat n) (x : Vec n) : act (M * N) x = act M (act N x) := by
  simp [act_eq_clm]
theorem act_one (x : Vec n) : act (1 : Mat n) x = x := by simp [act_eq_clm]
theorem act_zero (M : Mat n) : act M 0 = 0 := by simp [act_eq_clm]
theorem sub_act (M N : Mat n) (x : Vec n) : act (M - N) x = act M x - act N x := by
  simp [act_eq_clm]
theorem smul_act (c : ℝ) (M : Mat n) (x : Vec n) : act (c • M) x = c • act M x := by
  simp [act_eq_clm]
theorem act_sum {ι : Type*} (M : Mat n) (s : Finset ι) (f : ι → Vec n) :
    act M (∑ i ∈ s, f i) = ∑ i ∈ s, act M (f i) := by simp [act_eq_clm]
theorem continuous_act (M : Mat n) : Continuous (act M) := by
  have : act M = fun x => toEuclideanCLM (𝕜 := ℝ) M x := funext (act_eq_clm M)
  rw [this]; fun_prop

theorem Phi_add (A : Mat n) (s t : ℝ) : Phi A (s + t) = Phi A s * Phi A t := by
  unfold Phi
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right t)

theorem Phi_zero (A : Mat n) : Phi A 0 = 1 := by simp [Phi]

theorem hasDerivAt_Phi (A : Mat n) (t : ℝ) : HasDerivAt (Phi A) (Phi A t * A) t :=
  hasDerivAt_exp_smul_const A t

theorem continuous_Phi (A : Mat n) : Continuous (Phi A) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_Phi A t).continuousAt

/-- local error of one step -/
theorem local_error {A B : Mat n} {x b : ℝ → Vec n} {s t : ℝ} (hs : 0 ≤ s)
    (hx : ContinuousOn x (Ici 0))
    (he : ∀ r, 0 ≤ r → x r = (∫ v in (0 : ℝ)..r, act A (x v)) + act B (b r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u h, s ≤ u → u + h ≤ t → 0 ≤ h → h < δ →
      ‖x (u + h) - act (Phi A h) (x u) - act B (b (u + h) - b u)‖ ≤ ε * h := by
  have hsub : Icc s t ⊆ Ici (0 : ℝ) := fun v hv => hs.trans hv.1
  have hxc : ContinuousOn x (Icc s t) := hx.mono hsub
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  have hac : ContinuousOn (fun v => act A (x v)) (Icc s t) :=
    (continuous_act A).comp_continuousOn hxc
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hac) (ε / 2) (by positivity)
  have hd := (hasDerivAt_Phi A 0).isLittleO
  have hK1 : 0 < ε / (2 * (|K| + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hd.def hK1)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u h hu hut hh hlt => ?_⟩
  have hu0 : 0 ≤ u := hs.trans hu
  have hacI : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun v => act A (x v)) volume a b := fun a b ha hb =>
    ContinuousOn.intervalIntegrable (((continuous_act A).comp_continuousOn hx).mono
      fun v hv => (le_min ha hb).trans hv.1)
  have e1 : x (u + h) - x u - act B (b (u + h) - b u) = ∫ v in u..(u + h), act A (x v) := by
    rw [he (u + h) (by positivity), he u hu0, act_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hacI 0 u le_rfl hu0)
        (hacI u (u + h) hu0 (by positivity))]
    abel
  have e2 : (∫ v in u..(u + h), act A (x v)) - h • act A (x u)
      = ∫ v in u..(u + h), (act A (x v) - act A (x u)) := by
    rw [intervalIntegral.integral_sub (hacI u (u + h) hu0 (by positivity)) (by simp)]
    simp
  have e3 : ‖∫ v in u..(u + h), (act A (x v) - act A (x u))‖ ≤ ε / 2 * h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + h) (C := ε / 2)
      (f := fun v => act A (x v) - act A (x u)) (fun v hv => by
        rw [uIoc_of_le (by linarith)] at hv
        have := h1 v ⟨hu.trans hv.1.le, hv.2.trans hut⟩ u ⟨hu, by linarith⟩ (by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
          have := hlt.trans_le (min_le_left δ₁ δ₂)
          linarith [hv.2])
        rwa [dist_eq_norm] at this)
    simpa [abs_of_nonneg hh] using this
  have e4 : ‖act (Phi A h - 1 - h • A) (x u)‖ ≤ ε / 2 * h := by
    have h3 := h2 (y := h) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hh]; exact hlt.trans_le (min_le_right _ _))
    simp only [Phi_zero, one_mul, sub_zero] at h3
    rw [Real.norm_of_nonneg hh] at h3
    calc _ ≤ ‖Phi A h - 1 - h • A‖ * ‖x u‖ := norm_act_le _ _
      _ ≤ (ε / (2 * (|K| + 1)) * h) * (|K| + 1) := by
          gcongr
          exact (hK u ⟨hu, by linarith⟩).trans ((le_abs_self K).trans (by linarith))
      _ = ε / 2 * h := by field_simp
  have e5 : x (u + h) - act (Phi A h) (x u) - act B (b (u + h) - b u)
      = (∫ v in u..(u + h), (act A (x v) - act A (x u))) - act (Phi A h - 1 - h • A) (x u) := by
    rw [← e2, ← e1, sub_act, sub_act, act_one, smul_act]; abel
  rw [e5]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ ε / 2 * h + ε / 2 * h := add_le_add e3 e4
    _ = ε * h := by ring

/-- the grid of `N + 1` steps on `[s, t]` -/
noncomputable def grid (s t : ℝ) (N k : ℕ) : ℝ := s + k * ((t - s) / (N + 1))

theorem grid_succ (s t : ℝ) (N k : ℕ) : grid s t N (k + 1) = grid s t N k + (t - s) / (N + 1) := by
  unfold grid; push_cast; ring

theorem grid_zero (s t : ℝ) (N : ℕ) : grid s t N 0 = s := by simp [grid]

theorem grid_last (s t : ℝ) (N : ℕ) : grid s t N (N + 1) = t := by
  unfold grid; push_cast; field_simp; ring

theorem grid_mono {s t : ℝ} (h : s ≤ t) (N : ℕ) : Monotone (grid s t N) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [grid_succ]
  have : 0 ≤ (t - s) / (N + 1) := div_nonneg (sub_nonneg.2 h) (by positivity)
  linarith

/-- The noise of the source is a limit of sums of increments. -/
theorem tendsto_sum {A B : Mat n} {x b : ℝ → Vec n} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : ContinuousOn x (Ici 0))
    (he : ∀ r, 0 ≤ r → x r = (∫ v in (0 : ℝ)..r, act A (x v)) + act B (b r)) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid s t N (k + 1)) * B) (b (grid s t N (k + 1)) - b (grid s t N k)))
      atTop (𝓝 (x t - act (Phi A (t - s)) (x s))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t - s)).exists_bound_of_continuousOn
    (continuous_Phi A).continuousOn
  rw [Metric.tendsto_atTop]
  intro η hη
  have hD : 0 < (|C| + 1) * (t - s + 1) := by have := sub_nonneg.2 hst; positivity
  obtain ⟨δ, hδ, hloc⟩ := local_error (A := A) (B := B) (x := x) (b := b) (s := s) (t := t) hs hx he
    (ε := η / (2 * ((|C| + 1) * (t - s + 1)))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  set h := (t - s) / ((N : ℝ) + 1) with hh
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hst) hN1.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hδ] at hN₀
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hNh : ((N : ℝ) + 1) * h = t - s := by rw [hh]; field_simp
  have hg1 : ∀ k ∈ Finset.range (N + 1), grid s t N (k + 1) ≤ t := fun k hk => by
    have := grid_mono hst N (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
    rwa [grid_last] at this
  have hg0 : ∀ k, s ≤ grid s t N k := fun k => by
    have := grid_mono hst N (Nat.zero_le k); rwa [grid_zero] at this
  have tel : x t - act (Phi A (t - s)) (x s) = ∑ k ∈ Finset.range (N + 1),
      act (Phi A (t - grid s t N (k + 1)))
        (x (grid s t N (k + 1)) - act (Phi A h) (x (grid s t N k))) := by
    have := Finset.sum_range_sub (fun k => act (Phi A (t - grid s t N k)) (x (grid s t N k))) (N + 1)
    rw [grid_last, grid_zero, sub_self, Phi_zero, act_one] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [act_sub, ← act_mul, ← Phi_add, grid_succ]
    congr 3
    ring
  rw [dist_comm, dist_eq_norm, tel, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1), ‖act (Phi A (t - grid s t N (k + 1)))
        (x (grid s t N (k + 1)) - act (Phi A h) (x (grid s t N k)))
      - act (Phi A (t - grid s t N (k + 1)) * B) (b (grid s t N (k + 1)) - b (grid s t N k))‖
      ≤ (|C| + 1) * (η / (2 * ((|C| + 1) * (t - s + 1))) * h) := by
    intro k hk
    rw [act_mul, ← act_sub]
    refine (norm_act_le _ _).trans ?_
    have h1 := hloc (grid s t N k) h (hg0 k) (by rw [← grid_succ]; exact hg1 k hk) hh0 hhδ
    rw [← grid_succ] at h1
    have h2 := hC (t - grid s t N (k + 1)) ⟨by linarith [hg1 k hk], by linarith [hg0 (k + 1)]⟩
    gcongr
    exact h2.trans ((le_abs_self C).trans (by linarith))
  refine (norm_sum_le_of_le _ hterm).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have e : ((N : ℝ) + 1) * ((|C| + 1) * (η / (2 * ((|C| + 1) * (t - s + 1))) * h))
      = η / 2 * ((t - s) / (t - s + 1)) := by
    rw [show ((N : ℝ) + 1) * ((|C| + 1) * (η / (2 * ((|C| + 1) * (t - s + 1))) * h))
      = (((N : ℝ) + 1) * h) * ((|C| + 1) * (η / (2 * ((|C| + 1) * (t - s + 1))))) by ring, hNh]
    have : t - s + 1 ≠ 0 := by linarith
    field_simp
  rw [e]
  have h3 : (t - s) / (t - s + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  nlinarith

/-- Riemann sums of a continuous function. -/
theorem tendsto_riemann {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hst : s ≤ t) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1),
      (grid s t N (k + 1) - grid s t N k) * g (grid s t N (k + 1))) atTop
      (𝓝 (∫ v in s..t, g v)) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hD : 0 < t - s + 1 := by linarith
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc s t)))
    (η / (2 * (t - s + 1))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t - s) / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  set h := (t - s) / ((N : ℝ) + 1) with hh
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hst) hN1.le
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hδ] at hN₀
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hNh : ((N : ℝ) + 1) * h = t - s := by rw [hh]; field_simp
  have hg1 : ∀ k ∈ Finset.range (N + 1), grid s t N (k + 1) ≤ t := fun k hk => by
    have := grid_mono hst N (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
    rwa [grid_last] at this
  have hg0 : ∀ k, s ≤ grid s t N k := fun k => by
    have := grid_mono hst N (Nat.zero_le k); rwa [grid_zero] at this
  have tel : ∫ v in s..t, g v = ∑ k ∈ Finset.range (N + 1),
      ∫ v in (grid s t N k)..(grid s t N (k + 1)), g v := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ => hg.intervalIntegrable _ _,
      grid_zero, grid_last]
  rw [dist_comm, dist_eq_norm, tel, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      ‖(∫ v in (grid s t N k)..(grid s t N (k + 1)), g v)
        - (grid s t N (k + 1) - grid s t N k) * g (grid s t N (k + 1))‖
      ≤ η / (2 * (t - s + 1)) * h := by
    intro k hk
    have e : (∫ v in (grid s t N k)..(grid s t N (k + 1)), g v)
        - (grid s t N (k + 1) - grid s t N k) * g (grid s t N (k + 1))
        = ∫ v in (grid s t N k)..(grid s t N (k + 1)), (g v - g (grid s t N (k + 1))) := by
      rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (by simp)]; simp
    have hd : grid s t N (k + 1) - grid s t N k = h := by rw [grid_succ]; ring
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := grid s t N k)
      (b := grid s t N (k + 1)) (C := η / (2 * (t - s + 1)))
      (f := fun v => g v - g (grid s t N (k + 1))) (fun v hv => by
        rw [uIoc_of_le (by linarith)] at hv
        have := h1 v ⟨(hg0 k).trans hv.1.le, hv.2.trans (hg1 k hk)⟩ (grid s t N (k + 1))
          ⟨hg0 _, hg1 k hk⟩ (by
            rw [Real.dist_eq, abs_le]; constructor <;> linarith [hv.1, hv.2])
        rwa [dist_eq_norm] at this)
    rwa [hd, abs_of_nonneg hh0] at this
  refine (norm_sum_le_of_le _ hterm).trans_lt ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [show ((N : ℝ) + 1) * (η / (2 * (t - s + 1)) * h)
    = (((N : ℝ) + 1) * h) * (η / (2 * (t - s + 1))) by ring, hNh]
  have h3 : (t - s) * (η / (2 * (t - s + 1))) = η / 2 * ((t - s) / (t - s + 1)) := by
    field_simp
  have h4 : (t - s) / (t - s + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  rw [h3]; nlinarith

end TSU
