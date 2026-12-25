import Mathlib

/-!
# Law II with jumps: algebraic core of the jump-diffusion noise floor

Companion to the jump-noise extension of Law II in the monograph.

The floor is `s^2 + Φ(V) ≤ V (2a + κ V)` with `Φ(v) = d λ v log (1 + d N / v)`
(`λ` = jump rate `λ_J`, `N` = jump entropy power `N_J`, one jump component).

This file formalizes only the deterministic real analysis of this inequality.
The stochastic derivation of the inequality (filtering, de Bruijn balance,
entropy power inequality, Jensen over dates and histories) is NOT formalized.
-/

namespace Fama.LawIIJump

open Real Filter Set
open scoped Topology

/-- Jump premium `Φ(v) = d λ v log (1 + d N / v)`. -/
noncomputable def Phi (d lam N v : ℝ) : ℝ := d * lam * v * log (1 + d * N / v)

/-- Reduced gap `f(v) / v`, where `f(v) = v (2a + κv) - Φ(v) - s^2`. -/
noncomputable def slope (d a κ s lam N v : ℝ) : ℝ :=
  2 * a + κ * v - d * lam * log (1 + d * N / v) - s ^ 2 / v

/-- The diffusion-only floor `w(κ, a, s^2)`. -/
noncomputable def w (a κ s : ℝ) : ℝ := s ^ 2 / (a + √(a ^ 2 + κ * s ^ 2))

/-! ## The premium `Φ` -/

section Premium

variable {d lam N v : ℝ}

lemma log_term_nonneg (hd : 0 ≤ d) (hN : 0 ≤ N) (hv : 0 ≤ v) : 0 ≤ log (1 + d * N / v) := by
  have : 0 ≤ d * N / v := div_nonneg (mul_nonneg hd hN) hv
  exact log_nonneg (by linarith)

lemma log_term_pos (hd : 0 < d) (hN : 0 < N) (hv : 0 < v) : 0 < log (1 + d * N / v) := by
  have : 0 < d * N / v := div_pos (mul_pos hd hN) hv
  exact log_pos (by linarith)

theorem Phi_nonneg (hd : 0 ≤ d) (hl : 0 ≤ lam) (hN : 0 ≤ N) (hv : 0 ≤ v) :
    0 ≤ Phi d lam N v :=
  mul_nonneg (mul_nonneg (mul_nonneg hd hl) hv) (log_term_nonneg hd hN hv)

/-- Strict jump premium. -/
theorem Phi_pos (hd : 0 < d) (hl : 0 < lam) (hN : 0 < N) (hv : 0 < v) : 0 < Phi d lam N v :=
  mul_pos (mul_pos (mul_pos hd hl) hv) (log_term_pos hd hN hv)

@[simp] theorem Phi_zero_rate (d N v : ℝ) : Phi d 0 N v = 0 := by simp [Phi]

@[simp] theorem Phi_zero_power (d lam v : ℝ) : Phi d lam 0 v = 0 := by simp [Phi]

/-- `Φ` never exceeds `d^2 λ N`. -/
theorem Phi_le (hd : 0 ≤ d) (hl : 0 ≤ lam) (hN : 0 ≤ N) (hv : 0 < v) :
    Phi d lam N v ≤ d ^ 2 * (lam * N) := by
  have h0 : 0 ≤ d * N / v := div_nonneg (mul_nonneg hd hN) hv.le
  have h1 : log (1 + d * N / v) ≤ d * N / v := by
    have := log_le_sub_one_of_pos (show 0 < 1 + d * N / v by linarith)
    linarith
  calc Phi d lam N v ≤ d * lam * v * (d * N / v) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hd hl) hv.le)
    _ = d ^ 2 * (lam * N) := by field_simp

theorem Phi_mono_rate {lam' : ℝ} (hd : 0 ≤ d) (h : lam ≤ lam') (hN : 0 ≤ N) (hv : 0 ≤ v) :
    Phi d lam N v ≤ Phi d lam' N v :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hd) hv)
    (log_term_nonneg hd hN hv)

theorem Phi_mono_power {N' : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ lam) (hN : 0 ≤ N) (h : N ≤ N')
    (hv : 0 ≤ v) : Phi d lam N v ≤ Phi d lam N' v := by
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hd hl) hv)
  have h0 : 0 ≤ d * N / v := div_nonneg (mul_nonneg hd hN) hv
  refine log_le_log (by linarith) ?_
  gcongr

/-- `v ↦ v log (1 + c / v)` is strictly increasing on `(0, ∞)` for `c > 0`. -/
lemma strictMonoOn_mul_log {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun v => v * log (1 + c / v)) (Ioi 0) := by
  intro u (hu : 0 < u) v (hv : 0 < v) huv
  have hcu : 0 < c / u := div_pos hc hu
  have ht : 0 < u / v := div_pos hu hv
  have ht1 : 0 < 1 - u / v := by
    have : u / v < 1 := (div_lt_one hv).2 huv
    linarith
  have key := strictConcaveOn_log_Ioi.2 (show (1 + c / u) ∈ Ioi (0 : ℝ) from
      show 0 < 1 + c / u by linarith) (show (1 : ℝ) ∈ Ioi (0 : ℝ) from (one_pos : (0 : ℝ) < 1))
    (show 1 + c / u ≠ 1 by intro h; linarith) ht ht1 (by ring)
  have hcomb : u / v * (1 + c / u) + (1 - u / v) * 1 = 1 + c / v := by
    field_simp
    ring
  simp only [smul_eq_mul, log_one, mul_zero, add_zero, hcomb] at key
  have := mul_lt_mul_of_pos_left key hv
  calc u * log (1 + c / u) = v * (u / v * log (1 + c / u)) := by field_simp
    _ < v * log (1 + c / v) := this

theorem Phi_strictMonoOn (hd : 0 < d) (hl : 0 < lam) (hN : 0 < N) :
    StrictMonoOn (Phi d lam N) (Ioi 0) := by
  intro u hu v hv huv
  have h := strictMonoOn_mul_log (mul_pos hd hN) hu hv huv
  have := mul_lt_mul_of_pos_left h (mul_pos hd hl)
  simpa only [Phi, mul_assoc] using this

/-- `Φ(0+) = 0`. -/
theorem Phi_tendsto_zero_nhdsGT (hd : 0 < d) (hN : 0 ≤ N) :
    Tendsto (Phi d lam N) (𝓝[>] 0) (𝓝 0) := by
  rcases hN.eq_or_lt with rfl | hN
  · simp only [show Phi d lam 0 = fun _ => 0 from funext (Phi_zero_power d lam)]
    exact tendsto_const_nhds
  have hc : 0 < d * N := mul_pos hd hN
  have h1 : Tendsto (fun v : ℝ => v * log (v + d * N) - v * log v) (𝓝 0) (𝓝 0) := by
    have hA : ContinuousAt (fun v : ℝ => v * log (v + d * N)) 0 :=
      continuousAt_id.mul ((continuousAt_id.add continuousAt_const).log (by change (0 : ℝ) + d * N ≠ 0; rw [zero_add]; exact hc.ne'))
    have := hA.tendsto.sub (continuous_mul_log.tendsto (0 : ℝ))
    simpa using this
  have h2 := (h1.const_mul (d * lam)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
  have h3 : 1 + d * N / v = (v + d * N) / v := by field_simp
  rw [Phi, h3, log_div (by positivity) hv.ne']
  ring

/-- Convexity in the posterior variance `U` of the entropy power gain (the Jensen step). -/
theorem convexOn_log_term {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ (Ioi 0) (fun U => log (1 + c / U)) := by
  have hD : ∀ U : ℝ, 0 < U →
      HasDerivAt (fun U => log (1 + c / U)) ((U + c)⁻¹ - U⁻¹) U := by
    intro U hU
    have hUc : 0 < U + c := by linarith
    have h := (((hasDerivAt_id U).add_const c).log hUc.ne').fun_sub (hasDerivAt_log hU.ne')
    have h' : HasDerivAt (fun x => log (x + c) - log x) ((U + c)⁻¹ - U⁻¹) U := by
      simpa [one_div] using h
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hU] with x (hx : 0 < x)
    have hxc : 0 < x + c := by linarith
    rw [← log_div hxc.ne' hx.ne']
    congr 1
    field_simp
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi 0)
    (fun U hU => (hD U hU).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun U hU => (hD U hU).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    rw [(hD x hx).deriv, (hD y hy).deriv]
    have hxc : 0 < x + c := by linarith
    have hyc : 0 < y + c := by linarith
    have e : ∀ z : ℝ, 0 < z → (z + c)⁻¹ - z⁻¹ = -(c / (z * (z + c))) := by
      intro z hz
      have : 0 < z + c := by linarith
      field_simp
      ring
    rw [e x hx, e y hy, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hc (mul_pos hx hxc)
      (mul_le_mul hxy (by linarith) hxc.le hy.le)

/-- `Φ → 0` whenever the product `λ N → 0` (in particular `λ → 0` or `N → 0`). -/
theorem Phi_tendsto_zero {ι : Type*} {l : Filter ι} {lam N : ι → ℝ} (hd : 0 ≤ d)
    (hl : ∀ᶠ i in l, 0 ≤ lam i) (hN : ∀ᶠ i in l, 0 ≤ N i)
    (h : Tendsto (fun i => lam i * N i) l (𝓝 0)) (hv : 0 < v) :
    Tendsto (fun i => Phi d (lam i) (N i) v) l (𝓝 0) := by
  have hb : Tendsto (fun i => d ^ 2 * (lam i * N i)) l (𝓝 0) := by
    simpa using h.const_mul (d ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [hl, hN] with i h1 h2 using Phi_nonneg hd h1 h2 hv.le
  · filter_upwards [hl, hN] with i h1 h2 using Phi_le hd h1 h2 hv

end Premium

/-! ## The diffusion-only floor -/

section Diffusion

variable {a κ s : ℝ}

theorem w_nonneg (ha : 0 ≤ a) : 0 ≤ w a κ s :=
  div_nonneg (sq_nonneg s) (add_nonneg ha (sqrt_nonneg _))

theorem w_pos (ha : 0 ≤ a) (hk : 0 < κ) (hs : s ≠ 0) : 0 < w a κ s := by
  have h2 : 0 < s ^ 2 := by positivity
  have : 0 < √(a ^ 2 + κ * s ^ 2) :=
    sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg a) (mul_pos hk h2))
  exact div_pos h2 (by linarith)

/-- `w` solves `v (2a + κ v) = s^2`. -/
theorem w_spec (ha : 0 ≤ a) (hk : 0 < κ) : w a κ s * (2 * a + κ * w a κ s) = s ^ 2 := by
  by_cases hs : s = 0
  · simp [w, hs]
  have h2 : 0 < s ^ 2 := by positivity
  have hrad : 0 ≤ a ^ 2 + κ * s ^ 2 := add_nonneg (sq_nonneg a) (mul_pos hk h2).le
  have hr : 0 < √(a ^ 2 + κ * s ^ 2) :=
    sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg a) (mul_pos hk h2))
  have hden : a + √(a ^ 2 + κ * s ^ 2) ≠ 0 := by linarith
  unfold w
  field_simp
  have := sq_sqrt hrad
  have e : a ^ 2 + s ^ 2 * κ = a ^ 2 + κ * s ^ 2 := by ring
  rw [e]
  linear_combination (-1 : ℝ) * this

end Diffusion

/-! ## The positive root -/

section Root

variable {d a κ s lam N : ℝ}

/-- The floor inequality at `v > 0` is nonnegativity of `slope`. -/
lemma floor_iff_slope {v : ℝ} (hv : 0 < v) :
    s ^ 2 + Phi d lam N v ≤ v * (2 * a + κ * v) ↔ 0 ≤ slope d a κ s lam N v := by
  have e : v * slope d a κ s lam N v = v * (2 * a + κ * v) - (s ^ 2 + Phi d lam N v) := by
    unfold slope Phi
    field_simp
    ring
  rw [← sub_nonneg, ← e]
  exact mul_nonneg_iff_of_pos_left hv

lemma eq_iff_slope {v : ℝ} (hv : 0 < v) :
    v * (2 * a + κ * v) = s ^ 2 + Phi d lam N v ↔ slope d a κ s lam N v = 0 := by
  have e : v * slope d a κ s lam N v = v * (2 * a + κ * v) - (s ^ 2 + Phi d lam N v) := by
    unfold slope Phi
    field_simp
    ring
  rw [← sub_eq_zero, ← e, mul_eq_zero, or_iff_right hv.ne']

theorem slope_strictMonoOn (hd : 0 ≤ d) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N) :
    StrictMonoOn (slope d a κ s lam N) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  have h1 : κ * x < κ * y := mul_lt_mul_of_pos_left hxy hk
  have h2 : log (1 + d * N / y) ≤ log (1 + d * N / x) := by
    have : 0 ≤ d * N / y := div_nonneg (mul_nonneg hd hN) hy.le
    refine log_le_log (by linarith) ?_
    have := div_le_div_of_nonneg_left (mul_nonneg hd hN) hx hxy.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hd hl)
  have h4 : s ^ 2 / y ≤ s ^ 2 / x := div_le_div_of_nonneg_left (sq_nonneg s) hx hxy.le
  unfold slope
  linarith

lemma slope_continuousOn (hd : 0 ≤ d) (hN : 0 ≤ N) :
    ContinuousOn (slope d a κ s lam N) (Ioi 0) := by
  intro v (hv : 0 < v)
  have : 0 ≤ d * N / v := div_nonneg (mul_nonneg hd hN) hv.le
  have hne : 1 + d * N / v ≠ 0 := by positivity
  unfold slope
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := first | assumption | exact hv.ne')

/-- Nondegeneracy: diffusion present, or jumps with positive rate and entropy power. -/
def Nondeg (s lam N : ℝ) : Prop := 0 < s ^ 2 ∨ (0 < lam ∧ 0 < N)

lemma exists_slope_neg (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (h : Nondeg s lam N) : ∃ v, 0 < v ∧ v ≤ 1 ∧ slope d a κ s lam N v < 0 := by
  have hC : 0 < 2 * a + κ + 1 := by linarith
  rcases h with hs | ⟨hl', hN'⟩
  · refine ⟨min 1 (s ^ 2 / (2 * a + κ + 1)), lt_min one_pos (div_pos hs hC),
      min_le_left _ _, ?_⟩
    set v := min 1 (s ^ 2 / (2 * a + κ + 1)) with hvdef
    have hv : 0 < v := lt_min one_pos (div_pos hs hC)
    have h1 : κ * v ≤ κ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hk.le
    have h2 : 2 * a + κ + 1 ≤ s ^ 2 / v := by
      rw [le_div_iff₀ hv, mul_comm]
      exact (le_div_iff₀ hC).1 (min_le_right _ _)
    have h3 := mul_nonneg (mul_nonneg hd.le hl) (log_term_nonneg hd.le hN hv.le)
    unfold slope
    linarith
  · have hdl : 0 < d * lam := mul_pos hd hl'
    have hdN : 0 < d * N := mul_pos hd hN'
    set E := exp ((2 * a + κ + 1) / (d * lam)) with hE
    have hE0 : 0 < E := exp_pos _
    refine ⟨min 1 (d * N / E), lt_min one_pos (div_pos hdN hE0), min_le_left _ _, ?_⟩
    set v := min 1 (d * N / E) with hvdef
    have hv : 0 < v := lt_min one_pos (div_pos hdN hE0)
    have h1 : κ * v ≤ κ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hk.le
    have h2 : E ≤ d * N / v := by
      rw [le_div_iff₀ hv, mul_comm]
      exact (le_div_iff₀ hE0).1 (min_le_right _ _)
    have h3 : (2 * a + κ + 1) / (d * lam) ≤ log (1 + d * N / v) := by
      have h4 := log_le_log hE0 (show E ≤ 1 + d * N / v by linarith)
      rwa [hE, log_exp] at h4
    have h5 : 2 * a + κ + 1 ≤ d * lam * log (1 + d * N / v) := by
      have := (div_le_iff₀ hdl).1 h3
      linarith
    have h6 : 0 ≤ s ^ 2 / v := div_nonneg (sq_nonneg s) hv.le
    unfold slope
    linarith

lemma exists_slope_pos (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N) :
    ∃ v, 1 ≤ v ∧ 0 < slope d a κ s lam N v := by
  set C := d ^ 2 * (lam * N) + s ^ 2 with hCdef
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (sq_nonneg d) (mul_nonneg hl hN)) (sq_nonneg s)
  refine ⟨max 1 ((C + 1) / κ), le_max_left _ _, ?_⟩
  set v := max 1 ((C + 1) / κ) with hvdef
  have hv1 : 1 ≤ v := le_max_left _ _
  have hv : 0 < v := lt_of_lt_of_le one_pos hv1
  have h1 : C + 1 ≤ κ * v := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).1 (le_max_right _ _)
  have h2 : (Phi d lam N v + s ^ 2) / v ≤ C := by
    rw [div_le_iff₀ hv]
    have h3 := Phi_le hd.le hl hN hv
    have h4 : C * 1 ≤ C * v := mul_le_mul_of_nonneg_left hv1 hC
    linarith
  have e : (Phi d lam N v + s ^ 2) / v = d * lam * log (1 + d * N / v) + s ^ 2 / v := by
    unfold Phi
    field_simp
  unfold slope
  linarith

/-- Existence and uniqueness of the positive root of `v (2a + κ v) - Φ(v) = s^2`. -/
theorem existsUnique_root (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (h : Nondeg s lam N) :
    ∃! v, 0 < v ∧ v * (2 * a + κ * v) = s ^ 2 + Phi d lam N v := by
  obtain ⟨x, hx, hx1, hxn⟩ := exists_slope_neg (d := d) hd ha hk hl hN h
  obtain ⟨y, hy1, hyp⟩ := exists_slope_pos (s := s) hd ha hk hl hN
  have hxy : x ≤ y := hx1.trans hy1
  have hsub : Icc x y ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hx ht.1
  obtain ⟨v, hvm, hv0⟩ := intermediate_value_Icc hxy
    ((slope_continuousOn (a := a) (κ := κ) (s := s) (lam := lam) hd.le hN).mono hsub)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hxn.le, hyp.le⟩)
  have hv : 0 < v := hsub hvm
  refine ⟨v, ⟨hv, (eq_iff_slope hv).2 hv0⟩, ?_⟩
  rintro u ⟨hu, hue⟩
  exact (slope_strictMonoOn hd.le hk hl hN).injOn hu hv (((eq_iff_slope hu).1 hue).trans hv0.symm)

open Classical in
/-- The jump floor `v_J`; set to `0` when no positive root exists (no diffusion, no jumps). -/
noncomputable def vJ (d a κ s lam N : ℝ) : ℝ :=
  if h : ∃ v, 0 < v ∧ v * (2 * a + κ * v) = s ^ 2 + Phi d lam N v then h.choose else 0

theorem vJ_nonneg : 0 ≤ vJ d a κ s lam N := by
  unfold vJ
  split_ifs with h
  · exact h.choose_spec.1.le
  · exact le_rfl

/-- `v_J` is the positive root. -/
theorem vJ_spec (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (h : Nondeg s lam N) :
    0 < vJ d a κ s lam N ∧ vJ d a κ s lam N * (2 * a + κ * vJ d a κ s lam N)
      = s ^ 2 + Phi d lam N (vJ d a κ s lam N) := by
  have he := (existsUnique_root hd ha hk hl hN h).exists
  unfold vJ
  rw [dite_eq_left he]
  exact he.choose_spec

lemma slope_vJ (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (h : Nondeg s lam N) : slope d a κ s lam N (vJ d a κ s lam N) = 0 :=
  have r := vJ_spec hd ha hk hl hN h
  (eq_iff_slope r.1).1 r.2

/-- For `v > 0` the floor inequality holds exactly when `v_J ≤ v`. -/
theorem floor_iff (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (h : Nondeg s lam N) {v : ℝ} (hv : 0 < v) :
    s ^ 2 + Phi d lam N v ≤ v * (2 * a + κ * v) ↔ vJ d a κ s lam N ≤ v := by
  have r := (vJ_spec hd ha hk hl hN h).1
  rw [floor_iff_slope hv, ← slope_vJ hd ha hk hl hN h]
  exact (slope_strictMonoOn hd.le hk hl hN).le_iff_le r hv

/-- Any positive `V` satisfying the floor inequality lies above `v_J` (no nondegeneracy needed). -/
theorem vJ_le_of_floor (hd : 0 < d) (_ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    {V : ℝ} (hV : 0 < V) (hf : s ^ 2 + Phi d lam N V ≤ V * (2 * a + κ * V)) :
    vJ d a κ s lam N ≤ V := by
  by_cases he : ∃ v, 0 < v ∧ v * (2 * a + κ * v) = s ^ 2 + Phi d lam N v
  · unfold vJ
    rw [dite_eq_left he]
    obtain ⟨h1, h2⟩ := he.choose_spec
    refine ((slope_strictMonoOn (a := a) (s := s) hd.le hk hl hN).le_iff_le h1 hV).1 ?_
    exact le_of_eq_of_le ((eq_iff_slope h1).1 h2) ((floor_iff_slope hV).1 hf)
  · unfold vJ
    rw [dite_eq_right he]
    exact hV.le

/-- `v_J ≥ w(κ, a, s^2)`: jumps never lower the floor. -/
theorem w_le_vJ (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N) :
    w a κ s ≤ vJ d a κ s lam N := by
  by_cases h : Nondeg s lam N
  · obtain ⟨hv, heq⟩ := vJ_spec hd ha hk hl hN h
    by_contra hlt
    rw [not_le] at hlt
    have h1 : vJ d a κ s lam N * (2 * a + κ * vJ d a κ s lam N)
        < w a κ s * (2 * a + κ * w a κ s) := by
      have hpos : 0 < 2 * a + κ * (w a κ s + vJ d a κ s lam N) := by
        have := mul_pos hk (add_pos_of_nonneg_of_pos (w_nonneg (κ := κ) (s := s) ha) hv)
        linarith
      nlinarith [mul_pos (sub_pos.2 hlt) hpos]
    rw [w_spec ha hk, heq] at h1
    linarith [Phi_nonneg hd.le hl hN hv.le]
  · have hs : s = 0 := by
      by_contra hs
      exact h (Or.inl (by positivity))
    simp [w, hs, vJ_nonneg]

/-- Strictly so when the jump rate and jump entropy power are positive. -/
theorem w_lt_vJ (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 < lam) (hN : 0 < N) :
    w a κ s < vJ d a κ s lam N := by
  obtain ⟨hv, heq⟩ := vJ_spec hd ha hk hl.le hN.le (Or.inr ⟨hl, hN⟩)
  refine lt_of_le_of_ne (w_le_vJ hd ha hk hl.le hN.le) fun e => ?_
  rw [← e, w_spec ha hk] at heq
  rw [← e] at hv
  linarith [Phi_pos hd hl hN hv]

/-! ## Monotonicity of the lower bound -/

/-- Joint monotonicity: up in `s^2`, `λ`, `N`; down in `a`, `κ`. -/
theorem vJ_mono {a' κ' s' lam' N' : ℝ} (hd : 0 < d) (ha' : 0 ≤ a') (haa : a' ≤ a)
    (hk' : 0 < κ') (hkk : κ' ≤ κ) (hss : s ^ 2 ≤ s' ^ 2) (hl : 0 ≤ lam) (hll : lam ≤ lam')
    (hN : 0 ≤ N) (hNN : N ≤ N') :
    vJ d a κ s lam N ≤ vJ d a' κ' s' lam' N' := by
  by_cases h : Nondeg s lam N
  · have h' : Nondeg s' lam' N' := by
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl (lt_of_lt_of_le h hss)
      · exact Or.inr ⟨lt_of_lt_of_le h1 hll, lt_of_lt_of_le h2 hNN⟩
    obtain ⟨hv, heq⟩ := vJ_spec hd ha' hk' (hl.trans hll) (hN.trans hNN) h'
    set V := vJ d a' κ' s' lam' N'
    refine vJ_le_of_floor hd (ha'.trans haa) (hk'.trans_le hkk) hl hN hv ?_
    have h1 : Phi d lam N V ≤ Phi d lam' N' V :=
      (Phi_mono_rate hd.le hll hN hv.le).trans
        (Phi_mono_power hd.le (hl.trans hll) hN hNN hv.le)
    have h2 : V * (2 * a' + κ' * V) ≤ V * (2 * a + κ * V) :=
      mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_right hkk hv.le]) hv.le
    linarith
  · have hs : ¬ 0 < s ^ 2 := fun hs => h (Or.inl hs)
    have h0 : vJ d a κ s lam N = 0 := by
      unfold vJ
      rw [dite_eq_right]
      rintro ⟨v, hv, heq⟩
      have hP : Phi d lam N v = 0 := by
        rcases hl.eq_or_lt with rfl | hl0
        · simp
        rcases hN.eq_or_lt with rfl | hN0
        · simp
        exact absurd (Or.inr ⟨hl0, hN0⟩) h
      have hs0 : s ^ 2 = 0 := le_antisymm (not_lt.1 hs) (sq_nonneg s)
      have : 0 < v * (2 * a + κ * v) :=
        mul_pos hv (by linarith [mul_pos (hk'.trans_le hkk) hv])
      linarith
    rw [h0]
    exact vJ_nonneg

/-- Strict increase: if the data at the new root strictly exceed the old requirement. -/
theorem vJ_strict_of_requirement_lt {s' lam' N' : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ)
    (hl : 0 ≤ lam) (hN : 0 ≤ N) (hl' : 0 ≤ lam') (hN' : 0 ≤ N')
    (h : Nondeg s lam N) (h' : Nondeg s' lam' N')
    (hlt : s ^ 2 + Phi d lam N (vJ d a κ s' lam' N')
      < s' ^ 2 + Phi d lam' N' (vJ d a κ s' lam' N')) :
    vJ d a κ s lam N < vJ d a κ s' lam' N' := by
  obtain ⟨hv, heq⟩ := vJ_spec hd ha hk hl' hN' h'
  set V := vJ d a κ s' lam' N'
  have hf : s ^ 2 + Phi d lam N V ≤ V * (2 * a + κ * V) := by rw [heq]; exact hlt.le
  refine lt_of_le_of_ne (vJ_le_of_floor hd ha hk hl hN hv hf) fun e => ?_
  have h2 := (vJ_spec hd ha hk hl hN h).2
  rw [e] at h2
  linarith

theorem vJ_strictMono_diffusion {s' : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam)
    (hN : 0 ≤ N) (h : Nondeg s lam N) (hss : s ^ 2 < s' ^ 2) :
    vJ d a κ s lam N < vJ d a κ s' lam N :=
  vJ_strict_of_requirement_lt hd ha hk hl hN hl hN h
    (Or.inl (lt_of_le_of_lt (sq_nonneg s) hss)) (by linarith)

theorem vJ_strictMono_rate {lam' : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam)
    (hN : 0 < N) (h : Nondeg s lam N) (hll : lam < lam') :
    vJ d a κ s lam N < vJ d a κ s lam' N := by
  have hl' : 0 < lam' := lt_of_le_of_lt hl hll
  have h' : Nondeg s lam' N := Or.inr ⟨hl', hN⟩
  refine vJ_strict_of_requirement_lt hd ha hk hl hN.le hl'.le hN.le h h' ?_
  have hv := (vJ_spec hd ha hk hl'.le hN.le h').1
  set V := vJ d a κ s lam' N
  have : Phi d lam N V < Phi d lam' N V :=
    mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hll hd) hv) (log_term_pos hd hN hv)
  linarith

theorem vJ_strictMono_power {N' : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 < lam)
    (hN : 0 ≤ N) (h : Nondeg s lam N) (hNN : N < N') :
    vJ d a κ s lam N < vJ d a κ s lam N' := by
  have hN' : 0 < N' := lt_of_le_of_lt hN hNN
  have h' : Nondeg s lam N' := Or.inr ⟨hl, hN'⟩
  refine vJ_strict_of_requirement_lt hd ha hk hl.le hN hl.le hN'.le h h' ?_
  have hv := (vJ_spec hd ha hk hl.le hN'.le h').1
  set V := vJ d a κ s lam N'
  have : Phi d lam N V < Phi d lam N' V := by
    refine mul_lt_mul_of_pos_left ?_ (mul_pos (mul_pos hd hl) hv)
    have h0 : 0 ≤ d * N / V := div_nonneg (mul_nonneg hd.le hN) hv.le
    refine log_lt_log (by linarith) ?_
    have : d * N / V < d * N' / V :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hNN hd) hv
    linarith
  linarith

/-! ## Limits -/

/-- `v_J → w` whenever `λ N → 0`. -/
theorem vJ_tendsto_w {ι : Type*} {l : Filter ι} {lam N : ι → ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (hk : 0 < κ) (hl : ∀ᶠ i in l, 0 ≤ lam i) (hN : ∀ᶠ i in l, 0 ≤ N i)
    (h : Tendsto (fun i => lam i * N i) l (𝓝 0)) :
    Tendsto (fun i => vJ d a κ s (lam i) (N i)) l (𝓝 (w a κ s)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [hl, hN] with i h1 h2 using hb.trans_le (w_le_vJ hd ha hk h1 h2)
  · obtain ⟨c, hwc, hcb⟩ := exists_between hb
    have hw : 0 ≤ w a κ s := w_nonneg ha
    have hc : 0 < c := lt_of_le_of_lt hw hwc
    have hgap : s ^ 2 < c * (2 * a + κ * c) := by
      have hpos : 0 < 2 * a + κ * (c + w a κ s) := by
        have := mul_pos hk (add_pos_of_pos_of_nonneg hc hw)
        linarith
      nlinarith [mul_pos (sub_pos.2 hwc) hpos, w_spec (s := s) ha hk]
    have hP := (Phi_tendsto_zero hd.le hl hN h hc).eventually_lt_const
      (show 0 < c * (2 * a + κ * c) - s ^ 2 by linarith)
    filter_upwards [hl, hN, hP] with i h1 h2 h3
    exact (vJ_le_of_floor hd ha hk h1 h2 hc (by linarith)).trans_lt hcb

/-- `λ → 0` at fixed entropy power. -/
theorem vJ_tendsto_w_rate (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hN : 0 ≤ N) :
    Tendsto (fun lam => vJ d a κ s lam N) (𝓝[≥] 0) (𝓝 (w a κ s)) := by
  refine vJ_tendsto_w hd ha hk self_mem_nhdsWithin (Eventually.of_forall fun _ => hN) ?_
  have : Tendsto (fun lam : ℝ => lam * N) (𝓝 0) (𝓝 (0 * N)) := tendsto_id.mul_const N
  rw [zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `N → 0` at fixed rate. -/
theorem vJ_tendsto_w_power (hd : 0 < d) (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) :
    Tendsto (fun N => vJ d a κ s lam N) (𝓝[≥] 0) (𝓝 (w a κ s)) := by
  refine vJ_tendsto_w hd ha hk (Eventually.of_forall fun _ => hl) self_mem_nhdsWithin ?_
  have : Tendsto (fun N : ℝ => lam * N) (𝓝 0) (𝓝 (lam * 0)) := tendsto_id.const_mul lam
  rw [mul_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- Asymptotic form: if `V` satisfies the floor with a vanishing entropy remainder `e`
(in the monograph `e_H = 2 (h_H - h_0) / H`), then `liminf V ≥ v_J`. -/
theorem eventually_gt_of_approx_floor {ι : Type*} {l : Filter ι} {V e : ι → ℝ} (hd : 0 < d)
    (ha : 0 ≤ a) (hk : 0 < κ) (hl : 0 ≤ lam) (hN : 0 ≤ N)
    (hf : ∀ᶠ i in l, 0 < V i ∧
      s ^ 2 + Phi d lam N (V i) ≤ V i * (2 * a + κ * V i + e i))
    (he : Tendsto e l (𝓝 0)) {v : ℝ} (hv : v < vJ d a κ s lam N) :
    ∀ᶠ i in l, v < V i := by
  rcases le_or_gt v 0 with hv0 | hv0
  · filter_upwards [hf] with i hi using lt_of_le_of_lt hv0 hi.1
  have hneg : slope d a κ s lam N v < 0 := by
    by_contra hc
    rw [not_lt] at hc
    exact absurd (vJ_le_of_floor hd ha hk hl hN hv0 ((floor_iff_slope hv0).2 hc))
      (not_le.2 hv)
  filter_upwards [hf, he.eventually_lt_const (neg_pos.2 hneg)] with i hi hei
  obtain ⟨hVi, hineq⟩ := hi
  by_contra hle
  rw [not_lt] at hle
  have h1 := (slope_strictMonoOn (a := a) (s := s) hd.le hk hl hN).monotoneOn hVi hv0 hle
  have h2 : 0 ≤ slope d (a + e i / 2) κ s lam N (V i) := by
    refine (floor_iff_slope hVi).1 ?_
    have : 2 * (a + e i / 2) = 2 * a + e i := by ring
    rw [this]
    linarith
  have h3 : slope d (a + e i / 2) κ s lam N (V i) = slope d a κ s lam N (V i) + e i := by
    unfold slope
    ring
  linarith

end Root

end Fama.LawIIJump

#print axioms Fama.LawIIJump.Phi_nonneg
#print axioms Fama.LawIIJump.Phi_pos
#print axioms Fama.LawIIJump.Phi_le
#print axioms Fama.LawIIJump.Phi_strictMonoOn
#print axioms Fama.LawIIJump.Phi_tendsto_zero_nhdsGT
#print axioms Fama.LawIIJump.Phi_tendsto_zero
#print axioms Fama.LawIIJump.convexOn_log_term
#print axioms Fama.LawIIJump.w_spec
#print axioms Fama.LawIIJump.existsUnique_root
#print axioms Fama.LawIIJump.vJ_spec
#print axioms Fama.LawIIJump.floor_iff
#print axioms Fama.LawIIJump.vJ_le_of_floor
#print axioms Fama.LawIIJump.w_le_vJ
#print axioms Fama.LawIIJump.w_lt_vJ
#print axioms Fama.LawIIJump.vJ_mono
#print axioms Fama.LawIIJump.vJ_strictMono_diffusion
#print axioms Fama.LawIIJump.vJ_strictMono_rate
#print axioms Fama.LawIIJump.vJ_strictMono_power
#print axioms Fama.LawIIJump.vJ_tendsto_w
#print axioms Fama.LawIIJump.vJ_tendsto_w_rate
#print axioms Fama.LawIIJump.vJ_tendsto_w_power
#print axioms Fama.LawIIJump.eventually_gt_of_approx_floor
