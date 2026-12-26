import XW.LawMain

/-!
Reader's additions. (1) Weak noise: for every admissible choice of the other parameters there is
`s > 0` such that no equilibrium with `σ_y < s` has a stationary distribution of positive wealth.
(2) The print's class with the amplification factor only finite: `1 - k X X_W ≠ 0`.
-/

open Filter Topology Set

namespace XW

theorem no_stationary_wealth_small_noise {σF lam k r ρ : ℝ} (h1 : 0 < σF) (h3 : 0 < lam)
    (h4 : 0 < k) (h5 : 0 < r) (h6 : r < ρ) :
    ∃ s > 0, ∀ σy, 0 < σy → σy < s → NoStationaryWealth ⟨σF, σy, lam, k, r, ρ⟩ := by
  obtain ⟨b, hb⟩ : ∃ b, b = (lam/2 + 1/4 + 1)/r := ⟨_, rfl⟩
  have hrb : r*b = lam/2 + 1/4 + 1 := by rw [hb]; field_simp
  have hb0 : 0 < b := by rw [hb]; positivity
  have hc : Continuous fun σ : ℝ =>
      C1 ⟨σF, σ, lam, k, r, ρ⟩ ((σ/2+b*σ)^2) (2*(2*k*(lam+r)/σF^2)^2) := by
    simp only [C1, q0, M1, q2, M2, q4, KK, div_eq_mul_inv]; fun_prop
  have h0 : C1 ⟨σF, 0, lam, k, r, ρ⟩ (((0:ℝ)/2+b*0)^2) (2*(2*k*(lam+r)/σF^2)^2) = 0 := by
    unfold C1 q0 M1 q2 M2 q4 KK; simp
  have e1 : ∀ᶠ σ : ℝ in 𝓝 0,
      C1 ⟨σF, σ, lam, k, r, ρ⟩ ((σ/2+b*σ)^2) (2*(2*k*(lam+r)/σF^2)^2) < ρ - r :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp only [h0]; linarith)
  have e2 : ∀ᶠ σ : ℝ in 𝓝 0, k^2*σ^2 < 2*σF^2 :=
    (show Continuous fun σ : ℝ => k^2*σ^2 by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp; positivity)
  obtain ⟨s, hs, H⟩ := Metric.eventually_nhds_iff.mp (e1.and e2)
  refine ⟨s, hs, fun σy h2 hlt => ?_⟩
  obtain ⟨g1, g2⟩ := H (y := σy) (by rw [Real.dist_eq, sub_zero, abs_of_pos h2]; exact hlt)
  have hP : Par.Admissible ⟨σF, σy, lam, k, r, ρ⟩ := ⟨h1, h2, h3, h4, h5, h6⟩
  refine law_none hP (m := σy) (d := b*σy) (a := 2*k*(lam+r)/σF^2) h2 ?_ ?_ g1
  · show lam*σy/2 + σy^2/(4*σy) < r*(b*σy)
    have : σy^2/(4*σy) = σy/4 := by field_simp
    rw [this, ← mul_assoc, hrb]; nlinarith
  · intro X hX hbd
    refine step3 hP hX (c := σy/2+b*σy) (by positivity) ?_ g2.le hbd
    show σy^2 ≤ 4*r*(σy/2+b*σy)^2
    have e : 4*r*(σy/2+b*σy)^2 = σy^2*(r + 4*(r*b) + 4*(r*b)*b) := by ring
    rw [e, hrb]
    have : 1 ≤ r + 4*(lam/2+1/4+1) + 4*(lam/2+1/4+1)*b := by nlinarith [mul_pos h3 hb0]
    nlinarith [sq_nonneg σy]

theorem no_stationary_wealth_small_noise_print {σF lam k r ρ : ℝ} (h1 : 0 < σF) (h3 : 0 < lam)
    (h4 : 0 < k) (h5 : 0 < r) (h6 : r < ρ) :
    ∃ s > 0, ∀ σy, 0 < σy → σy < s → NoStationaryWealthPrint ⟨σF, σy, lam, k, r, ρ⟩ :=
  (no_stationary_wealth_small_noise h1 h3 h4 h5 h6).imp
    fun _ h => ⟨h.1, fun σy a b => (h.2 σy a b).print⟩

/-- The amplification factor is positive as soon as it is finite: only the limit at `W = ∞` is used. -/
theorem amp_pos_of_ne {P : Par} {X : ℝ × ℝ → ℝ} (hk : 0 < P.k) (hX : ContDiffOn ℝ 2 X pos)
    (hne : ∀ p ∈ pos, 1 - P.k*X p*DW X p ≠ 0)
    (hinf : ∀ y : ℝ, Tendsto (fun W => X (y, W)) atTop (𝓝 y)) :
    ∀ p ∈ pos, 0 < 1 - P.k*X p*DW X p := by
  have hconv : Convex ℝ pos := by
    have : pos = (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Ioi 0 := rfl
    rw [this]; exact (convex_Ioi 0).linear_preimage _
  have hcd : ContinuousOn (fun p => DW X p) pos :=
    (hX.continuousOn_fderiv_of_isOpen pos_open (by norm_num)).clm_apply continuousOn_const
  have hcont : ContinuousOn (fun p => 1 - P.k*X p*DW X p) pos :=
    continuousOn_const.sub ((continuousOn_const.mul hX.continuousOn).mul hcd)
  by_contra hcon
  push Not at hcon
  obtain ⟨p, hp, hle⟩ := hcon
  have hneg : ∀ q ∈ pos, 1 - P.k*X q*DW X q < 0 := by
    intro q hq
    by_contra h
    have hq0 : 0 ≤ 1 - P.k*X q*DW X q := not_lt.mp h
    obtain ⟨z, hz, h0⟩ := hconv.isPreconnected.intermediate_value hp hq hcont ⟨hle, hq0⟩
    exact hne z hz h0
  -- along `y = 0` the function `k X²/2 - W` increases, so `X²` cannot tend to `0`
  have hd : ∀ W ∈ Ioi (0:ℝ), HasDerivAt (fun W => P.k/2*X (0, W)^2 - W)
      (P.k*X (0, W)*DW X (0, W) - 1) W := by
    intro W hW
    have h1 : DifferentiableAt ℝ X (0, W) :=
      (hX.contDiffAt (pos_nhds (show (0, W) ∈ pos from hW))).differentiableAt (by norm_num)
    have h2 : HasDerivAt (fun W => X (0, W)) (DW X (0, W)) W :=
      h1.hasFDerivAt.comp_hasDerivAt W ((hasDerivAt_const W (0:ℝ)).prodMk (hasDerivAt_id W))
    exact (((h2.pow 2).const_mul (P.k/2)).sub (hasDerivAt_id W)).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun W => P.k/2*X (0, W)^2 - W) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun W h => (hd W h).continuousAt.continuousWithinAt)
      (fun W h => ?_) (fun W h => ?_)
    · rw [interior_Ioi] at h; exact (hd W h).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at h; rw [(hd W h).deriv]; linarith [hneg (0, W) h]
  have hlim : Tendsto (fun W => P.k/2*X (0, W)^2) atTop (𝓝 0) := by
    simpa using ((hinf 0).pow 2).const_mul (P.k/2)
  have hev := hlim.eventually (gt_mem_nhds one_pos)
  have hsq : 0 ≤ P.k/2*X (0, 1)^2 := by positivity
  obtain ⟨W', hW1', hW2'⟩ := (hev.and (eventually_ge_atTop 3)).exists
  have h3 := hmono (show (1:ℝ) ∈ Ioi 0 by simp) (show W' ∈ Ioi 0 by simp; linarith) (by linarith)
  simp only at h3
  linarith

/-- The print's class in the weakest wording: the amplification factor (14) is finite. -/
theorem print_of_finite {P : Par} {X : ℝ × ℝ → ℝ} (hk : 0 < P.k) (hX : ContDiffOn ℝ 2 X pos)
    (eq : ∀ p ∈ pos, C4 P X p = 0) (hne : ∀ p ∈ pos, 1 - P.k*X p*DW X p ≠ 0)
    (zero : ∀ y : ℝ, Tendsto (fun W => X (y, W)) (𝓝[>] 0) (𝓝 0))
    (infinity : ∀ y : ℝ, Tendsto (fun W => X (y, W)) atTop (𝓝 y))
    (slope : ∀ p ∈ pos, 0 ≤ Dy X p ∧ Dy X p ≤ 1) : PrintEquilibrium P X :=
  ⟨hX, eq, amp_pos_of_ne hk hX hne infinity, zero, infinity, slope⟩

end XW
#print axioms XW.no_stationary_wealth_small_noise_print
#print axioms XW.print_of_finite
