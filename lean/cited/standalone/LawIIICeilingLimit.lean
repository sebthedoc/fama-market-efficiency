/-
# Track D OP-2.3: Law III Ceiling Limit (`Δ → 0⁺`) and Theorem U Step 2 Transversality

Standalone Lean 4 formalization of two foundational analytical pieces of Law III
(`kasikirjoitus/core-sections/appendix-strategic-law.qmd`):

## Part (a): `Δ → 0⁺` Ceiling Limit for `π₂(Δ)`
1. **General remainder-bound ceiling limit (`tendsto_pi2_ratio_of_remainder_bound`):**
   If `π₂(Δ) = (C₂ / 2) * σ * √(Sigma0 * Δ) * (1 + rem Δ)` with `C₂, σ, Sigma0 > 0` and
   `|rem Δ| ≤ K * Δ ^ α` for some `K ≥ 0`, `α > 0` on `(0, δ₀)`, then
   `π₂(Δ) / ((C₂ / 2) * σ * √(Sigma0 * Δ)) → 1` as `Δ → 0⁺`.
2. **Exact scaling limit (`tendsto_pi2_div_sqrt_of_remainder_bound`):**
   `π₂(Δ) / √Δ → (C₂ / 2) * σ * √Sigma0` as `Δ → 0⁺`.
3. **Entry-window survival / non-vacuity corollaries
   (`eventually_entry_under_ceiling`, `eventually_monopoly_binds_above_ceiling`):**
   For `k(Δ) = c * σ * √(Sigma0 * Δ)`:
   - if `c < C₂ / 2`, then eventually `k(Δ) < π₂(Δ)` for all sufficiently small `Δ > 0`
     (second insider enters);
   - if `c > C₂ / 2`, then eventually `π₂(Δ) < k(Δ)` for all sufficiently small `Δ > 0`
     (monopoly ceiling binds).
4. **Unconditional exact repo ceiling limit (`tendsto_pi2_exact_ratio`,
   `tendsto_pi2_exact_div_sqrt`):**
   For the exact equilibrium formulas
     `ω_N(r) = ((N + 1) * r - 1) / (r * √r * (1 + (N - 1) * r))`,
     `Θ(r, q) = q * √(r * (1 - r)) / (1 - q * √r)`,
     `C₂(r̄) = Θ(r̄, 1)`,
     `π₂_exact(σ, Sigma0, ν, r₂, Δ) = (1 / 2) * σ * √(Sigma0 * Δ) * Θ(r₂ Δ, exp(-ν * Δ))`,
   when `r̄ ∈ (1/3, 1)` is the unique root of `ω₂(r̄) = 1` (with `r̄ ∈ (0.5303, 0.5304)`)
   and `r₂ Δ ∈ (1/3, 1)` solves `ω₂(r₂ Δ) = exp(-ν * Δ)` for `Δ > 0`, we prove
   `r₂ Δ → r̄` as `Δ → 0⁺`, hence unconditionally
     `π₂_exact(σ, Sigma0, ν, r₂, Δ) / ((C₂(r̄) / 2) * σ * √(Sigma0 * Δ)) → 1`
   and
     `π₂_exact(σ, Sigma0, ν, r₂, Δ) / √Δ → (C₂(r̄) / 2) * σ * √Sigma0`
   as `Δ → 0⁺`.

## Part (b): 1D Monotone-Map Transversality for Theorem U Step 2
1. **General 1D transversality uniqueness & existence:**
   - `unique_root_of_strictAntiOn`, `unique_root_of_strictMonoOn`: at most one root on `I`.
   - `strictAntiOn_of_deriv_neg`, `strictMonoOn_of_deriv_pos`: derivative criteria on
     convex intervals.
   - `existsUnique_root_of_deriv_neg`, `existsUnique_root_of_deriv_pos`: existence,
     uniqueness, and interior location in `(a, b)` under opposite endpoint signs.
   - `repelling_fixed_point_of_deriv_gt_one`: for `G(x) = F(x) - x` with `F'(x) > 1`,
     a fixed point `x*` is strictly repelling (`F(x) < x` for `x < x*`, `F(x) > x`
     for `x > x*`).
2. **Direct specialization to Theorem U Step 2 (all `N ≥ 1`, `q ∈ (0, 1)`):**
   Exact repo equations:
     `P_N(r) = ((N + 1) * r - 1) / (r * √(1 - r))`,
     `H_N(r) = q * √r * (1 + (N - 1) * r) / √(1 - r)`,
     `Q_N(r) = -3 * (N² - 1) * r² + (4 * N - 6) * r + 3`.
   We prove:
   - `hasDerivAt_omegaN`: exact derivative `ω_N'(r) = Q_N(r) / (2 * r² * √r * (1 + (N - 1) * r)²)`.
   - `omegaN_sign_structure`: unique root `r* ∈ (1/(N+1), 1)` of `ω_N(r) = q`, with
     `ω_N(r) < q` on `(1/(N+1), r*)` and `ω_N(r) > q` on `(r*, 1)`.
   - `existsUnique_theoremU_step2_root`: unique equilibrium root `r* ∈ (1/(N+1), 1)` of
     `P_N(r) = H_N(r)`.
   - `theoremU_step2_repelling`: `r < r* → P_N(r) < H_N(r)` and `r* < r → H_N(r) < P_N(r)`.
   - `theoremU_step2_orbit_strictMono_or_anti`: any orbit in `(1/(N+1), 1)` satisfying
     `P_N(r_t) = H_N(r_{t+1})` with `r_0 < r*` is strictly decreasing, and with `r_0 > r*`
     is strictly increasing.
   - `existsUnique_rbar_duopoly`: unique `r̄ ∈ (1/3, 1)` with `ω₂(r̄) = 1`, satisfying
     `5303 / 10000 < r̄ < 5304 / 10000`.

## Part (c): Bundled Headline Theorem
`lawIII_ceiling_transversality_headline`.

All proofs are axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only),
with no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`,
`implemented_by`, or `extern`.
-/
import Mathlib

namespace Fama.TrackD.LawIIICeilingLimit

open Set Filter Topology

/-! ### Part 1: General `Δ → 0⁺` Ceiling Limit and Entry-Window Corollaries -/

/-- Exact normalized ratio for `π₂(Δ) = (C₂ / 2) * σ * √(Sigma0 * Δ) * (1 + rem Δ)`
for `Δ > 0` with `C₂, σ, Sigma0 > 0`. -/
lemma pi2_normalized_ratio_eq {C₂ σ Sigma0 Δ : ℝ} {rem : ℝ → ℝ}
    (hC₂ : 0 < C₂) (hσ : 0 < σ) (hSigma0 : 0 < Sigma0) (hΔ : 0 < Δ) :
    ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) * (1 + rem Δ)) /
        ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)) = 1 + rem Δ := by
  have hden : (C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) ≠ 0 := by
    positivity
  exact mul_div_cancel_left₀ (1 + rem Δ) hden

/-- General `Δ → 0⁺` ceiling limit from a power-law remainder bound
`|rem Δ| ≤ K * Δ ^ α` (`α > 0`, `K ≥ 0`) on `(0, δ₀)`. -/
theorem tendsto_pi2_ratio_of_remainder_bound
    {C₂ σ Sigma0 K α δ₀ : ℝ} {pi2 rem : ℝ → ℝ}
    (hC₂ : 0 < C₂) (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hα : 0 < α) (hδ₀ : 0 < δ₀)
    (hdecomp : ∀ Δ ∈ Ioo (0 : ℝ) δ₀,
      pi2 Δ = (C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) * (1 + rem Δ))
    (hrem : ∀ Δ ∈ Ioo (0 : ℝ) δ₀, |rem Δ| ≤ K * Δ ^ α) :
    Tendsto
      (fun Δ : ℝ => pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hpow0 : Tendsto (fun Δ : ℝ => K * Δ ^ α) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun Δ : ℝ => Δ ^ α) 0 :=
      (Real.continuous_rpow_const hα.le).continuousAt
    have h1 : Tendsto (fun Δ : ℝ => Δ ^ α) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ α)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hα.ne'] at h1
    simpa using tendsto_const_nhds.mul h1
  have hrem0 : Tendsto rem (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine squeeze_zero_norm' ?_ hpow0
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with Δ hΔ
    simpa [Real.norm_eq_abs] using hrem Δ hΔ
  have hlim : Tendsto (fun Δ : ℝ => 1 + rem Δ) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hrem0
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with Δ hΔ
  rw [hdecomp Δ hΔ, pi2_normalized_ratio_eq hC₂ hσ hSigma0 hΔ.1]

/-- Exact scaling limit `π₂(Δ) / √Δ → (C₂ / 2) * σ * √Sigma0` as `Δ → 0⁺`
from the power-law remainder bound. -/
theorem tendsto_pi2_div_sqrt_of_remainder_bound
    {C₂ σ Sigma0 K α δ₀ : ℝ} {pi2 rem : ℝ → ℝ}
    (hC₂ : 0 < C₂) (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hα : 0 < α) (hδ₀ : 0 < δ₀)
    (hdecomp : ∀ Δ ∈ Ioo (0 : ℝ) δ₀,
      pi2 Δ = (C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) * (1 + rem Δ))
    (hrem : ∀ Δ ∈ Ioo (0 : ℝ) δ₀, |rem Δ| ≤ K * Δ ^ α) :
    Tendsto
      (fun Δ : ℝ => pi2 Δ / Real.sqrt Δ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((C₂ / 2) * σ * Real.sqrt Sigma0)) := by
  have hratio := tendsto_pi2_ratio_of_remainder_bound hC₂ hσ hSigma0 hα hδ₀ hdecomp hrem
  have hmul :
      Tendsto
        (fun Δ : ℝ =>
          ((C₂ / 2) * σ * Real.sqrt Sigma0) *
            (pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (((C₂ / 2) * σ * Real.sqrt Sigma0) * 1)) :=
    tendsto_const_nhds.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔpos : 0 < Δ := hΔ
  rw [Real.sqrt_mul hSigma0.le Δ]
  have hc_ne : (C₂ / 2) * σ * Real.sqrt Sigma0 ≠ 0 := by positivity
  have hsΔ_ne : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔpos)
  field_simp [hc_ne, hsΔ_ne]

/-- **Entry-window corollary (under the ceiling):** if `π₂(Δ) / ((C₂ / 2) * σ * √(Sigma0 * Δ)) → 1`
as `Δ → 0⁺` and `c < C₂ / 2`, then eventually `c * σ * √(Sigma0 * Δ) < π₂(Δ)` for all
sufficiently small `Δ > 0` (the second insider enters). -/
theorem eventually_entry_under_ceiling
    {C₂ σ Sigma0 c : ℝ} {pi2 : ℝ → ℝ}
    (hC₂ : 0 < C₂) (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hc : c < C₂ / 2)
    (hlim : Tendsto
      (fun Δ : ℝ => pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), c * σ * Real.sqrt (Sigma0 * Δ) < pi2 Δ := by
  have hlt : c / (C₂ / 2) < 1 := (div_lt_one (by positivity)).mpr hc
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      c / (C₂ / 2) < pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)) :=
    hlim.eventually (Ioi_mem_nhds hlt)
  filter_upwards [hev, self_mem_nhdsWithin] with Δ hΔlt hΔpos
  have hΔ : 0 < Δ := hΔpos
  have hden : 0 < (C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) := by positivity
  have := (lt_div_iff₀ hden).mp hΔlt
  have hsimp : c / (C₂ / 2) * ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)) =
      c * σ * Real.sqrt (Sigma0 * Δ) := by
    have hC2_ne : C₂ ≠ 0 := ne_of_gt hC₂
    field_simp [hC2_ne]
  rwa [hsimp] at this

/-- **Entry-window corollary (above the ceiling):** if `π₂(Δ) / ((C₂ / 2) * σ * √(Sigma0 * Δ)) → 1`
as `Δ → 0⁺` and `C₂ / 2 < c`, then eventually `π₂(Δ) < c * σ * √(Sigma0 * Δ)` for all
sufficiently small `Δ > 0` (the monopoly ceiling binds). -/
theorem eventually_monopoly_binds_above_ceiling
    {C₂ σ Sigma0 c : ℝ} {pi2 : ℝ → ℝ}
    (hC₂ : 0 < C₂) (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hc : C₂ / 2 < c)
    (hlim : Tendsto
      (fun Δ : ℝ => pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ))) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ), pi2 Δ < c * σ * Real.sqrt (Sigma0 * Δ) := by
  have hgt : 1 < c / (C₂ / 2) := (one_lt_div (by positivity)).mpr hc
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      pi2 Δ / ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)) < c / (C₂ / 2) :=
    hlim.eventually (Iio_mem_nhds hgt)
  filter_upwards [hev, self_mem_nhdsWithin] with Δ hΔlt hΔpos
  have hΔ : 0 < Δ := hΔpos
  have hden : 0 < (C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ) := by positivity
  have := (div_lt_iff₀ hden).mp hΔlt
  have hsimp : c / (C₂ / 2) * ((C₂ / 2) * σ * Real.sqrt (Sigma0 * Δ)) =
      c * σ * Real.sqrt (Sigma0 * Δ) := by
    have hC2_ne : C₂ ≠ 0 := ne_of_gt hC₂
    field_simp [hC2_ne]
  rwa [hsimp] at this

/-! ### Part 2: General 1D Monotone-Map Transversality (Theorem U Step 2 core) -/

/-- A strictly antitone function on `I` has at most one root in `I`. -/
theorem unique_root_of_strictAntiOn {G : ℝ → ℝ} {I : Set ℝ}
    (hanti : StrictAntiOn G I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hGx : G x = 0) (hGy : G y = 0) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have : G y < G x := hanti hx hy hlt
    linarith
  · exact heq
  · have : G x < G y := hanti hy hx hgt
    linarith

/-- A strictly monotone function on `I` has at most one root in `I`. -/
theorem unique_root_of_strictMonoOn {G : ℝ → ℝ} {I : Set ℝ}
    (hmono : StrictMonoOn G I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hGx : G x = 0) (hGy : G y = 0) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · have : G x < G y := hmono hx hy hlt
    linarith
  · exact heq
  · have : G y < G x := hmono hy hx hgt
    linarith

/-- **Derivative transversality criterion (decreasing):** if `G` is continuous on a convex
set `I` and `G'(x) < 0` on `interior I`, then `G` is strictly antitone on `I`. -/
theorem strictAntiOn_of_hasDerivAt_neg {G G' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I)
    (hcont : ContinuousOn G I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt G (G' x) x)
    (hneg : ∀ x ∈ interior I, G' x < 0) :
    StrictAntiOn G I :=
  strictAntiOn_of_deriv_neg hconv hcont (fun x hx => by
    rw [(hderiv x hx).deriv]
    exact hneg x hx)

/-- **Derivative transversality criterion (increasing):** if `G` is continuous on a convex
set `I` and `G'(x) > 0` on `interior I`, then `G` is strictly monotone on `I`. -/
theorem strictMonoOn_of_hasDerivAt_pos {G G' : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I)
    (hcont : ContinuousOn G I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt G (G' x) x)
    (hpos : ∀ x ∈ interior I, 0 < G' x) :
    StrictMonoOn G I :=
  strictMonoOn_of_deriv_pos hconv hcont (fun x hx => by
    rw [(hderiv x hx).deriv]
    exact hpos x hx)

/-- **1D Transversality Existence & Uniqueness (`G' < 0`, e.g. `F' < 1`):**
If `a < b`, `G` is continuous on `[a, b]`, `G'(x) < 0` on `(a, b)`, and
`G(a) > 0 > G(b)`, then there exists a unique root `x* ∈ [a, b]` of `G`, and
in fact `x* ∈ (a, b)`. -/
theorem existsUnique_root_of_deriv_neg {G G' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn G (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt G (G' x) x)
    (hneg : ∀ x ∈ Ioo a b, G' x < 0)
    (ha : 0 < G a) (hb : G b < 0) :
    ∃ x ∈ Ioo a b, G x = 0 ∧ ∀ y ∈ Icc a b, G y = 0 → y = x := by
  have hanti : StrictAntiOn G (Icc a b) :=
    strictAntiOn_of_hasDerivAt_neg (convex_Icc a b) hcont
      (fun x hx => hderiv x (by simpa [interior_Icc] using hx))
      (fun x hx => hneg x (by simpa [interior_Icc] using hx))
  have hmem : (0 : ℝ) ∈ Icc (G b) (G a) := ⟨hb.le, ha.le⟩
  obtain ⟨x, hxIcc, hGx⟩ := intermediate_value_Icc' hab.le hcont hmem
  have hx_ne_a : x ≠ a := fun h => by rw [h] at hGx; linarith
  have hx_ne_b : x ≠ b := fun h => by rw [h] at hGx; linarith
  have hxIoo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hxIcc.1 hx_ne_a.symm, lt_of_le_of_ne hxIcc.2 hx_ne_b⟩
  exact ⟨x, hxIoo, hGx, fun y hy hGy => unique_root_of_strictAntiOn hanti hy hxIcc hGy hGx⟩

/-- **1D Transversality Existence & Uniqueness (`G' > 0`, e.g. `F' > 1`):**
If `a < b`, `G` is continuous on `[a, b]`, `G'(x) > 0` on `(a, b)`, and
`G(a) < 0 < G(b)`, then there exists a unique root `x* ∈ [a, b]` of `G`, and
in fact `x* ∈ (a, b)`. -/
theorem existsUnique_root_of_deriv_pos {G G' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hcont : ContinuousOn G (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt G (G' x) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < G' x)
    (ha : G a < 0) (hb : 0 < G b) :
    ∃ x ∈ Ioo a b, G x = 0 ∧ ∀ y ∈ Icc a b, G y = 0 → y = x := by
  have hmono : StrictMonoOn G (Icc a b) :=
    strictMonoOn_of_hasDerivAt_pos (convex_Icc a b) hcont
      (fun x hx => hderiv x (by simpa [interior_Icc] using hx))
      (fun x hx => hpos x (by simpa [interior_Icc] using hx))
  have hmem : (0 : ℝ) ∈ Icc (G a) (G b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, hxIcc, hGx⟩ := intermediate_value_Icc hab.le hcont hmem
  have hx_ne_a : x ≠ a := fun h => by rw [h] at hGx; linarith
  have hx_ne_b : x ≠ b := fun h => by rw [h] at hGx; linarith
  have hxIoo : x ∈ Ioo a b := ⟨lt_of_le_of_ne hxIcc.1 hx_ne_a.symm, lt_of_le_of_ne hxIcc.2 hx_ne_b⟩
  exact ⟨x, hxIoo, hGx, fun y hy hGy => unique_root_of_strictMonoOn hmono hy hxIcc hGy hGx⟩

/-- **Repelling / isolated fixed point (`F' > 1`):**
For `G(x) = F(x) - x`, if `F'(x) > 1` on `interior I` and `F(x*) = x*`, then
`F(x) < x` for `x < x*` and `x < F(x)` for `x > x*` (in `I`). -/
theorem repelling_fixed_point_of_deriv_gt_one {F F' : ℝ → ℝ} {I : Set ℝ} {xstar : ℝ}
    (hconv : Convex ℝ I)
    (hcont : ContinuousOn F I)
    (hderiv : ∀ x ∈ interior I, HasDerivAt F (F' x) x)
    (hgt1 : ∀ x ∈ interior I, 1 < F' x)
    (hxstar : xstar ∈ I) (hfix : F xstar = xstar) :
    (∀ x ∈ I, x < xstar → F x < x) ∧ (∀ x ∈ I, xstar < x → x < F x) := by
  let G : ℝ → ℝ := fun x => F x - x
  have hGmono : StrictMonoOn G I :=
    strictMonoOn_of_hasDerivAt_pos hconv (hcont.sub continuousOn_id)
      (fun x hx => (hderiv x hx).sub (hasDerivAt_id x))
      (fun x hx => sub_pos.mpr (hgt1 x hx))
  have hGxstar : G xstar = 0 := sub_eq_zero.mpr hfix
  constructor
  · intro x hx hlt
    have : G x < G xstar := hGmono hx hxstar hlt
    dsimp [G] at this
    linarith
  · intro x hx hgt
    have : G xstar < G x := hGmono hxstar hx hgt
    dsimp [G] at this
    linarith

/-! ### Part 3: Specialization to Theorem U Step 2 (`P_N`, `H_N`, `ω_N`, `Q_N`) -/

/-- Left-hand side of Theorem U Step 2 equation (III):
`P_N(r) = ((N + 1) * r - 1) / (r * √(1 - r))`. -/
noncomputable def P_N (N : ℕ) (r : ℝ) : ℝ :=
  (((N : ℝ) + 1) * r - 1) / (r * Real.sqrt (1 - r))

/-- Right-hand side of Theorem U Step 2 equation (III):
`H_N(r) = q * √r * (1 + (N - 1) * r) / √(1 - r)`. -/
noncomputable def H_N (N : ℕ) (q r : ℝ) : ℝ :=
  q * Real.sqrt r * (1 + ((N : ℝ) - 1) * r) / Real.sqrt (1 - r)

/-- Characteristic ratio `ω_N(r) = ((N + 1) * r - 1) / (r * √r * (1 + (N - 1) * r))`,
so `P_N(r) = H_N(r) ↔ ω_N(r) = q` on `(1/(N+1), 1)`. -/
noncomputable def omegaN (N : ℕ) (r : ℝ) : ℝ :=
  (((N : ℝ) + 1) * r - 1) / (r * Real.sqrt r * (1 + ((N : ℝ) - 1) * r))

/-- Quadratic numerator in the logarithmic derivative of `ω_N`:
`Q_N(r) = -3 * (N² - 1) * r² + (4 * N - 6) * r + 3`. -/
def Q_N (N : ℕ) (r : ℝ) : ℝ :=
  -3 * ((N : ℝ) ^ 2 - 1) * r ^ 2 + (4 * (N : ℝ) - 6) * r + 3

/-- Profit factor `Θ(r, q) = q * √(r * (1 - r)) / (1 - q * √r)` from Lemma A1(b). -/
noncomputable def Theta (r q : ℝ) : ℝ :=
  q * Real.sqrt (r * (1 - r)) / (1 - q * Real.sqrt r)

/-- Duopoly ceiling constant as a function of `r̄`: `C₂(r̄) = Θ(r̄, 1)`. -/
noncomputable def C2_of (rbar : ℝ) : ℝ :=
  Theta rbar 1

/-- Exact duopoly profit `π₂(Δ) = (1/2) * σ * √(Sigma0 * Δ) * Θ(r₂(Δ), exp(-ν * Δ))`. -/
noncomputable def pi2_exact (σ Sigma0 ν : ℝ) (r2 : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  (1 / 2) * σ * Real.sqrt (Sigma0 * Δ) * Theta (r2 Δ) (Real.exp (-ν * Δ))

/-- Equivalence of `P_N(r) = H_N(r)` and `ω_N(r) = q` on `(0, 1)`. -/
lemma P_N_eq_H_N_iff_omegaN_eq {N : ℕ} (hN : 1 ≤ N) {q r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    P_N N r = H_N N q r ↔ omegaN N r = q := by
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_pos : 0 < 1 + ((N : ℝ) - 1) * r := by nlinarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1mr : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1mr
  unfold P_N H_N omegaN
  rw [div_eq_div_iff (by positivity) (by positivity),
      div_eq_iff (by positivity)]
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  constructor <;> intro h
  · have hcancel : (((N : ℝ) + 1) * r - 1) =
        q * (r * Real.sqrt r * (1 + ((N : ℝ) - 1) * r)) := by
      have : (((N : ℝ) + 1) * r - 1) * Real.sqrt (1 - r) =
          q * (r * Real.sqrt r * (1 + ((N : ℝ) - 1) * r)) * Real.sqrt (1 - r) := by
        linarith
      exact mul_right_cancel₀ hs1mr.ne' this
    exact hcancel
  · rw [h]; ring

/-- Sign comparison between `P_N(r)` and `H_N(r)` matches `omegaN(r)` vs `q`. -/
lemma P_N_lt_H_N_iff_omegaN_lt {N : ℕ} (hN : 1 ≤ N) {q r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    P_N N r < H_N N q r ↔ omegaN N r < q := by
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_pos : 0 < 1 + ((N : ℝ) - 1) * r := by nlinarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1mr : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1mr
  unfold P_N H_N omegaN
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
      div_lt_iff₀ (by positivity)]
  have : q * Real.sqrt r * (1 + ((N : ℝ) - 1) * r) * (r * Real.sqrt (1 - r)) =
      q * (r * Real.sqrt r * (1 + ((N : ℝ) - 1) * r)) * Real.sqrt (1 - r) := by ring
  rw [this]
  exact mul_lt_mul_iff_left₀ hs1mr

/-- Sign comparison: `H_N(r) < P_N(r) ↔ q < omegaN(r)`. -/
lemma H_N_lt_P_N_iff_lt_omegaN {N : ℕ} (hN : 1 ≤ N) {q r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    H_N N q r < P_N N r ↔ q < omegaN N r := by
  have hr0 : 0 < r := hr.1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_pos : 0 < 1 + ((N : ℝ) - 1) * r := by nlinarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hs1mr : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr h1mr
  unfold P_N H_N omegaN
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
      lt_div_iff₀ (by positivity)]
  have : q * Real.sqrt r * (1 + ((N : ℝ) - 1) * r) * (r * Real.sqrt (1 - r)) =
      q * (r * Real.sqrt r * (1 + ((N : ℝ) - 1) * r)) * Real.sqrt (1 - r) := by ring
  rw [this]
  exact mul_lt_mul_iff_left₀ hs1mr

/-- Endpoints of `ω_N`: `ω_N(1/(N+1)) = 0` and `ω_N(1) = 1`. -/
lemma omegaN_left {N : ℕ} (hN : 1 ≤ N) : omegaN N (1 / ((N : ℝ) + 1)) = 0 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hne : ((N : ℝ) + 1) ≠ 0 := by linarith
  unfold omegaN
  rw [mul_one_div_cancel hne, sub_self, zero_div]

lemma omegaN_one {N : ℕ} (hN : 1 ≤ N) : omegaN N 1 = 1 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold omegaN
  have hnum : ((N : ℝ) + 1) * 1 - 1 = (N : ℝ) := by ring
  have hden : 1 * Real.sqrt 1 * (1 + ((N : ℝ) - 1) * 1) = (N : ℝ) := by
    rw [Real.sqrt_one]; ring
  rw [hnum, hden, div_self (by linarith)]

/-- Exact derivative of `ω_N` for `r > 0` and `N ≥ 1`:
`ω_N'(r) = Q_N(r) / (2 * r² * √r * (1 + (N - 1) * r)²)`. -/
theorem hasDerivAt_omegaN {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (omegaN N)
      (Q_N N r / (2 * r ^ 2 * Real.sqrt r * (1 + ((N : ℝ) - 1) * r) ^ 2)) r := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc_pos : 0 < 1 + ((N : ℝ) - 1) * r := by nlinarith
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hu : HasDerivAt (fun x : ℝ => ((N : ℝ) + 1) * x - 1) ((N : ℝ) + 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((N : ℝ) + 1)).sub_const (1 : ℝ)
  have hv1 : HasDerivAt (fun x : ℝ => x * Real.sqrt x)
      (1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) r :=
    (hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')
  have hv2 : HasDerivAt (fun x : ℝ => 1 + ((N : ℝ) - 1) * x) ((N : ℝ) - 1) r := by
    have hmul : HasDerivAt (fun x : ℝ => ((N : ℝ) - 1) * x) (((N : ℝ) - 1) * 1) r :=
      (hasDerivAt_id r).const_mul ((N : ℝ) - 1)
    have hadd : HasDerivAt (fun x : ℝ => ((N : ℝ) - 1) * x + 1) (((N : ℝ) - 1) * 1) r :=
      hmul.add_const (1 : ℝ)
    rw [mul_one] at hadd
    have heq : (fun x : ℝ => 1 + ((N : ℝ) - 1) * x) = (fun x : ℝ => ((N : ℝ) - 1) * x + 1) := by
      ext x; ring
    rwa [heq]
  have hv : HasDerivAt (fun x : ℝ => x * Real.sqrt x * (1 + ((N : ℝ) - 1) * x))
      ((1 * Real.sqrt r + r * (1 / (2 * Real.sqrt r))) * (1 + ((N : ℝ) - 1) * r) +
        (r * Real.sqrt r) * ((N : ℝ) - 1)) r :=
    hv1.mul hv2
  have hdiv := hu.div hv (by positivity)
  have hfn : omegaN N = (fun x : ℝ => (((N : ℝ) + 1) * x - 1) / (x * Real.sqrt x * (1 + ((N : ℝ) - 1) * x))) := rfl
  rw [hfn]
  convert hdiv using 1
  unfold Q_N
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hsr_ne : Real.sqrt r ≠ 0 := hsr.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  have hc_ne : 1 + ((N : ℝ) - 1) * r ≠ 0 := hc_pos.ne'
  field_simp [hsr_ne, hr_ne, hc_ne]
  rw [hsq]
  ring

/-- `Q_N` is strictly decreasing on `[1/(N+1), ∞)` for all `N ≥ 1`. -/
lemma strictAntiOn_Q_N {N : ℕ} (hN : 1 ≤ N) :
    StrictAntiOn (Q_N N) (Ici (1 / ((N : ℝ) + 1))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · unfold Q_N
    fun_prop
  · intro x hx
    rw [interior_Ici] at hx
    have hderiv : HasDerivAt (Q_N N) (-6 * ((N : ℝ) ^ 2 - 1) * x + (4 * (N : ℝ) - 6)) x := by
      unfold Q_N
      have h1 : HasDerivAt (fun r : ℝ => -3 * ((N : ℝ) ^ 2 - 1) * r ^ 2)
          (-6 * ((N : ℝ) ^ 2 - 1) * x) x := by
        have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert hp.const_mul (-3 * ((N : ℝ) ^ 2 - 1)) using 1
        ring
      have h2 : HasDerivAt (fun r : ℝ => (4 * (N : ℝ) - 6) * r) (4 * (N : ℝ) - 6) x := by
        simpa using (hasDerivAt_id x).const_mul (4 * (N : ℝ) - 6)
      exact (h1.add h2).add_const (3 : ℝ)
    rw [hderiv.deriv]
    have hN1_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by nlinarith
    have hx_gt : 1 / ((N : ℝ) + 1) < x := hx
    have hbound : -6 * ((N : ℝ) ^ 2 - 1) * x ≤ -6 * ((N : ℝ) ^ 2 - 1) * (1 / ((N : ℝ) + 1)) := by
      nlinarith
    have hval : -6 * ((N : ℝ) ^ 2 - 1) * (1 / ((N : ℝ) + 1)) + (4 * (N : ℝ) - 6) =
        -2 * (N : ℝ) := by
      have hne : (N : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    linarith

/-- Endpoint value `Q_N(1/(N+1)) = 4N / (N+1) > 0`. -/
lemma Q_N_left_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Q_N N (1 / ((N : ℝ) + 1)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hne : (N : ℝ) + 1 ≠ 0 := by linarith
  have heq : Q_N N (1 / ((N : ℝ) + 1)) = 4 * (N : ℝ) / ((N : ℝ) + 1) := by
    unfold Q_N
    field_simp [hne]
    ring
  rw [heq]
  positivity

/-- Endpoint value `Q_N(1) = N * (4 - 3N)` (strictly negative for `N ≥ 2`). -/
lemma Q_N_one_eq (N : ℕ) : Q_N N 1 = (N : ℝ) * (4 - 3 * (N : ℝ)) := by
  unfold Q_N; ring

/-- `ω_N` is continuous on `(0, ∞)`. -/
lemma continuousOn_omegaN_Ioi {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (omegaN N) (Ioi (0 : ℝ)) := fun _ hr =>
  (hasDerivAt_omegaN hN hr).continuousAt.continuousWithinAt

/-- **Key sign structure of Theorem U Step 2 (all `N ≥ 1`, `q ∈ (0, 1)`):**
`ω_N(r) = q` has a unique root `r* ∈ (1/(N+1), 1)`, with `ω_N < q` on `(1/(N+1), r*)`
and `ω_N > q` on `(r*, 1)`. -/
theorem omegaN_sign_structure {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ rstar ∈ Ioo (1 / ((N : ℝ) + 1)) 1,
      omegaN N rstar = q ∧
      (∀ r ∈ Ioo (1 / ((N : ℝ) + 1)) rstar, omegaN N r < q) ∧
      (∀ r ∈ Ioo rstar 1, q < omegaN N r) := by
  set a : ℝ := 1 / ((N : ℝ) + 1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_pos : 0 < a := by positivity
  have ha_lt_one : a < 1 := by
    dsimp [a]
    rw [div_lt_one (by linarith)]
    linarith
  have hcont : ContinuousOn (omegaN N) (Icc a 1) :=
    (continuousOn_omegaN_Ioi hN).mono (fun _ hr => lt_of_lt_of_le ha_pos hr.1)
  have hwa : omegaN N a = 0 := omegaN_left hN
  have hw1 : omegaN N 1 = 1 := omegaN_one hN
  by_cases hN_eq1 : N = 1
  · -- Case `N = 1`: `Q_1(r) = 3 - 2r > 0` on `(1/2, 1)`, so `ω_1` is strictly increasing on `[1/2, 1]`.
    subst hN_eq1
    have hQpos : ∀ x ∈ Ioo a 1, 0 < Q_N 1 x := by
      intro x hx
      unfold Q_N
      norm_num
      linarith [hx.2]
    have hderiv_pos : ∀ x ∈ Ioo a 1,
        0 < Q_N 1 x / (2 * x ^ 2 * Real.sqrt x * (1 + (((1 : ℕ) : ℝ) - 1) * x) ^ 2) := by
      intro x hx
      have hx0 : 0 < x := lt_trans ha_pos hx.1
      have hQ := hQpos x hx
      positivity
    obtain ⟨rstar, hrstar, hwr, _⟩ :=
      existsUnique_root_of_deriv_pos ha_lt_one (hcont.sub continuousOn_const)
        (fun x hx => (hasDerivAt_omegaN hN (lt_trans ha_pos hx.1)).sub_const q)
        hderiv_pos (by dsimp; rw [hwa]; linarith) (by dsimp; rw [hw1]; linarith)
    have hmono : StrictMonoOn (omegaN 1) (Icc a 1) :=
      strictMonoOn_of_hasDerivAt_pos (convex_Icc a 1) hcont
        (fun x hx => hasDerivAt_omegaN hN (lt_trans ha_pos (by simpa [interior_Icc] using hx : x ∈ Ioo a 1).1))
        (fun x hx => hderiv_pos x (by simpa [interior_Icc] using hx))
    have hwr' : omegaN 1 rstar = q := sub_eq_zero.mp hwr
    refine ⟨rstar, hrstar, hwr', ?_, ?_⟩
    · intro r hr
      rw [← hwr']
      exact hmono ⟨hr.1.le, (lt_trans hr.2 hrstar.2).le⟩ ⟨hrstar.1.le, hrstar.2.le⟩ hr.2
    · intro r hr
      rw [← hwr']
      exact hmono ⟨hrstar.1.le, hrstar.2.le⟩ ⟨(lt_trans hrstar.1 hr.1).le, hr.2.le⟩ hr.1
  · -- Case `N ≥ 2`: `Q_N` decreases strictly from `> 0` at `a` to `< 0` at `1`, with unique zero `rp ∈ (a, 1)`.
    have hN2 : 2 ≤ N := by omega
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hQa : 0 < Q_N N a := Q_N_left_pos hN
    have hQ1 : Q_N N 1 < 0 := by rw [Q_N_one_eq]; nlinarith
    have hQcont : ContinuousOn (Q_N N) (Icc a 1) := by unfold Q_N; fun_prop
    obtain ⟨rp, hrp, hQrp⟩ :=
      intermediate_value_Icc' ha_lt_one.le hQcont ⟨hQ1.le, hQa.le⟩
    have hrp_Ioo : rp ∈ Ioo a 1 := by
      refine ⟨lt_of_le_of_ne hrp.1 ?_, lt_of_le_of_ne hrp.2 ?_⟩
      · intro h; rw [← h] at hQrp; linarith
      · intro h; rw [h] at hQrp; linarith
    have hQanti := strictAntiOn_Q_N hN
    -- `ω_N` strictly increasing on `[a, rp]`
    have hmono_left : StrictMonoOn (omegaN N) (Icc a rp) := by
      refine strictMonoOn_of_hasDerivAt_pos (convex_Icc a rp)
        (hcont.mono (Icc_subset_Icc_right hrp_Ioo.2.le))
        (fun x hx => hasDerivAt_omegaN hN (lt_trans ha_pos (by simpa [interior_Icc] using hx : x ∈ Ioo a rp).1))
        (fun x hx => ?_)
      have hx' : x ∈ Ioo a rp := by simpa [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans ha_pos hx'.1
      have hQx : 0 < Q_N N x := by
        rw [← hQrp]
        exact hQanti hx'.1.le hrp_Ioo.1.le hx'.2
      have hc : 0 < 1 + ((N : ℝ) - 1) * x := by nlinarith
      positivity
    -- `ω_N` strictly decreasing on `[rp, 1]`
    have hanti_right : StrictAntiOn (omegaN N) (Icc rp 1) := by
      refine strictAntiOn_of_hasDerivAt_neg (convex_Icc rp 1)
        (hcont.mono (Icc_subset_Icc_left hrp_Ioo.1.le))
        (fun x hx => hasDerivAt_omegaN hN (lt_trans ha_pos (lt_trans hrp_Ioo.1 (by simpa [interior_Icc] using hx : x ∈ Ioo rp 1).1)))
        (fun x hx => ?_)
      have hx' : x ∈ Ioo rp 1 := by simpa [interior_Icc] using hx
      have hx0 : 0 < x := lt_trans ha_pos (lt_trans hrp_Ioo.1 hx'.1)
      have hQx : Q_N N x < 0 := by
        rw [← hQrp]
        exact hQanti hrp_Ioo.1.le (lt_trans hrp_Ioo.1 hx'.1).le hx'.1
      have hc : 0 < 1 + ((N : ℝ) - 1) * x := by nlinarith
      exact div_neg_of_neg_of_pos hQx (by positivity)
    -- Therefore `ω_N(r) ≥ ω_N(1) = 1 > q` for all `r ∈ [rp, 1]`.
    have hge1_right : ∀ r ∈ Icc rp 1, 1 ≤ omegaN N r := by
      intro r hr
      rw [← hw1]
      exact hanti_right.antitoneOn hr ⟨hrp_Ioo.2.le, le_rfl⟩ hr.2
    have hwrp_gt : q < omegaN N rp := lt_of_lt_of_le hq1 (hge1_right rp ⟨le_rfl, hrp_Ioo.2.le⟩)
    -- Unique root on `[a, rp]`.
    obtain ⟨rstar, hrstar_mem, hwr⟩ :=
      intermediate_value_Icc hrp_Ioo.1.le (hcont.mono (Icc_subset_Icc_right hrp_Ioo.2.le))
        ⟨by rw [hwa]; exact hq0.le, hwrp_gt.le⟩
    have hrstar_Ioo_arp : rstar ∈ Ioo a rp := by
      refine ⟨lt_of_le_of_ne hrstar_mem.1 ?_, lt_of_le_of_ne hrstar_mem.2 ?_⟩
      · intro h; rw [← h, hwa] at hwr; linarith
      · intro h; rw [h] at hwr; linarith
    refine ⟨rstar, ⟨hrstar_Ioo_arp.1, lt_trans hrstar_Ioo_arp.2 hrp_Ioo.2⟩, hwr, ?_, ?_⟩
    · intro r hr
      rw [← hwr]
      exact hmono_left ⟨hr.1.le, (lt_trans hr.2 hrstar_Ioo_arp.2).le⟩ hrstar_mem hr.2
    · intro r hr
      by_cases hle : r ≤ rp
      · rw [← hwr]
        exact hmono_left hrstar_mem ⟨(lt_trans hrstar_Ioo_arp.1 hr.1).le, hle⟩ hr.1
      · exact lt_of_lt_of_le hq1 (hge1_right r ⟨(lt_of_not_ge hle).le, hr.2.le⟩)

/-- **Theorem U Step 2 Uniqueness:** For all `N ≥ 1` and `q ∈ (0, 1)`, the equation
`P_N(r) = H_N(r)` has a unique root `r* ∈ (1/(N+1), 1)`. -/
theorem existsUnique_theoremU_step2_root {N : ℕ} (hN : 1 ≤ N) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃! rstar, rstar ∈ Ioo (1 / ((N : ℝ) + 1)) 1 ∧ P_N N rstar = H_N N q rstar := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨rstar, hrstar, hwr, hlt, hgt⟩ := omegaN_sign_structure hN hq0 hq1
  refine ⟨rstar, ⟨hrstar, (P_N_eq_H_N_iff_omegaN_eq hN ⟨lt_trans ha_pos hrstar.1, hrstar.2⟩).mpr hwr⟩, ?_⟩
  intro y ⟨hy, hPy⟩
  have hwy := (P_N_eq_H_N_iff_omegaN_eq hN ⟨lt_trans ha_pos hy.1, hy.2⟩).mp hPy
  rcases lt_trichotomy y rstar with h | h | h
  · have := hlt y ⟨hy.1, h⟩; linarith
  · exact h
  · have := hgt y ⟨h, hy.2⟩; linarith

/-- **Theorem U Step 2 Repelling Property:** around the unique root `r* ∈ (1/(N+1), 1)`,
`P_N(r) < H_N(r)` for `r < r*` and `H_N(r) < P_N(r)` for `r > r*`. -/
theorem theoremU_step2_repelling {N : ℕ} (hN : 1 ≤ N) {q rstar : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hrstar : rstar ∈ Ioo (1 / ((N : ℝ) + 1)) 1)
    (hfix : P_N N rstar = H_N N q rstar) :
    (∀ r ∈ Ioo (1 / ((N : ℝ) + 1)) rstar, P_N N r < H_N N q r) ∧
    (∀ r ∈ Ioo rstar 1, H_N N q r < P_N N r) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨r0, hr0, hwr0, hlt, hgt⟩ := omegaN_sign_structure hN hq0 hq1
  have hwrstar := (P_N_eq_H_N_iff_omegaN_eq hN ⟨lt_trans ha_pos hrstar.1, hrstar.2⟩).mp hfix
  have heq : rstar = r0 := by
    rcases lt_trichotomy rstar r0 with h | h | h
    · have := hlt rstar ⟨hrstar.1, h⟩; linarith
    · exact h
    · have := hgt rstar ⟨h, hrstar.2⟩; linarith
  subst heq
  constructor
  · intro r hr
    exact (P_N_lt_H_N_iff_omegaN_lt hN ⟨lt_trans ha_pos hr.1, lt_trans hr.2 hr0.2⟩).mpr (hlt r hr)
  · intro r hr
    exact (H_N_lt_P_N_iff_lt_omegaN hN ⟨lt_trans ha_pos (lt_trans hr0.1 hr.1), hr.2⟩).mpr (hgt r hr)

/-- `H_N` is strictly increasing on `(0, 1)` for `N ≥ 1`, `q > 0`. -/
lemma strictMonoOn_H_N {N : ℕ} (hN : 1 ≤ N) {q : ℝ} (hq0 : 0 < q) :
    StrictMonoOn (H_N N q) (Ioo (0 : ℝ) 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  intro x hx y hy hxy
  unfold H_N
  have hnum : q * Real.sqrt x * (1 + ((N : ℝ) - 1) * x) <
      q * Real.sqrt y * (1 + ((N : ℝ) - 1) * y) := by
    have h1 : q * Real.sqrt x < q * Real.sqrt y :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx.1.le hxy) hq0
    have h2 : 1 + ((N : ℝ) - 1) * x ≤ 1 + ((N : ℝ) - 1) * y := by nlinarith
    have hcx : 0 < 1 + ((N : ℝ) - 1) * x := by nlinarith [hx.1]
    have hsy : 0 < q * Real.sqrt y := mul_pos hq0 (Real.sqrt_pos.mpr hy.1)
    calc q * Real.sqrt x * (1 + ((N : ℝ) - 1) * x)
        < q * Real.sqrt y * (1 + ((N : ℝ) - 1) * x) := mul_lt_mul_of_pos_right h1 hcx
      _ ≤ q * Real.sqrt y * (1 + ((N : ℝ) - 1) * y) := mul_le_mul_of_nonneg_left h2 hsy.le
  have hden : Real.sqrt (1 - y) < Real.sqrt (1 - x) :=
    Real.sqrt_lt_sqrt (sub_pos.mpr hy.2).le (by linarith)
  have hden_y : 0 < Real.sqrt (1 - y) := Real.sqrt_pos.mpr (sub_pos.mpr hy.2)
  have hny : 0 < q * Real.sqrt y * (1 + ((N : ℝ) - 1) * y) :=
    mul_pos (mul_pos hq0 (Real.sqrt_pos.mpr hy.1)) (by nlinarith [hy.1])
  calc q * Real.sqrt x * (1 + ((N : ℝ) - 1) * x) / Real.sqrt (1 - x)
      < q * Real.sqrt y * (1 + ((N : ℝ) - 1) * y) / Real.sqrt (1 - x) :=
        div_lt_div_of_pos_right hnum (Real.sqrt_pos.mpr (sub_pos.mpr hx.2))
    _ < q * Real.sqrt y * (1 + ((N : ℝ) - 1) * y) / Real.sqrt (1 - y) :=
        div_lt_div_of_pos_left hny hden_y hden

/-- **Theorem U Step 2 Orbit Monotonicity:**
Any sequence `seq : ℕ → ℝ` staying in `(1/(N+1), 1)` and obeying `P_N(seq t) = H_N(seq (t + 1))`
is strictly decreasing if `seq 0 < r*`, and strictly increasing if `seq 0 > r*`. -/
theorem theoremU_step2_orbit_monotone {N : ℕ} (hN : 1 ≤ N) {q rstar : ℝ} {seq : ℕ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hrstar : rstar ∈ Ioo (1 / ((N : ℝ) + 1)) 1)
    (hfix : P_N N rstar = H_N N q rstar)
    (hin : ∀ t : ℕ, seq t ∈ Ioo (1 / ((N : ℝ) + 1)) 1)
    (horbit : ∀ t : ℕ, P_N N (seq t) = H_N N q (seq (t + 1))) :
    (seq 0 < rstar → StrictAnti seq) ∧ (rstar < seq 0 → StrictMono seq) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨hlt, hgt⟩ := theoremU_step2_repelling hN hq0 hq1 hrstar hfix
  have hHmono := strictMonoOn_H_N hN hq0
  have hin01 : ∀ t, seq t ∈ Ioo (0 : ℝ) 1 := fun t => ⟨lt_trans ha_pos (hin t).1, (hin t).2⟩
  constructor
  · intro h0
    have hstep : ∀ t : ℕ, seq (t + 1) < seq t ∧ seq (t + 1) < rstar := by
      intro t
      induction t with
      | zero =>
        have hPH := hlt (seq 0) ⟨(hin 0).1, h0⟩
        rw [horbit 0] at hPH
        have h10 : seq 1 < seq 0 := (hHmono.lt_iff_lt (hin01 1) (hin01 0)).mp hPH
        exact ⟨h10, lt_trans h10 h0⟩
      | succ t ih =>
        have hPH := hlt (seq (t + 1)) ⟨(hin (t + 1)).1, ih.2⟩
        rw [horbit (t + 1)] at hPH
        have h21 : seq (t + 2) < seq (t + 1) :=
          (hHmono.lt_iff_lt (hin01 (t + 2)) (hin01 (t + 1))).mp hPH
        exact ⟨h21, lt_trans h21 ih.2⟩
    exact strictAnti_nat_of_succ_lt (fun t => (hstep t).1)
  · intro h0
    have hstep : ∀ t : ℕ, seq t < seq (t + 1) ∧ rstar < seq (t + 1) := by
      intro t
      induction t with
      | zero =>
        have hPH := hgt (seq 0) ⟨h0, (hin 0).2⟩
        rw [horbit 0] at hPH
        have h01 : seq 0 < seq 1 := (hHmono.lt_iff_lt (hin01 0) (hin01 1)).mp hPH
        exact ⟨h01, lt_trans h0 h01⟩
      | succ t ih =>
        have hPH := hgt (seq (t + 1)) ⟨ih.2, (hin (t + 1)).2⟩
        rw [horbit (t + 1)] at hPH
        have h12 : seq (t + 1) < seq (t + 2) :=
          (hHmono.lt_iff_lt (hin01 (t + 1)) (hin01 (t + 2))).mp hPH
        exact ⟨h12, lt_trans ih.2 h12⟩
    exact strictMono_nat_of_lt_succ (fun t => (hstep t).1)

/-! ### Part 4: Unconditional Exact Repo `Δ → 0⁺` Ceiling Limit (`ω₂(r₂(Δ)) = exp(-ν Δ)`) -/

/-- `ω₂(r) < 1` at `r = 5303 / 10000` (lower bracket for `r̄`). -/
lemma omegaN_2_lo_lt_one : omegaN 2 (5303 / 10000) < 1 := by
  have hr_pos : (0 : ℝ) < 5303 / 10000 := by norm_num
  have hden_pos : (0 : ℝ) < (5303 / 10000 : ℝ) * Real.sqrt (5303 / 10000) *
      (1 + (((2 : ℕ) : ℝ) - 1) * (5303 / 10000)) := by positivity
  unfold omegaN
  rw [div_lt_one hden_pos]
  have hsq_lo : (0 : ℝ) < (((2 : ℕ) : ℝ) + 1) * (5303 / 10000) - 1 := by norm_num
  nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg (5303 / 10000 : ℝ),
    sq_nonneg ((((2 : ℕ) : ℝ) + 1) * (5303 / 10000) - 1 -
      (5303 / 10000 : ℝ) * Real.sqrt (5303 / 10000) * (1 + (((2 : ℕ) : ℝ) - 1) * (5303 / 10000)))]

/-- `1 < ω₂(r)` at `r = 5304 / 10000` (upper bracket for `r̄`). -/
lemma one_lt_omegaN_2_hi : 1 < omegaN 2 (5304 / 10000) := by
  have hr_pos : (0 : ℝ) < 5304 / 10000 := by norm_num
  have hden_pos : (0 : ℝ) < (5304 / 10000 : ℝ) * Real.sqrt (5304 / 10000) *
      (1 + (((2 : ℕ) : ℝ) - 1) * (5304 / 10000)) := by positivity
  unfold omegaN
  rw [one_lt_div hden_pos]
  have hlhs_pos : (0 : ℝ) < (((2 : ℕ) : ℝ) + 1) * (5304 / 10000) - 1 := by norm_num
  nlinarith [Real.sq_sqrt hr_pos.le, Real.sqrt_nonneg (5304 / 10000 : ℝ)]

/-- `ω₂` is strictly increasing on `[1/3, 54/100]`. -/
lemma strictMonoOn_omegaN_2_left :
    StrictMonoOn (omegaN 2) (Icc (1 / 3 : ℝ) (54 / 100)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuousOn_omegaN_Ioi (N := 2) (by norm_num)).mono
      (fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) hx.1)
  · intro x hx
    have hx' : x ∈ Ioo (1 / 3 : ℝ) (54 / 100) := by simpa [interior_Icc] using hx
    have hx0 : 0 < x := lt_trans (by norm_num) hx'.1
    rw [(hasDerivAt_omegaN (N := 2) (by norm_num) hx0).deriv]
    have hQ : 0 < Q_N 2 x := by
      unfold Q_N
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]
      nlinarith [hx'.1, hx'.2]
    have hc : 0 < 1 + (((2 : ℕ) : ℝ) - 1) * x := by
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]; linarith
    positivity

/-- **Existence, uniqueness, and rational bracket of the duopoly ceiling root `r̄`:**
There exists a unique `r̄ ∈ (1/3, 54/100)` with `ω₂(r̄) = 1`; moreover
`5303 / 10000 < r̄ < 5304 / 10000` and `0 < C₂(r̄)`. -/
theorem existsUnique_rbar_duopoly :
    ∃ rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000),
      omegaN 2 rbar = 1 ∧
      0 < C2_of rbar ∧
      (∀ r ∈ Icc (1 / 3 : ℝ) (54 / 100), omegaN 2 r = 1 → r = rbar) := by
  have hmono := strictMonoOn_omegaN_2_left
  have hcont : ContinuousOn (omegaN 2) (Icc (5303 / 10000 : ℝ) (5304 / 10000)) :=
    (continuousOn_omegaN_Ioi (N := 2) (by norm_num)).mono
      (fun x hx => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 5303 / 10000) hx.1)
  have hlo := omegaN_2_lo_lt_one
  have hhi := one_lt_omegaN_2_hi
  obtain ⟨rbar, hrbar_cc, hwr⟩ :=
    intermediate_value_Icc (by norm_num : (5303 / 10000 : ℝ) ≤ 5304 / 10000) hcont ⟨hlo.le, hhi.le⟩
  have hrbar : rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000) := by
    refine ⟨lt_of_le_of_ne hrbar_cc.1 ?_, lt_of_le_of_ne hrbar_cc.2 ?_⟩
    · intro h; rw [← h] at hwr; linarith
    · intro h; rw [h] at hwr; linarith
  have hC2_pos : 0 < C2_of rbar := by
    unfold C2_of Theta
    have hr0 : 0 < rbar := lt_trans (by norm_num) hrbar.1
    have hr1 : rbar < 1 := lt_trans hrbar.2 (by norm_num)
    have hsr_lt : Real.sqrt rbar < 1 := by
      calc Real.sqrt rbar < Real.sqrt 1 := Real.sqrt_lt_sqrt hr0.le hr1
        _ = 1 := Real.sqrt_one
    have hnum : 0 < 1 * Real.sqrt (rbar * (1 - rbar)) := by
      have : 0 < rbar * (1 - rbar) := mul_pos hr0 (sub_pos.mpr hr1)
      positivity
    have hden : 0 < 1 - 1 * Real.sqrt rbar := by linarith
    exact div_pos hnum hden
  refine ⟨rbar, hrbar, hwr, hC2_pos, ?_⟩
  intro r hr hwr'
  have hrbar_big : rbar ∈ Icc (1 / 3 : ℝ) (54 / 100) :=
    ⟨by linarith [hrbar.1], by linarith [hrbar.2]⟩
  rcases lt_trichotomy r rbar with h | h | h
  · have := hmono hr hrbar_big h; linarith
  · exact h
  · have := hmono hrbar_big hr h; linarith

/-- **Exact root convergence `r₂(Δ) → r̄` as `Δ → 0⁺`:**
If `r₂(Δ) ∈ (1/3, r̄)` and `ω₂(r₂(Δ)) = exp(-ν * Δ)` for all `Δ > 0`, then
`r₂(Δ) → r̄` as `Δ → 0⁺`. -/
theorem tendsto_r2_to_rbar {ν rbar : ℝ} {r2 : ℝ → ℝ}
    (hrbar : rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000))
    (hwrbar : omegaN 2 rbar = 1)
    (hr2_mem : ∀ Δ : ℝ, 0 < Δ → r2 Δ ∈ Ioo (1 / 3 : ℝ) rbar)
    (hr2_eq : ∀ Δ : ℝ, 0 < Δ → omegaN 2 (r2 Δ) = Real.exp (-ν * Δ)) :
    Tendsto r2 (𝓝[>] (0 : ℝ)) (𝓝 rbar) := by
  have hmono := strictMonoOn_omegaN_2_left
  have hexp1 : Tendsto (fun Δ : ℝ => Real.exp (-ν * Δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun Δ : ℝ => Real.exp (-ν * Δ)) := by fun_prop
    have := hc.tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min (ε / 2) (rbar - 1 / 3)
  have hδ_pos : 0 < δ := by
    refine lt_min (by linarith) ?_
    linarith [hrbar.1]
  have hr_lo_mem : rbar - δ ∈ Icc (1 / 3 : ℝ) (54 / 100) := by
    refine ⟨?_, ?_⟩
    · have : δ ≤ rbar - 1 / 3 := min_le_right _ _
      linarith
    · linarith [hrbar.2, hδ_pos]
  have hrbar_mem : rbar ∈ Icc (1 / 3 : ℝ) (54 / 100) :=
    ⟨by linarith [hrbar.1], by linarith [hrbar.2]⟩
  have hw_lo_lt : omegaN 2 (rbar - δ) < 1 := by
    rw [← hwrbar]
    exact hmono hr_lo_mem hrbar_mem (by linarith)
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), omegaN 2 (rbar - δ) < Real.exp (-ν * Δ) :=
    hexp1.eventually (Ioi_mem_nhds hw_lo_lt)
  filter_upwards [hev, self_mem_nhdsWithin] with Δ hΔlt hΔpos
  have hmem := hr2_mem Δ hΔpos
  have hmem_big : r2 Δ ∈ Icc (1 / 3 : ℝ) (54 / 100) :=
    ⟨hmem.1.le, by linarith [hmem.2, hrbar.2]⟩
  have hgt_lo : rbar - δ < r2 Δ := by
    by_contra hle
    push Not at hle
    have := hmono.monotoneOn hmem_big hr_lo_mem hle
    rw [hr2_eq Δ hΔpos] at this
    linarith
  rw [Real.dist_eq, abs_lt]
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith [hmem.2]

/-- **Unconditional exact repo `Δ → 0⁺` ceiling limit:**
For the exact equilibrium profit
`π₂_exact σ Sigma0 ν r₂ Δ = (1/2) * σ * √(Sigma0 * Δ) * Θ(r₂ Δ, exp(-ν * Δ))`,
we have `π₂_exact σ Sigma0 ν r₂ Δ / ((C₂(r̄) / 2) * σ * √(Sigma0 * Δ)) → 1` as `Δ → 0⁺`. -/
theorem tendsto_pi2_exact_ratio {σ Sigma0 ν rbar : ℝ} {r2 : ℝ → ℝ}
    (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hrbar : rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000))
    (hwrbar : omegaN 2 rbar = 1)
    (hC2_pos : 0 < C2_of rbar)
    (hr2_mem : ∀ Δ : ℝ, 0 < Δ → r2 Δ ∈ Ioo (1 / 3 : ℝ) rbar)
    (hr2_eq : ∀ Δ : ℝ, 0 < Δ → omegaN 2 (r2 Δ) = Real.exp (-ν * Δ)) :
    Tendsto
      (fun Δ : ℝ =>
        pi2_exact σ Sigma0 ν r2 Δ / ((C2_of rbar / 2) * σ * Real.sqrt (Sigma0 * Δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
  have hr2_lim := tendsto_r2_to_rbar hrbar hwrbar hr2_mem hr2_eq
  have hq_lim : Tendsto (fun Δ : ℝ => Real.exp (-ν * Δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : Continuous (fun Δ : ℝ => Real.exp (-ν * Δ)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr0 : 0 < rbar := lt_trans (by norm_num) hrbar.1
  have hr1 : rbar < 1 := lt_trans hrbar.2 (by norm_num)
  have hden_ne : 1 - 1 * Real.sqrt rbar ≠ 0 := by
    have : Real.sqrt rbar < 1 := by
      calc Real.sqrt rbar < Real.sqrt 1 := Real.sqrt_lt_sqrt hr0.le hr1
        _ = 1 := Real.sqrt_one
    linarith
  have hnum_lim :
      Tendsto
        (fun Δ : ℝ => Real.exp (-ν * Δ) * Real.sqrt (r2 Δ * (1 - r2 Δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 * Real.sqrt (rbar * (1 - rbar)))) :=
    hq_lim.mul ((hr2_lim.mul (tendsto_const_nhds.sub hr2_lim)).sqrt)
  have hden_lim :
      Tendsto
        (fun Δ : ℝ => 1 - Real.exp (-ν * Δ) * Real.sqrt (r2 Δ))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1 * Real.sqrt rbar)) :=
    tendsto_const_nhds.sub (hq_lim.mul hr2_lim.sqrt)
  have hTheta_lim :
      Tendsto
        (fun Δ : ℝ => Theta (r2 Δ) (Real.exp (-ν * Δ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (C2_of rbar)) :=
    hnum_lim.div hden_lim hden_ne
  have hratio_lim :
      Tendsto
        (fun Δ : ℝ => Theta (r2 Δ) (Real.exp (-ν * Δ)) / C2_of rbar)
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    simpa [div_self hC2_pos.ne'] using hTheta_lim.div_const (C2_of rbar)
  refine hratio_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔpos
  have hΔ : 0 < Δ := hΔpos
  unfold pi2_exact
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hs_ne : Real.sqrt (Sigma0 * Δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (mul_pos hSigma0 hΔ))
  have hC_ne : C2_of rbar ≠ 0 := hC2_pos.ne'
  field_simp [hσ_ne, hs_ne, hC_ne]

/-- **Unconditional exact repo scaling limit:**
`π₂_exact σ Sigma0 ν r₂ Δ / √Δ → (C₂(r̄) / 2) * σ * √Sigma0` as `Δ → 0⁺`. -/
theorem tendsto_pi2_exact_div_sqrt {σ Sigma0 ν rbar : ℝ} {r2 : ℝ → ℝ}
    (hσ : 0 < σ) (hSigma0 : 0 < Sigma0)
    (hrbar : rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000))
    (hwrbar : omegaN 2 rbar = 1)
    (hC2_pos : 0 < C2_of rbar)
    (hr2_mem : ∀ Δ : ℝ, 0 < Δ → r2 Δ ∈ Ioo (1 / 3 : ℝ) rbar)
    (hr2_eq : ∀ Δ : ℝ, 0 < Δ → omegaN 2 (r2 Δ) = Real.exp (-ν * Δ)) :
    Tendsto
      (fun Δ : ℝ => pi2_exact σ Sigma0 ν r2 Δ / Real.sqrt Δ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((C2_of rbar / 2) * σ * Real.sqrt Sigma0)) := by
  have hratio := tendsto_pi2_exact_ratio hσ hSigma0 hrbar hwrbar hC2_pos hr2_mem hr2_eq
  have hmul :
      Tendsto
        (fun Δ : ℝ =>
          ((C2_of rbar / 2) * σ * Real.sqrt Sigma0) *
            (pi2_exact σ Sigma0 ν r2 Δ / ((C2_of rbar / 2) * σ * Real.sqrt (Sigma0 * Δ))))
        (𝓝[>] (0 : ℝ)) (𝓝 (((C2_of rbar / 2) * σ * Real.sqrt Sigma0) * 1)) :=
    tendsto_const_nhds.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  have hΔpos : 0 < Δ := hΔ
  rw [Real.sqrt_mul hSigma0.le Δ]
  have hc_ne : (C2_of rbar / 2) * σ * Real.sqrt Sigma0 ≠ 0 := by positivity
  have hsΔ_ne : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔpos)
  field_simp [hc_ne, hsΔ_ne]

/-! ### Part 5: Bundled Headline Theorem -/

/-- **Headline Theorem (Track D OP-2.3):**
Bundles:
1. Existence, uniqueness, rational bracket (`5303/10000 < r̄ < 5304/10000`), and positivity
   of the duopoly ceiling constant `C₂(r̄) = Θ(r̄, 1)`;
2. Exact repo `Δ → 0⁺` ceiling limit
   `π₂_exact(Δ) / ((C₂(r̄) / 2) * σ * √(Sigma0 * Δ)) → 1`, scaling limit
   `π₂_exact(Δ) / √Δ → (C₂(r̄) / 2) * σ * √Sigma0`, and both entry-window survival corollaries;
3. Theorem U Step 2 uniqueness, repelling sign structure, and orbit monotonicity for
   every `N ≥ 1` and `q ∈ (0, 1)`. -/
theorem lawIII_ceiling_transversality_headline :
    (∃ rbar ∈ Ioo (5303 / 10000 : ℝ) (5304 / 10000),
      omegaN 2 rbar = 1 ∧ 0 < C2_of rbar ∧
      (∀ r ∈ Icc (1 / 3 : ℝ) (54 / 100), omegaN 2 r = 1 → r = rbar) ∧
      (∀ {σ Sigma0 ν : ℝ} {r2 : ℝ → ℝ}, 0 < σ → 0 < Sigma0 →
        (∀ Δ : ℝ, 0 < Δ → r2 Δ ∈ Ioo (1 / 3 : ℝ) rbar) →
        (∀ Δ : ℝ, 0 < Δ → omegaN 2 (r2 Δ) = Real.exp (-ν * Δ)) →
        Tendsto
          (fun Δ : ℝ => pi2_exact σ Sigma0 ν r2 Δ / ((C2_of rbar / 2) * σ * Real.sqrt (Sigma0 * Δ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℝ)) ∧
        Tendsto
          (fun Δ : ℝ => pi2_exact σ Sigma0 ν r2 Δ / Real.sqrt Δ)
          (𝓝[>] (0 : ℝ)) (𝓝 ((C2_of rbar / 2) * σ * Real.sqrt Sigma0)) ∧
        (∀ c < C2_of rbar / 2,
          ∀ᶠ Δ in 𝓝[>] (0 : ℝ), c * σ * Real.sqrt (Sigma0 * Δ) < pi2_exact σ Sigma0 ν r2 Δ) ∧
        (∀ c, C2_of rbar / 2 < c →
          ∀ᶠ Δ in 𝓝[>] (0 : ℝ), pi2_exact σ Sigma0 ν r2 Δ < c * σ * Real.sqrt (Sigma0 * Δ)))) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ {q : ℝ}, 0 < q → q < 1 →
      ∃! rstar, rstar ∈ Ioo (1 / ((N : ℝ) + 1)) 1 ∧ P_N N rstar = H_N N q rstar ∧
        (∀ r ∈ Ioo (1 / ((N : ℝ) + 1)) rstar, P_N N r < H_N N q r) ∧
        (∀ r ∈ Ioo rstar 1, H_N N q r < P_N N r)) := by
  constructor
  · obtain ⟨rbar, hrbar, hwrbar, hC2_pos, huniq⟩ := existsUnique_rbar_duopoly
    refine ⟨rbar, hrbar, hwrbar, hC2_pos, huniq, ?_⟩
    intro σ Sigma0 ν r2 hσ hSigma0 hr2_mem hr2_eq
    have hlim := tendsto_pi2_exact_ratio hσ hSigma0 hrbar hwrbar hC2_pos hr2_mem hr2_eq
    have hsqrt := tendsto_pi2_exact_div_sqrt hσ hSigma0 hrbar hwrbar hC2_pos hr2_mem hr2_eq
    exact ⟨hlim, hsqrt,
      fun c hc => eventually_entry_under_ceiling hC2_pos hσ hSigma0 hc hlim,
      fun c hc => eventually_monopoly_binds_above_ceiling hC2_pos hσ hSigma0 hc hlim⟩
  · intro N hN q hq0 hq1
    obtain ⟨rstar, ⟨hrstar, hfix⟩, huniq⟩ := existsUnique_theoremU_step2_root hN hq0 hq1
    obtain ⟨hlt, hgt⟩ := theoremU_step2_repelling hN hq0 hq1 hrstar hfix
    exact ⟨rstar, ⟨hrstar, hfix, hlt, hgt⟩, fun y hy => huniq y ⟨hy.1, hy.2.1⟩⟩

#print axioms Fama.TrackD.LawIIICeilingLimit.tendsto_pi2_ratio_of_remainder_bound
#print axioms Fama.TrackD.LawIIICeilingLimit.tendsto_pi2_div_sqrt_of_remainder_bound
#print axioms Fama.TrackD.LawIIICeilingLimit.eventually_entry_under_ceiling
#print axioms Fama.TrackD.LawIIICeilingLimit.eventually_monopoly_binds_above_ceiling
#print axioms Fama.TrackD.LawIIICeilingLimit.existsUnique_root_of_deriv_neg
#print axioms Fama.TrackD.LawIIICeilingLimit.existsUnique_root_of_deriv_pos
#print axioms Fama.TrackD.LawIIICeilingLimit.repelling_fixed_point_of_deriv_gt_one
#print axioms Fama.TrackD.LawIIICeilingLimit.omegaN_sign_structure
#print axioms Fama.TrackD.LawIIICeilingLimit.existsUnique_theoremU_step2_root
#print axioms Fama.TrackD.LawIIICeilingLimit.theoremU_step2_repelling
#print axioms Fama.TrackD.LawIIICeilingLimit.theoremU_step2_orbit_monotone
#print axioms Fama.TrackD.LawIIICeilingLimit.existsUnique_rbar_duopoly
#print axioms Fama.TrackD.LawIIICeilingLimit.tendsto_pi2_exact_ratio
#print axioms Fama.TrackD.LawIIICeilingLimit.tendsto_pi2_exact_div_sqrt
#print axioms Fama.TrackD.LawIIICeilingLimit.lawIII_ceiling_transversality_headline

end Fama.TrackD.LawIIICeilingLimit
