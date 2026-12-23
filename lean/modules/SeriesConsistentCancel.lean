import Mathlib

set_option autoImplicit false

/-!
# Series-Consistent Common-Benchmark Cancellation (Lean Module #51)

Standalone Lean 4 formalization (`leanprover/lean4:v4.36.0`) of the exact
series-consistent common-benchmark cancellation theorem from
`wave104-t4ppg3-candset-lp/W104_CANDSET_LP.md` (`T4PP-G3`, `8/8` strictly `< 0`):

1. **Finite Group/Series Mean & Within-Series Demeaning:**
   - For any finite nonempty group/series `s : Finset ι` and any common benchmark
     return `R : ℝ`:
     `demean s (fun i => y i - R) i = demean s y i` identically.
   - `sum_demean_eq_zero`: `∑ i ∈ s, demean s x i = 0`.
   - `sum_demean_mul_sub_const`: `∑ i ∈ s, demean s x i * (y i - R) = ∑ i ∈ s, demean s x i * y i`.

2. **Multi-Group Panel (`SERIES-FE`) Exact Invariance:**
   - Using group-indexed returns `x y : γ → ι → ℝ` and group-specific common
     benchmark returns `R : γ → ℝ`, the within-series estimator preserves
     `S_xx`, `S_xy`, and `β̂ = S_xy / S_xx` identically independently of `R`.
   - Furthermore, `S_xx` is also invariant under shifting the regressor `x g`
     by any group-specific constant `c g`.

3. **Exact Within-Series Residuals, Normal Equations & SSR Invariance:**
   - `olsResidGroup s x y i = demean s y i - β̂ * demean s x i`
   - Exact invariance of residuals under arbitrary `R : γ → ℝ`
   - Exact within-group zero-mean residuals (`∑ i ∈ s, r_i = 0`)
   - Exact panel normal equation (`∑ g ∈ G, ∑ i ∈ mem g, x̃_{g,i} * r_{g,i} = 0` when `S_xx ≠ 0`)
   - Exact invariance of residual sum of squares (SSR) under arbitrary `R : γ → ℝ`

4. **Candidate-Set LP Zero-Width Collapse & Necessity Counterexample:**
   - On any all-unlinked same-`endDate` series with common benchmark `R ∈ C`,
     the LP objective `∑ i ∈ s, x̃_i * (r_i - R)` is constant over all `R ∈ C`,
     so `lo = hi = ∑ i ∈ s, x̃_i * r_i` (zero ambiguity width).
   - Constructive 2-class counterexample showing that non-series-consistent
     benchmark assignment (`R₁ ≠ R₂`) breaks cancellation.

5. **Verified Wave 104 `T4PP-G3` `8/8` Strictly-Negative Anchors:**
   - Exact rational interval certificates from
     `wave104-t4ppg3-candset-lp/w104_candset_lp.json` for both
     `series_consistent_cancel_fb_p5_p95` (`8/8 < 0`) and
     `pure_candset_series_consistent_lp` (`8/8 < 0`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, or `sorryAx`.
-/

namespace Fama.SeriesConsistentCancel

/-! ## Section 1: Finite Group/Series Mean & Within-Series Demeaning -/

/-- Arithmetic mean of `y` over a finite group/series `s`. -/
noncomputable def groupMean {ι : Type*} (s : Finset ι) (y : ι → ℝ) : ℝ :=
  (∑ i ∈ s, y i) / (s.card : ℝ)

/-- Within-series demeaned value `y_i - mean_s(y)`. -/
noncomputable def demean {ι : Type*} (s : Finset ι) (y : ι → ℝ) (i : ι) : ℝ :=
  y i - groupMean s y

/-- Group cardinality cast to `ℝ` is nonzero when the group is nonempty. -/
theorem card_ne_zero_real {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (s.card : ℝ) ≠ 0 := by
  exact_mod_cast hs.card_ne_zero

/-- Shifting every member of a nonempty group by `-R` shifts the group mean by `-R`. -/
theorem groupMean_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → ℝ) (R : ℝ) :
    groupMean s (fun i => y i - R) = groupMean s y - R := by
  unfold groupMean
  have hc : (s.card : ℝ) ≠ 0 := card_ne_zero_real hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hc]

/-- Shifting every member of a nonempty group by `+R` shifts the group mean by `+R`. -/
theorem groupMean_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → ℝ) (R : ℝ) :
    groupMean s (fun i => y i + R) = groupMean s y + R := by
  have h := groupMean_sub_const hs y (-R)
  simpa [sub_neg_eq_add] using h

/-- Group mean of a constant function equals that constant on any nonempty group. -/
theorem groupMean_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (R : ℝ) :
    groupMean s (fun _ => R) = R := by
  unfold groupMean
  have hc : (s.card : ℝ) ≠ 0 := card_ne_zero_real hs
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp [hc]

/-- **Core Common-Benchmark Cancellation Identity:**
    For any finite nonempty group/series `s` and common benchmark return `R`,
    `(y_i - R) - mean_s(y - R) = y_i - mean_s(y)` identically. -/
theorem demean_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → ℝ) (R : ℝ) (i : ι) :
    demean s (fun j => y j - R) i = demean s y i := by
  unfold demean
  rw [groupMean_sub_const hs y R]
  ring

/-- Additive shift invariance of within-series demeaning. -/
theorem demean_add_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (y : ι → ℝ) (R : ℝ) (i : ι) :
    demean s (fun j => y j + R) i = demean s y i := by
  unfold demean
  rw [groupMean_add_const hs y R]
  ring

/-- Within-series demeaning annihilates any group-constant benchmark `R`. -/
theorem demean_const_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (R : ℝ) (i : ι) :
    demean s (fun _ => R) i = 0 := by
  unfold demean
  rw [groupMean_const hs R, sub_self]

/-- Within-series demeaned values sum to zero over any nonempty group. -/
theorem sum_demean_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) :
    ∑ i ∈ s, demean s x i = 0 := by
  unfold demean groupMean
  have hc : (s.card : ℝ) ≠ 0 := card_ne_zero_real hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [hc]
  ring

/-- Orthogonality of demeaned regressor to any group-constant benchmark `R`. -/
theorem sum_demean_mul_const_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) (R : ℝ) :
    ∑ i ∈ s, demean s x i * R = 0 := by
  rw [← Finset.sum_mul, sum_demean_eq_zero hs x, zero_mul]

/-- Exact cancellation of a common benchmark `R` from the raw inner product
    `∑_{i ∈ s} x̃_i * (y_i - R) = ∑_{i ∈ s} x̃_i * y_i`. -/
theorem sum_demean_mul_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (R : ℝ) :
    ∑ i ∈ s, demean s x i * (y i - R) = ∑ i ∈ s, demean s x i * y i := by
  have hrew : (fun i => demean s x i * (y i - R)) =
      (fun i => demean s x i * y i - demean s x i * R) := by
    funext i; ring
  rw [hrew, Finset.sum_sub_distrib, sum_demean_mul_const_eq_zero hs x R, sub_zero]

/-- Exact cancellation of a common benchmark `R` from the demeaned cross-product. -/
theorem sum_demean_mul_demean_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (R : ℝ) :
    ∑ i ∈ s, demean s x i * demean s (fun j => y j - R) i =
      ∑ i ∈ s, demean s x i * demean s y i := by
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [demean_sub_const hs y R i]

/-- Demeaned cross-product equals the raw-`y` cross-product `∑ x̃_i * y_i`. -/
theorem sum_demean_mul_demean_eq_sum_demean_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) :
    ∑ i ∈ s, demean s x i * demean s y i = ∑ i ∈ s, demean s x i * y i := by
  have h := sum_demean_mul_sub_const hs x y (groupMean s y)
  simpa [demean] using h

/-! ## Section 2: Multi-Group Panel (`SERIES-FE`) Exact Invariance -/

/-- Within-group sum of squared demeaned regressors `S_xx,g`. -/
noncomputable def sxxGroup {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (demean s x i) ^ 2

/-- Within-group demeaned cross-product `S_xy,g`. -/
noncomputable def sxyGroup {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, demean s x i * demean s y i

/-- Within-group OLS slope `β̂_g = S_xy,g / S_xx,g`. -/
noncomputable def olsSlopeGroup {ι : Type*} (s : Finset ι) (x y : ι → ℝ) : ℝ :=
  sxyGroup s x y / sxxGroup s x

/-- Panel within-series `S_xx = ∑_g ∑_{i ∈ g} x̃_{g,i}²`. -/
noncomputable def sxxPanel {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x : γ → ι → ℝ) : ℝ :=
  ∑ g ∈ G, sxxGroup (mem g) (x g)

/-- Panel within-series `S_xy = ∑_g ∑_{i ∈ g} x̃_{g,i} ỹ_{g,i}`. -/
noncomputable def sxyPanel {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x y : γ → ι → ℝ) : ℝ :=
  ∑ g ∈ G, sxyGroup (mem g) (x g) (y g)

/-- Panel within-series (`SERIES-FE`) OLS slope `β̂ = S_xy / S_xx`. -/
noncomputable def olsSlopePanel {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x y : γ → ι → ℝ) : ℝ :=
  sxyPanel G mem x y / sxxPanel G mem x

/-- `S_xx` for a group is always nonnegative. -/
theorem sxxGroup_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ sxxGroup s x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- `S_xx` for a panel is always nonnegative. -/
theorem sxxPanel_nonneg {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x : γ → ι → ℝ) :
    0 ≤ sxxPanel G mem x :=
  Finset.sum_nonneg (fun g _ => sxxGroup_nonneg (mem g) (x g))

/-- `S_xx` is invariant to shifting the regressor within each group by a constant `c g`. -/
theorem sxxGroup_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x : ι → ℝ) (c : ℝ) :
    sxxGroup s (fun i => x i - c) = sxxGroup s x := by
  unfold sxxGroup
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [demean_sub_const hs x c i]

/-- Panel `S_xx` is invariant to group-specific constant shifts in `x`. -/
theorem sxxPanel_sub_group_const {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x : γ → ι → ℝ) (c : γ → ℝ) :
    sxxPanel G mem (fun g i => x g i - c g) = sxxPanel G mem x := by
  unfold sxxPanel
  refine Finset.sum_congr rfl ?_
  intro g hg
  exact sxxGroup_sub_const (hnon g hg) (x g) (c g)

/-- Within-group `S_xy,g` is identically invariant to subtracting a common benchmark `R`. -/
theorem sxyGroup_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (R : ℝ) :
    sxyGroup s x (fun i => y i - R) = sxyGroup s x y :=
  sum_demean_mul_demean_sub_const hs x y R

/-- Panel `S_xy` is identically invariant to arbitrary group-specific benchmarks `R : γ → ℝ`. -/
theorem sxyPanel_sub_group_benchmark {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x y : γ → ι → ℝ) (R : γ → ℝ) :
    sxyPanel G mem x (fun g i => y g i - R g) = sxyPanel G mem x y := by
  unfold sxyPanel
  refine Finset.sum_congr rfl ?_
  intro g hg
  exact sxyGroup_sub_const (hnon g hg) (x g) (y g) (R g)

/-- Single-group OLS slope is identically invariant to subtracting a common benchmark `R`. -/
theorem olsSlopeGroup_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (R : ℝ) :
    olsSlopeGroup s x (fun i => y i - R) = olsSlopeGroup s x y := by
  unfold olsSlopeGroup
  rw [sxyGroup_sub_const hs x y R]

/-- **Panel (`SERIES-FE`) Exact OLS Slope Invariance:**
    For any finite collection of nonempty groups `G` and any arbitrary
    group-specific common benchmark returns `R : γ → ℝ`, subtracting `R g`
    from every observation in group `g` leaves `β̂ = S_xy / S_xx` identically unchanged. -/
theorem olsSlopePanel_sub_group_benchmark {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x y : γ → ι → ℝ) (R : γ → ℝ) :
    olsSlopePanel G mem x (fun g i => y g i - R g) = olsSlopePanel G mem x y := by
  unfold olsSlopePanel
  rw [sxyPanel_sub_group_benchmark G mem hnon x y R]

/-- Simultaneous invariance of `S_xx`, `S_xy`, and `β̂` under arbitrary
    group-specific benchmark returns `R : γ → ℝ`. -/
theorem series_fe_exact_invariance {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x y : γ → ι → ℝ) (R : γ → ℝ) :
    sxxPanel G mem (fun g i => x g i) = sxxPanel G mem x ∧
    sxyPanel G mem x (fun g i => y g i - R g) = sxyPanel G mem x y ∧
    olsSlopePanel G mem x (fun g i => y g i - R g) = olsSlopePanel G mem x y :=
  ⟨rfl,
   sxyPanel_sub_group_benchmark G mem hnon x y R,
   olsSlopePanel_sub_group_benchmark G mem hnon x y R⟩

/-! ## Section 3: Exact Within-Series Residuals, Normal Equations & SSR Invariance -/

/-- Group fixed-effect intercept `α̂_g = mean_g(y) - β * mean_g(x)`. -/
noncomputable def groupIntercept {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (β : ℝ) : ℝ :=
  groupMean s y - β * groupMean s x

/-- Within-series residual `e_i = (y_i - α̂_g) - β * x_i`. -/
noncomputable def residAt {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  (y i - groupIntercept s x y β) - β * x i

/-- Expressing the fixed-effect residual directly in terms of demeaned variables. -/
theorem residAt_eq_demean {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (β : ℝ) (i : ι) :
    residAt s x y β i = demean s y i - β * demean s x i := by
  unfold residAt groupIntercept demean
  ring

/-- Group-level OLS residual using `β̂_g`. -/
noncomputable def olsResidGroup {ι : Type*} (s : Finset ι) (x y : ι → ℝ) (i : ι) : ℝ :=
  residAt s x y (olsSlopeGroup s x y) i

/-- Panel-level (`SERIES-FE`) OLS residual for group `g` and observation `i`. -/
noncomputable def olsResidPanel {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x y : γ → ι → ℝ) (g : γ) (i : ι) : ℝ :=
  residAt (mem g) (x g) (y g) (olsSlopePanel G mem x y) i

/-- Fixed-effect intercept shifts by exactly `-R` when `R` is subtracted from `y`. -/
theorem groupIntercept_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (β R : ℝ) :
    groupIntercept s x (fun i => y i - R) β = groupIntercept s x y β - R := by
  unfold groupIntercept
  rw [groupMean_sub_const hs y R]
  ring

/-- Single-group residual is identically invariant to subtracting a common benchmark `R`. -/
theorem olsResidGroup_sub_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (R : ℝ) (i : ι) :
    olsResidGroup s x (fun j => y j - R) i = olsResidGroup s x y i := by
  unfold olsResidGroup
  rw [residAt_eq_demean, residAt_eq_demean, demean_sub_const hs y R i,
      olsSlopeGroup_sub_const hs x y R]

/-- **Panel (`SERIES-FE`) Exact Residual Invariance:**
    Every observation's residual in every group `g ∈ G` is identically
    independent of the group-specific common benchmark return `R g`. -/
theorem olsResidPanel_sub_group_benchmark {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x y : γ → ι → ℝ) (R : γ → ℝ)
    {g : γ} (hg : g ∈ G) (i : ι) :
    olsResidPanel G mem x (fun g' j => y g' j - R g') g i =
      olsResidPanel G mem x y g i := by
  unfold olsResidPanel
  rw [residAt_eq_demean, residAt_eq_demean,
      demean_sub_const (hnon g hg) (y g) (R g) i,
      olsSlopePanel_sub_group_benchmark G mem hnon x y R]

/-- Within-group residuals sum to zero for any slope `β`. -/
theorem sum_residAt_eq_zero {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) (β : ℝ) :
    ∑ i ∈ s, residAt s x y β i = 0 := by
  have hrew : (fun i => residAt s x y β i) =
      (fun i => demean s y i - β * demean s x i) := by
    funext i; exact residAt_eq_demean s x y β i
  rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_demean_eq_zero hs y, sum_demean_eq_zero hs x, mul_zero, sub_zero]

/-- Exact panel normal equation: `∑_g ∑_{i ∈ g} x̃_{g,i} * e_{g,i} = 0` whenever `S_xx ≠ 0`. -/
theorem olsResidPanel_normal_eq {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x y : γ → ι → ℝ) (hsxx : sxxPanel G mem x ≠ 0) :
    ∑ g ∈ G, ∑ i ∈ mem g, demean (mem g) (x g) i * olsResidPanel G mem x y g i = 0 := by
  have hgrp : ∀ g ∈ G,
      ∑ i ∈ mem g, demean (mem g) (x g) i * olsResidPanel G mem x y g i =
        sxyGroup (mem g) (x g) (y g) -
          olsSlopePanel G mem x y * sxxGroup (mem g) (x g) := by
    intro g _
    unfold olsResidPanel sxyGroup sxxGroup
    have hrew : (fun i => demean (mem g) (x g) i * residAt (mem g) (x g) (y g) (olsSlopePanel G mem x y) i) =
        (fun i => demean (mem g) (x g) i * demean (mem g) (y g) i -
          olsSlopePanel G mem x y * (demean (mem g) (x g) i) ^ 2) := by
      funext i
      rw [residAt_eq_demean]
      ring
    rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hgrp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change sxyPanel G mem x y - olsSlopePanel G mem x y * sxxPanel G mem x = 0
  unfold olsSlopePanel
  field_simp [hsxx]
  ring

/-- Panel residual sum of squares (SSR). -/
noncomputable def ssrPanel {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (x y : γ → ι → ℝ) : ℝ :=
  ∑ g ∈ G, ∑ i ∈ mem g, (olsResidPanel G mem x y g i) ^ 2

/-- Panel SSR is identically invariant to arbitrary group-specific benchmarks `R : γ → ℝ`. -/
theorem ssrPanel_sub_group_benchmark {γ ι : Type*} (G : Finset γ) (mem : γ → Finset ι)
    (hnon : ∀ g ∈ G, (mem g).Nonempty) (x y : γ → ι → ℝ) (R : γ → ℝ) :
    ssrPanel G mem x (fun g i => y g i - R g) = ssrPanel G mem x y := by
  unfold ssrPanel
  refine Finset.sum_congr rfl ?_
  intro g hg
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [olsResidPanel_sub_group_benchmark G mem hnon x y R hg i]

/-! ## Section 4: Candidate-Set LP Zero-Width Collapse & Necessity Counterexample -/

/-- On an all-unlinked same-`endDate` series `s` with fund returns `r`,
    the linear contribution `∑_{i ∈ s} x̃_i * (r_i - R)` is identical across
    every pair of candidate benchmarks `R₁, R₂ ∈ C`. -/
theorem candset_obj_const_on_C {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x r : ι → ℝ) {R₁ R₂ : ℝ} :
    ∑ i ∈ s, demean s x i * (r i - R₁) = ∑ i ∈ s, demean s x i * (r i - R₂) := by
  rw [sum_demean_mul_sub_const hs x r R₁, sum_demean_mul_sub_const hs x r R₂]

/-- Exact zero-width collapse: for any nonempty candidate set `C : Finset ℝ`,
    every common benchmark `R ∈ C` attains the exact same objective value
    `v = ∑_{i ∈ s} x̃_i * r_i`, so `sup - inf = 0`. -/
theorem candset_series_consistent_zero_width {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (x r : ι → ℝ) (C : Finset ℝ) (hC : C.Nonempty) :
    ∃ v : ℝ, v = ∑ i ∈ s, demean s x i * r i ∧
      (∃ R₀ ∈ C, ∑ i ∈ s, demean s x i * (r i - R₀) = v) ∧
      (∀ R ∈ C, ∑ i ∈ s, demean s x i * (r i - R) = v) ∧
      (∀ R₁ ∈ C, ∀ R₂ ∈ C,
        (∑ i ∈ s, demean s x i * (r i - R₁)) - (∑ i ∈ s, demean s x i * (r i - R₂)) = 0) := by
  rcases hC with ⟨R₀, hR₀⟩
  refine ⟨∑ i ∈ s, demean s x i * r i, rfl, ?_, ?_, ?_⟩
  · exact ⟨R₀, hR₀, sum_demean_mul_sub_const hs x r R₀⟩
  · intro R _
    exact sum_demean_mul_sub_const hs x r R
  · intro R₁ _ R₂ _
    rw [candset_obj_const_on_C hs x r, sub_self]

/-- **Necessity of Series-Consistency (2-class counterexample):**
    When two share classes in the same series are assigned *different* benchmarks
    `R₁ ≠ R₂`, cancellation fails strictly whenever `x₁ ≠ x₂`.
    Concretely, `x = (0, 1)`, `y = (0, 0)`, `R₁ = 0`, `R₂ = 1` gives
    `x̃₀(y₀ - R₁) + x̃₁(y₁ - R₂) = -1/2 ≠ 0`. -/
theorem non_consistent_benchmark_breaks_cancellation :
    let s : Finset (Fin 2) := Finset.univ
    let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    let y : Fin 2 → ℝ := fun _ => 0
    let R : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    (∑ i ∈ s, demean s x i * (y i - R i)) ≠ (∑ i ∈ s, demean s x i * y i) := by
  intro s x y R
  have hs_card : (s.card : ℝ) = 2 := by
    norm_num [s]
  have hmean : groupMean s x = (1 : ℝ) / 2 := by
    unfold groupMean
    rw [hs_card]
    simp [s, x, Fin.sum_univ_two]
  have hd0 : demean s x 0 = -(1 : ℝ) / 2 := by
    unfold demean; rw [hmean]; simp [x]; ring
  have hd1 : demean s x 1 = (1 : ℝ) / 2 := by
    unfold demean; rw [hmean]; simp [x]; ring
  have hlhs : ∑ i ∈ s, demean s x i * (y i - R i) = -(1 : ℝ) / 2 := by
    rw [Fin.sum_univ_two, hd0, hd1]
    simp [y, R]
    ring
  have hrhs : ∑ i ∈ s, demean s x i * y i = 0 := by
    rw [Fin.sum_univ_two]
    simp [y]
  rw [hlhs, hrhs]
  norm_num

/-! ## Section 5: Verified Wave 104 `T4PP-G3` `8/8` Strictly-Negative Anchors -/

/-- Exact rational interval record `(lo, hi)` with `lo ≤ hi`. -/
structure BoundInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi

/-- Strict negativity predicate for a Manski / LP coefficient bound interval. -/
def strictlyNeg (I : BoundInterval) : Prop := I.hi < 0

/-- Wave 104 `series_consistent_cancel_fb_p5_p95` intervals from `w104_candset_lp.json`. -/
def w104_cancel_broad_bond_5Y : BoundInterval := ⟨-12016 / 10000, -8790 / 10000, by norm_num⟩
def w104_cancel_broad_bond_10Y : BoundInterval := ⟨-12271 / 10000, -8237 / 10000, by norm_num⟩
def w104_cancel_broad_eq_5Y : BoundInterval := ⟨-11593 / 10000, -10107 / 10000, by norm_num⟩
def w104_cancel_broad_eq_10Y : BoundInterval := ⟨-11112 / 10000, -9658 / 10000, by norm_num⟩
def w104_cancel_style_bond_5Y : BoundInterval := ⟨-10025 / 10000, -10025 / 10000, by norm_num⟩
def w104_cancel_style_bond_10Y : BoundInterval := ⟨-9703 / 10000, -9703 / 10000, by norm_num⟩
def w104_cancel_style_eq_5Y : BoundInterval := ⟨-10696 / 10000, -10672 / 10000, by norm_num⟩
def w104_cancel_style_eq_10Y : BoundInterval := ⟨-10330 / 10000, -10306 / 10000, by norm_num⟩

/-- All 8 `T4PP-G3` checks under `series_consistent_cancel_fb_p5_p95` lie strictly below `0`. -/
theorem w104_all_8_cancel_strictly_neg :
    strictlyNeg w104_cancel_broad_bond_5Y ∧
    strictlyNeg w104_cancel_broad_bond_10Y ∧
    strictlyNeg w104_cancel_broad_eq_5Y ∧
    strictlyNeg w104_cancel_broad_eq_10Y ∧
    strictlyNeg w104_cancel_style_bond_5Y ∧
    strictlyNeg w104_cancel_style_bond_10Y ∧
    strictlyNeg w104_cancel_style_eq_5Y ∧
    strictlyNeg w104_cancel_style_eq_10Y := by
  unfold strictlyNeg
    w104_cancel_broad_bond_5Y w104_cancel_broad_bond_10Y
    w104_cancel_broad_eq_5Y w104_cancel_broad_eq_10Y
    w104_cancel_style_bond_5Y w104_cancel_style_bond_10Y
    w104_cancel_style_eq_5Y w104_cancel_style_eq_10Y
  norm_num

/-- Wave 104 `pure_candset_series_consistent_lp` (`0` fallback) intervals from `w104_candset_lp.json`. -/
def w104_pure_broad_bond_5Y : BoundInterval := ⟨-12016 / 10000, -8791 / 10000, by norm_num⟩
def w104_pure_broad_bond_10Y : BoundInterval := ⟨-12271 / 10000, -8237 / 10000, by norm_num⟩
def w104_pure_broad_eq_5Y : BoundInterval := ⟨-13326 / 10000, -8370 / 10000, by norm_num⟩
def w104_pure_broad_eq_10Y : BoundInterval := ⟨-12386 / 10000, -8373 / 10000, by norm_num⟩
def w104_pure_style_bond_5Y : BoundInterval := ⟨-11842 / 10000, -8472 / 10000, by norm_num⟩
def w104_pure_style_bond_10Y : BoundInterval := ⟨-11430 / 10000, -8034 / 10000, by norm_num⟩
def w104_pure_style_eq_5Y : BoundInterval := ⟨-15470 / 10000, -5963 / 10000, by norm_num⟩
def w104_pure_style_eq_10Y : BoundInterval := ⟨-14766 / 10000, -5883 / 10000, by norm_num⟩

/-- All 8 `T4PP-G3` checks under `pure_candset_series_consistent_lp` (`0` fallback) lie strictly below `0`. -/
theorem w104_all_8_pure_strictly_neg :
    strictlyNeg w104_pure_broad_bond_5Y ∧
    strictlyNeg w104_pure_broad_bond_10Y ∧
    strictlyNeg w104_pure_broad_eq_5Y ∧
    strictlyNeg w104_pure_broad_eq_10Y ∧
    strictlyNeg w104_pure_style_bond_5Y ∧
    strictlyNeg w104_pure_style_bond_10Y ∧
    strictlyNeg w104_pure_style_eq_5Y ∧
    strictlyNeg w104_pure_style_eq_10Y := by
  unfold strictlyNeg
    w104_pure_broad_bond_5Y w104_pure_broad_bond_10Y
    w104_pure_broad_eq_5Y w104_pure_broad_eq_10Y
    w104_pure_style_bond_5Y w104_pure_style_bond_10Y
    w104_pure_style_eq_5Y w104_pure_style_eq_10Y
  norm_num

end Fama.SeriesConsistentCancel
