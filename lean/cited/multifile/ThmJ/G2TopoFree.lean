import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2
import Fama.ThmJ.G2Topo
import Fama.ThmJ.G2TopoN
import Fama.ThmJ.G2TopoEq
import Fama.ThmJ.G2TopoSphere

/-!
# Sphere regions beyond `N0`, and the free-`ε` question  ([AK])

**(1) Threshold.**  `exists_sphere_retract` ([AI]) gives sphere regions for `N < N0`.  Here:
* `exists_sphere_retract_of_point`: the same conclusion from ANY positive point `z0` of the sphere with all
  `r_i(z0) > 0`; hence `sphere_region_iff`: a region box meeting the sphere exists  iff  such a point exists.
* `obstruction_rows`, `not_isEq_large`, `region_sphere_empty`: if `y'Σy = 1`, `p > 0` and
  `D y + Σ y + D p y = t D a` then `4 < t² Σ_i D_i a_i²`.  So for `N ≥ S·A0/4` NO region box meets the sphere,
  and (stronger) NO load with `Λ ≥ lo > 0` has an `IsEq` at any `ε > 0`.
* `sphere_threshold`: there is a sharp `N*` with `0 < N* ≤ S·A0/4`: region sphere points exist for all
  `N < N*` and for no `N > N*`.  `sphere_ok_unique`: for one asset `N* = S·A0/4` exactly.

**(2) Free `ε`.**  `tmap_real`, `isEq_real_iff`: `IsEq` of a realised load at `ε` is `y = t q(κ r(G y))`,
`κ = ε/ε0`.  `RayUniq`: along each ray `κ ↦ t q(κ r(z))` the sphere is met only at `κ = 1`.  Under `RayUniq`
`eps_forced`: `IsEq` at any `ε` forces `ε = ε0`, `g y = y`; `brouwer_sphere_free_eps`: Brouwer on `K ∩ S`.
`rayUniq_sf0`: `RayUniq` for `σ_f² = 0`.
-/

open Matrix Finset Filter Topology
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch Fama.ThmJ.G2Topo Fama.ThmJ.G2TopoN
  Fama.ThmJ.G2TopoEq Fama.ThmJ.G2TopoSphere

namespace Fama.ThmJ.G2TopoFree

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-! ### The obstruction -/

lemma dot_eq_sum (y : ι → ℝ) : y ⬝ᵥ E.Sig *ᵥ y = ∑ i, y i * (E.Sig *ᵥ y) i := rfl

theorem obstruction_rows {t : ℝ} {y p : ι → ℝ} (hq : y ⬝ᵥ E.Sig *ᵥ y = 1) (hp : ∀ i, 0 < p i)
    (hrow : ∀ i, E.Dv i * y i + (E.Sig *ᵥ y) i + E.Dv i * p i * y i = t * (E.Dv i * E.a i)) :
    4 < t ^ 2 * E.A0 := by
  have e : ∑ i, (E.Dv i * y i ^ 2 + y i * (E.Sig *ᵥ y) i + E.Dv i * p i * y i ^ 2)
      = t * ∑ i, E.Dv i * E.a i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by linear_combination y i * hrow i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e
  rw [dot_eq_sum] at hq
  have hamgm : t * ∑ i, E.Dv i * E.a i * y i ≤ ∑ i, E.Dv i * y i ^ 2 + t ^ 2 / 4 * E.A0 := by
    have h1 : ∀ i ∈ Finset.univ, t * (E.Dv i * E.a i * y i)
        ≤ E.Dv i * y i ^ 2 + t ^ 2 / 4 * (E.Dv i * E.a i ^ 2) := fun i _ => by
      nlinarith [mul_nonneg (E.Dv_pos i).le (sq_nonneg (y i - t * E.a i / 2))]
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    exact h2
  have hy : ∃ i, y i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : y = 0 := funext hcon
    rw [this] at hq
    simp at hq
  obtain ⟨i0, hi0⟩ := hy
  have hP : 0 < ∑ i, E.Dv i * p i * y i ^ 2 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
    · exact mul_nonneg (mul_nonneg (E.Dv_pos i).le (hp i).le) (sq_nonneg _)
    · have := E.Dv_pos i0
      have := hp i0
      positivity
  linarith

/-- No load bounded below by a positive constant has an equilibrium at `N ≥ S·A0/4`. -/
theorem not_isEq_large (L : Load ι) {N : ℝ} {y : ι → ℝ} {ε : ℝ} (h : IsEq (E := E) L N y ε) :
    N < E.S * E.A0 / 4 := by
  obtain ⟨hN, hε, hfoc, hq⟩ := h
  have ht2 : Real.sqrt (E.S / N) ^ 2 = E.S / N := Real.sq_sqrt (div_pos E.S_pos hN).le
  have := obstruction_rows (E := E) (t := Real.sqrt (E.S / N)) (p := fun i => ε * L.Λ y i) hq
    (fun i => mul_pos hε (L.lo_pos.trans_le (L.lo_le _ i))) (fun i => by
      have e := hfoc i
      have hd := (E.Dv_pos i).ne'
      field_simp at e
      linarith)
  rw [ht2, div_mul_eq_mul_div, lt_div_iff₀ hN] at this
  linarith

lemma region_pos {t ε0 lo hi : ℝ} {c d : ι → ℝ} (hR : Region E t ε0 lo hi c d) {z : ι → ℝ}
    (hz : z ∈ Box c d) : (∀ i, 0 < z i) ∧ ∀ i, 0 < rInv E t z i := by
  refine ⟨fun i => (hR.c_pos i).trans_le (hz i).1, fun i => ?_⟩
  have h2 : 0 < rInv E t z i / ε0 := hR.lo_pos.trans_le (hR.lo_le z hz i)
  exact (div_pos_iff_of_pos_right hR.eps_pos).1 h2

/-- A region box can meet the sphere only if `4 < t² A0`. -/
theorem region_sphere_empty {t ε0 lo hi : ℝ} {c d : ι → ℝ} (hR : Region E t ε0 lo hi c d) {z : ι → ℝ}
    (hz : z ∈ Box c d) (hq : z ⬝ᵥ E.Sig *ᵥ z = 1) : 4 < t ^ 2 * E.A0 := by
  obtain ⟨hzp, hr⟩ := region_pos hR hz
  exact obstruction_rows hq hr (fun i => rInv_spec (E := E) t (fun j => (hzp j).ne') i)

theorem region_sphere_empty_N {N ε0 lo hi : ℝ} {c d : ι → ℝ} (hN : 0 < N)
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hge : E.S * E.A0 / 4 ≤ N) {z : ι → ℝ}
    (hz : z ∈ Box c d) : z ⬝ᵥ E.Sig *ᵥ z ≠ 1 := by
  intro hq
  have := region_sphere_empty hR hz hq
  rw [Real.sq_sqrt (div_pos E.S_pos hN).le, div_mul_eq_mul_div, lt_div_iff₀ hN] at this
  linarith

/-! ### Region boxes from an arbitrary positive sphere point -/

theorem exists_sphere_retract_of_point [Nonempty ι] (E : Econ ι) {t ε0 : ℝ} (hε : 0 < ε0)
    {z0 : ι → ℝ} (hz0p : ∀ i, 0 < z0 i) (hz0q : z0 ⬝ᵥ E.Sig *ᵥ z0 = 1)
    (hr0 : ∀ i, 0 < rInv E t z0 i) :
    ∃ (c d : ι → ℝ) (lo hi : ℝ) (ρ : (ι → ℝ) → ι → ℝ),
        (∀ i, c i < d i) ∧ Region E t ε0 lo hi c d ∧
        Continuous ρ ∧
        (∀ z ∈ Box c d, ρ z ∈ Box c d ∧ ρ z ⬝ᵥ E.Sig *ᵥ ρ z = 1) ∧
        (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → ρ z = z) ∧
        ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 := by
  have hex : ∃ h, (E.Sig *ᵥ z0) h ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : E.Sig *ᵥ z0 = 0 := funext hcon
    rw [this, dotProduct_zero] at hz0q
    exact zero_ne_one hz0q
  obtain ⟨h, hh⟩ := hex
  obtain ⟨s, hs, hsS⟩ : ∃ s : ℝ, s * s = 1 ∧ 0 < s * (E.Sig *ᵥ z0) h := by
    by_cases hp : 0 < (E.Sig *ᵥ z0) h
    · exact ⟨1, by norm_num, by simpa using hp⟩
    · refine ⟨-1, by norm_num, ?_⟩
      have : (E.Sig *ᵥ z0) h < 0 := lt_of_le_of_ne (not_lt.1 hp) hh
      linarith
  set x : ι → ℝ := fun i => rInv E t z0 i / ε0 with hx
  have hxp : ∀ i, 0 < x i := fun i => div_pos (hr0 i) hε
  have hAd := E.Dv_pos h
  have hVh1 : Vh E z0 h < 1 := by
    have hk := key (E := E) h z0 (z0 h)
    rw [Function.update_eq_self, hz0q, sub_self, mul_zero] at hk
    have hS := Sy_eq (E := E) h z0
    have : E.Dv h * (1 - Vh E z0 h) = ((E.Sig *ᵥ z0) h) ^ 2 := by rw [hS]; linarith
    have hpos : 0 < ((E.Sig *ᵥ z0) h) ^ 2 := by positivity
    rw [← this] at hpos
    have := (mul_pos_iff_of_pos_left hAd).1 hpos
    linarith
  have hev : ∀ᶠ y in 𝓝 z0, (∀ i, 0 < y i ∧ x i / 2 < rInv E t y i / ε0 ∧ rInv E t y i / ε0 < x i + 1) ∧
      (Vh E y h < 1 ∧ 0 < s * (E.Sig *ᵥ y) h) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · rw [Filter.eventually_all]
      intro i
      have hne : z0 i ≠ 0 := (hz0p i).ne'
      have hc : ContinuousAt (fun z : ι → ℝ => rInv E t z i / ε0) z0 :=
        (rInv_contAt t i hne).div_const _
      have e1 : ∀ᶠ z in 𝓝 z0, 0 < z i :=
        (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hz0p i))
      have e2 : ∀ᶠ z in 𝓝 z0, x i / 2 < rInv E t z i / ε0 :=
        hc.eventually (lt_mem_nhds (by have := hxp i; show x i / 2 < x i; linarith))
      have e3 : ∀ᶠ z in 𝓝 z0, rInv E t z i / ε0 < x i + 1 :=
        hc.eventually (gt_mem_nhds (by show x i < x i + 1; linarith))
      exact e1.and (e2.and e3)
    · exact (Vh_cont (E := E) h).continuousAt.eventually (gt_mem_nhds hVh1)
    · have hc : Continuous fun y : ι → ℝ => s * (E.Sig *ᵥ y) h :=
        continuous_const.mul ((continuous_apply h).comp (Continuous.matrix_mulVec continuous_const continuous_id))
      exact hc.continuousAt.eventually (lt_mem_nhds hsS)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  -- continuity of the graph function at the base point
  have hφ0 : phiS E h s z0 = z0 h := by
    have := retr_fix (E := E) hs hz0q hsS.le
    have h2 := congrFun this h
    simpa [retr] using h2
  obtain ⟨δ2, hδ2, hφ⟩ := Metric.continuousAt_iff.mp (phiS_cont (E := E) h s).continuousAt (δ / 2)
    (by positivity)
  obtain ⟨w, hwp, hwle, hw2, hwh⟩ : ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, w i ≤ δ / 2) ∧
      (∀ i, i ≠ h → w i ≤ δ2 / 2) ∧ w h = δ / 2 := by
    have hmin : 0 < min δ δ2 / 2 := by have := lt_min hδ hδ2; positivity
    refine ⟨fun i => if i = h then δ / 2 else min δ δ2 / 2, fun i => ?_, fun i => ?_, fun i hi => ?_, by simp⟩
    · by_cases hi : i = h
      · simp only [hi, ite_true]; positivity
      · simp only [hi, ite_false]; exact hmin
    · by_cases hi : i = h
      · simp [hi]
      · simp only [hi, if_false]; have := min_le_left δ δ2; linarith
    · simp only [hi, if_false]; have := min_le_right δ δ2; linarith
  have hcube : ∀ y : ι → ℝ, (∀ i, |y i - z0 i| ≤ w i) →
      (∀ i, 0 < y i ∧ x i / 2 < rInv E t y i / ε0 ∧ rInv E t y i / ε0 < x i + 1) ∧
      (Vh E y h < 1 ∧ 0 < s * (E.Sig *ᵥ y) h) := by
    intro y hy
    apply hball
    rw [dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hy i) (by linarith [hwle i])
  have hboxabs : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i), ∀ i, |y i - z0 i| ≤ w i := by
    intro y hy i
    obtain ⟨a, b⟩ := hy i
    have a' : z0 i - w i ≤ y i := a
    have b' : y i ≤ z0 i + w i := b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcorn1 : ∀ i, |(z0 i - w i) - z0 i| ≤ w i := fun i => by
    rw [show z0 i - w i - z0 i = -w i by ring, abs_neg, abs_of_pos (hwp i)]
  have hcorn2 : ∀ i, |(z0 i + w i) - z0 i| ≤ w i := fun i => by
    rw [show z0 i + w i - z0 i = w i by ring, abs_of_pos (hwp i)]
  obtain ⟨lo, hlo, hlox⟩ := exists_lo x hxp
  have hbox : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i), _ := fun y hy => hcube y (hboxabs y hy)
  have hRegion : Region E t ε0 lo (∑ j, (x j + 1)) (fun i => z0 i - w i) (fun i => z0 i + w i) := by
    refine ⟨hε, hlo, fun i => by show z0 i - w i ≤ z0 i + w i; linarith [hwp i], fun i => ((hcube _ hcorn1).1 i).1, ?_, ?_⟩
    · intro z hz i
      exact (hlox i).trans ((hcube z (hboxabs z hz)).1 i).2.1.le
    · intro z hz i
      have h1 := ((hcube z (hboxabs z hz)).1 i).2.2.le
      have h2 : x i + 1 ≤ ∑ j, (x j + 1) :=
        Finset.single_le_sum (f := fun j => x j + 1)
          (fun j _ => by have := hxp j; linarith) (Finset.mem_univ i)
      linarith
  have hK : z0 ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i) := fun i =>
    ⟨by dsimp only; linarith [hwp i], by dsimp only; linarith [hwp i]⟩
  have hH3 : ∀ y ∈ Box (fun i => z0 i - w i) (fun i => z0 i + w i),
      (fun i => z0 i - w i) h ≤ phiS E h s y ∧ phiS E h s y ≤ (fun i => z0 i + w i) h := by
    intro y hy
    have hyu : dist (Function.update y h (z0 h)) z0 < δ2 := by
      rw [dist_pi_lt_iff hδ2]
      intro i
      by_cases hi : i = h
      · subst hi; simp [hδ2]
      · rw [Function.update_of_ne hi, Real.dist_eq]
        exact lt_of_le_of_lt (hboxabs y hy i) (by linarith [hw2 i hi])
    have := hφ hyu
    rw [phiS_update, hφ0, Real.dist_eq, abs_lt] at this
    show z0 h - w h ≤ _ ∧ _ ≤ z0 h + w h
    rw [hwh]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨hc, hm, hf⟩ := retraction_box (E := E) h hs
    (fun y hy => (hbox y hy).2.1.le) (fun y hy => (hbox y hy).2.2.le) hH3
  exact ⟨_, _, lo, _, retr E h s, fun i => by show z0 i - w i < z0 i + w i; linarith [hwp i], hRegion, hc, hm, hf,
    z0, hK, hz0q⟩

/-! ### The exact threshold -/

/-- A positive point of the sphere with all inverse loads positive at `t`. -/
def SphereOK (E : Econ ι) (t : ℝ) : Prop :=
  ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ ∀ i, 0 < rInv E t z i

/-- EXACT: a region box meeting the sphere exists iff a positive sphere point with `r > 0` exists. -/
theorem sphere_region_iff [Nonempty ι] (E : Econ ι) {t ε0 : ℝ} (hε : 0 < ε0) :
    (∃ (c d : ι → ℝ) (lo hi : ℝ), Region E t ε0 lo hi c d ∧ ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1)
      ↔ SphereOK E t := by
  constructor
  · rintro ⟨c, d, lo, hi, hR, z, hz, hq⟩
    obtain ⟨hzp, hr⟩ := region_pos hR hz
    exact ⟨z, hzp, hq, hr⟩
  · rintro ⟨z, hzp, hq, hr⟩
    obtain ⟨c, d, lo, hi, ρ, _, hR, _, _, _, hne⟩ := exists_sphere_retract_of_point E hε hzp hq hr
    exact ⟨c, d, lo, hi, hR, hne⟩

lemma rInv_mono {t t' : ℝ} (htt : t ≤ t') {z : ι → ℝ} (hz : ∀ i, 0 < z i) (i : ι) :
    rInv E t z i ≤ rInv E t' z i := by
  unfold rInv
  apply div_le_div_of_nonneg_right _ (mul_pos (E.Dv_pos i) (hz i)).le
  have := mul_le_mul_of_nonneg_right htt (mul_pos (E.Dv_pos i) (E.a_pos i)).le
  nlinarith

lemma sphereOK_mono {t t' : ℝ} (htt : t ≤ t') (h : SphereOK E t) : SphereOK E t' := by
  obtain ⟨z, hz, hq, hr⟩ := h
  exact ⟨z, hz, hq, fun i => (hr i).trans_le (rInv_mono htt hz i)⟩

lemma sphereOK_large {t : ℝ} (h : SphereOK E t) : 4 < t ^ 2 * E.A0 := by
  obtain ⟨z, hz, hq, hr⟩ := h
  exact obstruction_rows hq hr (fun i => rInv_spec (E := E) t (fun j => (hz j).ne') i)

/-- **Sharp threshold.**  There is `N*` with `0 < N* ≤ S·A0/4` such that a positive sphere point with
`r > 0` (equivalently a region box meeting the sphere, with its retraction) exists for every `N < N*` and
for no `N > N*`.  Whether `N = N*` itself is admissible is not decided here. -/
theorem sphere_threshold [Nonempty ι] (E : Econ ι) :
    ∃ Nstar : ℝ, 0 < Nstar ∧ Nstar ≤ E.S * E.A0 / 4 ∧ ∀ N : ℝ, 0 < N →
      (N < Nstar → SphereOK E (Real.sqrt (E.S / N))) ∧
      (Nstar < N → ¬ SphereOK E (Real.sqrt (E.S / N))) := by
  set A : Set ℝ := {N | 0 < N ∧ SphereOK E (Real.sqrt (E.S / N))} with hA
  have hbdd : ∀ N ∈ A, N < E.S * E.A0 / 4 := by
    rintro N ⟨hN, hok⟩
    have := sphereOK_large hok
    rw [Real.sq_sqrt (div_pos E.S_pos hN).le, div_mul_eq_mul_div, lt_div_iff₀ hN] at this
    linarith
  obtain ⟨N0, hN0, H⟩ := exists_sphere_retract E
  have hmem : N0 / 2 ∈ A := by
    refine ⟨by positivity, ?_⟩
    obtain ⟨c, d, lo, hi, ρ, _, hR, _, _, _, hne⟩ := H (N0 / 2) (by positivity) (by linarith) 1 one_pos
    exact (sphere_region_iff E one_pos).1 ⟨c, d, lo, hi, hR, hne⟩
  have hne : A.Nonempty := ⟨_, hmem⟩
  have hbd : BddAbove A := ⟨E.S * E.A0 / 4, fun N hN => (hbdd N hN).le⟩
  refine ⟨sSup A, lt_of_lt_of_le (by positivity) (le_csSup hbd hmem), csSup_le hne fun N hN => (hbdd N hN).le,
    fun N hN => ⟨fun hlt => ?_, fun hgt hok => ?_⟩⟩
  · obtain ⟨N', hN', hlt'⟩ := exists_lt_of_lt_csSup hne hlt
    refine sphereOK_mono ?_ hN'.2
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left E.S_pos.le hN hlt'.le)
  · exact absurd (le_csSup hbd (show N ∈ A from ⟨hN, hok⟩)) (not_le.2 hgt)

/-! ### One asset: the threshold is exactly `S·A0/4` -/

section One

variable [Unique ι]

lemma sig_unique (z : ι → ℝ) (i : ι) : (E.Sig *ᵥ z) i = E.Dv i * z i := by
  have hi : i = default := Unique.eq_default i
  subst hi
  simp [Matrix.mulVec, dotProduct, Fintype.sum_unique, Econ.Dv]

lemma A0_unique : E.A0 = E.Dv default * E.a default ^ 2 := by
  simp [Econ.A0, Fintype.sum_unique]

/-- One asset: `SphereOK` holds iff `N < S·A0/4`. -/
theorem sphere_ok_unique {N : ℝ} (hN : 0 < N) :
    SphereOK E (Real.sqrt (E.S / N)) ↔ N < E.S * E.A0 / 4 := by
  have ht2 : Real.sqrt (E.S / N) ^ 2 = E.S / N := Real.sq_sqrt (div_pos E.S_pos hN).le
  have htp : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.2 (div_pos E.S_pos hN)
  have hiff : 4 < Real.sqrt (E.S / N) ^ 2 * E.A0 ↔ N < E.S * E.A0 / 4 := by
    rw [ht2, div_mul_eq_mul_div, lt_div_iff₀ hN]
    constructor <;> intro h <;> linarith
  rw [← hiff]
  constructor
  · exact sphereOK_large
  · intro h4
    set t := Real.sqrt (E.S / N) with ht
    set D := E.Dv default with hD
    have hDp : 0 < D := E.Dv_pos _
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.2 hDp
    have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDp.le
    refine ⟨fun _ => (Real.sqrt D)⁻¹, fun _ => inv_pos.2 hsD, ?_, fun i => ?_⟩
    · have hi := dot_eq_sum (E := E) (fun _ : ι => (Real.sqrt D)⁻¹)
      rw [hi, Fintype.sum_unique, sig_unique]
      simp only [← hD]
      field_simp
      linarith
    · have hi : i = default := Unique.eq_default i
      subst hi
      unfold rInv
      rw [sig_unique]
      refine div_pos ?_ (mul_pos hDp (inv_pos.2 hsD))
      have ha := E.a_pos (default : ι)
      have hx : 2 < t * E.a default * Real.sqrt D := by
        have hxp : 0 < t * E.a default * Real.sqrt D := by positivity
        have hxs : (t * E.a default * Real.sqrt D) ^ 2 > 4 := by
          rw [mul_pow, mul_pow, hsD2, A0_unique] at *
          nlinarith
        nlinarith
      have h3 : 2 * (Real.sqrt D)⁻¹ < t * E.a default := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hsD]; linarith
      have e : E.Dv default * (Real.sqrt D)⁻¹ = D * (Real.sqrt D)⁻¹ := rfl
      nlinarith [mul_lt_mul_of_pos_left h3 hDp]

end One

/-! ### Free `ε` -/

theorem tmap_real {t ε0 lo hi : ℝ} {G : (ι → ℝ) → ι → ℝ} (hA : Admissible E t ε0 lo hi G)
    (N ε : ℝ) (y : ι → ℝ) :
    Tmap (E := E) (realLoad hA) N ε y
      = Real.sqrt (E.S / N) • E.qv (fun i => (ε / ε0) * rInv E t (G y) i) := by
  unfold Tmap
  have : (fun i => ε * (realLoad hA).Λ y i) = fun i => (ε / ε0) * rInv E t (G y) i :=
    funext fun i => by simp only [realLoad]; ring
  rw [this]

/-- `IsEq` of a realised load at ANY `ε`: `y = t q((ε/ε0) r(G y))` and `y'Σy = 1`. -/
theorem isEq_real_iff {N t ε0 lo hi : ℝ} {G : (ι → ℝ) → ι → ℝ} (hA : Admissible E t ε0 lo hi G)
    (hN : 0 < N) {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsEq (E := E) (realLoad hA) N y ε ↔
      Real.sqrt (E.S / N) • E.qv (fun i => (ε / ε0) * rInv E t (G y) i) = y
        ∧ y ⬝ᵥ E.Sig *ᵥ y = 1 := by
  rw [isEq_iff_fixed_norm _ hN hε, tmap_real]

/-- Ray uniqueness: along every ray `κ ↦ t q(κ r(z))` through a positive sphere point with `r > 0`, the
sphere is met only at `κ = 1`. -/
def RayUniq (E : Econ ι) (t : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, 0 < z i) → (∀ i, 0 < rInv E t z i) → z ⬝ᵥ E.Sig *ᵥ z = 1 →
    ∀ κ : ℝ, 0 < κ →
      (t • E.qv (fun i => κ * rInv E t z i)) ⬝ᵥ E.Sig *ᵥ (t • E.qv (fun i => κ * rInv E t z i)) = 1 →
        κ = 1

/-- Under `RayUniq` the normalisation forces `ε = ε0`: free-`ε` `IsEq` for the sphere class is
fixed-`ε0` `IsEq`. -/
theorem eps_forced {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hRay : RayUniq E (Real.sqrt (E.S / N)))
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g)
    (hK : ∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1)
    (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y)))
    {y : ι → ℝ} {ε : ℝ} (h : IsEq (E := E) (realLoad hA) N y ε) :
    ε = ε0 ∧ y ∈ Box c d ∧ g y = y ∧ y ⬝ᵥ E.Sig *ᵥ y = 1 := by
  have hN := h.1
  have hε := h.2.1
  obtain ⟨hy, hq⟩ := (isEq_real_iff hA hN hε).1 h
  have hz : g (clampB c d y) ∈ Box c d := (hK _ (clampB_mem hR.cd y)).1
  have hzq := (hK _ (clampB_mem hR.cd y)).2
  obtain ⟨hzp, hr⟩ := region_pos hR hz
  have hκ := hRay _ hzp hr hzq (ε / ε0) (div_pos hε hR.eps_pos) (by
    rw [hy]; exact hq)
  have hεe : ε = ε0 := by
    have := hR.eps_pos
    field_simp at hκ
    linarith
  have h' : IsEq (E := E) (realLoad hA) N y ε0 := hεe ▸ h
  obtain ⟨_, hyK, hgy, hyn⟩ := (isEq_iff_fixed_box_sphere hR hg (fun z hz => (hK z hz).1) y).mp h'
  exact ⟨hεe, hyK, hgy, hyn⟩

/-- **Free-`ε` Brouwer necessity on the sphere** (under `RayUniq`). -/
theorem brouwer_sphere_free_eps {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hRay : RayUniq E (Real.sqrt (E.S / N)))
    (ρ : (ι → ℝ) → ι → ℝ) (hρc : Continuous ρ)
    (hρ : ∀ z ∈ Box c d, ρ z ∈ Box c d ∧ ρ z ⬝ᵥ E.Sig *ᵥ ρ z = 1)
    (hρid : ∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → ρ z = z)
    (H : ∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
      (∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1) →
      ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
        ∃ (y : ι → ℝ) (ε : ℝ), IsEq (E := E) (realLoad hA) N y ε)
    {h : (ι → ℝ) → ι → ℝ} (hh : Continuous h)
    (hhK : ∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 →
      h z ∈ Box c d ∧ h z ⬝ᵥ E.Sig *ᵥ h z = 1) :
    ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ h z = z := by
  have hgK : ∀ z ∈ Box c d, (fun w => h (ρ w)) z ∈ Box c d ∧
      (fun w => h (ρ w)) z ⬝ᵥ E.Sig *ᵥ (fun w => h (ρ w)) z = 1 := fun z hz =>
    hhK _ (hρ z hz).1 (hρ z hz).2
  have hgc : Continuous (fun w => h (ρ w)) := hh.comp hρc
  obtain ⟨y, ε, hy⟩ := H _ hgc hgK (adm_of_selfmap_box hR hgc fun z hz => (hgK z hz).1)
  obtain ⟨_, hyK, hgy, hyn⟩ := eps_forced hR hRay hgc hgK _ hy
  have hr : ρ y = y := hρid y hyK hyn
  have hgy' : h y = y := by
    have : h (ρ y) = y := hgy
    rwa [hr] at this
  exact ⟨y, hyK, hyn, hgy'⟩

/-- The unconditional-region version: for `0 < N < N0` and any `ε0 > 0`, if `RayUniq` holds at `t=√(S/N)`
then "every realised load of the sphere class has an `IsEq` at SOME `ε`" implies the Brouwer property of
`K ∩ S`. -/
theorem brouwer_sphere_free_eps_region [Nonempty ι] (E : Econ ι) :
    ∃ N0 : ℝ, 0 < N0 ∧ ∀ N : ℝ, 0 < N → N < N0 → RayUniq E (Real.sqrt (E.S / N)) →
      ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (c d : ι → ℝ) (lo hi : ℝ), (∀ i, c i < d i) ∧
        Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧ (∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1) ∧
        ((∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
          (∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1) →
          ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
            ∃ (y : ι → ℝ) (ε : ℝ), IsEq (E := E) (realLoad hA) N y ε) →
         ∀ k : (ι → ℝ) → ι → ℝ, Continuous k →
          (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → k z ∈ Box c d ∧ k z ⬝ᵥ E.Sig *ᵥ k z = 1) →
          ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ k z = z) := by
  obtain ⟨N0, hN0, H⟩ := exists_sphere_retract E
  refine ⟨N0, hN0, fun N hN hNN0 hRay ε0 hε => ?_⟩
  obtain ⟨c, d, lo, hi, ρ, hcd, hR, hρc, hρ, hρid, hne⟩ := H N hN hNN0 ε0 hε
  exact ⟨c, d, lo, hi, hcd, hR, hne, fun HH k hk hkK =>
    brouwer_sphere_free_eps hR hRay ρ hρc hρ hρid HH hk hkK⟩

/-! ### `RayUniq` for `σ_f² = 0` -/

theorem rayUniq_sf0 (hs : E.sf2 = 0) (t : ℝ) : RayUniq E t := by
  intro z hzp hr hq κ hκ hm
  haveI : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp at hq
  have hzr : ∀ i, z i = t * E.a i / (2 + rInv E t z i) := by
    intro i
    have h1 := rInv_sf0 (E := E) hs t i (hzp i).ne'
    have h2 : 0 < 2 + rInv E t z i := by linarith [hr i]
    have hz := (hzp i).ne'
    rw [eq_div_iff h2.ne', h1]
    field_simp
    ring
  have hta : ∀ i, 0 < t * E.a i := fun i => by
    have h2 : 0 < 2 + rInv E t z i := by linarith [hr i]
    have := hzr i
    rw [eq_div_iff h2.ne'] at this
    nlinarith [hzp i]
  have hw : (t • E.qv (fun i => κ * rInv E t z i)) = fun i => t * E.a i / (2 + κ * rInv E t z i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, qv_sf0 hs (fun j => (mul_pos hκ (hr j)).le) i]
    ring
  have hqz : ∑ i, E.su i * z i ^ 2 = 1 := by
    have := E.sig_quad z
    rw [hs] at this
    simp at this
    linarith
  rw [hw, E.sig_quad, hs] at hm
  simp only [zero_mul, zero_add] at hm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- κ < 1: w > z
    have : ∑ i, E.su i * z i ^ 2 < ∑ i, E.su i * (t * E.a i / (2 + κ * rInv E t z i)) ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      refine mul_lt_mul_of_pos_left ?_ (E.su_pos i)
      have h1 : z i < t * E.a i / (2 + κ * rInv E t z i) := by
        rw [hzr i]
        apply div_lt_div_of_pos_left (hta i) (by nlinarith [hr i]) (by nlinarith [hr i])
      exact pow_lt_pow_left₀ h1 (hzp i).le two_ne_zero
    linarith
  · have : ∑ i, E.su i * (t * E.a i / (2 + κ * rInv E t z i)) ^ 2 < ∑ i, E.su i * z i ^ 2 := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      refine mul_lt_mul_of_pos_left ?_ (E.su_pos i)
      have hwp : 0 < t * E.a i / (2 + κ * rInv E t z i) :=
        div_pos (hta i) (by nlinarith [hr i])
      have h1 : t * E.a i / (2 + κ * rInv E t z i) < z i := by
        conv_rhs => rw [hzr i]
        apply div_lt_div_of_pos_left (hta i) (by nlinarith [hr i]) (by nlinarith [hr i])
      exact pow_lt_pow_left₀ h1 hwp.le two_ne_zero
    linarith

end Fama.ThmJ.G2TopoFree

open Fama.ThmJ.G2TopoFree in
#print axioms obstruction_rows
open Fama.ThmJ.G2TopoFree in
#print axioms not_isEq_large
open Fama.ThmJ.G2TopoFree in
#print axioms exists_sphere_retract_of_point
open Fama.ThmJ.G2TopoFree in
#print axioms sphere_threshold
open Fama.ThmJ.G2TopoFree in
#print axioms sphere_ok_unique
open Fama.ThmJ.G2TopoFree in
#print axioms eps_forced
open Fama.ThmJ.G2TopoFree in
#print axioms brouwer_sphere_free_eps_region
open Fama.ThmJ.G2TopoFree in
#print axioms rayUniq_sf0
