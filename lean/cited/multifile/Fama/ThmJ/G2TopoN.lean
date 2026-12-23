import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2
import Fama.ThmJ.G2Topo

/-!
# Brouwer on an `n`-box is NECESSARY for the method: general economy, general `ε0`, general `ι`

`G2Topo2` did this for one fixed economy (`|ι|=2`, `σ_f²=0`, `β=0`, `N=1`, `a=S=1`), `ε0=1` and
`K=[1/4,1/3]²`.  Here everything is general:

* `ι` any `Fintype` with `DecidableEq`, `E : Econ ι` any economy, `N`, `ε0 > 0` arbitrary;
* `K = Box c d = {z | c_i ≤ z_i ≤ d_i}` any box in the admissible region (`Region`: `0 < c_i ≤ d_i` and
  `lo ≤ r_i(z)/ε0 ≤ hi` on `K`, `lo > 0`);
* `brouwer_box_of_foc`: if for every continuous self-map `g` of `K` the realised load
  `realLoad (G = g ∘ clamp)` has a FOC solution at `ε0`, then every continuous self-map of `K` has a
  fixed point (Brouwer on the compact convex `n`-box).
* `foc_iff_fixed_box`: the FOC solutions of the realised load are exactly the fixed points of `g` in `K`.

Existence of regions:
* `region_symm`: for `σ_f² = 0` (any `β`, `σ_u`, `a`, `S`) and every `0 < c0 ≤ d0`, `2 d0 < t`,
  `ε0 > 0`, the box `{c0 a_i ≤ z_i ≤ d0 a_i}` is a region (explicit `lo = (t/d0-2)/ε0`,
  `hi = (t/c0-2)/ε0`); for `a = S = 1`, `t = 1`, `ε0 = 1`, `c0 = 1/4`, `d0 = 1/3` it is `G2Topo2`'s box.
* `exists_region`: for EVERY economy `E` (any `σ_f²≥0`, `β`, `σ_u`, `a`, `S`), every `N > 0`, `ε0 > 0`
  there is a non-degenerate region box (`c_i < d_i`).

The conclusion concerns `FOC` at `ε0` (the inner fixed point of `T_ε`), NOT `IsEq`.
-/

open Matrix Finset Filter Topology
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch Fama.ThmJ.G2Topo

namespace Fama.ThmJ.G2TopoN

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-- The box `{z | c ≤ z ≤ d}`. -/
def Box (c d : ι → ℝ) : Set (ι → ℝ) := {z | ∀ i, c i ≤ z i ∧ z i ≤ d i}

/-- Coordinatewise clamp onto the box. -/
def clampB (c d : ι → ℝ) (y : ι → ℝ) : ι → ℝ := fun i => max (c i) (min (d i) (y i))

/-- A box lying in the admissible region of `E` at `(t, ε0)` with load bounds `lo, hi`. -/
structure Region (E : Econ ι) (t ε0 lo hi : ℝ) (c d : ι → ℝ) : Prop where
  eps_pos : 0 < ε0
  lo_pos : 0 < lo
  cd : ∀ i, c i ≤ d i
  c_pos : ∀ i, 0 < c i
  lo_le : ∀ z ∈ Box c d, ∀ i, lo ≤ rInv E t z i / ε0
  le_hi : ∀ z ∈ Box c d, ∀ i, rInv E t z i / ε0 ≤ hi

lemma clampB_mem {c d : ι → ℝ} (hcd : ∀ i, c i ≤ d i) (y : ι → ℝ) : clampB c d y ∈ Box c d :=
  fun i => ⟨le_max_left _ _, max_le (hcd i) (min_le_left _ _)⟩

lemma clampB_cont (c d : ι → ℝ) : Continuous (clampB c d) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

lemma clampB_of_mem {c d y : ι → ℝ} (h : y ∈ Box c d) : clampB c d y = y := by
  funext i
  obtain ⟨h1, h2⟩ := h i
  show max (c i) (min (d i) (y i)) = y i
  rw [min_eq_right h2, max_eq_right h1]

/-- Every continuous self-map of the region box yields an admissible `G = g ∘ clampB`. -/
theorem adm_of_selfmap_box {t ε0 lo hi : ℝ} {c d : ι → ℝ} (hR : Region E t ε0 lo hi c d)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g) (hK : ∀ z ∈ Box c d, g z ∈ Box c d) :
    Admissible E t ε0 lo hi (fun y => g (clampB c d y)) where
  cont := hg.comp (clampB_cont c d)
  eps_pos := hR.eps_pos
  lo_pos := hR.lo_pos
  ne := fun y i =>
    ((hR.c_pos i).trans_le (hK _ (clampB_mem hR.cd y) i).1).ne'
  lo_le := fun y i => hR.lo_le _ (hK _ (clampB_mem hR.cd y)) i
  le_hi := fun y i => hR.le_hi _ (hK _ (clampB_mem hR.cd y)) i

/-- FOC at `ε0` for the realised load ⇔ `y` is a fixed point of `g` in the box. -/
theorem foc_iff_fixed_box {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g) (hK : ∀ z ∈ Box c d, g z ∈ Box c d)
    (y : ι → ℝ) :
    FOC (E := E) (realLoad (adm_of_selfmap_box hR hg hK)) N y ε0 ↔ y ∈ Box c d ∧ g y = y := by
  rw [foc_iff_fixed_realLoad]
  constructor
  · intro h
    have hy : y ∈ Box c d := by rw [← h]; exact hK _ (clampB_mem hR.cd y)
    refine ⟨hy, ?_⟩
    have := h; simp only [clampB_of_mem hy] at this; exact this
  · rintro ⟨hy, h⟩
    simp only [clampB_of_mem hy]; exact h

/-- **Necessity of Brouwer on the `n`-box (general `ι`, `E`, `N`, `ε0`, box).**  If for every continuous
self-map `g` of the region box `K` the realised load has a FOC solution at `ε0`, then every continuous
self-map of `K` has a fixed point.  (Conclusion about `FOC` at `ε0`, not `IsEq`.) -/
theorem brouwer_box_of_foc {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d)
    (H : ∀ g : (ι → ℝ) → ι → ℝ, Continuous g → (∀ z ∈ Box c d, g z ∈ Box c d) →
      ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
        ∃ y, FOC (E := E) (realLoad hA) N y ε0)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g) (hK : ∀ z ∈ Box c d, g z ∈ Box c d) :
    ∃ z ∈ Box c d, g z = z := by
  obtain ⟨y, hy⟩ := H g hg hK (adm_of_selfmap_box hR hg hK)
  exact ⟨y, (foc_iff_fixed_box hR hg hK y).mp hy⟩

/-! ### Explicit symmetric family (`σ_f² = 0`) -/

lemma rInv_sf0 (hs : E.sf2 = 0) (t : ℝ) {z : ι → ℝ} (i : ι) (hz : z i ≠ 0) :
    rInv E t z i = t * E.a i / z i - 2 := by
  have hD : E.Dv i = E.su i := by simp [Econ.Dv, Econ.Sig, hs]
  have hS : (E.Sig *ᵥ z) i = E.su i * z i := by
    simp [Matrix.mulVec, dotProduct, Econ.Sig, hs]
  have hu := (E.su_pos i).ne'
  unfold rInv
  rw [hD, hS]
  field_simp
  ring

/-- For `σ_f² = 0` and every `0 < c0 ≤ d0`, `2 d0 < t`, `ε0 > 0`, the box `{c0 a_i ≤ z_i ≤ d0 a_i}`
is a region with `lo = (t/d0-2)/ε0`, `hi = (t/c0-2)/ε0`.  (`E0`: `a=1`, `t=1`, `ε0=1`, `[1/4,1/3]`.) -/
theorem region_symm (hs : E.sf2 = 0) {t ε0 c0 d0 : ℝ} (hc : 0 < c0) (hcd : c0 ≤ d0)
    (hd : 2 * d0 < t) (hε : 0 < ε0) :
    Region E t ε0 ((t / d0 - 2) / ε0) ((t / c0 - 2) / ε0) (fun i => c0 * E.a i) (fun i => d0 * E.a i) where
  eps_pos := hε
  lo_pos := by
    have hd0 : 0 < d0 := hc.trans_le hcd
    have : 2 < t / d0 := by rw [lt_div_iff₀ hd0]; linarith
    exact div_pos (by linarith) hε
  cd := fun i => mul_le_mul_of_nonneg_right hcd (E.a_pos i).le
  c_pos := fun i => mul_pos hc (E.a_pos i)
  lo_le := fun z hz i => by
    obtain ⟨h1, h2⟩ := hz i
    have ha := E.a_pos i
    have hd0 : 0 < d0 := hc.trans_le hcd
    have hzp : 0 < z i := lt_of_lt_of_le (mul_pos hc ha) h1
    rw [rInv_sf0 hs t i hzp.ne']
    have ht : 0 < t := by linarith
    have : t / d0 ≤ t * E.a i / z i := by
      rw [div_le_div_iff₀ hd0 hzp]; nlinarith [mul_le_mul_of_nonneg_left h2 ht.le]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  le_hi := fun z hz i => by
    obtain ⟨h1, h2⟩ := hz i
    have ha := E.a_pos i
    have hd0 : 0 < d0 := hc.trans_le hcd
    have hzp : 0 < z i := lt_of_lt_of_le (mul_pos hc ha) h1
    rw [rInv_sf0 hs t i hzp.ne']
    have ht : 0 < t := by linarith
    have : t * E.a i / z i ≤ t / c0 := by
      rw [div_le_div_iff₀ hzp hc]; nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]
    exact div_le_div_of_nonneg_right (by linarith) hε.le

/-- Brouwer on the `n`-box `{c0 a_i ≤ z_i ≤ d0 a_i}` is necessary, for the whole symmetric family
(`σ_f²=0`, any `ι`, `β`, `σ_u`, `a`, `S`, `N>0`, `ε0>0`, `0<c0≤d0<√(S/N)/2`). -/
theorem brouwer_symm_of_foc (hs : E.sf2 = 0) {N ε0 c0 d0 : ℝ} (hc : 0 < c0) (hcd : c0 ≤ d0)
    (hd : 2 * d0 < Real.sqrt (E.S / N)) (hε : 0 < ε0)
    (H : ∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
      (∀ z ∈ Box (fun i => c0 * E.a i) (fun i => d0 * E.a i),
        g z ∈ Box (fun i => c0 * E.a i) (fun i => d0 * E.a i)) →
      ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 ((Real.sqrt (E.S / N) / d0 - 2) / ε0)
          ((Real.sqrt (E.S / N) / c0 - 2) / ε0)
          (fun y => g (clampB (fun i => c0 * E.a i) (fun i => d0 * E.a i) y))),
        ∃ y, FOC (E := E) (realLoad hA) N y ε0)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g)
    (hK : ∀ z ∈ Box (fun i => c0 * E.a i) (fun i => d0 * E.a i),
      g z ∈ Box (fun i => c0 * E.a i) (fun i => d0 * E.a i)) :
    ∃ z ∈ Box (fun i => c0 * E.a i) (fun i => d0 * E.a i), g z = z :=
  brouwer_box_of_foc (region_symm hs hc hcd hd hε) H hg hK

/-! ### Existence of a non-degenerate region for every economy -/

section Exists

/-- Numerator of `rInv`. -/
lemma rInv_num_cont (t : ℝ) (i : ι) :
    Continuous fun z : ι → ℝ => t * E.Dv i * E.a i - E.Dv i * z i - (E.Sig *ᵥ z) i :=
  (continuous_const.sub (continuous_const.mul (continuous_apply i))).sub
    ((continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id))

lemma rInv_contAt (t : ℝ) (i : ι) {z0 : ι → ℝ} (h : z0 i ≠ 0) :
    ContinuousAt (fun z : ι → ℝ => rInv E t z i) z0 := by
  unfold rInv
  exact (rInv_num_cont t i).continuousAt.div
    (continuous_const.mul (continuous_apply i)).continuousAt
    (mul_ne_zero (E.Dv_pos i).ne' h)

/-- A small constant vector has all `r_i > 0`. -/
lemma exists_small {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ ∀ i : ι, 0 < rInv E t (fun _ => s) i := by
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : ι,
      0 < t * E.Dv i * E.a i - E.Dv i * s - (E.Sig *ᵥ (fun _ : ι => s)) i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun s : ℝ =>
        t * E.Dv i * E.a i - E.Dv i * s - (E.Sig *ᵥ (fun _ : ι => s)) i :=
      (rInv_num_cont (E := E) t i).comp (continuous_pi fun _ => continuous_id)
    have h0 : 0 < t * E.Dv i * E.a i - E.Dv i * (0:ℝ) - (E.Sig *ᵥ (fun _ : ι => (0:ℝ))) i := by
      have hp := mul_pos (mul_pos ht (E.Dv_pos i)) (E.a_pos i)
      have e : (fun _ : ι => (0:ℝ)) = 0 := rfl
      simpa [e] using hp
    exact hc.continuousAt.eventually (lt_mem_nhds h0)
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (0 < s ∧ ∀ i : ι,
      0 < t * E.Dv i * E.a i - E.Dv i * s - (E.Sig *ᵥ (fun _ : ι => s)) i) :=
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and (nhdsWithin_le_nhds hev)
  obtain ⟨s, hs0, hs⟩ := h2.exists
  refine ⟨s, hs0, fun i => ?_⟩
  unfold rInv
  exact div_pos (hs i) (mul_pos (E.Dv_pos i) hs0)

/-- `lo` below every positive `x_i`. -/
lemma exists_lo (x : ι → ℝ) (hx : ∀ i, 0 < x i) : ∃ lo : ℝ, 0 < lo ∧ ∀ i, lo ≤ x i / 2 := by
  refine ⟨1 / (1 + ∑ j, 2 / x j), ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ j, 2 / x j := Finset.sum_nonneg fun j _ => (div_pos two_pos (hx j)).le
    positivity
  · have h1 : 2 / x i ≤ 1 + ∑ j, 2 / x j := by
      have := Finset.single_le_sum (f := fun j => 2 / x j)
        (fun j _ => (div_pos two_pos (hx j)).le) (Finset.mem_univ i)
      have : 0 ≤ ∑ j, 2 / x j := Finset.sum_nonneg fun j _ => (div_pos two_pos (hx j)).le
      linarith [Finset.single_le_sum (f := fun j => 2 / x j)
        (fun j _ => (div_pos two_pos (hx j)).le) (Finset.mem_univ i)]
    calc 1 / (1 + ∑ j, 2 / x j) ≤ 1 / (2 / x i) :=
          one_div_le_one_div_of_le (div_pos two_pos (hx i)) h1
      _ = x i / 2 := by field_simp

/-- **Every economy has a non-degenerate admissible region box** (any `σ_f² ≥ 0`, `β`, `σ_u`, `a`, `S`,
`N > 0`, `ε0 > 0`). -/
theorem exists_region (E : Econ ι) {N ε0 : ℝ} (hN : 0 < N) (hε : 0 < ε0) :
    ∃ (c d : ι → ℝ) (lo hi : ℝ), (∀ i, c i < d i) ∧
      Region E (Real.sqrt (E.S / N)) ε0 lo hi c d := by
  set t := Real.sqrt (E.S / N) with htdef
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos E.S_pos hN)
  obtain ⟨s, hs0, hsr⟩ := exists_small (E := E) ht
  set z0 : ι → ℝ := fun _ => s with hz0
  set x : ι → ℝ := fun i => rInv E t z0 i / ε0 with hx
  have hxp : ∀ i, 0 < x i := fun i => div_pos (hsr i) hε
  have hev : ∀ᶠ z in 𝓝 z0, ∀ i, 0 < z i ∧ x i / 2 < rInv E t z i / ε0 ∧
      rInv E t z i / ε0 < x i + 1 := by
    rw [Filter.eventually_all]
    intro i
    have hne : z0 i ≠ 0 := hs0.ne'
    have hc : ContinuousAt (fun z : ι → ℝ => rInv E t z i / ε0) z0 :=
      (rInv_contAt t i hne).div_const _
    have e1 : ∀ᶠ z in 𝓝 z0, 0 < z i :=
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < z0 i from hs0))
    have e2 : ∀ᶠ z in 𝓝 z0, x i / 2 < rInv E t z i / ε0 :=
      hc.eventually (lt_mem_nhds (by have := hxp i; show x i / 2 < x i; linarith))
    have e3 : ∀ᶠ z in 𝓝 z0, rInv E t z i / ε0 < x i + 1 :=
      hc.eventually (gt_mem_nhds (by show x i < x i + 1; linarith))
    exact e1.and (e2.and e3)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hbox : ∀ z : ι → ℝ, (∀ i, z0 i - δ / 2 ≤ z i ∧ z i ≤ z0 i + δ / 2) →
      ∀ i, 0 < z i ∧ x i / 2 < rInv E t z i / ε0 ∧ rInv E t z i / ε0 < x i + 1 := by
    intro z hz
    apply hball
    rw [dist_pi_lt_iff hδ]
    intro i
    obtain ⟨h1, h2⟩ := hz i
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨lo, hlo, hlox⟩ := exists_lo x hxp
  refine ⟨fun i => z0 i - δ / 2, fun i => z0 i + δ / 2, lo, ∑ j, (x j + 1), fun i => by linarith, ?_⟩
  have hcorner : (∀ i, z0 i - δ / 2 ≤ (fun i => z0 i - δ / 2) i ∧
      (fun i => z0 i - δ / 2) i ≤ z0 i + δ / 2) := fun i => ⟨le_rfl, by simp; linarith⟩
  refine ⟨hε, hlo, fun i => by linarith, fun i => (hbox _ hcorner i).1, ?_, ?_⟩
  · intro z hz i
    exact ((hlox i).trans (hbox z hz i).2.1.le)
  · intro z hz i
    have h1 := (hbox z hz i).2.2.le
    have h2 : x i + 1 ≤ ∑ j, (x j + 1) :=
      Finset.single_le_sum (f := fun j => x j + 1)
        (fun j _ => by have := hxp j; linarith) (Finset.mem_univ i)
    linarith

/-- **Brouwer on an `n`-box is necessary, for every economy**: for every `E`, `N>0`, `ε0>0` there is a
non-degenerate box `K` (`c_i<d_i`) and loads `lo, hi` such that "every realised load has a FOC solution at
`ε0`" implies "every continuous self-map of `K` has a fixed point". -/
theorem exists_box_brouwer_of_foc (E : Econ ι) {N ε0 : ℝ} (hN : 0 < N) (hε : 0 < ε0) :
    ∃ (c d : ι → ℝ) (lo hi : ℝ), (∀ i, c i < d i) ∧
      ((∀ g : (ι → ℝ) → ι → ℝ, Continuous g → (∀ z ∈ Box c d, g z ∈ Box c d) →
        ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
          ∃ y, FOC (E := E) (realLoad hA) N y ε0) →
      ∀ g : (ι → ℝ) → ι → ℝ, Continuous g → (∀ z ∈ Box c d, g z ∈ Box c d) →
        ∃ z ∈ Box c d, g z = z) := by
  obtain ⟨c, d, lo, hi, hcd, hR⟩ := exists_region E hN hε
  exact ⟨c, d, lo, hi, hcd, fun H _ hg hK => brouwer_box_of_foc hR H hg hK⟩

end Exists

end Fama.ThmJ.G2TopoN

open Fama.ThmJ.G2TopoN in
#print axioms brouwer_box_of_foc
open Fama.ThmJ.G2TopoN in
#print axioms brouwer_symm_of_foc
open Fama.ThmJ.G2TopoN in
#print axioms exists_box_brouwer_of_foc
