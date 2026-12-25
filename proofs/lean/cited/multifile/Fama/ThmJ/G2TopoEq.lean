import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2
import Fama.ThmJ.G2Topo
import Fama.ThmJ.G2TopoN

/-!
# `FOC` versus `IsEq` on the Brouwer box, and the paper's `Λ_h` versus the realised loads

Part 1 (`FOC` vs `IsEq`).  `IsEq L N y ε` of `G2Sandwich` is, by definition,
`0 < N ∧ 0 < ε ∧ FOC L N y ε ∧ y'Σy = 1`.  It contains NO optimality / second-order condition:
the only conditions beyond `FOC` are the normalisation `y'Σy = 1` and `ε > 0` (and `N > 0`).
* `isEq_iff_foc_norm`  : this unfolding (`IsEq` = `FOC` + `0<N` + `0<ε` + normalisation).
* `isEq_iff_foc_value` : for `N>0`, `ε>0`: `IsEq ⟺ FOC ∧ N = f(εΛ(y))` (the normalisation is the value
  equation (★★)); so a `FOC` solution is an equilibrium iff `N` equals `f(εΛ(y))`, and `N` cannot be
  rescaled freely because `N` enters `FOC` through `t = √(S/N)`.
* `isEq_iff_fixed_box_sphere` : for the realised load of a self-map `g` of a region box `K`,
  `IsEq(N,y,ε0) ⟺ 0<N ∧ y∈K ∧ g y = y ∧ y'Σy = 1` (a fixed point of `g` ON THE `Σ`-SPHERE).
* `exists_not_sphere`, `not_isEq_of_const`, `isEq_universal_false`: for every nondegenerate box there is a
  continuous self-map (a constant) whose realised load has NO `IsEq` at `ε0`.  So "every realised load has
  an `IsEq` at `ε0`" is FALSE; the statement `[all realised loads have IsEq at ε0] ⇒ Brouwer` is vacuous and
  NO Brouwer-equivalence for `IsEq` at fixed `ε0` over all self-maps of a box exists.
* `brouwer_sphere_of_isEq`: the correct sphere version: if `K ∩ sphere` is a retract of `K` (hypothesis `ρ`)
  and every realised load of a self-map of `K` with values on `K ∩ sphere` has an `IsEq` at `ε0`, then every
  continuous self-map of `K ∩ sphere` has a fixed point.

Part 2 (the paper's `Λ_h`).  `LamH E c y h = a_h S c (c + (1-c) min(V_h(y),1))`,
`V_h(y) = w'Σw − (Σw)_h²/Σ_hh`, `w = y` with `y_h` set to `0`.
* `lamH_load`        : for `0<c<1` it is a `Load` of `G2Sandwich` (continuous, `lo ≤ Λ ≤ hi`; uses `V_h ≥ 0`).
* `realised_of_ne`   : exact characterisation of the realised class at `(N, ε0)`: a `Load` is reproduced by
  `realLoad` (with `G = Tmap`) iff its `Tmap` has no zero coordinate.
* `lamH_realised_sf0`: for `σ_f² = 0` the `Λ_h` load is realised (its `Tmap` is `t a/(2+p) > 0`).
* `reflect_not_lamH` : in every nondegenerate region box with `σ_f² = 0`, the realised load of the reflection
  `z ↦ c+d−z` depends on its own `y_h`, while every `Λ_h` is independent of `y_h`: the realised class is
  STRICTLY LARGER than the `Λ_h` family, and the Brouwer equivalence of `G2TopoN` is for the general class.
-/

open Matrix Finset
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch Fama.ThmJ.G2Topo Fama.ThmJ.G2TopoN

namespace Fama.ThmJ.G2TopoEq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-! ### Part 1: `FOC` versus `IsEq` -/

theorem isEq_iff_foc_norm (L : Load ι) (N : ℝ) (y : ι → ℝ) (ε : ℝ) :
    IsEq (E := E) L N y ε ↔
      (0 < N ∧ 0 < ε) ∧ FOC (E := E) L N y ε ∧ y ⬝ᵥ E.Sig *ᵥ y = 1 := by
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, c, d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, b, c, d⟩

theorem isEq_iff_foc_value (L : Load ι) {N : ℝ} (hN : 0 < N) {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsEq (E := E) L N y ε ↔ FOC (E := E) L N y ε ∧ N = E.f (fun i => ε * L.Λ y i) := by
  constructor
  · intro h; exact ⟨h.2.2.1, equilibrium_value_eq L h⟩
  · rintro ⟨hf, hv⟩
    refine ⟨hN, hε, hf, ?_⟩
    have := foc_quad L hN hε.le hf
    rw [← hv] at this
    rw [this]; exact div_self hN.ne'

/-- `IsEq` is `Tmap`-fixed point + normalisation. -/
theorem isEq_iff_fixed_norm (L : Load ι) {N : ℝ} (hN : 0 < N) {y : ι → ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsEq (E := E) L N y ε ↔ Tmap (E := E) L N ε y = y ∧ y ⬝ᵥ E.Sig *ᵥ y = 1 := by
  constructor
  · intro h; exact ⟨fixed_of_foc L hε.le h.2.2.1, h.2.2.2⟩
  · rintro ⟨h1, h2⟩; exact ⟨hN, hε, foc_of_fixed L hε.le h1, h2⟩

theorem isEq_iff_fixed_box_sphere {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d)
    {g : (ι → ℝ) → ι → ℝ} (hg : Continuous g) (hK : ∀ z ∈ Box c d, g z ∈ Box c d) (y : ι → ℝ) :
    IsEq (E := E) (realLoad (adm_of_selfmap_box hR hg hK)) N y ε0 ↔
      0 < N ∧ y ∈ Box c d ∧ g y = y ∧ y ⬝ᵥ E.Sig *ᵥ y = 1 := by
  constructor
  · intro h
    have := (foc_iff_fixed_box hR hg hK y).mp h.2.2.1
    exact ⟨h.1, this.1, this.2, h.2.2.2⟩
  · rintro ⟨hN, hy, hgy, hn⟩
    exact ⟨hN, hR.eps_pos, (foc_iff_fixed_box hR hg hK y).mpr ⟨hy, hgy⟩, hn⟩

/-- A nondegenerate box is not contained in the `Σ`-sphere. -/
lemma exists_not_sphere [Nonempty ι] {c d : ι → ℝ} (hcd : ∀ i, c i < d i) :
    ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z ≠ 1 := by
  by_contra hcon
  push_neg at hcon
  have hc : c ∈ Box c d := fun i => ⟨le_rfl, (hcd i).le⟩
  have hd : d ∈ Box c d := fun i => ⟨(hcd i).le, le_rfl⟩
  have hm : (fun i => (c i + d i) / 2) ∈ Box c d := fun i =>
    ⟨by linarith [hcd i], by linarith [hcd i]⟩
  have e1 := hcon c hc
  have e2 := hcon d hd
  have e3 := hcon _ hm
  rw [sig_quad] at e1 e2 e3
  have hB : ∑ i, E.β i * ((c i + d i) / 2)
      = ((∑ i, E.β i * c i) + ∑ i, E.β i * d i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hU : ∑ i, E.su i * c i ^ 2 + ∑ i, E.su i * d i ^ 2
      - 2 * ∑ i, E.su i * ((c i + d i) / 2) ^ 2 = ∑ i, E.su i * (c i - d i) ^ 2 / 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 < ∑ i, E.su i * (c i - d i) ^ 2 / 2 := by
    refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
    have h1 := E.su_pos i
    have h2 : 0 < (c i - d i) ^ 2 := by
      have := mul_pos_of_neg_of_neg (sub_neg.2 (hcd i)) (sub_neg.2 (hcd i)); nlinarith
    positivity
  rw [hB] at e3
  have hs := E.sf2_nonneg
  have h5 : 0 ≤ E.sf2 * ((∑ i, E.β i * c i) - ∑ i, E.β i * d i) ^ 2 / 2 := by positivity
  nlinarith

theorem not_isEq_of_const {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) {zs : ι → ℝ} (hz : zs ∈ Box c d)
    (hn : zs ⬝ᵥ E.Sig *ᵥ zs ≠ 1) (y : ι → ℝ) :
    ¬ IsEq (E := E)
      (realLoad (adm_of_selfmap_box hR (g := fun _ => zs) continuous_const (fun _ _ => hz)))
      N y ε0 := by
  intro h
  obtain ⟨_, _, hgy, hn'⟩ := (isEq_iff_fixed_box_sphere hR (g := fun _ => zs) continuous_const
    (fun _ _ => hz) y).mp h
  have e : zs = y := hgy
  rw [← e] at hn'
  exact hn hn'

/-- "Every realised load has an `IsEq` at `ε0`" is FALSE on every nondegenerate region box. -/
theorem isEq_universal_false [Nonempty ι] {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hcd : ∀ i, c i < d i) :
    ¬ (∀ g : (ι → ℝ) → ι → ℝ, Continuous g → (∀ z ∈ Box c d, g z ∈ Box c d) →
      ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
        ∃ y, IsEq (E := E) (realLoad hA) N y ε0) := by
  intro H
  obtain ⟨zs, hz, hn⟩ := exists_not_sphere (E := E) hcd
  obtain ⟨y, hy⟩ := H (fun _ => zs) continuous_const (fun _ _ => hz)
    (adm_of_selfmap_box hR (g := fun _ => zs) continuous_const (fun _ _ => hz))
  exact not_isEq_of_const hR hz hn y hy

/-- Sphere version of the Brouwer necessity for `IsEq` at `ε0`. -/
theorem brouwer_sphere_of_isEq {N ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hN : 0 < N)
    (ρ : (ι → ℝ) → ι → ℝ) (hρc : Continuous ρ)
    (hρ : ∀ z ∈ Box c d, ρ z ∈ Box c d ∧ ρ z ⬝ᵥ E.Sig *ᵥ ρ z = 1)
    (hρid : ∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → ρ z = z)
    (H : ∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
      (∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1) →
      ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
        ∃ y, IsEq (E := E) (realLoad hA) N y ε0)
    {h : (ι → ℝ) → ι → ℝ} (hh : Continuous h)
    (hhK : ∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 →
      h z ∈ Box c d ∧ h z ⬝ᵥ E.Sig *ᵥ h z = 1) :
    ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ h z = z := by
  have hgK : ∀ z ∈ Box c d, (fun w => h (ρ w)) z ∈ Box c d ∧
      (fun w => h (ρ w)) z ⬝ᵥ E.Sig *ᵥ (fun w => h (ρ w)) z = 1 := fun z hz =>
    hhK _ (hρ z hz).1 (hρ z hz).2
  have hgc : Continuous (fun w => h (ρ w)) := hh.comp hρc
  obtain ⟨y, hy⟩ := H _ hgc hgK (adm_of_selfmap_box hR hgc fun z hz => (hgK z hz).1)
  obtain ⟨_, hyK, hgy, hyn⟩ := (isEq_iff_fixed_box_sphere hR hgc (fun z hz => (hgK z hz).1) y).mp hy
  have hr : ρ y = y := hρid y hyK hyn
  have hgy' : h y = y := by
    have : h (ρ y) = y := hgy
    rwa [hr] at this
  exact ⟨y, hyK, hyn, hgy'⟩

/-! ### Part 2: the paper's `Λ_h` -/

/-- `y` with coordinate `h` set to `0`. -/
def zeroAt (h : ι) (y : ι → ℝ) : ι → ℝ := fun j => if j = h then 0 else y j

lemma zeroAt_cont (h : ι) : Continuous (zeroAt h : (ι → ℝ) → ι → ℝ) :=
  continuous_pi fun j => by
    by_cases hj : j = h
    · simp only [zeroAt, hj, if_true]; exact continuous_const
    · simp only [zeroAt, hj, if_false]; exact continuous_apply j

/-- `V_h(y) = w'Σw − (Σw)_h² / Σ_hh`, `w = y` with `y_h := 0` (the conditional variance of the other
positions' payoff given the `h`-th signal). -/
noncomputable def Vh (E : Econ ι) (y : ι → ℝ) (h : ι) : ℝ :=
  zeroAt h y ⬝ᵥ E.Sig *ᵥ zeroAt h y - ((E.Sig *ᵥ zeroAt h y) h) ^ 2 / E.Dv h

/-- The paper's `Λ_h = a_h S c (c + (1-c) min(V_h(y), 1))`, `c = 1/(N+1)`. -/
noncomputable def LamH (E : Econ ι) (c : ℝ) (y : ι → ℝ) (h : ι) : ℝ :=
  E.a h * E.S * c * (c + (1 - c) * min (Vh E y h) 1)

lemma sig_mulVec_apply (x : ι → ℝ) (i : ι) :
    (E.Sig *ᵥ x) i = E.sf2 * E.β i * (∑ j, E.β j * x j) + E.su i * x i := by
  simp only [mulVec, dotProduct, Econ.Sig, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Vh_nonneg (y : ι → ℝ) (h : ι) : 0 ≤ Vh E y h := by
  set w := zeroAt h y with hw
  have hwh : w h = 0 := by simp [hw, zeroAt]
  have hq := E.sig_quad w
  have hb := sig_mulVec_apply (E := E) w h
  rw [hwh, mul_zero, add_zero] at hb
  have hD : E.Dv h = E.sf2 * E.β h ^ 2 + E.su h := by
    simp only [Econ.Dv, Econ.Sig, ite_true]; ring
  have hDp := E.Dv_pos h
  set B := ∑ j, E.β j * w j with hB
  set U := ∑ i, E.su i * w i ^ 2 with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun i _ => mul_nonneg (E.su_pos i).le (sq_nonneg _)
  have hsu := E.su_pos h
  have hs := E.sf2_nonneg
  have e : Vh E y h = U + E.sf2 * B ^ 2 * E.su h / E.Dv h := by
    unfold Vh
    rw [← hw, hq, hb]
    field_simp
    rw [hD]; ring
  rw [e]
  have : 0 ≤ E.sf2 * B ^ 2 * E.su h / E.Dv h := by positivity
  linarith

lemma Vh_cont (h : ι) : Continuous fun y : ι → ℝ => Vh E y h := by
  have hz := zeroAt_cont h
  have hm : Continuous fun y : ι → ℝ => E.Sig *ᵥ zeroAt h y :=
    Continuous.matrix_mulVec continuous_const hz
  unfold Vh
  refine Continuous.sub ?_ (Continuous.div_const ((continuous_apply h).comp hm |>.pow 2) _)
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp hz).mul ((continuous_apply j).comp hm)

lemma Vh_update (y : ι → ℝ) (h : ι) (v : ℝ) : Vh E (Function.update y h v) h = Vh E y h := by
  have : zeroAt h (Function.update y h v) = zeroAt h y := by
    funext j
    by_cases hj : j = h
    · simp [zeroAt, hj]
    · simp [zeroAt, hj, Function.update_of_ne hj]
  simp only [Vh, this]

/-- For `0<c<1`, `Λ_h` is a `Load` (continuous, bounded above and away from `0`). -/
theorem lamH_load {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ L : Load ι, ∀ y i, L.Λ y i = LamH E c y i := by
  obtain ⟨alo, halo0, halo⟩ := exists_lo E.a E.a_pos
  have hS := E.S_pos
  refine ⟨{ Λ := fun y i => LamH E c y i, cont := ?_, lo := alo * E.S * c ^ 2,
            hi := (∑ j, E.a j) * E.S * c, lo_pos := by positivity, lo_le := ?_, le_hi := ?_ },
    fun _ _ => rfl⟩
  · refine continuous_pi fun i => ?_
    unfold LamH
    exact continuous_const.mul ((continuous_const.add (continuous_const.mul
      ((Vh_cont i).min continuous_const))))
  · intro y i
    show alo * E.S * c ^ 2 ≤ LamH E c y i
    have hm : 0 ≤ min (Vh E y i) 1 := le_min (Vh_nonneg y i) one_pos.le
    have h1 : c * c ≤ c + (1 - c) * min (Vh E y i) 1 := by
      nlinarith [mul_nonneg (sub_pos.2 hc1).le hm]
    have h2 : alo ≤ E.a i := by linarith [halo i, E.a_pos i]
    unfold LamH
    have h3 : E.a i * E.S * c * (c * c) ≤ E.a i * E.S * c * (c + (1 - c) * min (Vh E y i) 1) :=
      mul_le_mul_of_nonneg_left h1 (by have := E.a_pos i; positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hS.le (sq_nonneg c))]
  · intro y i
    show LamH E c y i ≤ (∑ j, E.a j) * E.S * c
    have hm : min (Vh E y i) 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 ≤ min (Vh E y i) 1 := le_min (Vh_nonneg y i) one_pos.le
    have h1 : c + (1 - c) * min (Vh E y i) 1 ≤ 1 := by
      nlinarith [mul_nonneg (sub_pos.2 hc1).le (sub_nonneg.2 hm)]
    have h2 : E.a i ≤ ∑ j, E.a j :=
      Finset.single_le_sum (f := E.a) (fun j _ => (E.a_pos j).le) (Finset.mem_univ i)
    unfold LamH
    have h3 : E.a i * E.S * c * (c + (1 - c) * min (Vh E y i) 1) ≤ E.a i * E.S * c * 1 :=
      mul_le_mul_of_nonneg_left h1 (by have := E.a_pos i; positivity)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hS.le hc0.le)]

/-! ### Which loads the realisation reproduces -/

lemma tmap_cont (L : Load ι) (N ε : ℝ) (hε : 0 ≤ ε) :
    Continuous (Tmap (E := E) L N ε) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have h1 : ContinuousAt (fun y => fun i => ε * L.Λ y i) y :=
    (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp L.cont)).continuousAt
  exact ((continuousAt_qv (E := E) hp).comp h1).const_smul (Real.sqrt (E.S / N))

lemma rInv_tmap (L : Load ι) {N ε : ℝ} (hε : 0 ≤ ε) {y : ι → ℝ}
    (hne : ∀ i, Tmap (E := E) L N ε y i ≠ 0) (i : ι) :
    rInv E (Real.sqrt (E.S / N)) (Tmap (E := E) L N ε y) i = ε * L.Λ y i := by
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have h1 := rInv_spec (E := E) (Real.sqrt (E.S / N)) hne i
  have hG : E.Gm (fun j => ε * L.Λ y j) *ᵥ Tmap (E := E) L N ε y
      = Real.sqrt (E.S / N) • (fun i => E.Dv i * E.a i) := by
    unfold Tmap
    rw [mulVec_smul, E.Gm_qv hp]
  have h2 := congrFun hG i
  rw [Gm_apply] at h2
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have hd := (E.Dv_pos i).ne'
  have hz := hne i
  have h3 : E.Dv i * (rInv E (Real.sqrt (E.S / N)) (Tmap (E := E) L N ε y) i - ε * L.Λ y i)
      * Tmap (E := E) L N ε y i = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h hd
    · linarith
  · exact absurd h hz

/-- **Exact characterisation of the realised class at `(N, ε0)`**: a `Load` is reproduced by `realLoad`
(with `G = Tmap`) as soon as its `Tmap` has no zero coordinate (and conversely every realised load has
`Tmap = G` with `G` nowhere zero: `tmap_realLoad`, `Admissible.ne`). -/
theorem realised_of_ne (L : Load ι) {N ε0 : ℝ} (hε : 0 < ε0)
    (hne : ∀ y i, Tmap (E := E) L N ε0 y i ≠ 0) :
    ∃ hA : Admissible E (Real.sqrt (E.S / N)) ε0 L.lo L.hi (Tmap (E := E) L N ε0),
      ∀ y i, (realLoad hA).Λ y i = L.Λ y i := by
  have hval : ∀ y i, rInv E (Real.sqrt (E.S / N)) (Tmap (E := E) L N ε0 y) i / ε0 = L.Λ y i :=
    fun y i => by rw [rInv_tmap L hε.le (hne y) i]; field_simp
  refine ⟨{ cont := tmap_cont L N ε0 hε.le, eps_pos := hε, lo_pos := L.lo_pos, ne := hne,
            lo_le := fun y i => ?_, le_hi := fun y i => ?_ }, fun y i => ?_⟩
  · rw [hval]; exact L.lo_le y i
  · rw [hval]; exact L.le_hi y i
  · exact hval y i

lemma qv_sf0 (hs : E.sf2 = 0) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    E.qv p i = E.a i / (2 + p i) := by
  have h := congrFun (E.Gm_qv hp) i
  rw [Gm_apply] at h
  have hD : E.Dv i = E.su i := by simp [Econ.Dv, Econ.Sig, hs]
  have hS : (E.Sig *ᵥ E.qv p) i = E.su i * E.qv p i := by
    simp [Matrix.mulVec, dotProduct, Econ.Sig, hs]
  rw [hS, hD] at h
  have hu := (E.su_pos i).ne'
  have hp2 : 0 < 2 + p i := by linarith [hp i]
  rw [eq_div_iff hp2.ne']
  have : E.su i * (E.qv p i * (2 + p i)) = E.su i * E.a i := by linarith
  exact mul_left_cancel₀ hu this

lemma tmap_ne_zero_sf0 (hs : E.sf2 = 0) (L : Load ι) {N ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (y : ι → ℝ) (i : ι) : Tmap (E := E) L N ε y i ≠ 0 := by
  have hp : ∀ j, 0 ≤ ε * L.Λ y j := fun j => mul_nonneg hε (L.lo_pos.le.trans (L.lo_le _ j))
  have ht : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.mpr (div_pos E.S_pos hN)
  have hpos : 0 < 2 + ε * L.Λ y i := by linarith [hp i]
  simp only [Tmap, Pi.smul_apply, smul_eq_mul]
  rw [qv_sf0 hs hp i]
  have := E.a_pos i
  positivity

/-- For `σ_f² = 0` the paper's `Λ_h` load IS realised by the construction (with `G = Tmap`). -/
theorem lamH_realised_sf0 (hs : E.sf2 = 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {N ε0 : ℝ} (hN : 0 < N) (hε : 0 < ε0) :
    ∃ L : Load ι, (∀ y i, L.Λ y i = LamH E c y i) ∧
      ∃ hA : Admissible E (Real.sqrt (E.S / N)) ε0 L.lo L.hi (Tmap (E := E) L N ε0),
        ∀ y i, (realLoad hA).Λ y i = L.Λ y i := by
  obtain ⟨L, hL⟩ := lamH_load (E := E) hc0 hc1
  exact ⟨L, hL, realised_of_ne L hε (tmap_ne_zero_sf0 hs L hN hε.le)⟩

/-! ### The realised class is strictly larger than the `Λ_h` family -/

/-- The reflection of the box. -/
def reflMap (c d : ι → ℝ) : (ι → ℝ) → ι → ℝ := fun z i => c i + d i - z i

lemma reflMap_cont (c d : ι → ℝ) : Continuous (reflMap c d) :=
  continuous_pi fun i => continuous_const.sub (continuous_apply i)

lemma reflMap_mem (c d : ι → ℝ) {z : ι → ℝ} (hz : z ∈ Box c d) : reflMap c d z ∈ Box c d :=
  fun i => ⟨by simp only [reflMap]; linarith [(hz i).2], by simp only [reflMap]; linarith [(hz i).1]⟩

/-- In every nondegenerate region box with `σ_f² = 0` (`N>0`), the realised load of the reflection is NOT
of the `Λ_h` form for any `c'`: it depends on its own `y_h`, which every `Λ_h` does not. -/
theorem reflect_not_lamH (hs : E.sf2 = 0) {N ε0 lo hi : ℝ} (hN : 0 < N) {c d : ι → ℝ}
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hcd : ∀ i, c i < d i) (h0 : ι) (c' : ℝ) :
    ¬ ∀ y i, (realLoad (adm_of_selfmap_box hR (reflMap_cont c d) (fun _ hz => reflMap_mem c d hz))).Λ y i
        = LamH E c' y i := by
  intro H
  set t := Real.sqrt (E.S / N) with ht
  have htp : 0 < t := Real.sqrt_pos.mpr (div_pos E.S_pos hN)
  have hc : c ∈ Box c d := fun i => ⟨le_rfl, (hcd i).le⟩
  set y2 : ι → ℝ := Function.update c h0 (d h0) with hy2
  have hy2K : y2 ∈ Box c d := by
    intro j
    by_cases hj : j = h0
    · subst hj; simp [hy2, (hcd j).le]
    · simp [hy2, Function.update_of_ne hj, (hcd j).le]
  have e1 := H c h0
  have e2 := H y2 h0
  have hV : LamH E c' y2 h0 = LamH E c' c h0 := by
    unfold LamH
    rw [show Vh E y2 h0 = Vh E c h0 from by rw [hy2]; exact Vh_update c h0 (d h0)]
  have e1' : rInv E t (reflMap c d (clampB c d c)) h0 / ε0 = LamH E c' c h0 := e1
  have e2' : rInv E t (reflMap c d (clampB c d y2)) h0 / ε0 = LamH E c' y2 h0 := e2
  rw [clampB_of_mem hc] at e1'
  rw [clampB_of_mem hy2K] at e2'
  have hz1 : reflMap c d c h0 = d h0 := by simp [reflMap]
  have hz2 : reflMap c d y2 h0 = c h0 := by simp [reflMap, hy2]
  have hcp : 0 < c h0 := hR.c_pos h0
  have hdp : 0 < d h0 := hcp.trans (hcd h0)
  have r1 : rInv E t (reflMap c d c) h0 = t * E.a h0 / d h0 - 2 := by
    have := rInv_sf0 (E := E) hs t (z := reflMap c d c) h0 (by rw [hz1]; exact hdp.ne')
    rw [this, hz1]
  have r2 : rInv E t (reflMap c d y2) h0 = t * E.a h0 / c h0 - 2 := by
    have := rInv_sf0 (E := E) hs t (z := reflMap c d y2) h0 (by rw [hz2]; exact hcp.ne')
    rw [this, hz2]
  rw [r1] at e1'
  rw [r2] at e2'
  have heq : (t * E.a h0 / d h0 - 2) / ε0 = (t * E.a h0 / c h0 - 2) / ε0 := by
    rw [e1', e2', hV]
  have hε0 := hR.eps_pos
  have h3 : t * E.a h0 / d h0 = t * E.a h0 / c h0 := by
    have := (div_left_inj₀ hε0.ne').mp heq
    linarith
  rw [div_eq_div_iff hdp.ne' hcp.ne'] at h3
  have hta : 0 < t * E.a h0 := mul_pos htp (E.a_pos h0)
  nlinarith [mul_pos hta (sub_pos.2 (hcd h0))]

end Fama.ThmJ.G2TopoEq

open Fama.ThmJ.G2TopoEq in
#print axioms isEq_iff_foc_value
open Fama.ThmJ.G2TopoEq in
#print axioms isEq_universal_false
open Fama.ThmJ.G2TopoEq in
#print axioms brouwer_sphere_of_isEq
open Fama.ThmJ.G2TopoEq in
#print axioms lamH_load
open Fama.ThmJ.G2TopoEq in
#print axioms realised_of_ne
open Fama.ThmJ.G2TopoEq in
#print axioms lamH_realised_sf0
open Fama.ThmJ.G2TopoEq in
#print axioms reflect_not_lamH
