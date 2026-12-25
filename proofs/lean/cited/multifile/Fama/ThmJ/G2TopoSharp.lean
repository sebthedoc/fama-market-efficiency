import Mathlib
import Fama.M5.G2Sandwich
import Fama.ThmJ.G2Branch
import Fama.ThmJ.G2Branch2
import Fama.ThmJ.G2Topo
import Fama.ThmJ.G2TopoN
import Fama.ThmJ.G2TopoEq
import Fama.ThmJ.G2TopoSphere
import Fama.ThmJ.G2TopoFree

/-!
# The SHARP threshold `N0*(E) = S / t*(E)²` for the sphere retraction

`G2TopoSphere.exists_sphere_retract` covers `N < N0` with `N0 = S/T0²` built from ONE sphere point
`z0 = κ·1` and a crude (sum, `+1`) bound.  Here the SAME proof is run at an arbitrary positive sphere point
(`G2TopoFree.exists_sphere_retract_of_point`) and the optimal point is taken:

* `ratio E z i = (D_i z_i + (Σz)_i)/(D_i a_i)`;  `rInv E t z i > 0  ⇔  ratio E z i < t` (`rInv_pos_iff`).
* `tstar E := sInf {t > 0 | ∃ z > 0, z'Σz = 1, ∀ i, ratio E z i < t}`, i.e. `inf_{z ∈ S, z>0} max_i ratio_i(z)`
  (`tstar_le_maxRatio`, `exists_maxRatio_lt` identify it with that infimum);  `N0star E := S / t*²`.
* `exists_sphere_retract_sharp`, `brouwer_sphere_unconditional_sharp`: the conclusions of `exists_sphere_retract` hold for ALL
  `0 < N < N0star E` (with `0 < N0star E ≤ S·A0/4`).
* `no_region_of_ge`: SHARP — for `N ≥ N0star E` no region box meets the sphere (`tstar_lt_of_region`).
* `n0_le_n0star`, `old_N0_le`: the earlier threshold (any `N0` with the property, and `S/T0²` for every `z0`) is
  `≤ N0star E`.
* `N_lt_N0star_of_isEq`: every `IsEq` of a load `≥ lo > 0` at a POSITIVE `y` has `N < N0star E`.
* `n0star_unique`: one asset, `N0star = S·A0/4`; `E1`/`n0star_E1`: `σ_f²=0`, `a=S=σ_u²=1` gives `1/4`,
  while the earlier bound for `z0 = 1` is `1/9`.
-/

open Matrix Finset Filter Topology
open Fama.M5.G2Sandwich Fama.M5.G2Sandwich.Econ Fama.ThmJ.G2Branch Fama.ThmJ.G2Topo Fama.ThmJ.G2TopoN
  Fama.ThmJ.G2TopoEq Fama.ThmJ.G2TopoSphere Fama.ThmJ.G2TopoFree

namespace Fama.ThmJ.G2TopoSharp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Econ ι}

/-- `(D_i z_i + (Σz)_i)/(D_i a_i)`. -/
noncomputable def ratio (E : Econ ι) (z : ι → ℝ) (i : ι) : ℝ :=
  (E.Dv i * z i + (E.Sig *ᵥ z) i) / (E.Dv i * E.a i)

/-- Positive point of the sphere `{z'Σz = 1}`. -/
def PosSphere (E : Econ ι) (z : ι → ℝ) : Prop := (∀ i, 0 < z i) ∧ z ⬝ᵥ E.Sig *ᵥ z = 1

noncomputable def maxRatio [Nonempty ι] (E : Econ ι) (z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (ratio E z)

/-- The admissible values of `t`. -/
def Tset (E : Econ ι) : Set ℝ := {t | 0 < t ∧ ∃ z, PosSphere E z ∧ ∀ i, ratio E z i < t}

/-- `t*(E) = inf_{z ∈ S, z>0} max_i (D_i z_i + (Σz)_i)/(D_i a_i)` (as the infimum of `Tset`). -/
noncomputable def tstar (E : Econ ι) : ℝ := sInf (Tset E)

/-- `N0*(E) = S / t*²`. -/
noncomputable def N0star (E : Econ ι) : ℝ := E.S / tstar E ^ 2

lemma rInv_pos_iff {t : ℝ} {z : ι → ℝ} (hz : ∀ i, 0 < z i) (i : ι) :
    0 < rInv E t z i ↔ ratio E z i < t := by
  have hDa : 0 < E.Dv i * E.a i := mul_pos (E.Dv_pos i) (E.a_pos i)
  unfold rInv ratio
  rw [div_pos_iff_of_pos_right (mul_pos (E.Dv_pos i) (hz i)), div_lt_iff₀ hDa]
  constructor <;> intro h <;> nlinarith

lemma maxRatio_lt_iff [Nonempty ι] {z : ι → ℝ} {t : ℝ} :
    maxRatio E z < t ↔ ∀ i, ratio E z i < t := by
  unfold maxRatio
  rw [Finset.sup'_lt_iff]
  simp

lemma ratio_le_maxRatio [Nonempty ι] (z : ι → ℝ) (i : ι) : ratio E z i ≤ maxRatio E z :=
  Finset.le_sup' (ratio E z) (Finset.mem_univ i)

lemma A0_pos [Nonempty ι] : 0 < E.A0 :=
  Finset.sum_pos (fun i _ => mul_pos (E.Dv_pos i) (pow_pos (E.a_pos i) 2)) Finset.univ_nonempty

lemma sphereOK_iff_tset {t : ℝ} (ht : 0 < t) : SphereOK E t ↔ t ∈ Tset E := by
  constructor
  · rintro ⟨z, hz, hq, hr⟩
    exact ⟨ht, z, ⟨hz, hq⟩, fun i => (rInv_pos_iff hz i).1 (hr i)⟩
  · rintro ⟨_, z, ⟨hz, hq⟩, hr⟩
    exact ⟨z, hz, hq, fun i => (rInv_pos_iff hz i).2 (hr i)⟩

/-- `√(4/A0) < t` for every `t ∈ Tset`. -/
lemma tset_lower [Nonempty ι] {t : ℝ} (ht : t ∈ Tset E) : Real.sqrt (4 / E.A0) < t := by
  obtain ⟨htp, z, ⟨hz, hq⟩, hr⟩ := ht
  have h4 : 4 < t ^ 2 * E.A0 :=
    sphereOK_large ⟨z, hz, hq, fun i => (rInv_pos_iff hz i).2 (hr i)⟩
  have hA := A0_pos (E := E)
  by_contra hcon
  have hle : t ≤ Real.sqrt (4 / E.A0) := not_lt.1 hcon
  have h2 : t ^ 2 ≤ 4 / E.A0 := by
    have := pow_le_pow_left₀ htp.le hle 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [le_div_iff₀ hA] at h2
  linarith

lemma tset_nonempty [Nonempty ι] : (Tset E).Nonempty := by
  obtain ⟨N0, hN0, H⟩ := exists_sphere_retract E
  obtain ⟨c, d, lo, hi, ρ, _, hR, _, _, _, hne⟩ := H (N0 / 2) (by positivity) (by linarith) 1 one_pos
  have hok := (sphere_region_iff E one_pos).1 ⟨c, d, lo, hi, hR, hne⟩
  have ht : 0 < Real.sqrt (E.S / (N0 / 2)) := Real.sqrt_pos.2 (div_pos E.S_pos (by positivity))
  exact ⟨_, (sphereOK_iff_tset ht).1 hok⟩

lemma tstar_ge [Nonempty ι] : Real.sqrt (4 / E.A0) ≤ tstar E :=
  le_csInf tset_nonempty fun _ ht => (tset_lower ht).le

lemma tstar_pos [Nonempty ι] : 0 < tstar E :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (div_pos (by norm_num) A0_pos)) tstar_ge

lemma tstar_le [Nonempty ι] {t : ℝ} (ht : t ∈ Tset E) : tstar E ≤ t :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ ht

/-- `t*` is the infimum of `max_i ratio_i` over positive sphere points: it is `≤` each of them … -/
theorem tstar_le_maxRatio [Nonempty ι] {z : ι → ℝ} (hz : PosSphere E z) :
    tstar E ≤ maxRatio E z := by
  by_contra hcon
  have hlt : maxRatio E z < tstar E := not_le.1 hcon
  have : tstar E ∈ Tset E := ⟨tstar_pos, z, hz, maxRatio_lt_iff.1 hlt⟩
  -- strictness: pick t' strictly between
  set t' := (max (maxRatio E z) 0 + tstar E) / 2 with ht'
  have hm : max (maxRatio E z) 0 < tstar E := max_lt hlt tstar_pos
  have ht'p : 0 < t' := by have := le_max_right (maxRatio E z) 0; rw [ht']; linarith [tstar_pos (E := E)]
  have ht'lt : t' < tstar E := by rw [ht']; linarith
  have hmem : t' ∈ Tset E := ⟨ht'p, z, hz, fun i => by
    have := ratio_le_maxRatio (E := E) z i
    have := le_max_left (maxRatio E z) 0
    rw [ht']; linarith⟩
  exact absurd (tstar_le hmem) (not_le.2 ht'lt)

/-- … and every `t > t*` exceeds some `max_i ratio_i`. -/
theorem exists_maxRatio_lt [Nonempty ι] {t : ℝ} (ht : tstar E < t) :
    ∃ z, PosSphere E z ∧ maxRatio E z < t := by
  obtain ⟨t', ht', hlt⟩ := exists_lt_of_csInf_lt tset_nonempty ht
  obtain ⟨_, z, hz, hr⟩ := ht'
  exact ⟨z, hz, maxRatio_lt_iff.2 fun i => (hr i).trans hlt⟩

/-- Core strictness: a positive sphere point with all `ratio < t` (`t>0`) gives `t* < t`. -/
theorem tstar_lt_of_point [Nonempty ι] {z : ι → ℝ} (hz : PosSphere E z) {t : ℝ} (ht : 0 < t)
    (hr : ∀ i, ratio E z i < t) : tstar E < t := by
  have hlt : maxRatio E z < t := maxRatio_lt_iff.2 hr
  set t' := (max (maxRatio E z) 0 + t) / 2 with ht'
  have hm : max (maxRatio E z) 0 < t := max_lt hlt ht
  have ht'p : 0 < t' := by have := le_max_right (maxRatio E z) 0; rw [ht']; linarith
  have ht'lt : t' < t := by rw [ht']; linarith
  have hmem : t' ∈ Tset E := ⟨ht'p, z, hz, fun i => by
    have := ratio_le_maxRatio (E := E) z i
    have := le_max_left (maxRatio E z) 0
    rw [ht']; linarith⟩
  exact lt_of_le_of_lt (tstar_le hmem) ht'lt

lemma N_lt_iff [Nonempty ι] {N : ℝ} (hN : 0 < N) :
    N < N0star E ↔ tstar E < Real.sqrt (E.S / N) := by
  have hp : 0 < tstar E ^ 2 := pow_pos tstar_pos 2
  unfold N0star
  rw [Real.lt_sqrt tstar_pos.le, lt_div_iff₀ hp, lt_div_iff₀ hN]
  constructor <;> intro h <;> linarith

/-- `N0*` lies in `(0, S·A0/4]`. -/
theorem n0star_bounds [Nonempty ι] : 0 < N0star E ∧ N0star E ≤ E.S * E.A0 / 4 := by
  have hp : 0 < tstar E ^ 2 := pow_pos tstar_pos 2
  refine ⟨div_pos E.S_pos hp, ?_⟩
  have h4 : 4 / E.A0 ≤ tstar E ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (tstar_ge (E := E)) 2
    rwa [Real.sq_sqrt (div_pos (by norm_num) A0_pos).le] at this
  have hA := A0_pos (E := E)
  rw [div_le_iff₀ hA] at h4
  unfold N0star
  rw [div_le_iff₀ hp]
  nlinarith [E.S_pos]

/-! ### Main theorems -/

theorem exists_sphere_retract_sharp [Nonempty ι] (E : Econ ι) :
    0 < N0star E ∧ ∀ N : ℝ, 0 < N → N < N0star E → ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (c d : ι → ℝ) (lo hi : ℝ) (ρ : (ι → ℝ) → ι → ℝ),
        (∀ i, c i < d i) ∧ Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧
        Continuous ρ ∧
        (∀ z ∈ Box c d, ρ z ∈ Box c d ∧ ρ z ⬝ᵥ E.Sig *ᵥ ρ z = 1) ∧
        (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → ρ z = z) ∧
        ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 := by
  refine ⟨n0star_bounds.1, fun N hN hNN ε0 hε => ?_⟩
  obtain ⟨z, hz, hm⟩ := exists_maxRatio_lt ((N_lt_iff hN).1 hNN)
  exact exists_sphere_retract_of_point E hε hz.1 hz.2
    (fun i => (rInv_pos_iff hz.1 i).2 (maxRatio_lt_iff.1 hm i))

theorem brouwer_sphere_unconditional_sharp [Nonempty ι] (E : Econ ι) :
    0 < N0star E ∧ ∀ N : ℝ, 0 < N → N < N0star E → ∀ ε0 : ℝ, 0 < ε0 →
      ∃ (c d : ι → ℝ) (lo hi : ℝ), (∀ i, c i < d i) ∧
        Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧ (∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1) ∧
        ((∀ g : (ι → ℝ) → ι → ℝ, Continuous g →
          (∀ z ∈ Box c d, g z ∈ Box c d ∧ g z ⬝ᵥ E.Sig *ᵥ g z = 1) →
          ∀ (hA : Admissible E (Real.sqrt (E.S / N)) ε0 lo hi (fun y => g (clampB c d y))),
            ∃ y, IsEq (E := E) (realLoad hA) N y ε0) →
         ∀ k : (ι → ℝ) → ι → ℝ, Continuous k →
          (∀ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 → k z ∈ Box c d ∧ k z ⬝ᵥ E.Sig *ᵥ k z = 1) →
          ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1 ∧ k z = z) := by
  obtain ⟨hpos, H⟩ := exists_sphere_retract_sharp E
  refine ⟨hpos, fun N hN hNN ε0 hε => ?_⟩
  obtain ⟨c, d, lo, hi, ρ, hcd, hR, hρc, hρ, hρid, hne⟩ := H N hN hNN ε0 hε
  exact ⟨c, d, lo, hi, hcd, hR, hne, fun HH k hk hkK =>
    brouwer_sphere_of_isEq hR hN ρ hρc hρ hρid HH hk hkK⟩

/-! ### Sharpness -/

/-- A region box meeting the sphere forces `t* < t`. -/
theorem tstar_lt_of_region [Nonempty ι] {t ε0 lo hi : ℝ} {c d : ι → ℝ}
    (hR : Region E t ε0 lo hi c d) (ht : 0 < t) {z : ι → ℝ} (hz : z ∈ Box c d)
    (hq : z ⬝ᵥ E.Sig *ᵥ z = 1) : tstar E < t := by
  obtain ⟨hzp, hr⟩ := region_pos hR hz
  exact tstar_lt_of_point ⟨hzp, hq⟩ ht fun i => (rInv_pos_iff hzp i).1 (hr i)

/-- **Sharp:** for `N ≥ N0*(E)` no region box meets the sphere. -/
theorem no_region_of_ge [Nonempty ι] {N ε0 lo hi : ℝ} {c d : ι → ℝ} (hN : 0 < N)
    (hR : Region E (Real.sqrt (E.S / N)) ε0 lo hi c d) (hge : N0star E ≤ N) {z : ι → ℝ}
    (hz : z ∈ Box c d) : z ⬝ᵥ E.Sig *ᵥ z ≠ 1 := by
  intro hq
  have ht : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.2 (div_pos E.S_pos hN)
  have := (N_lt_iff hN).2 (tstar_lt_of_region hR ht hz hq)
  linarith

/-- Exact: a region box meeting the sphere exists at `N` iff `N < N0*`. -/
theorem region_iff_lt [Nonempty ι] {N : ℝ} (hN : 0 < N) {ε0 : ℝ} (hε : 0 < ε0) :
    (∃ (c d : ι → ℝ) (lo hi : ℝ), Region E (Real.sqrt (E.S / N)) ε0 lo hi c d ∧
        ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1) ↔ N < N0star E := by
  constructor
  · rintro ⟨c, d, lo, hi, hR, z, hz, hq⟩
    by_contra hcon
    exact no_region_of_ge hN hR (not_lt.1 hcon) hz hq
  · intro hNN
    obtain ⟨_, H⟩ := exists_sphere_retract_sharp E
    obtain ⟨c, d, lo, hi, ρ, _, hR, _, _, _, hne⟩ := H N hN hNN ε0 hε
    exact ⟨c, d, lo, hi, hR, hne⟩

/-- The threshold of `exists_sphere_retract` (any `N0` with the property of `exists_sphere_retract`) is `≤ N0*`. -/
theorem n0_le_n0star [Nonempty ι] {N0 : ℝ}
    (H : ∀ N : ℝ, 0 < N → N < N0 → ∃ (c d : ι → ℝ) (lo hi : ℝ),
      Region E (Real.sqrt (E.S / N)) 1 lo hi c d ∧ ∃ z ∈ Box c d, z ⬝ᵥ E.Sig *ᵥ z = 1) :
    N0 ≤ N0star E := by
  by_contra hcon
  have hlt : N0star E < N0 := not_le.1 hcon
  obtain ⟨c, d, lo, hi, hR, hne⟩ := H (N0star E) n0star_bounds.1 hlt
  exact (region_iff_lt n0star_bounds.1 one_pos).1 ⟨c, d, lo, hi, hR, hne⟩ |>.false

/-- The earlier value `S/T0²` at ANY positive sphere point is `≤ N0*`. -/
theorem old_N0_le [Nonempty ι] {z0 : ι → ℝ} (hz : PosSphere E z0) :
    E.S / (1 + ∑ i, |ratio E z0 i|) ^ 2 ≤ N0star E := by
  have hnn : 0 ≤ ∑ i, |ratio E z0 i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hT : 0 < 1 + ∑ i, |ratio E z0 i| := by linarith
  have hr : ∀ i, ratio E z0 i < 1 + ∑ i, |ratio E z0 i| := fun i => by
    have h2 := le_abs_self (ratio E z0 i)
    have h3 : |ratio E z0 i| ≤ ∑ j, |ratio E z0 j| :=
      Finset.single_le_sum (f := fun j => |ratio E z0 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hle : tstar E ≤ 1 + ∑ i, |ratio E z0 i| := (tstar_lt_of_point hz hT hr).le
  unfold N0star
  exact div_le_div_of_nonneg_left E.S_pos.le (pow_pos tstar_pos 2)
    (pow_le_pow_left₀ tstar_pos.le hle 2)

/-- **Corollary.** Every `IsEq` of a load bounded below by a positive constant, at a positive `y`,
lies in `0 < N < N0*(E)`. -/
theorem N_lt_N0star_of_isEq [Nonempty ι] (L : Load ι) {N : ℝ} {y : ι → ℝ} {ε : ℝ}
    (h : IsEq (E := E) L N y ε) (hy : ∀ i, 0 < y i) : 0 < N ∧ N < N0star E := by
  obtain ⟨hN, hε, hfoc, hq⟩ := h
  refine ⟨hN, (N_lt_iff hN).2 ?_⟩
  have ht : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.2 (div_pos E.S_pos hN)
  refine tstar_lt_of_point ⟨hy, hq⟩ ht fun i => ?_
  have hp : 0 < ε * L.Λ y i := mul_pos hε (L.lo_pos.trans_le (L.lo_le _ i))
  have hrow : E.Dv i * y i + (E.Sig *ᵥ y) i + E.Dv i * (ε * L.Λ y i) * y i
      = Real.sqrt (E.S / N) * (E.Dv i * E.a i) := by
    have e := hfoc i
    have hd := (E.Dv_pos i).ne'
    field_simp at e
    linarith
  have hDa : 0 < E.Dv i * E.a i := mul_pos (E.Dv_pos i) (E.a_pos i)
  unfold ratio
  rw [div_lt_iff₀ hDa]
  have : 0 < E.Dv i * (ε * L.Λ y i) * y i := mul_pos (mul_pos (E.Dv_pos i) hp) (hy i)
  linarith

/-! ### One asset -/

section One

variable [Unique ι]

/-- One asset: `N0* = S·A0/4`. -/
theorem n0star_unique : N0star E = E.S * E.A0 / 4 := by
  have hb := n0star_bounds (E := E)
  refine le_antisymm hb.2 ?_
  by_contra hcon
  have hlt : E.S * E.A0 / 4 > N0star E := not_le.1 hcon
  set N := (N0star E + E.S * E.A0 / 4) / 2 with hNdef
  have hNp : 0 < N := by rw [hNdef]; linarith [hb.1]
  have hN1 : N0star E < N := by rw [hNdef]; linarith
  have hN2 : N < E.S * E.A0 / 4 := by rw [hNdef]; linarith
  have hok := (sphere_ok_unique (E := E) hNp).2 hN2
  have ht : 0 < Real.sqrt (E.S / N) := Real.sqrt_pos.2 (div_pos E.S_pos hNp)
  have hle := tstar_le ((sphereOK_iff_tset ht).1 hok)
  have hle2 : tstar E ^ 2 ≤ E.S / N := by
    have := pow_le_pow_left₀ tstar_pos.le hle 2
    rwa [Real.sq_sqrt (div_pos E.S_pos hNp).le] at this
  rw [le_div_iff₀ hNp] at hle2
  have hp : 0 < tstar E ^ 2 := pow_pos tstar_pos 2
  have : N ≤ N0star E := by
    unfold N0star
    rw [le_div_iff₀ hp]
    linarith
  linarith

end One

/-! ### Worked check: one asset, `σ_f² = 0`, `a = S = σ_u² = 1` -/

/-- `Econ Unit` with `σ_f² = 0`, `β = 0`, `σ_u² = 1`, `a = 1`, `S = 1`. -/
def E1 : Econ Unit where
  sf2 := 0
  β := fun _ => 0
  su := fun _ => 1
  a := fun _ => 1
  S := 1
  sf2_nonneg := le_refl _
  su_pos := fun _ => one_pos
  a_pos := fun _ => one_pos
  S_pos := one_pos

lemma E1_Sig : E1.Sig = 1 := by
  ext i j; cases i; cases j; simp [Econ.Sig, E1]

lemma E1_Dv : E1.Dv () = 1 := by simp [Econ.Dv, E1_Sig]

lemma E1_a : E1.a () = 1 := rfl

lemma E1_A0 : E1.A0 = 1 := by simp [Econ.A0, E1_Dv, E1_a]

/-- The true threshold is `N0* = 1/4`. -/
theorem n0star_E1 : N0star E1 = 1 / 4 := by
  rw [n0star_unique, E1_A0]
  simp [E1]

/-- The earlier value at `z0 = 1` (`ratio = 2`, `T0 = 3`) is `1/9 < 1/4`. -/
theorem old_N0_E1 :
    E1.S / (1 + ∑ i, |ratio E1 (fun _ => (1:ℝ)) i|) ^ 2 = 1 / 9 ∧ (1 : ℝ) / 9 < N0star E1 := by
  refine ⟨?_, by rw [n0star_E1]; norm_num⟩
  have hr : ratio E1 (fun _ => (1:ℝ)) () = 2 := by
    have : (E1.Sig *ᵥ fun _ : Unit => (1:ℝ)) () = 1 := by simp [E1_Sig]
    simp only [ratio, this, E1_Dv, E1_a]; norm_num
  rw [Fintype.sum_unique]
  simp only [default] at hr ⊢
  rw [hr]
  show (1:ℝ) / (1 + |2|) ^ 2 = 1 / 9
  norm_num [abs_of_pos]

open Fama.ThmJ.G2TopoSharp in
#print axioms exists_sphere_retract_sharp
open Fama.ThmJ.G2TopoSharp in
#print axioms brouwer_sphere_unconditional_sharp
open Fama.ThmJ.G2TopoSharp in
#print axioms no_region_of_ge
open Fama.ThmJ.G2TopoSharp in
#print axioms region_iff_lt
open Fama.ThmJ.G2TopoSharp in
#print axioms n0_le_n0star
open Fama.ThmJ.G2TopoSharp in
#print axioms old_N0_le
open Fama.ThmJ.G2TopoSharp in
#print axioms N_lt_N0star_of_isEq
open Fama.ThmJ.G2TopoSharp in
#print axioms n0star_E1
