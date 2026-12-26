import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-!
# Folding Score Bound for Law-Invariant Coherent Risk Measures

Settles Remark A.6 of Muqiao Huang & Ruodu Wang,
*"Coherent risk measures and uniform integrability"*,
*Finance and Stochastics* 30, pp. 527–552 (2026),
`doi:10.1007/s00780-026-00587-7`; `arXiv:2404.03783v3 [q-fin.RM]` (5 Apr 2025),
Appendix A.2, p. 28 (with property (A.1) on p. 27):

> "It remains an open question whether property (A.1) holds for the class of
> law-invariant coherent risk measures. For this class, we did not find any
> example of `ρ ≠ E` satisfying `s_ρ = ∞`, although we could not prove
> `s_ρ < ∞` for all `ρ ≠ E`. By Kusuoka's representation (Kusuoka (2001)),
> any law-invariant coherent risk measure `ρ` on `L^∞` can be represented as
> `ρ = sup_{h ∈ H_ρ} ρ_h` where `H_ρ` is a set of concave distortion functions.
> If `H_ρ` is a finite set, then by using Theorem 3.1 we can obtain (A.1).
> For an infinite `H_ρ`, this is not clear."

**Answer: YES.** For any probability space `(Ω, m, P)`, any nonempty set `H`
of concave distortion functions (finite, countably infinite, or uncountable;
continuous or discontinuous at `0`) containing at least one `h₀ ∈ H` with
`h₀ ≠ id` on `[0, 1]`, and every bounded measurable `X : Ω → ℝ`,

  `ρ(|X|) ≤ (2 + (h₀(1/2) + 1/2) / (h₀(1/2) - 1/2)) * max (ρ(X)) (ρ(-X))`.

Hence `s_ρ ≤ 2 + (h₀(1/2) + 1/2) / (h₀(1/2) - 1/2) < ∞` whenever `ρ ≠ E`.
-/

noncomputable section

namespace HuangWang2026

open MeasureTheory Set

/-! ## Section 1: Concave distortion functions and elementary properties -/

/-- A concave distortion function on `[0, 1]` (continuity at `0` is not required). -/
structure ConcaveDistort (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  one : h 1 = 1
  mono : MonotoneOn h (Icc (0 : ℝ) 1)
  concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) h

namespace ConcaveDistort

variable {h : ℝ → ℝ} (hh : ConcaveDistort h)

include hh in
lemma nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ h t := by
  rw [← hh.zero]
  exact hh.mono ⟨le_refl 0, zero_le_one⟩ ht ht.1

include hh in
lemma le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : h t ≤ 1 := by
  rw [← hh.one]
  exact hh.mono ht ⟨zero_le_one, le_refl 1⟩ ht.2

include hh in
/-- Every concave distortion satisfies `h(t) ≥ t` on `[0, 1]`. -/
lemma ge_id {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ≤ h t := by
  have hc := hh.concave.2 ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
    ht.1 (sub_nonneg.mpr ht.2) (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, hh.one, hh.zero] at hc
  exact hc

include hh in
/-- Every concave distortion is subadditive: `h(s + t) ≤ h(s) + h(t)` for `s, t ≥ 0`, `s + t ≤ 1`. -/
lemma subadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    h (s + t) ≤ h s + h t := by
  by_cases hsum : s + t = 0
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    simp [hs0, ht0, hh.zero]
  · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    have hmem_st : s + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hst⟩
    have hmem_0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have hs_div_nn : 0 ≤ s / (s + t) := div_nonneg hs hpos.le
    have ht_div_nn : 0 ≤ t / (s + t) := div_nonneg ht hpos.le
    have h1 := hh.concave.2 hmem_st hmem_0 hs_div_nn ht_div_nn
      (by field_simp)
    have h2 := hh.concave.2 hmem_st hmem_0 ht_div_nn hs_div_nn
      (by field_simp; ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hh.zero] at h1 h2
    have hs_eq : s / (s + t) * (s + t) = s := by field_simp
    have ht_eq : t / (s + t) * (s + t) = t := by field_simp
    rw [hs_eq] at h1
    rw [ht_eq] at h2
    have hadd : (s / (s + t) + t / (s + t)) * h (s + t) ≤ h s + h t := by linarith
    have hcoef : s / (s + t) + t / (s + t) = 1 := by field_simp
    rw [hcoef, one_mul] at hadd
    exact hadd

include hh in
/-- If a concave distortion is not the identity on `[0, 1]`, then `h(t) > t` for all `t ∈ (0, 1)`. -/
lemma gt_id_of_ne_id (hne : ∃ t ∈ Icc (0 : ℝ) 1, h t ≠ t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t < h t := by
  by_contra hle
  push Not at hle
  have heq_t : h t = t := le_antisymm hle (hh.ge_id ⟨ht.1.le, ht.2.le⟩)
  rcases hne with ⟨u, hu, hu_ne⟩
  have hu_ge : u ≤ h u := hh.ge_id hu
  have hu_gt : u < h u := lt_of_le_of_ne hu_ge (Ne.symm hu_ne)
  have hu_pos : 0 < u := by
    by_contra h0
    have : u = 0 := le_antisymm (not_lt.mp h0) hu.1
    rw [this, hh.zero] at hu_gt
    linarith
  have hu_lt1 : u < 1 := by
    by_contra h1
    have : u = 1 := le_antisymm hu.2 (not_lt.mp h1)
    rw [this, hh.one] at hu_gt
    linarith
  rcases lt_or_ge u t with hut | htu
  · -- Write `t = lam * u + (1 - lam) * 1`
    set lam := (1 - t) / (1 - u)
    have h1u : 0 < 1 - u := by linarith
    have hlam_pos : 0 < lam := div_pos (by linarith [ht.2]) h1u
    have h1lam_nn : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one h1u).mpr (by linarith)
      linarith
    have hc := hh.concave.2 hu ⟨zero_le_one, le_refl 1⟩ hlam_pos.le h1lam_nn (by ring)
    simp only [smul_eq_mul, mul_one, hh.one] at hc
    have harg : lam * u + (1 - lam) = t := by
      simp only [lam]; field_simp; ring
    rw [harg, heq_t] at hc
    have : t < lam * h u + (1 - lam) := by
      calc t = lam * u + (1 - lam) := harg.symm
        _ < lam * h u + (1 - lam) := by nlinarith
    linarith
  · -- Write `t = lam * 0 + (1 - lam) * u`
    set lam := (u - t) / u
    have h1lam_pos : 0 < 1 - lam := by
      have : 1 - lam = t / u := by simp only [lam]; field_simp; ring
      rw [this]; exact div_pos ht.1 hu_pos
    have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) hu_pos.le
    have hc := hh.concave.2 ⟨le_refl 0, zero_le_one⟩ hu hlam_nn h1lam_pos.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hh.zero] at hc
    have harg : (1 - lam) * u = t := by
      simp only [lam]; field_simp; ring
    rw [harg, heq_t] at hc
    have : t < (1 - lam) * h u := by
      calc t = (1 - lam) * u := harg.symm
        _ < (1 - lam) * h u := by nlinarith
    linarith

include hh in
/-- Concavity with `h(0) = 0` yields `u * h(t) ≥ t * h(u)` for `0 ≤ t ≤ u ≤ 1`. -/
lemma mul_le_mul_of_le {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu1 : u ≤ 1) :
    t * h u ≤ u * h t := by
  by_cases hu0 : u = 0
  · have ht0 : t = 0 := le_antisymm (by linarith) ht
    simp [ht0, hu0]
  · have hu_pos : 0 < u := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
    have hmem_u : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu1⟩
    have hmem_0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
    have h1 : 0 ≤ t / u := div_nonneg ht hu_pos.le
    have h2 : 0 ≤ 1 - t / u := by
      have : t / u ≤ 1 := (div_le_one hu_pos).mpr htu
      linarith
    have hc := hh.concave.2 hmem_u hmem_0 h1 h2 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, hh.zero] at hc
    have harg : t / u * u = t := by field_simp
    rw [harg] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hu_pos.le
    have hrhs : u * (t / u * h u) = t * h u := by field_simp
    linarith

end ConcaveDistort

/-- The dual distortion function `g(t) = 1 - h(1 - t)`. -/
def dualDistort (h : ℝ → ℝ) (t : ℝ) : ℝ := 1 - h (1 - t)

namespace DualDistort

variable {h : ℝ → ℝ} (hh : ConcaveDistort h)

include hh in
lemma nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ dualDistort h t := by
  unfold dualDistort
  have : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  linarith [hh.le_one this]

include hh in
lemma mul_ge_mul_of_le {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu1 : u ≤ 1) :
    u * dualDistort h t ≤ t * dualDistort h u := by
  unfold dualDistort
  by_cases hu0 : u = 0
  · have ht0 : t = 0 := le_antisymm (by linarith) ht
    simp [ht0, hu0]
  · have hu_pos : 0 < u := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
    have hmem_1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem_1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
    have h1 : 0 ≤ t / u := div_nonneg ht hu_pos.le
    have h2 : 0 ≤ 1 - t / u := by
      have : t / u ≤ 1 := (div_le_one hu_pos).mpr htu
      linarith
    have hc := hh.concave.2 hmem_1u hmem_1 h1 h2 (by ring)
    simp only [smul_eq_mul, mul_one, hh.one] at hc
    have harg : t / u * (1 - u) + (1 - t / u) = 1 - t := by field_simp; ring
    rw [harg] at hc
    have hmul := mul_le_mul_of_nonneg_left hc hu_pos.le
    have hsimp : u * (t / u * h (1 - u) + (1 - t / u)) = t * h (1 - u) + u - t := by
      field_simp; ring
    linarith

include hh in
/-- Cross-multiplication form of `g / h` monotonicity: `g(t) * h(u) ≤ g(u) * h(t)`. -/
lemma cross_mul_le {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) (hu1 : u ≤ 1) :
    dualDistort h t * h u ≤ dualDistort h u * h t := by
  by_cases hu0 : u = 0
  · have ht0 : t = 0 := le_antisymm (by linarith) ht
    simp [ht0, hu0]
  · have hu_pos : 0 < u := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, hu1⟩
    have hh_u : 0 ≤ h u := hh.nonneg hu_mem
    have hg_u : 0 ≤ dualDistort h u := nonneg hh hu_mem
    have h1 : u * dualDistort h t ≤ t * dualDistort h u := mul_ge_mul_of_le hh ht htu hu1
    have h2 : t * h u ≤ u * h t := hh.mul_le_mul_of_le ht htu hu1
    have hchain : u * (dualDistort h t * h u) ≤ u * (dualDistort h u * h t) := by
      calc u * (dualDistort h t * h u)
          = (u * dualDistort h t) * h u := by ring
        _ ≤ (t * dualDistort h u) * h u := mul_le_mul_of_nonneg_right h1 hh_u
        _ = dualDistort h u * (t * h u) := by ring
        _ ≤ dualDistort h u * (u * h t) := mul_le_mul_of_nonneg_left h2 hg_u
        _ = u * (dualDistort h u * h t) := by ring
    exact le_of_mul_le_mul_left hchain hu_pos

include hh in
lemma ratio_mono {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu1 : u ≤ 1) :
    dualDistort h t / h t ≤ dualDistort h u / h u := by
  have hht : 0 < h t := lt_of_lt_of_le ht (hh.ge_id ⟨ht.le, le_trans htu hu1⟩)
  have hhu : 0 < h u := lt_of_lt_of_le (lt_of_lt_of_le ht htu) (hh.ge_id ⟨by linarith, hu1⟩)
  rw [div_le_div_iff₀ hht hhu]
  exact cross_mul_le hh ht.le htu hu1

include hh in
lemma ratio_lt_one (hne : ∃ t ∈ Icc (0 : ℝ) 1, h t ≠ t) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    dualDistort h t / h t < 1 := by
  have hht : 0 < h t := lt_trans ht.1 (hh.gt_id_of_ne_id hne ht)
  rw [div_lt_one hht]
  unfold dualDistort
  have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := hh.gt_id_of_ne_id hne h1t
  have h2 := hh.gt_id_of_ne_id hne ht
  linarith

end DualDistort

/-! ## Section 2: Algebraic Lemma 3.2 (multiplicative form) -/

/-- Multiplicative form of Huang & Wang Lemma 3.2: avoids division by zero. -/
lemma lemma_3_2_mul {a b A B : ℝ} (ha0 : 0 ≤ a) (_ha1 : a < 1) (hb0 : 0 ≤ b) (_hb1 : b < 1) :
    (1 - a * b) * (A + B) ≤ (2 + a + b) * max (A - a * B) (B - b * A) := by
  set M := max (A - a * B) (B - b * A)
  have hA : A - a * B ≤ M := le_max_left _ _
  have hB : B - b * A ≤ M := le_max_right _ _
  nlinarith

/-- Uniform constant from `a = g(z)/h(z)`, `b = g(1-z)/h(1-z)` for any `z ∈ (0, 1)`. -/
lemma ratio_bound_half {h : ℝ → ℝ} (hh : ConcaveDistort h)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, h t ≠ t) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (2 + dualDistort h z / h z + dualDistort h (1 - z) / h (1 - z)) /
      (1 - (dualDistort h z / h z) * (dualDistort h (1 - z) / h (1 - z))) ≤
      (h (1 / 2) + 1 / 2) / (h (1 / 2) - 1 / 2) := by
  set a := dualDistort h z / h z
  set b := dualDistort h (1 - z) / h (1 - z)
  set c := dualDistort h (1 / 2) / h (1 / 2)
  have h1z : 1 - z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have ha0 : 0 ≤ a := div_nonneg (DualDistort.nonneg hh ⟨hz.1.le, hz.2.le⟩)
    (hh.nonneg ⟨hz.1.le, hz.2.le⟩)
  have hb0 : 0 ≤ b := div_nonneg (DualDistort.nonneg hh ⟨h1z.1.le, h1z.2.le⟩)
    (hh.nonneg ⟨h1z.1.le, h1z.2.le⟩)
  have hc0 : 0 ≤ c := div_nonneg (DualDistort.nonneg hh ⟨by norm_num, by norm_num⟩)
    (hh.nonneg ⟨by norm_num, by norm_num⟩)
  have ha1 : a < 1 := DualDistort.ratio_lt_one hh hne hz
  have hb1 : b < 1 := DualDistort.ratio_lt_one hh hne h1z
  have hc1 : c < 1 := DualDistort.ratio_lt_one hh hne hhalf
  have h_half_gt : (1 / 2 : ℝ) < h (1 / 2) := hh.gt_id_of_ne_id hne hhalf
  have hab_sum : a + b ≤ 1 + c := by
    rcases le_or_gt z (1 / 2) with hz_le | hz_gt
    · have : a ≤ c := DualDistort.ratio_mono hh hz.1 hz_le (by norm_num)
      linarith
    · have : b ≤ c := DualDistort.ratio_mono hh h1z.1 (by linarith) (by norm_num)
      linarith
  have hab_prod : a * b ≤ c := by
    rcases le_or_gt z (1 / 2) with hz_le | hz_gt
    · have : a ≤ c := DualDistort.ratio_mono hh hz.1 hz_le (by norm_num)
      nlinarith
    · have : b ≤ c := DualDistort.ratio_mono hh h1z.1 (by linarith) (by norm_num)
      nlinarith
  have hstep : (2 + a + b) / (1 - a * b) ≤ (3 + c) / (1 - c) := by
    have hd1 : 0 < 1 - a * b := by nlinarith
    have hd2 : 0 < 1 - c := by linarith
    rw [div_le_div_iff₀ hd1 hd2]
    nlinarith
  have h_eq : (3 + c) / (1 - c) = (h (1 / 2) + 1 / 2) / (h (1 / 2) - 1 / 2) := by
    have hhh : h (1 / 2) ≠ 0 := by linarith
    have hd_half : h (1 / 2) - 1 / 2 ≠ 0 := by linarith
    have hd_c : 1 - c ≠ 0 := by linarith
    have hdual_half : dualDistort h (1 / 2) = 1 - h (1 / 2) := by
      unfold dualDistort; norm_num
    simp only [c, hdual_half]
    field_simp
    ring
  linarith

/-! ## Section 3: Choquet distortion risk measure and Kusuoka supremum -/

section RiskMeasures

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- Positive-part Choquet integral `A_h(X) = ∫_{x > 0} h(P(X > x)) dx`. -/
def A_int (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), h (P.real {ω | x < X ω})

/-- Negative-part Choquet integral `C_h(X) = ∫_{x ≤ 0} (1 - h(P(X > x))) dx`. -/
def C_int (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ x in Iic (0 : ℝ), (1 - h (P.real {ω | x < X ω}))

/-- Concave distortion risk measure `ρ_h(X) = A_h(X) - C_h(X)`. -/
def rho_h (h : ℝ → ℝ) (X : Ω → ℝ) : ℝ :=
  A_int P h X - C_int P h X

/-- Kusuoka-represented law-invariant coherent risk measure `ρ(X) = sup_{h ∈ H} ρ_h(X)`. -/
def rho_Kusuoka (H : Set (ℝ → ℝ)) (X : Ω → ℝ) : ℝ :=
  sSup ((fun h => rho_h P h X) '' H)

/-- Tail probability function `x ↦ P.real {ω | x < X ω}` is antitone. -/
lemma tail_antitone [IsProbabilityMeasure P] (X : Ω → ℝ) :
    Antitone (fun x : ℝ => P.real {ω | x < X ω}) := by
  intro x y hxy
  exact measureReal_mono (fun ω hω => lt_of_le_of_lt hxy hω)

lemma tail_mem_Icc [IsProbabilityMeasure P] (X : Ω → ℝ) (x : ℝ) :
    P.real {ω | x < X ω} ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  calc P.real {ω | x < X ω} ≤ P.real (univ : Set Ω) := measureReal_mono (subset_univ _)
    _ = 1 := by simp

lemma tail_ge_mem_Icc [IsProbabilityMeasure P] (X : Ω → ℝ) (x : ℝ) :
    P.real {ω | x ≤ X ω} ∈ Icc (0 : ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  calc P.real {ω | x ≤ X ω} ≤ P.real (univ : Set Ω) := measureReal_mono (subset_univ _)
    _ = 1 := by simp

lemma comp_tail_antitone [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h) (X : Ω → ℝ) :
    Antitone (fun x : ℝ => h (P.real {ω | x < X ω})) := by
  intro x y hxy
  exact hh.mono (tail_mem_Icc P X y) (tail_mem_Icc P X x) (tail_antitone P X hxy)

lemma comp_tail_ge_antitone [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h) (X : Ω → ℝ) :
    Antitone (fun x : ℝ => h (P.real {ω | x ≤ X ω})) := by
  intro x y hxy
  exact hh.mono (tail_ge_mem_Icc P X y) (tail_ge_mem_Icc P X x)
    (measureReal_mono (fun ω hω => le_trans hxy hω))

lemma tail_zero_of_bound {X : Ω → ℝ} {M x : ℝ} (hX : ∀ ω, |X ω| ≤ M) (hx : M ≤ x) :
    P.real {ω | x < X ω} = 0 := by
  have hemp : {ω | x < X ω} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact le_trans (le_abs_self (X ω)) (le_trans (hX ω) hx)
  simp [hemp]

lemma tail_one_of_bound [IsProbabilityMeasure P] {X : Ω → ℝ} {M x : ℝ}
    (hX : ∀ ω, |X ω| ≤ M) (hx : x < -M) :
    P.real {ω | x < X ω} = 1 := by
  have huniv : {ω | x < X ω} = univ := by
    ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
    have := neg_le_of_abs_le (hX ω)
    linarith
  simp [huniv]

lemma integrableOn_A_int [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hX : ∀ ω, |X ω| ≤ M) :
    IntegrableOn (fun x : ℝ => h (P.real {ω | x < X ω})) (Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ => h (P.real {ω | x < X ω})) :=
    (comp_tail_antitone P hh X).measurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => h (P.real {ω | x < X ω})) (Ioc 0 M) volume := by
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hh.nonneg (tail_mem_Icc P X x))]
    exact hh.le_one (tail_mem_Icc P X x)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ => h (P.real {ω | x < X ω})) =
      (Ioc (0 : ℝ) M).indicator (fun x : ℝ => h (P.real {ω | x < X ω})) := by
    ext x
    by_cases h1 : x ∈ Ioc (0 : ℝ) M
    · simp [h1, h1.1]
    · rw [indicator_of_notMem h1]
      by_cases h2 : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h2]
        have hgt : M ≤ x := by
          by_contra hlt; exact h1 ⟨h2, (not_le.mp hlt).le⟩
        rw [tail_zero_of_bound P hX hgt, hh.zero]
      · simp [h2]
  rw [hind, integrable_indicator_iff measurableSet_Ioc]
  exact hint_Ioc

lemma integrableOn_C_int [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hX : ∀ ω, |X ω| ≤ M) :
    IntegrableOn (fun x : ℝ => 1 - h (P.real {ω | x < X ω})) (Iic (0 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ => 1 - h (P.real {ω | x < X ω})) :=
    measurable_const.sub (comp_tail_antitone P hh X).measurable
  have hint_Icc : IntegrableOn (fun x : ℝ => 1 - h (P.real {ω | x < X ω})) (Icc (-M) 0) volume := by
    refine IntegrableOn.of_bound (measure_Icc_lt_top) hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hmem := tail_mem_Icc P X x
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hh.le_one hmem))]
    linarith [hh.nonneg hmem]
  rw [← integrable_indicator_iff measurableSet_Iic]
  have hind : (Iic (0 : ℝ)).indicator (fun x : ℝ => 1 - h (P.real {ω | x < X ω})) =
      (Icc (-M) (0 : ℝ)).indicator (fun x : ℝ => 1 - h (P.real {ω | x < X ω})) := by
    ext x
    by_cases h1 : x ∈ Icc (-M) (0 : ℝ)
    · simp [h1, h1.2]
    · rw [indicator_of_notMem h1]
      by_cases h2 : x ∈ Iic (0 : ℝ)
      · rw [indicator_of_mem h2]
        have hlt : x < -M := by
          by_contra hge; exact h1 ⟨not_lt.mp hge, h2⟩
        rw [tail_one_of_bound P hX hlt, hh.one, sub_self]
      · simp [h2]
  rw [hind, integrable_indicator_iff measurableSet_Icc]
  exact hint_Icc

lemma integrableOn_A_int_ge [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hX : ∀ ω, |X ω| ≤ M) :
    IntegrableOn (fun x : ℝ => h (P.real {ω | x ≤ X ω})) (Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ => h (P.real {ω | x ≤ X ω})) :=
    (comp_tail_ge_antitone P hh X).measurable
  have hint_Ioc : IntegrableOn (fun x : ℝ => h (P.real {ω | x ≤ X ω})) (Ioc 0 M) volume := by
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (hh.nonneg (tail_ge_mem_Icc P X x))]
    exact hh.le_one (tail_ge_mem_Icc P X x)
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ => h (P.real {ω | x ≤ X ω})) =
      (Ioc (0 : ℝ) M).indicator (fun x : ℝ => h (P.real {ω | x ≤ X ω})) := by
    ext x
    by_cases h1 : x ∈ Ioc (0 : ℝ) M
    · simp [h1, h1.1]
    · rw [indicator_of_notMem h1]
      by_cases h2 : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h2]
        have hgt : M < x := by
          by_contra hle; exact h1 ⟨h2, not_lt.mp hle⟩
        have hemp : {ω | x ≤ X ω} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (le_trans (le_abs_self (X ω)) (hX ω)) hgt
        simp [hemp, hh.zero]
      · simp [h2]
  rw [hind, integrable_indicator_iff measurableSet_Ioc]
  exact hint_Ioc

lemma integrableOn_dual_ge [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (_hM : 0 ≤ M) (hX : ∀ ω, |X ω| ≤ M) :
    IntegrableOn (fun x : ℝ => dualDistort h (P.real {ω | x ≤ X ω})) (Ioi (0 : ℝ)) volume := by
  have hmeas : Measurable (fun x : ℝ => dualDistort h (P.real {ω | x ≤ X ω})) := by
    unfold dualDistort
    refine measurable_const.sub (Monotone.measurable fun x y hxy => ?_)
    have hsub : 1 - P.real {ω | x ≤ X ω} ≤ 1 - P.real {ω | y ≤ X ω} := by
      have : P.real {ω | y ≤ X ω} ≤ P.real {ω | x ≤ X ω} :=
        measureReal_mono (fun ω hω => le_trans hxy hω)
      linarith
    exact hh.mono ⟨by linarith [(tail_ge_mem_Icc P X x).2], by linarith [(tail_ge_mem_Icc P X x).1]⟩
      ⟨by linarith [(tail_ge_mem_Icc P X y).2], by linarith [(tail_ge_mem_Icc P X y).1]⟩ hsub
  have hint_Ioc : IntegrableOn (fun x : ℝ => dualDistort h (P.real {ω | x ≤ X ω})) (Ioc 0 M) volume := by
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with x
    have hmem := tail_ge_mem_Icc P X x
    rw [Real.norm_of_nonneg (DualDistort.nonneg hh hmem)]
    unfold dualDistort
    have h1 : 1 - P.real {ω | x ≤ X ω} ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    linarith [hh.nonneg h1]
  rw [← integrable_indicator_iff measurableSet_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator (fun x : ℝ => dualDistort h (P.real {ω | x ≤ X ω})) =
      (Ioc (0 : ℝ) M).indicator (fun x : ℝ => dualDistort h (P.real {ω | x ≤ X ω})) := by
    ext x
    by_cases h1 : x ∈ Ioc (0 : ℝ) M
    · simp [h1, h1.1]
    · rw [indicator_of_notMem h1]
      by_cases h2 : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem h2]
        have hgt : M < x := by
          by_contra hle; exact h1 ⟨h2, not_lt.mp hle⟩
        have hemp : {ω | x ≤ X ω} = ∅ := by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
          exact lt_of_le_of_lt (le_trans (le_abs_self (X ω)) (hX ω)) hgt
        simp [hemp, dualDistort, hh.one]
      · simp [h2]
  rw [hind, integrable_indicator_iff measurableSet_Ioc]
  exact hint_Ioc

/-- For Lebesgue-a.e. `x ∈ ℝ`, `P(X ≥ x) = P(X > x)`. -/
lemma ae_tail_ge_eq_gt [IsProbabilityMeasure P] (X : Ω → ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), P.real {ω | x ≤ X ω} = P.real {ω | x < X ω} := by
  have hcount : ({x : ℝ | ¬ContinuousAt (fun y : ℝ => P.real {ω | y < X ω}) x}).Countable :=
    (tail_antitone P X).countable_not_continuousAt
  have hnull : volume {x : ℝ | ¬ContinuousAt (fun y : ℝ => P.real {ω | y < X ω}) x} = 0 :=
    hcount.measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hnull
  intro hcont
  apply hx
  apply le_antisymm
  · -- At a continuity point `x`, for every `y < x`, `P(X ≥ x) ≤ P(X > y)`.
    have htend : Filter.Tendsto (fun y : ℝ => P.real {ω | y < X ω}) (nhdsWithin x (Iio x))
        (nhds (P.real {ω | x < X ω})) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact measureReal_mono (fun ω hω => by
      simp only [mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le (mem_Iio.mp hy) hω)
  · exact measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; exact le_of_lt hω)

lemma A_int_ge_eq_A_int [IsProbabilityMeasure P] {h : ℝ → ℝ} (X : Ω → ℝ) :
    ∫ x in Ioi (0 : ℝ), h (P.real {ω | x ≤ X ω}) = A_int P h X := by
  unfold A_int
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_tail_ge_eq_gt P X] with x hx _
  rw [hx]

/-- Substitution `x ↦ -x`: `C_h(X) = ∫_{x > 0} g(P(-X ≥ x)) dx`. -/
lemma C_int_eq_dual_ge [IsProbabilityMeasure P] {h : ℝ → ℝ} (X : Ω → ℝ)
    (hX_meas : Measurable X) :
    C_int P h X = ∫ x in Ioi (0 : ℝ), dualDistort h (P.real {ω | x ≤ -X ω}) := by
  unfold C_int dualDistort
  have hcomp : ∀ x : ℝ, 1 - h (P.real {ω | x < X ω}) =
      1 - h (1 - P.real {ω | -x ≤ -X ω}) := by
    intro x
    congr 2
    have hset : {ω | -x ≤ -X ω} = {ω | x < X ω}ᶜ := by
      ext ω; simp [not_lt]
    rw [hset]
    have hmeas_set : MeasurableSet {ω | x < X ω} := measurableSet_lt measurable_const hX_meas
    rw [measureReal_compl hmeas_set]
    simp
  simp_rw [hcomp]
  have hlhs : ∫ x in Iic (0 : ℝ), (1 - h (1 - P.real {ω | -x ≤ -X ω})) =
      ∫ x in Iio (0 : ℝ), (1 - h (1 - P.real {ω | -x ≤ -X ω})) :=
    (setIntegral_congr_set Iio_ae_eq_Iic.symm)
  rw [hlhs, ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  have hchg : ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun z : ℝ => 1 - h (1 - P.real {ω | z ≤ -X ω})) (-x) =
      ∫ x : ℝ, (Ioi (0 : ℝ)).indicator (fun z : ℝ => 1 - h (1 - P.real {ω | z ≤ -X ω})) x := by
    have hIoc : ∀ a b : ℝ, Measure.map Neg.neg (volume : Measure ℝ) (Ioc a b) = volume (Ioc a b) := by
      intro a b
      rw [Measure.map_apply measurable_neg measurableSet_Ioc]
      have hpre : Neg.neg ⁻¹' Ioc a b = Ico (-b) (-a) := by
        ext x; simp only [mem_preimage, mem_Ioc, mem_Ico]
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hpre, Real.volume_Ico, Real.volume_Ioc]
      congr 1; ring
    haveI : IsLocallyFiniteMeasure (Measure.map Neg.neg (volume : Measure ℝ)) := by
      refine ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
      calc Measure.map Neg.neg (volume : Measure ℝ) (Ioo (x - 1) (x + 1))
          ≤ Measure.map Neg.neg (volume : Measure ℝ) (Ioc (x - 1) (x + 1)) :=
            measure_mono Ioo_subset_Ioc_self
        _ = volume (Ioc (x - 1) (x + 1)) := hIoc _ _
        _ < ⊤ := measure_Ioc_lt_top
    have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume :=
      Measure.ext_of_Ioc _ _ fun a b _hab => hIoc a b
    have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
      ⟨(MeasurableEquiv.neg ℝ).measurable, hmap⟩
    exact hmp.integral_comp' _
  rw [← hchg]
  congr 1; ext x
  by_cases hx : x < 0
  · simp [hx, neg_pos.mpr hx]
  · simp [hx, not_lt.mpr (by linarith [not_lt.mp hx] : -x ≤ 0)]

/-- Disjoint tail identity for `|X|`: `P(|X| > x) = P(X > x) + P(-X > x)` for `x ≥ 0`. -/
lemma tail_abs_eq_add [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_meas : Measurable X)
    {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | x < |X ω|} = P.real {ω | x < X ω} + P.real {ω | x < -X ω} := by
  have hunion : {ω | x < |X ω|} = {ω | x < X ω} ∪ {ω | x < -X ω} := by
    ext ω; simp [lt_abs]
  have hdisj : Disjoint {ω | x < X ω} {ω | x < -X ω} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [mem_ofPred_eq] at h1 h2
    linarith
  rw [hunion, measureReal_union hdisj (measurableSet_lt measurable_const hX_meas.neg)]

lemma A_int_abs_le_add [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    rho_h P h (fun ω => |X ω|) ≤ A_int P h X + A_int P h (fun ω => -X ω) := by
  unfold rho_h
  have hC0 : C_int P h (fun ω => |X ω|) = 0 := by
    unfold C_int
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have huniv : {ω | x < |X ω|} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact lt_of_lt_of_le hx (abs_nonneg _)
    simp [huniv, hh.one]
  rw [hC0, sub_zero]
  unfold A_int
  have hint_pos := integrableOn_A_int P hh hM hX
  have hint_neg := integrableOn_A_int P hh hM (X := fun ω => -X ω) (fun ω => by simpa using hX ω)
  have hint_abs := integrableOn_A_int P hh hM (X := fun ω => |X ω|) (fun ω => by simpa using hX ω)
  rw [← integral_add hint_pos hint_neg]
  refine setIntegral_mono_on hint_abs (hint_pos.add hint_neg) measurableSet_Ioi ?_
  intro x hx
  rw [tail_abs_eq_add P hX_meas hx.le]
  refine hh.subadd measureReal_nonneg measureReal_nonneg ?_
  rw [← tail_abs_eq_add P hX_meas hx.le]
  exact (tail_mem_Icc P (fun ω => |X ω|) x).2

lemma C_int_le_A_id_neg [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    C_int P h X ≤ A_int P id (fun ω => -X ω) := by
  have hid : ConcaveDistort id :=
    ⟨rfl, rfl, monotoneOn_id, concaveOn_id (convex_Icc 0 1)⟩
  rw [C_int_eq_dual_ge P X hX_meas, ← A_int_ge_eq_A_int P (h := id) (fun ω => -X ω)]
  refine setIntegral_mono_on
    (integrableOn_dual_ge P hh hM (fun ω => by simpa using hX ω))
    (integrableOn_A_int_ge P hid hM (fun ω => by simpa using hX ω))
    measurableSet_Ioi ?_
  intro x _
  unfold dualDistort id
  have hmem := tail_ge_mem_Icc P (fun ω => -X ω) x
  have h1 : 1 - P.real {ω | x ≤ -X ω} ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  linarith [hh.ge_id h1]

lemma expect_abs_eq [IsProbabilityMeasure P]
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    A_int P id X + A_int P id (fun ω => -X ω) = A_int P id (fun ω => |X ω|) := by
  have hid : ConcaveDistort id :=
    ⟨rfl, rfl, monotoneOn_id, concaveOn_id (convex_Icc 0 1)⟩
  unfold A_int
  have hint_pos := integrableOn_A_int P hid hM hX
  have hint_neg := integrableOn_A_int P hid hM (X := fun ω => -X ω) (fun ω => by simpa using hX ω)
  rw [← integral_add hint_pos hint_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [id_eq]
  exact (tail_abs_eq_add P hX_meas hx.le).symm

lemma A_int_id_abs_le_rho_abs [IsProbabilityMeasure P] {h : ℝ → ℝ} (hh : ConcaveDistort h)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (_hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    A_int P id (fun ω => |X ω|) ≤ rho_h P h (fun ω => |X ω|) := by
  have hid : ConcaveDistort id :=
    ⟨rfl, rfl, monotoneOn_id, concaveOn_id (convex_Icc 0 1)⟩
  unfold rho_h
  have hC0 : C_int P h (fun ω => |X ω|) = 0 := by
    unfold C_int
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have huniv : {ω | x < |X ω|} = univ := by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact lt_of_lt_of_le hx (abs_nonneg _)
    simp [huniv, hh.one]
  rw [hC0, sub_zero]
  unfold A_int
  refine setIntegral_mono_on
    (integrableOn_A_int P hid hM (fun ω => by simpa using hX ω))
    (integrableOn_A_int P hh hM (fun ω => by simpa using hX ω))
    measurableSet_Ioi ?_
  intro x _
  exact hh.ge_id (tail_mem_Icc P (fun ω => |X ω|) x)

lemma rho_h_bddAbove [IsProbabilityMeasure P] {H : Set (ℝ → ℝ)}
    (hH : ∀ h ∈ H, ConcaveDistort h) {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX : ∀ ω, |X ω| ≤ M) :
    BddAbove ((fun h => rho_h P h X) '' H) := by
  refine ⟨M, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  have hh' := hH h hh
  unfold rho_h
  have hC_nn : 0 ≤ C_int P h X :=
    setIntegral_nonneg measurableSet_Iic fun x _ => sub_nonneg.mpr (hh'.le_one (tail_mem_Icc P X x))
  have hA_le : A_int P h X ≤ M := by
    unfold A_int
    have hsplit : ∫ x in Ioi (0 : ℝ), h (P.real {ω | x < X ω}) =
        ∫ x in Ioc (0 : ℝ) M, h (P.real {ω | x < X ω}) := by
      symm
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases h1 : x ∈ Ioc (0 : ℝ) M
      · simp [h1, h1.1]
      · rw [indicator_of_notMem h1]
        by_cases h2 : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem h2]
          have hgt : M ≤ x := by by_contra hlt; exact h1 ⟨h2, (not_le.mp hlt).le⟩
          rw [tail_zero_of_bound P hX hgt, hh'.zero]
        · simp [h2]
    rw [hsplit]
    calc ∫ x in Ioc (0 : ℝ) M, h (P.real {ω | x < X ω})
        ≤ ∫ _x in Ioc (0 : ℝ) M, (1 : ℝ) := by
          refine setIntegral_mono_on
            ((integrableOn_A_int P hh' hM hX).mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc ?_
          intro x _; exact hh'.le_one (tail_mem_Icc P X x)
      _ = M := by simp [hM]
  linarith

/-! ## Section 4: Theorem 3.1 for a single concave distortion `h₀ ≠ id` -/

theorem theorem_3_1_single [IsProbabilityMeasure P] {h₀ : ℝ → ℝ} (hh₀ : ConcaveDistort h₀)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, h₀ t ≠ t)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    rho_h P h₀ (fun ω => |X ω|) ≤
      ((h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
        max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h_half_gt : (1 / 2 : ℝ) < h₀ (1 / 2) := hh₀.gt_id_of_ne_id hne hhalf
  have hc_ge_one : 1 ≤ (h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2) := by
    rw [one_le_div (by linarith)]; linarith
  set z := P.real {ω | X ω ≤ 0}
  have hz_mem : z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    calc z ≤ P.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp
  by_cases hz0 : z = 0
  · -- Case `z = 0`: `X > 0` a.s., so `C(X) = 0` and `B(X) = 0`.
    have hC0 : C_int P h₀ X = 0 := by
      unfold C_int
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hset : {ω | x < X ω} = {ω | X ω ≤ x}ᶜ := by ext ω; simp [not_le]
      have hnull : P.real {ω | X ω ≤ x} = 0 := by
        apply le_antisymm _ measureReal_nonneg
        calc P.real {ω | X ω ≤ x} ≤ z :=
              measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; exact le_trans hω hx)
          _ = 0 := hz0
      rw [hset, measureReal_compl (measurableSet_le hX_meas measurable_const), hnull]
      simp [hh₀.one]
    have hB0 : A_int P h₀ (fun ω => -X ω) = 0 := by
      unfold A_int
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hnull : P.real {ω | x < -X ω} = 0 := by
        apply le_antisymm _ measureReal_nonneg
        calc P.real {ω | x < -X ω} ≤ z :=
              measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; linarith [mem_Ioi.mp hx])
          _ = 0 := hz0
      rw [hnull, hh₀.zero]
    have h1 := A_int_abs_le_add P hh₀ hM hX_meas hX
    have hrhoX : rho_h P h₀ X = A_int P h₀ X := by unfold rho_h; rw [hC0, sub_zero]
    have hle_max : rho_h P h₀ (fun ω => |X ω|) ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
      calc rho_h P h₀ (fun ω => |X ω|) ≤ A_int P h₀ X + 0 := by rw [← hB0]; exact h1
        _ = rho_h P h₀ X := by rw [add_zero, hrhoX]
        _ ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := le_max_left _ _
    have hmax_nn : 0 ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
      calc (0 : ℝ) ≤ A_int P h₀ X := setIntegral_nonneg measurableSet_Ioi fun x _ => hh₀.nonneg (tail_mem_Icc P X x)
        _ = rho_h P h₀ X := hrhoX.symm
        _ ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := le_max_left _ _
    calc rho_h P h₀ (fun ω => |X ω|) ≤ 1 * max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hc_ge_one hmax_nn
  · by_cases hz1 : z = 1
    · -- Case `z = 1`: `X ≤ 0` a.s., so `A(X) = 0` and `D(X) = 0`.
      have hpos0 : P.real {ω | 0 < X ω} = 0 := by
        have hset : {ω | 0 < X ω} = {ω | X ω ≤ 0}ᶜ := by ext ω; simp [not_le]
        rw [hset, measureReal_compl (measurableSet_le hX_meas measurable_const)]
        have huniv1 : P.real (univ : Set Ω) = 1 := by simp
        rw [huniv1]
        change 1 - z = 0
        linarith
      have hA0 : A_int P h₀ X = 0 := by
        unfold A_int
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        have hnull : P.real {ω | x < X ω} = 0 := by
          apply le_antisymm _ measureReal_nonneg
          calc P.real {ω | x < X ω} ≤ P.real {ω | 0 < X ω} :=
                measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; exact lt_trans hx hω)
            _ = 0 := hpos0
        rw [hnull, hh₀.zero]
      have hD0' : C_int P h₀ (fun ω => -X ω) = 0 := by
        unfold C_int
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
        have hset : {ω | x < -X ω} = {ω | -x ≤ X ω}ᶜ := by ext ω; simp [not_le]; constructor <;> intro h <;> linarith
        have hnull : P.real {ω | -x ≤ X ω} = 0 := by
          apply le_antisymm _ measureReal_nonneg
          calc P.real {ω | -x ≤ X ω} ≤ P.real {ω | 0 < X ω} :=
                measureReal_mono (fun ω hω => by
                  simp only [mem_ofPred_eq] at hω ⊢; linarith [mem_Iio.mp hx])
            _ = 0 := hpos0
        rw [hset, measureReal_compl (measurableSet_le measurable_const hX_meas), hnull]
        simp [hh₀.one]
      have h1 := A_int_abs_le_add P hh₀ hM hX_meas hX
      have hrhoNeg : rho_h P h₀ (fun ω => -X ω) = A_int P h₀ (fun ω => -X ω) := by
        unfold rho_h; rw [hD0', sub_zero]
      have hle_max : rho_h P h₀ (fun ω => |X ω|) ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        calc rho_h P h₀ (fun ω => |X ω|) ≤ 0 + A_int P h₀ (fun ω => -X ω) := by rw [← hA0]; exact h1
          _ = rho_h P h₀ (fun ω => -X ω) := by rw [zero_add, hrhoNeg]
          _ ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := le_max_right _ _
      have hmax_nn : 0 ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        calc (0 : ℝ) ≤ A_int P h₀ (fun ω => -X ω) :=
              setIntegral_nonneg measurableSet_Ioi fun x _ => hh₀.nonneg (tail_mem_Icc P (fun ω => -X ω) x)
          _ = rho_h P h₀ (fun ω => -X ω) := hrhoNeg.symm
          _ ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := le_max_right _ _
      calc rho_h P h₀ (fun ω => |X ω|) ≤ 1 * max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hc_ge_one hmax_nn
    · -- Main case: `z ∈ (0, 1)`.
      have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hz_mem.1 (Ne.symm hz0),
        lt_of_le_of_ne hz_mem.2 hz1⟩
      have h1z_ioo : 1 - z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz_ioo.2], by linarith [hz_ioo.1]⟩
      set a := dualDistort h₀ z / h₀ z
      set b := dualDistort h₀ (1 - z) / h₀ (1 - z)
      have ha0 : 0 ≤ a := div_nonneg (DualDistort.nonneg hh₀ hz_mem) (hh₀.nonneg hz_mem)
      have hb0 : 0 ≤ b := div_nonneg (DualDistort.nonneg hh₀ ⟨h1z_ioo.1.le, h1z_ioo.2.le⟩)
        (hh₀.nonneg ⟨h1z_ioo.1.le, h1z_ioo.2.le⟩)
      have ha1 : a < 1 := DualDistort.ratio_lt_one hh₀ hne hz_ioo
      have hb1 : b < 1 := DualDistort.ratio_lt_one hh₀ hne h1z_ioo
      have hhz : 0 < h₀ z := lt_trans hz_ioo.1 (hh₀.gt_id_of_ne_id hne hz_ioo)
      have hh1z : 0 < h₀ (1 - z) := lt_trans h1z_ioo.1 (hh₀.gt_id_of_ne_id hne h1z_ioo)
      -- Bound `D ≤ b * A`
      have hD_le : C_int P h₀ (fun ω => -X ω) ≤ b * A_int P h₀ X := by
        rw [C_int_eq_dual_ge P (fun ω => -X ω) hX_meas.neg]
        simp_rw [neg_neg]
        rw [← A_int_ge_eq_A_int P (h := h₀) X, ← integral_const_mul]
        refine setIntegral_mono_on
          (integrableOn_dual_ge P hh₀ hM hX)
          ((integrableOn_A_int_ge P hh₀ hM hX).const_mul b)
          measurableSet_Ioi ?_
        intro x hx
        have ht_le : P.real {ω | x ≤ X ω} ≤ 1 - z := by
          have hset : {ω | 0 < X ω} = {ω | X ω ≤ 0}ᶜ := by ext ω; simp [not_le]
          calc P.real {ω | x ≤ X ω} ≤ P.real {ω | 0 < X ω} :=
                measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; exact lt_of_lt_of_le hx hω)
            _ = 1 - z := by
              rw [hset, measureReal_compl (measurableSet_le hX_meas measurable_const)]; simp [z]
        have hcross := DualDistort.cross_mul_le hh₀ measureReal_nonneg ht_le h1z_ioo.2.le
        show dualDistort h₀ (P.real {ω | x ≤ X ω}) ≤ b * h₀ (P.real {ω | x ≤ X ω})
        simp only [b]
        rw [div_mul_eq_mul_div, le_div_iff₀ hh1z]
        exact hcross
      -- Bound `C ≤ a * B`
      have hC_le : C_int P h₀ X ≤ a * A_int P h₀ (fun ω => -X ω) := by
        rw [C_int_eq_dual_ge P X hX_meas, ← A_int_ge_eq_A_int P (h := h₀) (fun ω => -X ω),
          ← integral_const_mul]
        refine setIntegral_mono_on
          (integrableOn_dual_ge P hh₀ hM (X := fun ω => -X ω) (fun ω => by simpa using hX ω))
          ((integrableOn_A_int_ge P hh₀ hM (X := fun ω => -X ω) (fun ω => by simpa using hX ω)).const_mul a)
          measurableSet_Ioi ?_
        intro x hx
        have ht_le : P.real {ω | x ≤ -X ω} ≤ z :=
          measureReal_mono (fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; linarith [mem_Ioi.mp hx])
        have hcross := DualDistort.cross_mul_le hh₀ measureReal_nonneg ht_le hz_ioo.2.le
        show dualDistort h₀ (P.real {ω | x ≤ -X ω}) ≤ a * h₀ (P.real {ω | x ≤ -X ω})
        simp only [a]
        rw [div_mul_eq_mul_div, le_div_iff₀ hhz]
        exact hcross
      -- Combine via Lemma 3.2 (multiplicative form) and `ratio_bound_half`
      set A := A_int P h₀ X
      set B := A_int P h₀ (fun ω => -X ω)
      have h1ab : 0 < 1 - a * b := by nlinarith
      have hlem := lemma_3_2_mul (A := A) (B := B) ha0 ha1 hb0 hb1
      have hmax_le : max (A - a * B) (B - b * A) ≤
          max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        unfold rho_h
        exact max_le_max (by linarith) (by linarith)
      have hcoef := ratio_bound_half hh₀ hne hz_ioo
      have h2ab_nn : 0 ≤ (2 + a + b) / (1 - a * b) := div_nonneg (by linarith) h1ab.le
      have hAB_le : A + B ≤ ((2 + a + b) / (1 - a * b)) *
          max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        calc A + B ≤ ((2 + a + b) / (1 - a * b)) * max (A - a * B) (B - b * A) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ h1ab]; linarith
          _ ≤ ((2 + a + b) / (1 - a * b)) * max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) :=
              mul_le_mul_of_nonneg_left hmax_le h2ab_nn
      have hmax_nn : 0 ≤ max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        have hsum_nn : 0 ≤ A + B := add_nonneg
          (setIntegral_nonneg measurableSet_Ioi fun x _ => hh₀.nonneg (tail_mem_Icc P X x))
          (setIntegral_nonneg measurableSet_Ioi fun x _ => hh₀.nonneg (tail_mem_Icc P (fun ω => -X ω) x))
        have : 0 ≤ (2 + a + b) * max (A - a * B) (B - b * A) := le_trans (mul_nonneg h1ab.le hsum_nn) hlem
        have : 0 ≤ max (A - a * B) (B - b * A) := nonneg_of_mul_nonneg_right this (by linarith)
        exact le_trans this hmax_le
      calc rho_h P h₀ (fun ω => |X ω|) ≤ A + B := A_int_abs_le_add P hh₀ hM hX_meas hX
        _ ≤ ((2 + a + b) / (1 - a * b)) * max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := hAB_le
        _ ≤ ((h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
              max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) :=
            mul_le_mul_of_nonneg_right hcoef hmax_nn

/-! ## Section 5: Main Theorem (Huang and Wang, Remark A.6) -/

/-- **Main Theorem (Huang & Wang 2026, Remark A.6, YES):**
For any probability space `(Ω, m, P)`, any nonempty set `H` of concave distortion functions
containing at least one `h₀ ∈ H` that is not the identity on `[0, 1]`, and every bounded
measurable `X : Ω → ℝ`,

  `ρ(|X|) ≤ (2 + (h₀(1/2) + 1/2) / (h₀(1/2) - 1/2)) * max (ρ(X)) (ρ(-X))`.
-/
theorem huang_wang_remark_A6_yes [IsProbabilityMeasure P]
    {H : Set (ℝ → ℝ)} (hH_nonempty : H.Nonempty) (hH : ∀ h ∈ H, ConcaveDistort h)
    {h₀ : ℝ → ℝ} (hh₀_mem : h₀ ∈ H) (hne : ∃ t ∈ Icc (0 : ℝ) 1, h₀ t ≠ t)
    {X : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hX_meas : Measurable X) (hX : ∀ ω, |X ω| ≤ M) :
    rho_Kusuoka P H (fun ω => |X ω|) ≤
      (2 + (h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
        max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) := by
  have hh₀ := hH h₀ hh₀_mem
  have hbdd_X := rho_h_bddAbove P hH hM hX
  have hbdd_negX := rho_h_bddAbove P hH hM (X := fun ω => -X ω) (fun ω => by simpa using hX ω)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hc_nn : 0 ≤ (h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2) := by
    have := hh₀.gt_id_of_ne_id hne hhalf
    exact div_nonneg (by linarith) (by linarith)
  refine csSup_le (hH_nonempty.image _) ?_
  rintro _ ⟨h, hh_mem, rfl⟩
  have hh := hH h hh_mem
  have h_le_X : rho_h P h X ≤ rho_Kusuoka P H X := le_csSup hbdd_X ⟨h, hh_mem, rfl⟩
  have h_le_negX : rho_h P h (fun ω => -X ω) ≤ rho_Kusuoka P H (fun ω => -X ω) :=
    le_csSup hbdd_negX ⟨h, hh_mem, rfl⟩
  have h0_le_X : rho_h P h₀ X ≤ rho_Kusuoka P H X := le_csSup hbdd_X ⟨h₀, hh₀_mem, rfl⟩
  have h0_le_negX : rho_h P h₀ (fun ω => -X ω) ≤ rho_Kusuoka P H (fun ω => -X ω) :=
    le_csSup hbdd_negX ⟨h₀, hh₀_mem, rfl⟩
  calc rho_h P h (fun ω => |X ω|)
      ≤ A_int P h X + A_int P h (fun ω => -X ω) := A_int_abs_le_add P hh hM hX_meas hX
    _ = rho_h P h X + rho_h P h (fun ω => -X ω) + C_int P h X + C_int P h (fun ω => -X ω) := by
        unfold rho_h; ring
    _ ≤ 2 * max (rho_h P h X) (rho_h P h (fun ω => -X ω)) +
          (A_int P id (fun ω => -X ω) + A_int P id X) := by
        have hC1 := C_int_le_A_id_neg P hh hM hX_meas hX
        have hC2 := C_int_le_A_id_neg P hh hM hX_meas.neg (X := fun ω => -X ω) (fun ω => by simpa using hX ω)
        have hnegneg : (fun ω => - -X ω) = X := by ext ω; ring
        rw [hnegneg] at hC2
        have hu1 : rho_h P h X ≤ max (rho_h P h X) (rho_h P h (fun ω => -X ω)) := le_max_left _ _
        have hu2 : rho_h P h (fun ω => -X ω) ≤ max (rho_h P h X) (rho_h P h (fun ω => -X ω)) := le_max_right _ _
        linarith
    _ = 2 * max (rho_h P h X) (rho_h P h (fun ω => -X ω)) + A_int P id (fun ω => |X ω|) := by
        rw [add_comm (A_int P id (fun ω => -X ω)) (A_int P id X), expect_abs_eq P hM hX_meas hX]
    _ ≤ 2 * max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) +
          rho_h P h₀ (fun ω => |X ω|) := by
        have hm := max_le_max h_le_X h_le_negX
        have he := A_int_id_abs_le_rho_abs P hh₀ hM hX_meas hX
        linarith
    _ ≤ 2 * max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) +
          ((h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
            max (rho_h P h₀ X) (rho_h P h₀ (fun ω => -X ω)) := by
        linarith [theorem_3_1_single P hh₀ hne hM hX_meas hX]
    _ ≤ 2 * max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) +
          ((h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
            max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) := by
        have hm0 := max_le_max h0_le_X h0_le_negX
        linarith [mul_le_mul_of_nonneg_left hm0 hc_nn]
    _ = (2 + (h₀ (1 / 2) + 1 / 2) / (h₀ (1 / 2) - 1 / 2)) *
          max (rho_Kusuoka P H X) (rho_Kusuoka P H (fun ω => -X ω)) := by ring

end RiskMeasures

/-! ## Section 6: Concrete non-vacuity instance with an infinite `H` -/

/-- `h₀(t) = min (2t) 1` (Expected Shortfall at level `1/2`). -/
def esHalf (t : ℝ) : ℝ := min (2 * t) 1

lemma esHalf_concaveDistort : ConcaveDistort esHalf := by
  refine ⟨by norm_num [esHalf], by norm_num [esHalf], ?_, ?_⟩
  · intro x _ y _ hxy
    exact min_le_min_right 1 (by linarith)
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x _ y _ a b ha hb hab
    unfold esHalf
    simp only [smul_eq_mul]
    refine le_min ?_ ?_
    · have h1 : min (2 * x) 1 ≤ 2 * x := min_le_left _ _
      have h2 : min (2 * y) 1 ≤ 2 * y := min_le_left _ _
      nlinarith
    · have h1 : min (2 * x) 1 ≤ 1 := min_le_right _ _
      have h2 : min (2 * y) 1 ≤ 1 := min_le_right _ _
      nlinarith

/-- Countably infinite family `h_n(t) = (1 - 1/(n+1)) * t + (1/(n+1)) * min (2t) 1`. -/
def infFamilyFun (n : ℕ) (t : ℝ) : ℝ :=
  (1 - 1 / ((n : ℝ) + 1)) * t + (1 / ((n : ℝ) + 1)) * esHalf t

lemma infFamilyFun_concaveDistort (n : ℕ) : ConcaveDistort (infFamilyFun n) := by
  set α := 1 / ((n : ℝ) + 1)
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h1α_nn : 0 ≤ 1 - α := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [infFamilyFun, esHalf]
  · simp [infFamilyFun, esHalf]
  · intro x hx y hy hxy
    unfold infFamilyFun
    have he := esHalf_concaveDistort.mono hx hy hxy
    nlinarith
  · refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    unfold infFamilyFun
    simp only [smul_eq_mul]
    have he := esHalf_concaveDistort.concave.2 hx hy ha hb hab
    simp only [smul_eq_mul] at he
    nlinarith

def infFamily : Set (ℝ → ℝ) := Set.range infFamilyFun

lemma infFamily_infinite : infFamily.Infinite := by
  have hinj : Function.Injective infFamilyFun := by
    intro m n hmn
    have heval := congr_fun hmn (1 / 2)
    simp only [infFamilyFun, esHalf] at heval
    norm_num at heval
    have h1 : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h1
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  exact Set.infinite_range_of_injective hinj

/-- Concrete witness: fair coin on `Bool`, infinite Kusuoka set `infFamily`,
`h₀ = esHalf = infFamilyFun 0`, `X = ±1`, yielding explicit bound `s_ρ ≤ 5`. -/
theorem nonvacuity_infinite_family :
    let P : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let X : Bool → ℝ := fun b => if b then 1 else -1
    IsProbabilityMeasure P ∧
    infFamily.Infinite ∧
    (∀ h ∈ infFamily, ConcaveDistort h) ∧
    esHalf ∈ infFamily ∧
    (∃ t ∈ Icc (0 : ℝ) 1, esHalf t ≠ t) ∧
    rho_Kusuoka P infFamily (fun b => |X b|) ≤
      5 * max (rho_Kusuoka P infFamily X) (rho_Kusuoka P infFamily (fun b => -X b)) := by
  intro P X
  have hP : IsProbabilityMeasure P := by
    constructor
    simp [P]
    exact ENNReal.inv_two_add_inv_two
  have hmem0 : esHalf ∈ infFamily := by
    refine ⟨0, ?_⟩
    ext t; simp [infFamilyFun]
  have hne : ∃ t ∈ Icc (0 : ℝ) 1, esHalf t ≠ t :=
    ⟨1 / 2, by norm_num, by norm_num [esHalf]⟩
  have hall : ∀ h ∈ infFamily, ConcaveDistort h := by
    rintro _ ⟨n, rfl⟩
    exact infFamilyFun_concaveDistort n
  have hX_meas : Measurable X := measurable_of_finite X
  have hX_bd : ∀ b, |X b| ≤ 1 := by intro b; cases b <;> norm_num [X]
  have hmain := huang_wang_remark_A6_yes P ⟨esHalf, hmem0⟩ hall hmem0 hne
    (by norm_num) hX_meas hX_bd
  have hconst : (2 + (esHalf (1 / 2) + 1 / 2) / (esHalf (1 / 2) - 1 / 2)) = 5 := by
    norm_num [esHalf]
  rw [hconst] at hmain
  exact ⟨hP, infFamily_infinite, hall, hmem0, hne, hmain⟩

#print axioms huang_wang_remark_A6_yes
#print axioms nonvacuity_infinite_family

end HuangWang2026
