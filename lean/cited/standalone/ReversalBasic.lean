import Mathlib

/-!
# Disclosure reversal: the efficiency factors f_n and the limit f_1 → 1/3

Model inputs (from `tiimi/julkaisu/bet/reversal/reversal.py`, see README.md):
with q = exp(-νΔ) ∈ (0,1), the root r_n ∈ (0,1) of
  (n+1) r - 1 = q r^{3/2} (1 + (n-1) r)
and f_n = (1-q)/(1-q r_n), f_0 = 1.  We work in t = √r ∈ (0,1), r = t².
-/

namespace Fama.New20.Reversal

open Filter Topology Set

/-- Root equation of `reversal.py` (`Mk.r`) in the variable `t = √r`. -/
def RootEq (n : ℕ) (q t : ℝ) : Prop :=
  ((n : ℝ) + 1) * t ^ 2 - 1 = q * t ^ 3 * (1 + ((n : ℝ) - 1) * t ^ 2)

/-- `f_n = (1-q)/(1-q r_n)` with `r_n = t²` (`Mk.f`, n ≥ 1). -/
noncomputable def fCoef (q t : ℝ) : ℝ := (1 - q) / (1 - q * t ^ 2)

/-- The one-buyer closed form in `t`. -/
noncomputable def phi1 (t : ℝ) : ℝ := (1 + t - t ^ 2) / (t ^ 2 * (1 + 2 * t))

lemma one_sub_mul_pos {q t : ℝ} (_hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < 1 - q * t ^ 2 := by
  have : t ^ 2 < 1 := by nlinarith
  nlinarith [mul_pos _hq0 (pow_pos ht0 2)]

/-- Closed form of `f_1` at the root. -/
lemma f1_closed {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : RootEq 1 q t) : fCoef q t = phi1 t := by
  have h' : 2 * t ^ 2 - 1 = q * t ^ 3 := by
    unfold RootEq at h; norm_num at h; linarith
  have hd := one_sub_mul_pos hq0 hq1 ht0 ht1
  unfold fCoef phi1
  rw [div_eq_div_iff hd.ne' (by positivity)]
  linear_combination (-(1 + t)) * (-h')

/-- Existence and uniqueness of the one-buyer root `r_1 = t²` (the bisection in `Mk.r`). -/
lemma exists_unique_root1 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃! t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧ RootEq 1 q t := by
  have hcont : ContinuousOn (fun t : ℝ => 2 * t ^ 2 - 1 - q * t ^ 3) (Icc (7 / 10) 1) := by
    fun_prop
  have hz : (0 : ℝ) ∈ Icc ((fun t : ℝ => 2 * t ^ 2 - 1 - q * t ^ 3) (7 / 10))
      ((fun t : ℝ => 2 * t ^ 2 - 1 - q * t ^ 3) 1) := by
    constructor <;> simp only <;> nlinarith
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (by norm_num) hcont hz
  have ht1 : t ≠ 1 := by
    rintro rfl; simp only at hzero; linarith
  refine ⟨t, ⟨⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht1⟩, ?_⟩, ?_⟩
  · unfold RootEq; simp only at hzero; norm_num; linarith
  · rintro u ⟨⟨hu0, hu1⟩, hu⟩
    have hu' : 2 * u ^ 2 - 1 = q * u ^ 3 := by
      unfold RootEq at hu; norm_num at hu; linarith
    have ht' : 2 * t ^ 2 - 1 = q * t ^ 3 := by simp only at hzero; linarith
    have ht0 : 0 < t := by linarith [ht.1]
    -- (t-u)(t²+tu+u²-2t²u²)·q-free identity: eliminate q
    have key : (t - u) * (t ^ 2 + t * u + u ^ 2 - 2 * t ^ 2 * u ^ 2) = 0 := by
      have e1 : (2 * t ^ 2 - 1) * u ^ 3 = q * t ^ 3 * u ^ 3 := by rw [ht']
      have e2 : (2 * u ^ 2 - 1) * t ^ 3 = q * u ^ 3 * t ^ 3 := by rw [hu']
      nlinarith [e1, e2]
    have hpos : 0 < t ^ 2 + t * u + u ^ 2 - 2 * t ^ 2 * u ^ 2 := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.2]
      have a : t ^ 2 * u ^ 2 ≤ t ^ 2 := by simpa using mul_le_mul_of_nonneg_left hu2 (sq_nonneg t)
      have b : t ^ 2 * u ^ 2 ≤ u ^ 2 := by simpa using mul_le_mul_of_nonneg_right ht2 (sq_nonneg u)
      nlinarith [mul_pos ht0 hu0]
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · linarith

/-- The key squeeze: at a one-buyer root, `1 - t ≤ 1 - q`. -/
lemma one_sub_t_le {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : RootEq 1 q t) : 1 - t ≤ 1 - q := by
  have h' : 2 * t ^ 2 - 1 = q * t ^ 3 := by
    unfold RootEq at h; norm_num at h; linarith
  have h3 : t ^ 3 ≤ 1 := by nlinarith [pow_pos ht0 3, pow_pos ht0 2]
  have : (1 - q) * t ^ 3 = (1 - t) * (1 + t - t ^ 2) := by linear_combination h'
  have h4 : 1 ≤ 1 + t - t ^ 2 := by nlinarith
  have h5 : 0 ≤ 1 - q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 h5, mul_le_mul_of_nonneg_left h4 (by linarith : (0:ℝ) ≤ 1 - t)]

theorem phi1_at_one : phi1 1 = 1 / 3 := by unfold phi1; norm_num

lemma phi1_continuousAt : ContinuousAt phi1 1 := by
  unfold phi1
  have h1 : Continuous (fun t : ℝ => 1 + t - t ^ 2) := by fun_prop
  have h2 : Continuous (fun t : ℝ => t ^ 2 * (1 + 2 * t)) := by fun_prop
  exact ContinuousAt.div h1.continuousAt h2.continuousAt (by show (1:ℝ) ^ 2 * (1 + 2 * 1) ≠ 0; norm_num)

/-- **f_1 → 1/3.** For any family of one-buyer roots `t q ∈ (0,1)`, `f_1(q) → 1/3` as `q ↑ 1`. -/
theorem f1_tendsto (t : ℝ → ℝ)
    (ht : ∀ q ∈ Ioo (0 : ℝ) 1, t q ∈ Ioo (0 : ℝ) 1 ∧ RootEq 1 q (t q)) :
    Tendsto (fun q => fCoef q (t q)) (𝓝[<] 1) (𝓝 (1 / 3)) := by
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have ht1 : Tendsto t (𝓝[<] 1) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun q : ℝ => q) ?_ tendsto_const_nhds ?_ ?_
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝 1))
    · filter_upwards [hev] with q hq
      have := one_sub_t_le hq.1 hq.2 (ht q hq).1.1 (ht q hq).1.2 (ht q hq).2
      linarith
    · filter_upwards [hev] with q hq
      exact le_of_lt (ht q hq).1.2
  have hcomp : Tendsto (fun q => phi1 (t q)) (𝓝[<] 1) (𝓝 (1 / 3)) := by
    have := phi1_continuousAt.tendsto.comp ht1
    rwa [phi1_at_one] at this
  refine hcomp.congr' ?_
  filter_upwards [hev] with q hq
  exact (f1_closed hq.1 hq.2 (ht q hq).1.1 (ht q hq).1.2 (ht q hq).2).symm

/-- Two-buyer roots stay away from 1: `t < 4/5` (so `r_2 < 0.64`), for all `q ≤ 1`. -/
lemma root2_lt {q t : ℝ} (_hq0 : 0 < q) (hq1 : q ≤ 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : RootEq 2 q t) : t < 4 / 5 := by
  have h' : 3 * t ^ 2 - 1 = q * t ^ 3 * (1 + t ^ 2) := by
    unfold RootEq at h; norm_num at h; linarith
  by_contra hc
  rw [not_lt] at hc
  have hfac : 0 < t ^ 4 + t ^ 3 + 2 * t ^ 2 - t - 1 := by nlinarith [pow_pos ht0 3, pow_pos ht0 2]
  have hneg : t ^ 5 + t ^ 3 - 3 * t ^ 2 + 1 < 0 := by
    have : t ^ 5 + t ^ 3 - 3 * t ^ 2 + 1 = (t - 1) * (t ^ 4 + t ^ 3 + 2 * t ^ 2 - t - 1) := by ring
    rw [this]; nlinarith
  have hle : q * t ^ 3 * (1 + t ^ 2) ≤ t ^ 3 * (1 + t ^ 2) := by
    have : 0 ≤ t ^ 3 * (1 + t ^ 2) := by positivity
    nlinarith
  nlinarith

/-- `0 ≤ f_2 ≤ (25/9)(1-q)`: `f_2 = O(Δ)`. -/
lemma f2_bound {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : RootEq 2 q t) : 0 ≤ fCoef q t ∧ fCoef q t ≤ 25 / 9 * (1 - q) := by
  have h4 := root2_lt hq0 hq1.le ht0 ht1 h
  have hd := one_sub_mul_pos hq0 hq1 ht0 ht1
  have hd2 : 9 / 25 ≤ 1 - q * t ^ 2 := by nlinarith [mul_pos hq0 (pow_pos ht0 2)]
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  unfold fCoef
  rw [div_le_iff₀ hd]
  nlinarith

/-- **f_2 → 0** (indeed linearly in `1-q`). -/
theorem f2_tendsto (t : ℝ → ℝ)
    (ht : ∀ q ∈ Ioo (0 : ℝ) 1, t q ∈ Ioo (0 : ℝ) 1 ∧ RootEq 2 q (t q)) :
    Tendsto (fun q => fCoef q (t q)) (𝓝[<] 1) (𝓝 0) := by
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ), q ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hup : Tendsto (fun q : ℝ => 25 / 9 * (1 - q)) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => 25 / 9 * (1 - q)) (𝓝 1) (𝓝 (25 / 9 * (1 - 1))) := by
      apply Continuous.tendsto; fun_prop
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hev] with q hq
    exact (f2_bound hq.1 hq.2 (ht q hq).1.1 (ht q hq).1.2 (ht q hq).2).1
  · filter_upwards [hev] with q hq
    exact (f2_bound hq.1 hq.2 (ht q hq).1.1 (ht q hq).1.2 (ht q hq).2).2

end Fama.New20.Reversal
