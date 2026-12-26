import KV.ExistWL

/-!
# The solution of (W) at `+∞`: limit of `w / E` in the three cases `γ > K`, `γ = K`, `γ < K`
-/

open Filter Topology Set

namespace KV
namespace Params
variable {p : Params} {X w v : ℝ → ℝ}

lemma dr_pos : 0 < p.ρ - p.r := sub_pos.mpr p.r_lt_ρ

/-- `ch` at `b(+∞)` in terms of the root `K` of `G`. -/
lemma ch_binf {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (m : ℝ) :
    p.ch p.binf m = (m - 1 / K) * (p.binf * m + p.r * K) := by
  have hd := p.dr_pos.ne'
  have h1 := p.α_pos.ne'; have h2 := p.S_pos.ne'
  have key : p.binf * (1 - K) - (p.ρ - p.r) * K - p.r * K ^ 2 = 0 := by
    have : p.binf * (1 - K) - (p.ρ - p.r) * K - p.r * K ^ 2 = p.binf * p.G K := by
      unfold G z binf; field_simp; ring
    rw [this, hG, mul_zero]
  have hK' := hK.ne'
  unfold ch
  field_simp
  linear_combination m * key

lemma ch_binf_neg {K m : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hm : 0 < m) (h : m < 1 / K) :
    p.ch p.binf m < 0 := by
  rw [ch_binf hK hG]
  have := p.binf_pos; have := p.r_pos
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

lemma ch_binf_pos {K m : ℝ} (hK : 0 < K) (hG : p.G K = 0) (h : 1 / K < m) :
    0 < p.ch p.binf m := by
  rw [ch_binf hK hG]
  have := p.binf_pos; have := p.r_pos
  have : 0 < m := (one_div_pos.mpr hK).trans h
  exact mul_pos (by linarith) (by positivity)

lemma ch_binf_gamma : p.ch p.binf (1 / p.γ) = -p.Q0 := by
  have := p.γ_pos.ne'; unfold ch binf Q0; field_simp; ring

/-- `ch` at smaller `b`. -/
lemma ch_le {b m : ℝ} (hb : b ≤ p.binf) (hm : 1 ≤ m) : p.ch b m ≤ p.ch p.binf m := by
  unfold ch
  have : 0 ≤ m ^ 2 - m := by nlinarith
  nlinarith

lemma ch_neg {K b m : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hb0 : 0 < b) (hb : b ≤ p.binf) (hm : 0 < m)
    (h : m < 1 / K) : p.ch b m < 0 := by
  rcases le_total 1 m with h1 | h1
  · exact (ch_le hb h1).trans_lt (ch_binf_neg hK hG hm h)
  · have := p.dr_pos; have := p.r_pos
    have h2 : b * (m ^ 2 - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0.le (by nlinarith)
    have h3 : 0 < (p.ρ - p.r) * m := by positivity
    unfold ch; linarith

/-- The positive root of `G` exists and is below 1. -/
lemma exists_K (p : Params) : ∃ K, 0 < K ∧ K < 1 ∧ p.G K = 0 := by
  have hz : 0 < p.z := by
    have := p.dr_pos; have := p.α_pos; have := p.S_pos; unfold z; positivity
  have hd := p.dr_pos; have hr := p.r_pos
  have hcont : ContinuousOn p.G (Icc 0 1) := by unfold G; fun_prop
  have h0 : p.G 0 = 1 := by unfold G; ring
  have h1 : p.G 1 < 0 := by
    have : 0 < 1 / p.z * (p.r * 1 / (p.ρ - p.r) + 1) := by positivity
    unfold G; linarith
  obtain ⟨K, hK, hG⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont
    (show (0:ℝ) ∈ Icc (p.G 1) (p.G 0) from ⟨h1.le, by rw [h0]; exact zero_le_one⟩)
  refine ⟨K, lt_of_le_of_ne hK.1 ?_, lt_of_le_of_ne hK.2 ?_, hG⟩
  · rintro rfl; rw [h0] at hG; exact one_ne_zero hG
  · rintro rfl; exact h1.ne hG

lemma Tfun_eq (y : ℝ) : p.Tfun w y = Real.exp (1 / p.γ * y) * w y := by
  unfold Tfun; congr 2; ring

lemma ch_tendsto (hX : p.IsX X) (m : ℝ) :
    Tendsto (fun y => p.ch (p.bfun X y) m) atTop (𝓝 (p.ch p.binf m)) := by
  unfold ch
  exact ((hX.b_top.mul_const _).sub_const _).sub_const _

lemma ex_shift (c m Y : ℝ) : c * Real.exp (m * Y) * Real.exp (-m * Y) = c := by
  rw [mul_assoc, ← Real.exp_add, show m * Y + -m * Y = 0 by ring, Real.exp_zero, mul_one]

namespace WSol
variable (hX : p.IsX X) (h : p.WSol X w v)
include h

lemma end_top {A m B n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    EndNonneg (fun y => E3 A m B n 0 1 y - w y) atTop ∧
    EndNonneg (fun y => w y - E3 A m B n 0 1 y) atTop := by
  have h1 : Tendsto (E3 A m B n 0 1) atTop (𝓝 0) := by
    have := (((exp_top hm).const_mul A).add ((exp_top hn).const_mul B)).add
      ((exp_top one_pos).const_mul 0)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun y => ?_
    unfold E3; ring
  have h2 := h.top
  constructor
  · exact .of_tendsto (by simpa using h1.sub h2)
  · exact .of_tendsto (by simpa using h2.sub h1)

include hX

/-- `e^y w → 0` at `+∞` when `γ < 1`. -/
theorem Wt_top (hγ1 : p.γ < 1) : Tendsto (Wtfun w) atTop (𝓝 0) := by
  obtain ⟨K, hK, hK1, hG⟩ := p.exists_K
  have hγ := p.γ_pos
  have g1 : 1 < 1 / p.γ := by rw [lt_div_iff₀ hγ]; linarith
  have g2 : 1 < 1 / K := by rw [lt_div_iff₀ hK]; linarith
  obtain ⟨μ, m1, m2⟩ := _root_.exists_between (lt_min g1 g2)
  have m3 := lt_min_iff.mp m2
  have hμ : 0 < μ := by linarith
  have hc := ch_binf_neg hK hG hμ m3.2
  set c := -p.ch p.binf μ with hcdef
  have hc0 : 0 < c := by linarith
  set C := 1 / c + w 0 with hC
  have hC0 : 0 < C := add_pos_of_pos_of_nonneg (by positivity) (h.nonneg 0)
  have key := le_E3_Ici hX h.sol (A := C) (m := μ) (B := 0) (n := 1) (C := 0) (l := 1) (a := 0)
    (fun y hy => by
      have e1 : p.ch (p.bfun X y) μ ≤ -c := by
        rw [hcdef, neg_neg]; exact ch_le (hX.b_lt y).le m1.le
      have e2 : p.Esrc y ≤ Real.exp (-μ * y) := by
        rw [Esrc_eq]; exact Real.exp_le_exp.mpr (by have : 0 < y := hy; nlinarith)
      have e3 := Real.exp_pos (-μ * y)
      have e4 : 1 ≤ C * c := by
        have : 1 / c * c = 1 := by field_simp
        rw [hC, add_mul, this]; have := mul_nonneg (h.nonneg 0) hc0.le; linarith
      have e5 : C * Real.exp (-μ * y) * p.ch (p.bfun X y) μ ≤ C * Real.exp (-μ * y) * (-c) := by
        gcongr
      have e6 : 1 * Real.exp (-μ * y) ≤ C * c * Real.exp (-μ * y) := by gcongr
      simp only [zero_mul, add_zero]
      linarith)
    (by unfold E3; simp only [mul_zero, Real.exp_zero, mul_one, add_zero]
        rw [hC]; have : 0 < 1 / c := by positivity
        linarith)
    (h.end_top hμ one_pos).1
  refine squeeze_zero' (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos y).le (h.nonneg y))
    ((eventually_ge_atTop 0).mono fun y hy => ?_)
    (show Tendsto (fun y => C * Real.exp (-(μ - 1) * y)) atTop (𝓝 0) by
      have := (exp_top (show 0 < μ - 1 by linarith)).const_mul C
      rwa [mul_zero] at this)
  have := key y hy
  unfold E3 at this
  simp only [zero_mul, add_zero] at this
  calc Wtfun w y ≤ Real.exp y * (C * Real.exp (-μ * y)) :=
        mul_le_mul_of_nonneg_left this (Real.exp_pos y).le
    _ = C * Real.exp (-(μ - 1) * y) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

theorem T_top_large {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hKγ : K < p.γ) :
    0 < p.Q0 ∧ Tendsto (p.Tfun w) atTop (𝓝 (1 / p.Q0)) := by
  have hγ := p.γ_pos
  have g : 1 / p.γ < 1 / K := one_div_lt_one_div_of_lt hK hKγ
  have gp : 0 < 1 / p.γ := by positivity
  have hQ : 0 < p.Q0 := by
    have := ch_binf_neg hK hG gp g
    rw [ch_binf_gamma] at this; linarith
  refine ⟨hQ, ?_⟩
  obtain ⟨μ, m1, m2⟩ := _root_.exists_between g
  have hμ : 0 < μ := gp.trans m1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- slack `η`
  set η := ε / 2 with hη
  have hη0 : 0 < η := by positivity
  have l1 := ((ch_tendsto hX (1 / p.γ)).mul_const (1 / p.Q0 + η)).add_const 1
  have l2 := ((ch_tendsto hX (1 / p.γ)).mul_const (1 / p.Q0 - η)).add_const 1
  rw [ch_binf_gamma] at l1 l2
  have n1 : -p.Q0 * (1 / p.Q0 + η) + 1 < 0 := by
    have : -p.Q0 * (1 / p.Q0 + η) + 1 = -(p.Q0 * η) := by field_simp; ring
    rw [this]; linarith [mul_pos hQ hη0]
  have n2 : 0 < -p.Q0 * (1 / p.Q0 - η) + 1 := by
    have : -p.Q0 * (1 / p.Q0 - η) + 1 = p.Q0 * η := by field_simp; ring
    rw [this]; exact mul_pos hQ hη0
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((l1.eventually (gt_mem_nhds n1)).and
    (l2.eventually (lt_mem_nhds n2)))
  set c := w Y + |1 / p.Q0 - η| * p.Esrc Y with hc
  have hc0 : 0 ≤ c := add_nonneg (h.nonneg Y) (mul_nonneg (abs_nonneg _) (p.Esrc_pos Y).le)
  set C := c * Real.exp (μ * Y) with hC
  have hCY : C * Real.exp (-μ * Y) = c := ex_shift c μ Y
  have hC0 : 0 ≤ C := by positivity
  have t : ∀ y, C * Real.exp (-μ * y) * p.ch (p.bfun X y) μ ≤ 0 := fun y =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (ch_neg hK hG (hX.b_pos y) (hX.b_lt y).le hμ m2).le
  have ub := le_E3_Ici hX h.sol (A := 1 / p.Q0 + η) (m := 1 / p.γ) (B := C) (n := μ) (C := 0)
    (l := 1) (a := Y) (fun y hy => by
      have e1 := (hY y (le_of_lt hy)).1
      have e2 := mul_nonpos_of_nonneg_of_nonpos (p.Esrc_pos y).le e1.le
      have := t y
      rw [← Esrc_eq]; linarith)
    (by have : 0 ≤ (1 / p.Q0 + η) * p.Esrc Y := mul_nonneg (by positivity) (p.Esrc_pos Y).le
        have h3 : 0 ≤ |1 / p.Q0 - η| * p.Esrc Y := mul_nonneg (abs_nonneg _) (p.Esrc_pos Y).le
        unfold E3; rw [← Esrc_eq, hCY, hc]; linarith)
    (h.end_top gp hμ).1
  have lb := E3_le_Ici hX h.sol (A := 1 / p.Q0 - η) (m := 1 / p.γ) (B := -C) (n := μ) (C := 0)
    (l := 1) (a := Y) (fun y hy => by
      have e1 := (hY y (le_of_lt hy)).2
      have e2 := mul_nonneg (p.Esrc_pos y).le e1.le
      have := t y
      rw [← Esrc_eq]; linarith)
    (by have : (1 / p.Q0 - η) * p.Esrc Y ≤ |1 / p.Q0 - η| * p.Esrc Y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (p.Esrc_pos Y).le
        have := h.nonneg Y
        unfold E3; rw [← Esrc_eq, neg_mul, hCY, hc]; linarith)
    (h.end_top gp hμ).2
  have l3 := (exp_top (show 0 < μ - 1 / p.γ by linarith)).const_mul C
  rw [mul_zero] at l3
  obtain ⟨Y', hY'⟩ := eventually_atTop.mp (l3.eventually (gt_mem_nhds hη0))
  refine ⟨max Y Y', fun y hy => ?_⟩
  have u := ub y ((le_max_left _ _).trans hy)
  have l := lb y ((le_max_left _ _).trans hy)
  have s := hY' y ((le_max_right _ _).trans hy)
  have hE := Real.exp_pos (1 / p.γ * y)
  have e1 : Real.exp (1 / p.γ * y) * Real.exp (-(1 / p.γ) * y) = 1 := by
    rw [← Real.exp_add, show 1 / p.γ * y + -(1 / p.γ) * y = 0 by ring, Real.exp_zero]
  have e2 : Real.exp (1 / p.γ * y) * Real.exp (-μ * y) = Real.exp (-(μ - 1 / p.γ) * y) := by
    rw [← Real.exp_add]; congr 1; ring
  have u2 := mul_le_mul_of_nonneg_left u hE.le
  have l4 := mul_le_mul_of_nonneg_left l hE.le
  have eu : Real.exp (1 / p.γ * y) * E3 (1 / p.Q0 + η) (1 / p.γ) C μ 0 1 y
      = (1 / p.Q0 + η) + C * Real.exp (-(μ - 1 / p.γ) * y) := by
    unfold E3; linear_combination (1 / p.Q0 + η) * e1 + C * e2
  have el : Real.exp (1 / p.γ * y) * E3 (1 / p.Q0 - η) (1 / p.γ) (-C) μ 0 1 y
      = (1 / p.Q0 - η) - C * Real.exp (-(μ - 1 / p.γ) * y) := by
    unfold E3; linear_combination (1 / p.Q0 - η) * e1 - C * e2
  rw [eu, ← Tfun_eq] at u2
  rw [el, ← Tfun_eq] at l4
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem T_top_le {K : ℝ} (hK : 0 < K) (hG : p.G K = 0) (hKγ : p.γ ≤ K) :
    p.Q0 ≤ 0 ∧ Tendsto (p.Tfun w) atTop atTop := by
  have hγ := p.γ_pos
  have gp : 0 < 1 / p.γ := by positivity
  have hK1 : K < 1 := by
    by_contra hn; push Not at hn
    have h1 := p.binf_pos; have h2 := p.dr_pos; have h3 := p.r_pos
    have := ch_binf hK hG 1
    unfold ch at this
    have h4 : 1 / K ≤ 1 := by rw [div_le_one hK]; exact hn
    have : 0 ≤ (1 - 1 / K) * (p.binf * 1 + p.r * K) := mul_nonneg (by linarith) (by positivity)
    linarith
  have k1 : 1 < 1 / K := by rw [lt_div_iff₀ hK]; linarith
  rcases eq_or_lt_of_le hKγ with he | hlt
  · -- resonance
    have hQ : p.Q0 = 0 := by
      have := ch_binf hK hG (1 / p.γ)
      rw [ch_binf_gamma, he, sub_self, zero_mul] at this; linarith
    refine ⟨hQ.le, ?_⟩
    rw [tendsto_atTop]
    intro M₀
    set M := max M₀ 1 with hM
    have hM0 : 0 < M := lt_max_of_lt_right one_pos
    -- `μ` slightly above `1/γ`
    have hcont : Tendsto (fun m => p.ch p.binf m) (𝓝[>] (1 / p.γ)) (𝓝 0) := by
      have h1 : Continuous fun m => p.ch p.binf m := by unfold ch; fun_prop
      have h2 := h1.tendsto (1 / p.γ)
      rw [ch_binf_gamma, hQ, neg_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨μ, hμ1, hμ2⟩ := ((hcont.eventually (gt_mem_nhds
      (show (0:ℝ) < 1 / (4 * M) by positivity))).and self_mem_nhdsWithin).exists
    have hμ2 : 1 / p.γ < μ := hμ2
    have hμ : 0 < μ := gp.trans hμ2
    have hμ3 : 1 ≤ μ := by rw [he] at hμ2; linarith
    have l1 := (ch_tendsto hX (1 / p.γ)).mul_const (2 * M)
    rw [ch_binf_gamma, hQ, neg_zero, zero_mul] at l1
    obtain ⟨Y, hY⟩ := eventually_atTop.mp (l1.eventually (lt_mem_nhds
      (show (-(1/2) : ℝ) < 0 by norm_num)))
    set C := 2 * M * p.Esrc Y * Real.exp (μ * Y) with hC
    have hC0 : 0 < C := by have := p.Esrc_pos Y; positivity
    have hCE : ∀ y ≥ Y, C * Real.exp (-μ * y) ≤ 2 * M * p.Esrc y := by
      intro y hy
      rw [hC, Esrc_eq, Esrc_eq, mul_assoc, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      have : -(1 / p.γ) * Y + (μ * Y + -μ * y) ≤ -(1 / p.γ) * y := by nlinarith
      have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr this) (show 0 ≤ 2 * M by positivity)
      linarith
    have lb := E3_le_Ici hX h.sol (A := 2 * M) (m := 1 / p.γ) (B := -C) (n := μ) (C := 0)
      (l := 1) (a := Y) (fun y hy => by
        have e1 := hY y (le_of_lt hy)
        have hE := p.Esrc_pos y
        have e2 : p.ch (p.bfun X y) μ ≤ 1 / (4 * M) := (ch_le (hX.b_lt y).le hμ3).trans hμ1.le
        have e3 := hCE y (le_of_lt hy)
        have e4 : C * Real.exp (-μ * y) * p.ch (p.bfun X y) μ ≤ 2 * M * p.Esrc y * (1 / (4 * M)) :=
          calc _ ≤ C * Real.exp (-μ * y) * (1 / (4 * M)) := by gcongr
            _ ≤ _ := by gcongr
        have e5 : 2 * M * p.Esrc y * (1 / (4 * M)) = p.Esrc y / 2 := by field_simp; ring
        have e6 := mul_lt_mul_of_pos_left e1 hE
        rw [← Esrc_eq]; linarith)
      (by have : C * Real.exp (-μ * Y) = 2 * M * p.Esrc Y := ex_shift _ μ Y
          have := h.nonneg Y
          unfold E3; rw [← Esrc_eq]; linarith)
      (h.end_top gp hμ).2
    have l3 := (exp_top (show 0 < μ - 1 / p.γ by linarith)).const_mul C
    rw [mul_zero] at l3
    filter_upwards [l3.eventually (gt_mem_nhds hM0), eventually_ge_atTop Y] with y s hy
    have l4 := mul_le_mul_of_nonneg_left (lb y hy) (Real.exp_pos (1 / p.γ * y)).le
    have e1 : Real.exp (1 / p.γ * y) * Real.exp (-(1 / p.γ) * y) = 1 := by
      rw [← Real.exp_add, show 1 / p.γ * y + -(1 / p.γ) * y = 0 by ring, Real.exp_zero]
    have e2 : Real.exp (1 / p.γ * y) * Real.exp (-μ * y) = Real.exp (-(μ - 1 / p.γ) * y) := by
      rw [← Real.exp_add]; congr 1; ring
    have el : Real.exp (1 / p.γ * y) * E3 (2 * M) (1 / p.γ) (-C) μ 0 1 y
        = 2 * M - C * Real.exp (-(μ - 1 / p.γ) * y) := by
      unfold E3; linear_combination (2 * M) * e1 - C * e2
    rw [el, ← Tfun_eq] at l4
    have := le_max_left M₀ 1
    linarith
  · have g : 1 / K < 1 / p.γ := one_div_lt_one_div_of_lt hγ hlt
    have hQ : p.Q0 < 0 := by
      have := ch_binf_pos hK hG g
      rw [ch_binf_gamma] at this; linarith
    refine ⟨hQ.le, ?_⟩
    obtain ⟨μ, m1, m2⟩ := _root_.exists_between g
    have hμ : 0 < μ := by linarith
    obtain ⟨Y, hY⟩ := eventually_atTop.mp ((ch_tendsto hX μ).eventually
      (lt_mem_nhds (ch_binf_pos hK hG m1)))
    set C := w Y * Real.exp (μ * Y) with hC
    have hC0 : 0 < C := mul_pos (h.pos hX Y) (Real.exp_pos _)
    have lb := E3_le_Ici hX h.sol (A := C) (m := μ) (B := 0) (n := 1) (C := 0)
      (l := 1) (a := Y) (fun y hy => by
        have e1 := hY y (le_of_lt hy)
        have := p.Esrc_pos y
        have : 0 < C * Real.exp (-μ * y) * p.ch (p.bfun X y) μ := by positivity
        linarith)
      (by have : C * Real.exp (-μ * Y) = w Y := ex_shift _ μ Y
          unfold E3; linarith)
      (h.end_top hμ one_pos).2
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop Y).mono fun y hy => ?_)
      ((Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos
        (show 0 < 1 / p.γ - μ by linarith)).mpr tendsto_id)).const_mul_atTop hC0)
    have l4 := mul_le_mul_of_nonneg_left (lb y hy) (Real.exp_pos (1 / p.γ * y)).le
    rw [Tfun_eq]
    refine le_trans (le_of_eq ?_) l4
    unfold E3
    simp only [Function.comp, id]
    rw [show (1 / p.γ - μ) * y = 1 / p.γ * y + -μ * y by ring, Real.exp_add]; ring

end WSol
end Params
end KV
#print axioms KV.Params.WSol.T_top_le
