import KV.Interface
import KV.Calc
import KV.ExistX1
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Equation (X) in the variables `Z = X - X₀`, `P = -X'`: truncated system and bounds

`Z' = P₀ - P`, `P' = P - (2P²/S)(r Z + (ρ - r)(P - P₀))`. In the truncated system `P` is replaced on
the right by its clamp `chi L P` to `[1/(2α), L]`.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace KV

namespace Params
variable (p : Params)

lemma QInf_pos : 0 < p.QInf := by
  have := p.r_pos; have := p.γ_pos; have h := sub_pos.mpr p.r_lt_ρ
  unfold QInf; positivity

lemma ZInf_pos : 0 < p.ZInf := by
  have := p.r_pos; have := p.α_pos; have := p.S_pos
  unfold ZInf; positivity

/-- Upper bound for `Z`. -/
def Zbar : ℝ := max 1 (1 / p.γ) * p.ZInf

lemma Zbar_pos : 0 < p.Zbar := mul_pos (lt_max_of_lt_left one_pos) p.ZInf_pos

/-- The nullcline of `P'` at critical points. -/
def B (y : ℝ) : ℝ := Real.exp (-y / p.γ) / (p.r * p.γ) + 1 / p.α

/-- The derivative of `P₀`. -/
def dP0 (y : ℝ) : ℝ := -(Real.exp (-y / p.γ) / (p.γ ^ 2 * p.QInf))

lemma P0_gt (y : ℝ) : 1 / p.α < p.P0 y := by
  have := p.γ_pos; have := p.QInf_pos
  unfold P0
  have : 0 < Real.exp (-y / p.γ) / (p.γ * p.QInf) := by positivity
  linarith

lemma P0_pos (y : ℝ) : 0 < p.P0 y := lt_trans (one_div_pos.mpr p.α_pos) (p.P0_gt y)

lemma r_lt_QInf : p.r < p.QInf := by
  have := div_pos (sub_pos.mpr p.r_lt_ρ) p.γ_pos
  unfold QInf; linarith

lemma P0_lt_B (y : ℝ) : p.P0 y < p.B y := by
  have h1 := p.γ_pos; have h2 := p.r_pos
  have h3 : p.r * p.γ < p.γ * p.QInf := by nlinarith [p.r_lt_QInf]
  have := div_lt_div_of_pos_left (Real.exp_pos (-y / p.γ)) (by positivity) h3
  unfold P0 B; linarith

lemma exp_anti {x y : ℝ} (h : x < y) : Real.exp (-y / p.γ) < Real.exp (-x / p.γ) :=
  Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) p.γ_pos)

lemma P0_anti : StrictAnti p.P0 := by
  intro x y h
  have := p.γ_pos; have := p.QInf_pos
  have := div_lt_div_of_pos_right (p.exp_anti h) (by positivity : 0 < p.γ * p.QInf)
  unfold P0; linarith

lemma B_anti : StrictAnti p.B := by
  intro x y h
  have := p.γ_pos; have := p.r_pos
  have := div_lt_div_of_pos_right (p.exp_anti h) (by positivity : 0 < p.r * p.γ)
  unfold B; linarith

lemma B_gt (y : ℝ) : 1 / p.α < p.B y := (p.P0_gt y).trans (p.P0_lt_B y)

lemma hasDerivAt_exp_γ (y : ℝ) :
    HasDerivAt (fun y => Real.exp (-y / p.γ)) (-(Real.exp (-y / p.γ) / p.γ)) y := by
  have h : HasDerivAt (fun y : ℝ => -y / p.γ) (-1 / p.γ) y := (hasDerivAt_neg y).div_const _
  convert h.exp using 1
  ring

lemma hasDerivAt_P0 (y : ℝ) : HasDerivAt p.P0 (p.dP0 y) y := by
  have h := ((p.hasDerivAt_exp_γ y).div_const (p.γ * p.QInf)).add_const (1 / p.α)
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'
  refine h.congr_deriv ?_
  unfold dP0; field_simp

lemma dP0_neg (y : ℝ) : p.dP0 y < 0 := by
  have := p.γ_pos; have := p.QInf_pos; have := Real.exp_pos (-y / p.γ)
  unfold dP0; rw [neg_lt_zero]; positivity

/-- `dP0 = -(P₀ - 1/α)/γ`. -/
lemma dP0_eq (y : ℝ) : p.dP0 y = -(p.P0 y - 1 / p.α) / p.γ := by
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'
  unfold dP0 P0; field_simp; ring

/-- (B-id) -/
lemma B_id (y c : ℝ) :
    p.r * (c - p.P0 y) + (p.ρ - p.r) * p.dP0 y = p.r * (c - p.B y) := by
  have h1 := p.γ_pos.ne'; have h2 := p.QInf_pos.ne'; have h3 := p.r_pos.ne'
  have h4 : p.γ * p.QInf = p.r * p.γ + (p.ρ - p.r) := by unfold QInf; field_simp
  have h5 : p.r * (Real.exp (-y / p.γ) / (p.γ * p.QInf))
      + (p.ρ - p.r) * (Real.exp (-y / p.γ) / (p.γ ^ 2 * p.QInf))
      = Real.exp (-y / p.γ) / p.γ := by
    field_simp
    linear_combination -(1:ℝ) * h4
  have h6 : p.r * (Real.exp (-y / p.γ) / (p.r * p.γ)) = Real.exp (-y / p.γ) / p.γ := by
    field_simp
  unfold P0 B dP0
  linear_combination h6 - h5

/-- `Φ(y, 0) < 0`. -/
lemma phi_low (y : ℝ) : p.dP0 y - p.P0 y < 0 := by
  linarith [p.dP0_neg y, p.P0_pos y]

/-- `Φ(y, Zbar) > 0`. -/
lemma phi_high (y : ℝ) : 0 < p.dP0 y - p.P0 y + 2 * p.P0 y ^ 2 / p.S * (p.r * p.Zbar) := by
  have ha := p.α_pos; have hg := p.γ_pos; have hr := p.r_pos; have hS := p.S_pos
  set M := max 1 (1 / p.γ) with hM
  have e1 : 2 * p.P0 y ^ 2 / p.S * (p.r * p.Zbar) = M * p.α * p.P0 y ^ 2 := by
    unfold Zbar ZInf; rw [← hM]; field_simp
  rw [e1, p.dP0_eq]
  set q := p.P0 y
  have hq : 1 / p.α < q := p.P0_gt y
  have hx : 0 < p.α * q - 1 := by
    have := (div_lt_iff₀ ha).mp hq; linarith
  set x := p.α * q - 1 with hxd
  have hqe : q = (1 + x) / p.α := by rw [hxd]; field_simp; ring
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 1 / p.γ ≤ M := le_max_right _ _
  have key : 0 < M * (1 + x) ^ 2 - (1 + x) - x * (1 / p.γ) := by nlinarith [mul_pos hx hx]
  have : -(q - 1 / p.α) / p.γ - q + M * p.α * q ^ 2
      = (M * (1 + x) ^ 2 - (1 + x) - x * (1 / p.γ)) / p.α := by
    rw [hqe]; field_simp; ring
  rw [this]
  exact div_pos key ha

/-! ### The clamps -/

/-- Clamp of `P` to `[1/(2α), L]`. -/
def chi (L P : ℝ) : ℝ := max (1 / (2 * p.α)) (min P L)

/-- Clamp of `Z` to `[0, Zbar]`. -/
def zet (Z : ℝ) : ℝ := max 0 (min Z p.Zbar)

lemma half_lt : 1 / (2 * p.α) < 1 / p.α := by
  have := p.α_pos
  exact one_div_lt_one_div_of_lt this (by linarith)

lemma chi_lip (L x y : ℝ) : |p.chi L x - p.chi L y| ≤ |x - y| := by
  unfold chi
  rw [max_comm (1 / (2 * p.α)), max_comm (1 / (2 * p.α))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x L y L).trans ?_)
  simp

lemma zet_lip (x y : ℝ) : |p.zet x - p.zet y| ≤ |x - y| := by
  unfold zet
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max x p.Zbar y p.Zbar).trans ?_)
  simp

lemma chi_pos (L P : ℝ) : 0 < p.chi L P := by
  have := p.α_pos
  exact lt_max_of_lt_left (by positivity)

lemma chi_eq {L P : ℝ} (h1 : 1 / p.α ≤ P) (h2 : P ≤ L) : p.chi L P = P := by
  unfold chi; rw [min_eq_left h2, max_eq_right (p.half_lt.le.trans h1)]

lemma zet_eq {Z : ℝ} (h1 : 0 ≤ Z) (h2 : Z ≤ p.Zbar) : p.zet Z = Z := by
  unfold zet; rw [min_eq_left h2, max_eq_right h1]

lemma zet_low {Z : ℝ} (h : Z ≤ 0) : p.zet Z = 0 := by
  unfold zet; exact max_eq_left ((min_le_left _ _).trans h)

lemma zet_high {Z : ℝ} (h : p.Zbar ≤ Z) : p.zet Z = p.Zbar := by
  unfold zet; rw [min_eq_right h, max_eq_right p.Zbar_pos.le]

/-- If the clamp lies strictly between its ends, it does nothing. -/
lemma chi_inner {L P c : ℝ} (h : p.chi L P = c) (h1 : 1 / (2 * p.α) < c) (h2 : c < L) : P = c := by
  unfold chi at h
  rcases max_choice (1 / (2 * p.α)) (min P L) with h3 | h3
  · rw [h3] at h; linarith
  · rw [h3] at h
    rcases min_choice P L with h4 | h4
    · rw [h4] at h; exact h
    · rw [h4] at h; linarith

/-- Right-hand side of the equation for `P`. -/
def gP (q z c : ℝ) : ℝ := c - 2 * c ^ 2 / p.S * (p.r * z + (p.ρ - p.r) * (c - q))

/-! ### Solutions on a half line with `0 ≤ Z ≤ Zbar` -/

/-- A solution of the truncated system on `[a, ∞)` with `Z` in its band. -/
structure TSol (L a : ℝ) (Z P : ℝ → ℝ) : Prop where
  dZ : ∀ y, a ≤ y → HasDerivAt Z (p.P0 y - p.chi L (P y)) y
  dP : ∀ y, a ≤ y → HasDerivAt P (p.gP (p.P0 y) (Z y) (p.chi L (P y))) y
  nonneg : ∀ y, a ≤ y → 0 ≤ Z y
  le_bar : ∀ y, a ≤ y → Z y ≤ p.Zbar
  B_lt : p.B a < L

variable {p}

lemma TSol.mono {L a b : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) (hab : a ≤ b) : p.TSol L b Z P :=
  ⟨fun y hy => h.dZ y (hab.trans hy), fun y hy => h.dP y (hab.trans hy),
    fun y hy => h.nonneg y (hab.trans hy), fun y hy => h.le_bar y (hab.trans hy),
    (p.B_anti.antitone hab).trans_lt h.B_lt⟩

/-- (P-crit): the derivative of `P'` at a zero of `P'`. -/
lemma TSol.crit {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) {y : ℝ} (hy : a ≤ y)
    (h0 : p.gP (p.P0 y) (Z y) (p.chi L (P y)) = 0) :
    HasDerivAt (fun t => p.gP (p.P0 t) (Z t) (p.chi L (P t)))
      (2 * p.r * p.chi L (P y) ^ 2 / p.S * (p.chi L (P y) - p.B y)) y := by
  have hP := h.dP y hy
  rw [h0] at hP
  have hc := hasDerivAt_zero_comp (p.chi_lip L) hP
  have hZ := h.dZ y hy
  have hq := p.hasDerivAt_P0 y
  have h1 := hc.sub ((((hc.pow 2).const_mul 2).div_const p.S).mul
    ((hZ.const_mul p.r).add ((hc.sub hq).const_mul (p.ρ - p.r))))
  have hS := p.S_pos.ne'
  refine h1.congr_deriv ?_
  have hB := p.B_id y (p.chi L (P y))
  simp only [Pi.pow_apply]
  field_simp
  linear_combination (2 * p.chi L (P y) ^ 2) * hB

lemma TSol.contG {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) :
    ContinuousOn (fun t => p.gP (p.P0 t) (Z t) (p.chi L (P t))) (Ici a) := by
  have h1 : ContinuousOn Z (Ici a) := fun t ht => (h.dZ t ht).continuousAt.continuousWithinAt
  have h2 : ContinuousOn P (Ici a) := fun t ht => (h.dP t ht).continuousAt.continuousWithinAt
  have h3 : ContinuousOn p.P0 (Ici a) :=
    fun t _ => (p.hasDerivAt_P0 t).continuousAt.continuousWithinAt
  unfold gP chi
  fun_prop

lemma B_le_chi {L a P y : ℝ} (h : p.B a < L) (hy : a ≤ y) (hP : p.B y ≤ P) : p.B y ≤ p.chi L P :=
  le_max_of_le_right (le_min hP ((p.B_anti.antitone hy).trans h.le))

/-- Once `P` rises above the nullcline it rises for ever, and `Z` would fall below zero. -/
lemma TSol.no_rise {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) {y : ℝ} (hy : a ≤ y)
    (hB : p.B y ≤ P y) (hG : 0 < p.gP (p.P0 y) (Z y) (p.chi L (P y))) : False := by
  replace h := h.mono hy
  have mono : ∀ t, y ≤ t → (∀ s ∈ Ico y t, 0 < p.gP (p.P0 s) (Z s) (p.chi L (P s))) → P y ≤ P t := by
    intro t ht hs
    rcases eq_or_lt_of_le ht with e | hlt
    · rw [e]
    obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope P _ hlt
      (fun s hs => (h.dP s hs.1).continuousAt.continuousWithinAt) (fun s hs => h.dP s hs.1.le)
    have h3 := hs s ⟨hs1.1.le, hs1.2⟩
    rw [hs2, lt_div_iff₀ (by linarith)] at h3
    linarith
  have hr := p.r_pos; have hS := p.S_pos
  have pos := stay_pos h.contG hG (fun t ht h0 hlt => by
    refine ⟨_, ?_, h.crit ht.le h0⟩
    have h1 : p.B t < p.B y := p.B_anti ht
    have h2 : p.B y ≤ p.chi L (P t) := by
      have := mono t ht.le hlt
      exact le_max_of_le_right (le_min (hB.trans this) h.B_lt.le)
    have := p.chi_pos L (P t)
    have : 0 < p.chi L (P t) - p.B t := by linarith
    positivity)
  have hδ : 0 < p.B y - p.P0 y := by linarith [p.P0_lt_B y]
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_le hδ h.dZ (fun t ht => by
    have h1 : p.P0 t ≤ p.P0 y := p.P0_anti.antitone ht
    have h2 : P y ≤ P t := mono t ht (fun s hs => pos s hs.1)
    have h3 : p.B y ≤ p.chi L (P t) := le_max_of_le_right (le_min (hB.trans h2) h.B_lt.le)
    linarith) 0
  linarith [h.nonneg t ht]

/-- Once `P` falls below `1/α` it falls for ever, and `Z` would rise above `Zbar`. -/
lemma TSol.no_fall {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) {y : ℝ} (hy : a ≤ y)
    (hB : P y < 1 / p.α) (hG : p.gP (p.P0 y) (Z y) (p.chi L (P y)) < 0) : False := by
  replace h := h.mono hy
  have mono : ∀ t, y ≤ t → (∀ s ∈ Ico y t, 0 < -p.gP (p.P0 s) (Z s) (p.chi L (P s))) →
      P t ≤ P y := by
    intro t ht hs
    rcases eq_or_lt_of_le ht with e | hlt
    · rw [e]
    obtain ⟨s, hs1, hs2⟩ := exists_hasDerivAt_eq_slope P _ hlt
      (fun s hs => (h.dP s hs.1).continuousAt.continuousWithinAt) (fun s hs => h.dP s hs.1.le)
    have h3 := hs s ⟨hs1.1.le, hs1.2⟩
    rw [hs2, neg_pos, div_lt_iff₀ (by linarith)] at h3
    linarith
  have hr := p.r_pos; have hS := p.S_pos
  have chile : ∀ t, P t ≤ P y → p.chi L (P t) ≤ max (1 / (2 * p.α)) (P y) := fun t ht =>
    max_le_max le_rfl ((min_le_left _ _).trans ht)
  have hm : max (1 / (2 * p.α)) (P y) < 1 / p.α := max_lt p.half_lt hB
  have pos := stay_pos (G := fun t => -p.gP (p.P0 t) (Z t) (p.chi L (P t))) h.contG.neg
    (by linarith) (fun t ht h0 hlt => by
    refine ⟨_, ?_, (h.crit ht.le (neg_eq_zero.mp h0)).neg⟩
    have h1 := chile t (mono t ht.le hlt)
    have h2 := p.B_gt t
    have := p.chi_pos L (P t)
    have h3 : 0 < p.B t - p.chi L (P t) := by linarith
    have h4 : 0 < 2 * p.r * p.chi L (P t) ^ 2 / p.S * (p.B t - p.chi L (P t)) := by positivity
    linarith)
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_deriv_le (f := fun t => -Z t) (sub_pos.mpr hm)
    (fun t ht => (h.dZ t ht).neg) (fun t ht => by
    have h1 := p.P0_gt t
    have h3 := chile t (mono t ht (fun s hs => pos s hs.1))
    linarith) (-p.Zbar)
  linarith [h.le_bar t ht]

/-- Lower bound for `P`. -/
lemma TSol.lower {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) (ha : 1 / p.α ≤ P a) :
    ∀ y, a ≤ y → 1 / p.α ≤ P y := by
  intro y hy
  by_contra hn
  push Not at hn
  rcases eq_or_lt_of_le hy with e | hlt
  · rw [← e] at hn; linarith
  obtain ⟨t, ht, h1, h2⟩ := cross_up (P := fun t => -P t) (M := -(1 / p.α)) hlt
    (fun t ht => (h.dP t ht.1).neg) (by linarith) (by linarith)
  exact h.no_fall ht.1.le (by linarith) (by linarith)

/-- Upper bound for `P`. -/
lemma TSol.upper {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) (ha : P a ≤ p.B a) :
    ∀ y, a ≤ y → P y ≤ p.B a := by
  intro y hy
  by_contra hn
  push Not at hn
  rcases eq_or_lt_of_le hy with e | hlt
  · rw [← e] at hn; linarith
  obtain ⟨t, ht, h1, h2⟩ := cross_up hlt (fun t ht => h.dP t ht.1) ha hn
  exact h.no_rise ht.1.le ((p.B_anti.antitone ht.1.le).trans h1.le) h2

/-- The bound of `P` on `[c, ∞)` that does not depend on the left end `a ≤ c - 1`. -/
def Mb (p : Params) (c : ℝ) : ℝ := max (p.B (c - 1)) (p.Zbar + p.P0 (c - 1))

lemma TSol.upper_unif {L a : ℝ} {Z P : ℝ → ℝ} (h : p.TSol L a Z P) (hL : p.Mb (a + 1) ≤ L)
    {c : ℝ} (hc : a + 1 ≤ c) : ∀ y, c ≤ y → P y ≤ p.Mb c := by
  intro y hy
  by_contra hn
  push Not at hn
  by_cases hex : ∃ t ∈ Icc (c - 1) y, P t ≤ p.Mb c
  · obtain ⟨t, ht, hle⟩ := hex
    have hlt : t < y := by
      rcases eq_or_lt_of_le ht.2 with e | hlt
      · rw [e] at hle; linarith
      · exact hlt
    obtain ⟨s, hs, h1, h2⟩ := cross_up hlt (fun s hs => h.dP s (by linarith [hs.1, ht.1])) hle hn
    have h3 : c - 1 ≤ s := ht.1.trans hs.1.le
    exact h.no_rise (by linarith) ((p.B_anti.antitone h3).trans ((le_max_left _ _).trans h1.le)) h2
  · push Not at hex
    obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope Z _ (by linarith : c - 1 < c)
      (fun s hs => (h.dZ s (by linarith [hs.1])).continuousAt.continuousWithinAt)
      (fun s hs => h.dZ s (by linarith [hs.1]))
    have h1 := hex s ⟨hs.1.le, by linarith [hs.2]⟩
    have h2 : p.P0 s ≤ p.P0 (c - 1) := p.P0_anti.antitone hs.1.le
    have hMc : p.Mb c ≤ p.Mb (a + 1) :=
      max_le_max (p.B_anti.antitone (by linarith)) (by linarith [p.P0_anti.antitone (by linarith : a + 1 - 1 ≤ c - 1)])
    have h3 : p.Mb c ≤ p.chi L (P s) := le_max_of_le_right (le_min h1.le (hMc.trans hL))
    have h4 : p.Zbar + p.P0 (c - 1) ≤ p.Mb c := le_max_right _ _
    have h5 : c - (c - 1) = 1 := by ring
    rw [h5, div_one] at hse
    -- strict: `Z c ≤ Z (c-1) - Zbar ≤ 0`, so all are equalities unless `P0 s < P0 (c-1)`
    have h6 : p.P0 s < p.P0 (c - 1) := p.P0_anti hs.1
    linarith [h.nonneg c (by linarith), h.le_bar (c - 1) (by linarith)]

end Params

end KV
