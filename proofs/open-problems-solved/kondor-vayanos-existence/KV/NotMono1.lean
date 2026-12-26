import KV.Dictionary
import KV.Calc
import KV.ExistX2

/-!
# A need not decrease, part 1: from an arbitrary solution to functions of `y`

PROOF_NOT_MONOTONE.md, Section 1. Parameters `nm`: `r = 1, ρ = 2, α = 1, γ = 100, S = 2·10⁵`.
From any solution `(q, F)` with `A` nonincreasing we get the functions `w, u = -w', λ = 1/P, V` of
`y = log q - γ log w`, collected in the structure `NM`.
-/

open Set Filter Topology

noncomputable section

namespace KV

/-- The parameters of the counterexample. -/
def nm : Params where
  r := 1
  ρ := 2
  ρbar := 0
  α := 1
  γ := 100
  S := 200000
  m := 0
  r_pos := by norm_num
  r_lt_ρ := by norm_num
  α_pos := by norm_num
  γ_pos := by norm_num
  S_pos := by norm_num

/-- `E(y) = e^{-y/γ}`. -/
def Ex (y : ℝ) : ℝ := Real.exp (-y / 100)

/-- What is used of a solution with `A` nonincreasing. -/
structure NM (w u du lam V : ℝ → ℝ) : Prop where
  dw : ∀ y, HasDerivAt w (-u y) y
  du' : ∀ y, HasDerivAt u (du y) y
  u_pos : ∀ y, 0 < u y
  u_anti : Antitone u
  w_pos : ∀ y, 0 < w y
  w_bot : Tendsto w atBot atTop
  w_top : Tendsto w atTop (𝓝 0)
  lam_pos : ∀ y, 0 < lam y
  eqW : ∀ y, 100000 * lam y ^ 2 * (du y + u y) = Ex y - w y - u y
  dlam : ∀ y, HasDerivAt lam (V y / 100000 + 1 / 100000 / lam y - lam y) y
  dV : ∀ y, HasDerivAt V (1 + Ex y / 100 - 1 / lam y) y
  F_bot : ∃ c, Tendsto (fun y => w y - Ex y - V y) atBot (𝓝 c)
  F_top : ∃ c, Tendsto (fun y => w y - Ex y - V y) atTop (𝓝 c)

section
variable {p : Params} {q F : ℝ → ℝ}

/-- `y(v) = log q(v) - γ log v`. -/
def yOf (p : Params) (q : ℝ → ℝ) (v : ℝ) : ℝ := Real.log (q v) - p.γ * Real.log v

variable (hs : p.IsSolution q F)
include hs

lemma dq {v : ℝ} (hv : 0 < v) : HasDerivAt q (deriv q v) v :=
  ((hs.q_smooth.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hv)).hasDerivAt

lemma dF {v : ℝ} (hv : 0 < v) : HasDerivAt F (deriv F v) v :=
  ((hs.F_smooth.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hv)).hasDerivAt

omit hs in
lemma dd_of {f : ℝ → ℝ} (h : ContDiffOn ℝ 2 f (Ioi 0)) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv f) (deriv (deriv f) v) v := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at h
  have h1 := ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp h).2.2
  exact ((h1.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hv)).hasDerivAt

lemma dA {v : ℝ} (hv : 0 < v) : HasDerivAt (p.A q) (deriv (p.A q) v) v := by
  have h1 := (hasDerivAt_const v p.γ).div (hasDerivAt_id v) hv.ne'
  have h2 := (dd_of hs.q_smooth hv).div (dq hs hv) (hs.q_pos v hv).ne'
  exact (h1.sub h2).differentiableAt.hasDerivAt

lemma dy {v : ℝ} (hv : 0 < v) : HasDerivAt (yOf p q) (-p.A q v) v := by
  have h := ((dq hs hv).log (hs.q_pos v hv).ne').sub ((Real.hasDerivAt_log hv.ne').const_mul p.γ)
  refine h.congr_deriv ?_
  unfold Params.A; ring

lemma y_top : Tendsto (yOf p q) atTop atBot := by
  obtain ⟨b, hb, h⟩ := hs.q_top
  have h1 := (Real.continuousAt_log hb.ne').tendsto.comp h
  have h2 : Tendsto (fun v => -(p.γ * Real.log v)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.const_mul_atTop p.γ_pos)
  exact (h1.add_atBot h2).congr fun v => by simp only [Function.comp, yOf]; ring

variable (hA : AntitoneOn (p.A q) (Ioi 0))
include hA

lemma A_pos {v : ℝ} (hv : 0 < v) : 0 < p.A q v := by
  by_contra hc
  push Not at hc
  obtain ⟨t, h1, h2⟩ := (((y_top hs).eventually_lt_atBot (yOf p q v)).and
    (eventually_gt_atTop v)).exists
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ h2
    (fun s h => (dy hs (hv.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (hv.trans h.1))
  have h3 := hA hv (hv.trans hs1.1) hs1.1.le
  have h4 : (yOf p q t - yOf p q v) / (t - v) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← hse] at h4
  linarith

lemma y_anti : StrictAntiOn (yOf p q) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) < a := ha
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ hab
    (fun s h => (dy hs (ha'.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (ha'.trans h.1))
  have h3 := A_pos hs hA (ha'.trans hs1.1)
  have h5 : 0 < b - a := by linarith
  have h4 : (yOf p q b - yOf p q a) / (b - a) < 0 := by rw [← hse]; linarith
  rw [div_lt_iff₀ h5, zero_mul] at h4
  linarith

omit hA in
lemma y_zero : Tendsto (yOf p q) (𝓝[>] 0) atTop := by
  obtain ⟨a, ha, h⟩ := hs.A_zero
  have h1 := h.eventually (lt_mem_nhds (half_lt_self ha))
  obtain ⟨v₀, hv₀, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h1
  have hv₀' : (0:ℝ) < v₀ := hv₀
  set v₁ := v₀ / 2 with hv₁
  have h10 : 0 < v₁ := by positivity
  have h11 : v₁ < v₀ := by linarith
  have key : ∀ v ∈ Ioo 0 v₁, yOf p q v₁ + a / 2 * Real.log v₁ - a / 2 * Real.log v ≤ yOf p q v := by
    intro v hv
    have hd : ∀ s, 0 < s → HasDerivAt (fun s => yOf p q s + a / 2 * Real.log s)
        (-p.A q s + a / 2 * s⁻¹) s := fun s h =>
      (dy hs h).add ((Real.hasDerivAt_log h.ne').const_mul _)
    obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope _ _ hv.2
      (fun s h => (hd s (hv.1.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun s h => hd s (hv.1.trans h.1))
    have hs0 : 0 < s := hv.1.trans hs1.1
    have h3 : a / 2 < p.A q s * s := h2 ⟨hs0, hs1.2.trans h11⟩
    have h4 : a / 2 * s⁻¹ < p.A q s := by rw [← div_eq_mul_inv, div_lt_iff₀ hs0]; exact h3
    have h5 : 0 < v₁ - v := by linarith [hv.2]
    have h6 : (yOf p q v₁ + a / 2 * Real.log v₁ - (yOf p q v + a / 2 * Real.log v)) / (v₁ - v) < 0 := by
      rw [← hse]; linarith
    rw [div_lt_iff₀ h5, zero_mul] at h6
    linarith
  have h7 : Tendsto (fun v => yOf p q v₁ + a / 2 * Real.log v₁ - a / 2 * Real.log v)
      (𝓝[>] 0) atTop := by
    have := (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (half_pos ha))
    exact (tendsto_atTop_add_const_left _ (yOf p q v₁ + a / 2 * Real.log v₁)
      (tendsto_neg_atBot_atTop.comp this)).congr fun v => by simp only [Function.comp]; ring
  refine tendsto_atTop_mono' _ ?_ h7
  filter_upwards [Ioo_mem_nhdsGT h10] with v hv using key v hv

omit hA in
lemma y_surj (y : ℝ) : ∃ v, 0 < v ∧ yOf p q v = y := by
  obtain ⟨a, h1, ha⟩ := (((y_zero hs).eventually_ge_atTop y).and self_mem_nhdsWithin).exists
  obtain ⟨b, h2, hb⟩ := (((y_top hs).eventually_le_atBot y).and (eventually_ge_atTop a)).exists
  have ha' : (0:ℝ) < a := ha
  obtain ⟨v, hv, h3⟩ := intermediate_value_Icc' hb
    (fun s h => (dy hs (ha'.trans_le h.1)).continuousAt.continuousWithinAt) ⟨h2, h1⟩
  exact ⟨v, ha'.trans_le hv.1, h3⟩

/-- `1 + A - F' > 0`. -/
lemma den_pos' (hα : p.α = 1) {v : ℝ} (hv : 0 < v) : 0 < p.α + p.A q v - deriv F v := by
  have hcont : ContinuousOn (fun v => p.α + p.A q v - deriv F v) (Ioi 0) := fun v hv =>
    (((dA hs hv).continuousAt.const_add _).sub (dd_of hs.F_smooth hv).continuousAt).continuousWithinAt
  -- a point where it is positive
  obtain ⟨ξ, hξ, hpos⟩ : ∃ ξ, 0 < ξ ∧ 0 < p.α + p.A q ξ - deriv F ξ := by
    obtain ⟨a, ha, h⟩ := hs.A_zero
    obtain ⟨c, hc⟩ := hs.F_zero
    obtain ⟨v₀, hv₀, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((h.eventually (lt_mem_nhds (half_lt_self ha))).and
        (hc.eventually (Metric.ball_mem_nhds c (by positivity : 0 < a / 16))))
    have hv₀' : (0:ℝ) < v₀ := hv₀
    set t := v₀ / 4 with ht
    have ht0 : 0 < t := by positivity
    obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope F _ (by linarith : t < 2 * t)
      (fun s h => (dF hs (ht0.trans_le h.1)).continuousAt.continuousWithinAt)
      (fun s h => dF hs (ht0.trans h.1))
    have hs0 : 0 < s := ht0.trans hs1.1
    have e1 := (h2 (show t ∈ Ioo 0 v₀ from ⟨ht0, by linarith⟩)).2
    have e2 := (h2 (show 2 * t ∈ Ioo 0 v₀ from ⟨by linarith, by linarith⟩)).2
    have e3 := (h2 (show s ∈ Ioo 0 v₀ from ⟨hs0, by linarith [hs1.2]⟩)).1
    rw [Real.dist_eq, abs_lt] at e1 e2
    have e4 : deriv F s * t < a / 8 := by
      rw [hse, show 2 * t - t = t by ring, div_mul_cancel₀ _ ht0.ne']; linarith
    have e3' : a / 2 < p.A q s * s := e3
    have hAs := A_pos hs hA hs0
    have e5 : p.A q s * s < p.A q s * (2 * t) := mul_lt_mul_of_pos_left hs1.2 hAs
    have e6 : deriv F s * t < p.A q s * t := by linarith
    have e7 := lt_of_mul_lt_mul_right e6 ht0.le
    exact ⟨s, hs0, by rw [hα]; linarith⟩
  by_contra hn
  push Not at hn
  obtain ⟨t, ht, h0⟩ := isPreconnected_Ioi.intermediate_value (show v ∈ Ioi (0:ℝ) from hv)
    (show ξ ∈ Ioi (0:ℝ) from hξ) hcont ⟨hn, hpos.le⟩
  exact hs.den_ne t ht h0

end

/-- Section 1 of PROOF_NOT_MONOTONE.md. -/
theorem exists_NM {q F : ℝ → ℝ} (hs : nm.IsSolution q F) (hA : AntitoneOn (nm.A q) (Ioi 0)) :
    ∃ w u du lam V : ℝ → ℝ, NM w u du lam V := by
  choose w hw0 hwy using y_surj hs
  have hyw : ∀ v, 0 < v → w (yOf nm q v) = v := fun v hv =>
    (y_anti hs hA).injOn (hw0 _) hv (hwy _)
  have wlt : ∀ {y v}, 0 < v → (w y < v ↔ yOf nm q v < y) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti hs hA).lt_iff_gt hv (hw0 y)).symm
  have ltw : ∀ {y v}, 0 < v → (v < w y ↔ y < yOf nm q v) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti hs hA).lt_iff_gt (hw0 y) hv).symm
  have wanti : Antitone w := by
    intro a b hab
    by_contra hc
    push Not at hc
    have := (ltw (hw0 a)).mp hc
    rw [hwy] at this; linarith
  have wcont : ∀ y, ContinuousAt w y := by
    intro y
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hm : 0 < max (w y - ε) (w y / 2) := lt_max_of_lt_right (half_pos (hw0 y))
    have h1 : max (w y - ε) (w y / 2) < w y := max_lt (by linarith) (half_lt_self (hw0 y))
    have h2 := (ltw hm).mp h1
    have h3 := (wlt (by linarith [hw0 y] : 0 < w y + ε)).mp (by linarith : w y < w y + ε)
    filter_upwards [Ioo_mem_nhds h3 h2] with t ht
    have h4 := (ltw hm).mpr ht.2
    have h5 := (wlt (by linarith [hw0 y] : 0 < w y + ε)).mpr ht.1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (w y - ε) (w y / 2)]
  set u : ℝ → ℝ := fun y => 1 / nm.A q (w y) with hu
  have Apos : ∀ y, 0 < nm.A q (w y) := fun y => A_pos hs hA (hw0 y)
  have dw : ∀ y, HasDerivAt w (-u y) y := fun y => by
    have h := HasDerivAt.of_local_left_inverse (wcont y) (dy hs (hw0 y))
      (neg_ne_zero.mpr (Apos y).ne') (Eventually.of_forall hwy)
    refine h.congr_deriv ?_
    simp only [hu]; rw [inv_neg, one_div]
  set du : ℝ → ℝ := fun y => deriv (nm.A q) (w y) * u y ^ 3 with hdu
  have du' : ∀ y, HasDerivAt u (du y) y := fun y => by
    have hn := (Apos y).ne'
    have h := (hasDerivAt_const y (1:ℝ)).div ((dA hs (hw0 y)).comp y (dw y)) hn
    refine h.congr_deriv ?_
    simp only [Function.comp, hdu, hu]; field_simp; ring
  have upos : ∀ y, 0 < u y := fun y => one_div_pos.mpr (Apos y)
  have uA : ∀ y, u y * nm.A q (w y) = 1 := fun y => one_div_mul_cancel (Apos y).ne'
  set P : ℝ → ℝ := fun y => u y + 1 - u y * deriv F (w y) with hP
  have Pform : ∀ y, P y = u y * (nm.α + nm.A q (w y) - deriv F (w y)) := fun y => by
    have : nm.α = 1 := rfl
    simp only [hP]; rw [this]; linear_combination -(uA y)
  have Ppos : ∀ y, 0 < P y := fun y => by
    rw [Pform]; exact mul_pos (upos y) (den_pos' hs hA rfl (hw0 y))
  have hrp : ∀ y, (q (w y)) ^ (-1 / nm.γ) = Ex y / w y := fun y => by
    have h1 : q (w y) = Real.exp y * w y ^ nm.γ := by
      have h2 : Real.exp (yOf nm q (w y)) = q (w y) / w y ^ nm.γ := by
        unfold yOf
        rw [Real.exp_sub, Real.exp_log (hs.q_pos _ (hw0 y)), mul_comm nm.γ,
          ← Real.rpow_def_of_pos (hw0 y)]
      rw [hwy] at h2
      rw [h2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hw0 y) _).ne']
    rw [h1]
    exact nm.qOf_rpow (fun _ => y) (hw0 y)
  have hz : nm.z = 100000 := by norm_num [Params.z, nm]
  set lam : ℝ → ℝ := fun y => 1 / P y with hlam
  have lP : ∀ y, lam y * P y = 1 := fun y => one_div_mul_cancel (Ppos y).ne'
  have dE : ∀ y, HasDerivAt Ex (-(Ex y / 100)) y := fun y => nm.hasDerivAt_exp_γ y
  have hD : ∀ y, 1 / (nm.α + nm.A q (w y) - deriv F (w y)) ^ 2 = u y ^ 2 * lam y ^ 2 := fun y => by
    have h1 := (den_pos' hs hA rfl (hw0 y)).ne'
    have h2 := (upos y).ne'
    simp only [hlam]; rw [Pform]; field_simp
  have eqW : ∀ y, 100000 * lam y ^ 2 * (du y + u y) = Ex y - w y - u y := fun y => by
    have h := hs.eq26 (w y) (hw0 y)
    unfold Params.Eq26 at h
    rw [hrp, hz, div_eq_mul_one_div _ ((nm.α + nm.A q (w y) - deriv F (w y)) ^ 2), hD] at h
    have e1 : nm.r = 1 := rfl
    have e2 : nm.ρ = 2 := rfl
    rw [e1, e2] at h
    have hw := (hw0 y).ne'
    have h3 : (Ex y / w y - 1) / (2 - 1) * nm.A q (w y) * w y = (Ex y - w y) * nm.A q (w y) := by
      field_simp; ring
    rw [h3] at h
    have hAu := uA y
    have hdu' : du y = deriv (nm.A q) (w y) * u y ^ 3 := rfl
    rw [hdu']
    clear_value u du lam P
    linear_combination (u y) * h + (Ex y - w y
      - 100000 * lam y ^ 2 * u y * (u y * nm.A q (w y) + 1)) * hAu
  set V : ℝ → ℝ := fun y => w y - Ex y - F (w y) - 2 with hV
  have dFw : ∀ y, HasDerivAt (fun y => F (w y)) (deriv F (w y) * -u y) y := fun y =>
    (dF hs (hw0 y)).comp y (dw y)
  have dV : ∀ y, HasDerivAt V (1 + Ex y / 100 - 1 / lam y) y := fun y => by
    refine ((((dw y).sub (dE y)).sub (dFw y)).sub_const 2).congr_deriv ?_
    simp only [hlam, one_div_one_div, hP]; ring
  have dlam : ∀ y, HasDerivAt lam (V y / 100000 + 1 / 100000 / lam y - lam y) y := fun y => by
    have dP := ((du' y).add_const 1).sub
      ((du' y).mul ((dd_of hs.F_smooth (hw0 y)).comp y (dw y)))
    have h := (hasDerivAt_const y (1:ℝ)).div dP (Ppos y).ne'
    refine h.congr_deriv ?_
    have h27 := hs.eq27 (w y) (hw0 y)
    unfold Params.Eq27 at h27
    rw [hrp, hz, div_eq_mul_one_div _ ((nm.α + nm.A q (w y) - deriv F (w y)) ^ 2), hD] at h27
    have e1 : nm.r = 1 := rfl
    have e2 : nm.ρ = 2 := rfl
    have e3 : nm.α = 1 := rfl
    have e4 : nm.m = 0 := rfl
    have e5 : nm.ρbar = 0 := rfl
    rw [e1, e2, e3, e4, e5, Real.log_one] at h27
    have hw := (hw0 y).ne'
    have h3 : (Ex y / w y - 1) / (2 - 1) * deriv F (w y) * w y
        = (Ex y - w y) * deriv F (w y) := by field_simp; ring
    rw [h3] at h27
    have hW := eqW y
    have hAu := uA y
    have hl := lP y
    have hPd : P y = u y + 1 - u y * deriv F (w y) := rfl
    have hVd : V y = w y - Ex y - F (w y) - 2 := rfl
    have e6 : 1 / 100000 / lam y = P y / 100000 := by simp only [hlam]; field_simp
    rw [e6, hVd]
    have e7 : (0 * P y - 1 * (du y - (du y * deriv F (w y)
        + u y * (deriv (deriv F) (w y) * -u y)))) / P y ^ 2
        = -(lam y ^ 2) * (du y * (1 - deriv F (w y)) + u y ^ 2 * deriv (deriv F) (w y)) := by
      have := (Ppos y).ne'
      simp only [hlam]; field_simp; ring
    refine Eq.trans e7 ?_
    set a := nm.A q (w y)
    set f1 := deriv F (w y)
    set f2 := deriv (deriv F) (w y)
    have e8 : lam y = lam y ^ 2 * (u y + 1 - u y * f1) := by
      rw [← hPd]; linear_combination -(lam y) * hl
    rw [hPd]
    clear_value u du lam P V a f1 f2
    linear_combination (-1 / 100000) * h27 - (1 / 100000) * (1 - f1) * hW + e8
      - lam y ^ 2 * (2 * u y + u y * a + 1 - 2 * u y * f1) * hAu
  have wbot : Tendsto w atBot atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
    filter_upwards [eventually_lt_atBot (yOf nm q (max M 1))] with y hy
    exact (le_max_left M 1).trans ((ltw hM).mpr hy).le
  have wtop : Tendsto w atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hw0⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (yOf nm q ε)] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw0 y)]
    exact (wlt hε).mpr hy
  have Vid : ∀ y, w y - Ex y - V y = F (w y) + 2 := fun y => by simp only [hV]; ring
  refine ⟨w, u, du, lam, V, ⟨dw, du', upos, fun a b hab => ?_, hw0, wbot,
    wtop.mono_right nhdsWithin_le_nhds, fun y => one_div_pos.mpr (Ppos y), eqW, dlam, dV, ?_, ?_⟩⟩
  · exact one_div_le_one_div_of_le (Apos a) (hA (hw0 b) (hw0 a) (wanti hab))
  · obtain ⟨c, hc⟩ := hs.F_top
    exact ⟨c + 2, ((hc.comp wbot).add_const 2).congr fun y => (Vid y).symm⟩
  · obtain ⟨c, hc⟩ := hs.F_zero
    exact ⟨c + 2, ((hc.comp wtop).add_const 2).congr fun y => (Vid y).symm⟩

end KV
