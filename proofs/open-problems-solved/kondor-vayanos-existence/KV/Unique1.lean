import KV.StatementU
import KV.NotMono1

/-!
# Uniqueness, part 1: `A > 0` for every solution, and the passage to `X` and `w`

UNIQUE.md, Sections 1 and 2. At a zero of `A`, (26) gives `A' < 0`; so after a zero `A < 0`, and
`y = log q - γ log w` rises, against `y → -∞`.
-/

open Set Filter Topology

noncomputable section

namespace KV

/-- What is used of a solution, in the variable `y`. -/
structure US (p : Params) (w v a X P P1 : ℝ → ℝ) : Prop where
  dw : ∀ y, HasDerivAt w (v y) y
  dv : ∀ y, HasDerivAt v (a y) y
  v_neg : ∀ y, v y < 0
  w_pos : ∀ y, 0 < w y
  w_top : Tendsto w atTop (𝓝 0)
  dX : ∀ y, HasDerivAt X (-P y) y
  dP : ∀ y, HasDerivAt P (P1 y) y
  P_pos : ∀ y, 0 < P y
  eqW : ∀ y, p.S / (2 * P y ^ 2) * (a y + v y) + (p.ρ - p.r) * v y - p.r * w y
    + Real.exp (-y / p.γ) = 0
  eqX : ∀ y, p.S / (2 * P y ^ 2) * (P y - P1 y) - (p.ρ - p.r) * P y - p.r * X y + p.Csrc y = 0
  F_bot : ∃ c, Tendsto (fun y => p.α * (w y - X y) - y) atBot (𝓝 c)
  F_top : ∃ c, Tendsto (fun y => p.α * (w y - X y) - y) atTop (𝓝 c)

section
variable {p : Params} {q F : ℝ → ℝ} (hs : p.IsSolution q F)
include hs

/-- At a zero of `A`, `A' < 0`. -/
lemma dA_neg {v : ℝ} (hv : 0 < v) (h0 : p.A q v = 0) : deriv (p.A q) v < 0 := by
  have h := hs.eq26 v hv
  have hd := hs.den_ne v hv
  have hz : 0 < p.z := by
    have := p.α_pos; have := p.S_pos; have := sub_pos.mpr p.r_lt_ρ
    unfold Params.z; positivity
  unfold Params.Eq26 at h
  rw [h0] at h hd
  have h2 : 0 < (p.α + 0 - deriv F v) ^ 2 := by positivity
  have h3 : p.z * deriv (p.A q) v / (p.α + 0 - deriv F v) ^ 2 = -1 := by
    simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_sub] at h ⊢
    linarith
  rw [div_eq_iff h2.ne'] at h3
  by_contra hc
  push Not at hc
  have := mul_nonneg hz.le hc
  linarith

/-- `A > 0` for every solution. -/
theorem A_pos_all {v : ℝ} (hv : 0 < v) : 0 < p.A q v := by
  by_contra hc
  push Not at hc
  -- a point `a ≥ v` with `A a < 0`
  obtain ⟨a, ha, hneg⟩ : ∃ a, 0 < a ∧ p.A q a < 0 := by
    rcases lt_or_eq_of_le hc with h | h
    · exact ⟨v, hv, h⟩
    · have h1 := sign_of_deriv_pos (g := fun t => -p.A q t) (dA hs hv).neg
        (neg_pos.mpr (dA_neg hs hv h)) (by simp [h])
      obtain ⟨t, ht1, ht2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi v))).exists
      have ht2' : v < t := ht2
      exact ⟨t, hv.trans ht2', by linarith [ht1.1 ht2']⟩
  have hall := stay_pos (G := fun t => -p.A q t) (a := a)
    (fun t ht => ((dA hs (ha.trans_le ht)).continuousAt.neg).continuousWithinAt) (by linarith)
    (fun y hy h0 _ => ⟨_, neg_pos.mpr (dA_neg hs (ha.trans hy) (by linarith)),
      (dA hs (ha.trans hy)).neg⟩)
  obtain ⟨t, h1, h2⟩ := (((y_top hs).eventually_lt_atBot (yOf p q a)).and
    (eventually_gt_atTop a)).exists
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ h2
    (fun s h => (dy hs (ha.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (ha.trans h.1))
  have h4 : (yOf p q t - yOf p q a) / (t - a) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [← hse] at h4
  linarith [hall s hs1.1.le]

lemma y_anti_all : StrictAntiOn (yOf p q) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) < a := ha
  obtain ⟨s, hs1, hse⟩ := exists_hasDerivAt_eq_slope (yOf p q) _ hab
    (fun s h => (dy hs (ha'.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun s h => dy hs (ha'.trans h.1))
  have h3 := A_pos_all hs (ha'.trans hs1.1)
  have h5 : 0 < b - a := by linarith
  have h4 : (yOf p q b - yOf p q a) / (b - a) < 0 := by rw [← hse]; linarith
  rw [div_lt_iff₀ h5, zero_mul] at h4
  linarith

/-- `α + A - F' > 0` for every solution: otherwise `F' > α` everywhere and `F` is unbounded. -/
theorem den_pos_all {v : ℝ} (hv : 0 < v) : 0 < p.α + p.A q v - deriv F v := by
  have hcont : ContinuousOn (fun v => p.α + p.A q v - deriv F v) (Ioi 0) := fun v hv =>
    (((dA hs hv).continuousAt.const_add _).sub (dd_of hs.F_smooth hv).continuousAt).continuousWithinAt
  by_contra hn
  push Not at hn
  have hall : ∀ t, 0 < t → p.α + p.A q t - deriv F t < 0 := by
    intro t ht
    by_contra hc
    push Not at hc
    obtain ⟨s, hs1, h0⟩ := isPreconnected_Ioi.intermediate_value (show v ∈ Ioi (0:ℝ) from hv)
      (show t ∈ Ioi (0:ℝ) from ht) hcont ⟨hn, hc⟩
    exact hs.den_ne s hs1 h0
  obtain ⟨c, hc⟩ := hs.F_top
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((hc.eventually (gt_mem_nhds (lt_add_one c))).and
    (eventually_gt_atTop 0))
  obtain ⟨t, ht, h1⟩ := exists_lt_of_deriv_le (f := fun t => -F t) (a := Y) p.α_pos
    (fun t ht => (dF hs (hY t ht).2).neg)
    (fun t ht => by
      have := (hY t ht).2
      linarith [hall t this, A_pos_all hs this]) (-(c + 1))
  linarith [(hY t ht).1]

omit hs in
/-- (W) from (26): `A₁ = A'(w)`, `f = F'(w)`. -/
lemma alg26 (p : Params) {A P A₁ f Q : ℝ} (v : ℝ) (hA : A ≠ 0) (hP : P ≠ 0)
    (hf : f = p.α + A - p.α * A * P)
    (h : 1 = (Q - p.r) / (p.ρ - p.r) * A * v - p.z * (A₁ + A ^ 2) / (p.α + A - f) ^ 2) :
    p.S / (2 * P ^ 2) * (-(A₁ / A ^ 3) + -(1 / A)) + (p.ρ - p.r) * -(1 / A) - p.r * v + Q * v = 0 := by
  have hd := (sub_pos.mpr p.r_lt_ρ).ne'
  have ha := p.α_pos.ne'
  have key : p.S / (2 * P ^ 2) * (-(A₁ / A ^ 3) + -(1 / A)) + (p.ρ - p.r) * -(1 / A) - p.r * v + Q * v
      = (p.ρ - p.r) / A * ((Q - p.r) / (p.ρ - p.r) * A * v
        - p.z * (A₁ + A ^ 2) / (p.α + A - f) ^ 2 - 1) := by
    have e : p.α + A - f = p.α * A * P := by rw [hf]; ring
    rw [e]; unfold Params.z
    field_simp
    ring
  rw [key, ← h]; ring

omit hs in
/-- (X) from (26) and (27): `f₂ = F''(w)`, `G = F(w)`. -/
lemma alg27 (p : Params) {A P A₁ f f₂ Q G : ℝ} (v y : ℝ) (hA : A ≠ 0) (hP : P ≠ 0)
    (hf : f = p.α + A - p.α * A * P) (hQ : Q * v = Real.exp (-y / p.γ))
    (h : 1 = (Q - p.r) / (p.ρ - p.r) * A * v - p.z * (A₁ + A ^ 2) / (p.α + A - f) ^ 2)
    (h' : 1 = (p.r * G - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar) / (p.ρ - p.r)
      + (Q - p.r) / (p.ρ - p.r) * f * v
      - p.z * (f₂ - A * (2 * p.α + A - 2 * f)) / (p.α + A - f) ^ 2) :
    p.S / (2 * P ^ 2) * (P - (A₁ / A ^ 3 * (1 - f / p.α) + f₂ / (p.α * A ^ 2)))
      - (p.ρ - p.r) * P - p.r * (v - (G + y) / p.α) + p.Csrc y = 0 := by
  have hd := (sub_pos.mpr p.r_lt_ρ).ne'
  have ha := p.α_pos.ne'
  have hW := alg26 p v hA hP hf h
  have key : p.S / (2 * P ^ 2) * (P - (A₁ / A ^ 3 * (1 - f / p.α) + f₂ / (p.α * A ^ 2)))
      - (p.ρ - p.r) * P - p.r * (v - (G + y) / p.α) + p.Csrc y
      = (p.S / (2 * P ^ 2) * (-(A₁ / A ^ 3) + -(1 / A)) + (p.ρ - p.r) * -(1 / A) - p.r * v + Q * v)
          * (1 - f / p.α)
        + (p.ρ - p.r) / p.α * ((p.r * G - p.r * Real.log p.r - p.α * p.m + p.ρ - p.ρbar)
          / (p.ρ - p.r) + (Q - p.r) / (p.ρ - p.r) * f * v
          - p.z * (f₂ - A * (2 * p.α + A - 2 * f)) / (p.α + A - f) ^ 2 - 1) := by
    have e : p.α + A - f = p.α * A * P := by rw [hf]; ring
    rw [e, hf]; unfold Params.z Params.Csrc Params.c0
    rw [← hQ]
    field_simp
    ring
  rw [key, hW, ← h']; ring

/-- Section 2 of UNIQUE.md. -/
theorem exists_US : ∃ w v a X P P1 : ℝ → ℝ, US p w v a X P P1 ∧
    ∀ t, 0 < t → w (yOf p q t) = t ∧ F t = p.α * (t - X (yOf p q t)) - yOf p q t := by
  have hα := p.α_pos
  choose w hw0 hwy using y_surj hs
  have hyw : ∀ v, 0 < v → w (yOf p q v) = v := fun v hv =>
    (y_anti_all hs).injOn (hw0 _) hv (hwy _)
  have wlt : ∀ {y v}, 0 < v → (w y < v ↔ yOf p q v < y) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti_all hs).lt_iff_gt hv (hw0 y)).symm
  have ltw : ∀ {y v}, 0 < v → (v < w y ↔ y < yOf p q v) := fun {y v} hv => by
    conv_rhs => rw [← hwy y]
    exact ((y_anti_all hs).lt_iff_gt (hw0 y) hv).symm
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
  have Apos : ∀ y, 0 < p.A q (w y) := fun y => A_pos_all hs (hw0 y)
  have dw : ∀ y, HasDerivAt w (-(1 / p.A q (w y))) y := fun y => by
    have h := HasDerivAt.of_local_left_inverse (wcont y) (dy hs (hw0 y))
      (neg_ne_zero.mpr (Apos y).ne') (Eventually.of_forall hwy)
    refine h.congr_deriv ?_
    rw [inv_neg, one_div]
  have du : ∀ y, HasDerivAt (fun y => 1 / p.A q (w y))
      (deriv (p.A q) (w y) / p.A q (w y) ^ 3) y := fun y => by
    have hn := (Apos y).ne'
    have h := (hasDerivAt_const y (1:ℝ)).div ((dA hs (hw0 y)).comp y (dw y)) hn
    refine h.congr_deriv ?_
    simp only [Function.comp]; field_simp; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, ∀ y, P y
      = (p.α + p.A q (w y) - deriv F (w y)) / (p.α * p.A q (w y)) := ⟨_, fun _ => rfl⟩
  have Ppos : ∀ y, 0 < P y := fun y => by
    rw [hP]; exact div_pos (den_pos_all hs (hw0 y)) (mul_pos hα (Apos y))
  have hf : ∀ y, deriv F (w y) = p.α + p.A q (w y) - p.α * p.A q (w y) * P y := fun y => by
    have := (Apos y).ne'
    rw [hP]; field_simp; ring
  have dFw : ∀ y, HasDerivAt (fun y => F (w y)) (deriv F (w y) * -(1 / p.A q (w y))) y := fun y =>
    (dF hs (hw0 y)).comp y (dw y)
  have hrp : ∀ y, (q (w y)) ^ (-1 / p.γ) = Real.exp (-y / p.γ) / w y := fun y => by
    have h1 : q (w y) = Real.exp y * w y ^ p.γ := by
      have h2 : Real.exp (yOf p q (w y)) = q (w y) / w y ^ p.γ := by
        unfold yOf
        rw [Real.exp_sub, Real.exp_log (hs.q_pos _ (hw0 y)), mul_comm p.γ,
          ← Real.rpow_def_of_pos (hw0 y)]
      rw [hwy] at h2
      rw [h2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hw0 y) _).ne']
    rw [h1]
    exact p.qOf_rpow (fun _ => y) (hw0 y)
  have hQ : ∀ y, (q (w y)) ^ (-1 / p.γ) * w y = Real.exp (-y / p.γ) := fun y => by
    rw [hrp, div_mul_cancel₀ _ (hw0 y).ne']
  have wbot : Tendsto w atBot atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
    filter_upwards [eventually_lt_atBot (yOf p q (max M 1))] with y hy
    exact (le_max_left M 1).trans ((ltw hM).mpr hy).le
  have wtop : Tendsto w atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hw0⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_gt_atTop (yOf p q ε)] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw0 y)]
    exact (wlt hε).mpr hy
  have Fid : ∀ y, p.α * (w y - (w y - (F (w y) + y) / p.α)) - y = F (w y) := fun y => by
    field_simp; ring
  refine ⟨w, fun y => -(1 / p.A q (w y)), fun y => -(deriv (p.A q) (w y) / p.A q (w y) ^ 3),
    fun y => w y - (F (w y) + y) / p.α, P,
    fun y => deriv (p.A q) (w y) / p.A q (w y) ^ 3 * (1 - deriv F (w y) / p.α)
      + deriv (deriv F) (w y) / (p.α * p.A q (w y) ^ 2),
    { dw := dw
      dv := fun y => (du y).neg
      v_neg := fun y => neg_neg_of_pos (one_div_pos.mpr (Apos y))
      w_pos := hw0
      w_top := wtop.mono_right nhdsWithin_le_nhds
      dX := fun y => ?_
      dP := fun y => ?_
      P_pos := Ppos
      eqW := fun y => ?_
      eqX := fun y => ?_
      F_bot := ?_
      F_top := ?_ }, fun t ht => ⟨hyw t ht, ?_⟩⟩
  · refine ((dw y).sub (((dFw y).add (hasDerivAt_id y)).div_const p.α)).congr_deriv ?_
    have := (Apos y).ne'
    rw [hP]; field_simp; ring
  · have e : P = fun y => 1 / p.α + 1 / p.A q (w y) - 1 / p.A q (w y) * deriv F (w y) / p.α := by
      funext y
      have := (Apos y).ne'
      rw [hP]; field_simp; ring
    rw [e]
    refine (((du y).const_add (1 / p.α)).sub (((du y).mul
      ((dd_of hs.F_smooth (hw0 y)).comp y (dw y))).div_const p.α)).congr_deriv ?_
    have := (Apos y).ne'
    simp only [Function.comp]
    field_simp; ring
  · have h := hs.eq26 (w y) (hw0 y)
    rw [← hQ y]
    exact alg26 p (w y) (Apos y).ne' (Ppos y).ne' (hf y) h
  · exact alg27 p (w y) y (Apos y).ne' (Ppos y).ne' (hf y) (hQ y) (hs.eq26 (w y) (hw0 y))
      (hs.eq27 (w y) (hw0 y))
  · obtain ⟨c, hc⟩ := hs.F_top
    exact ⟨c, (hc.comp wbot).congr fun y => (Fid y).symm⟩
  · obtain ⟨c, hc⟩ := hs.F_zero
    exact ⟨c, (hc.comp wtop).congr fun y => (Fid y).symm⟩
  · simp only [hyw t ht]; field_simp; ring

end
end KV
#print axioms KV.exists_US
