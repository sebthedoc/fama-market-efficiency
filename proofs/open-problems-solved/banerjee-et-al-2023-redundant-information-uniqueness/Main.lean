import Mathlib
/-! Banerjee, Breon-Drish, Kaniel and Kremer (2023), scalar part. -/
open Real Filter Topology Set
namespace RedundantInfo

/-- The polynomial inequality behind the bound `1/9`. -/
lemma phi_nonneg {l B C : ℝ} (hl : 1 / 9 ≤ l) (hB : l < B) (hBC : B < C) (hC : C ≤ 1) :
    0 ≤ B * C * (B + C - 1 + l) + l * (B + C) * (1 - (B + C)) := by
  have hl1 : l < 1 := by linarith
  have hB0 : 0 < B := by linarith
  have hC0 : 0 < C := by linarith
  rcases le_or_gt 1 (B + C) with h | h
  · have h1 : 0 ≤ (1 - B) * (1 - C) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 - B) * (1 - C) * (B + C - 1 + l) := mul_nonneg h1 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg (B + C - 1)) (by linarith : 0 ≤ 1 - l)]
  · rcases le_or_gt (1 - l) (B + C) with h' | h'
    · have : 0 ≤ B * C * (B + C - 1 + l) := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ l * (B + C) * (1 - (B + C)) := mul_nonneg (by positivity) (by linarith)
      linarith
    · have h1 : 0 ≤ ((B + C) ^ 2 / 4 - B * C) * (1 - l - (B + C)) :=
        mul_nonneg (by nlinarith [sq_nonneg (B - C)]) (by linarith)
      have h2 : 0 ≤ (B + C) ^ 2 - (1 + 3 * l) * (B + C) + 4 * l := by
        nlinarith [sq_nonneg (B + C - (1 + 3 * l) / 2),
          mul_nonneg (by linarith : 0 ≤ 9 * l - 1) (by linarith : 0 ≤ 1 - l)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ (B + C) / 4) h2]

/-- `τ_p1` as a function of `B2`; `k = τz λ1²/γ²`, `s = x²/τη`. -/
noncomputable def q (k P s B : ℝ) : ℝ := k * B ^ 2 / (B ^ 2 / P + s) ^ 2

lemma q_pos {k P s B : ℝ} (hk : 0 < k) (hP : 0 < P) (hs : 0 ≤ s) (hB : 0 < B) : 0 < q k P s B := by
  unfold q; positivity

/-- Every solution lies between `l` and `1`. -/
lemma sol_range {l T K B : ℝ} (hT : 0 < T) (hK : 0 < K) (hl1 : l < 1)
    (h : T * (B - l) = K * (1 - B)) : l < B ∧ B < 1 := by
  constructor
  · by_contra h'; push Not at h'
    nlinarith [mul_nonneg hT.le (by linarith : 0 ≤ l - B), mul_pos hK (by linarith : 0 < 1 - B)]
  · by_contra h'; push Not at h'
    nlinarith [mul_pos hT (by linarith : 0 < B - l), mul_nonneg hK.le (by linarith : 0 ≤ B - 1)]

lemma no_two {k P s t K l B C : ℝ} (hk : 0 < k) (hP : 0 < P) (hs : 0 ≤ s) (ht : 0 < t)
    (hK : 0 < K) (hl : 1 / 9 ≤ l) (hl1 : l < 1) (hB : 0 < B) (hC : 0 < C)
    (h1 : (t + q k P s B) * (B - l) = K * (1 - B))
    (h2 : (t + q k P s C) * (C - l) = K * (1 - C)) (hBC : B < C) : False := by
  obtain ⟨b1, b2⟩ := sol_range (add_pos ht (q_pos hk hP hs hB)) hK hl1 h1
  obtain ⟨c1, c2⟩ := sol_range (add_pos ht (q_pos hk hP hs hC)) hK hl1 h2
  have hphi := phi_nonneg hl b1 hBC c2.le
  -- B² q(B) ≤ C² q(C)
  have hm : B ^ 2 * q k P s B ≤ C ^ 2 * q k P s C := by
    have e : ∀ X : ℝ, 0 < X → X ^ 2 * q k P s X = k * (X ^ 2 / (X ^ 2 / P + s)) ^ 2 := by
      intro X hX; unfold q; field_simp
    rw [e B hB, e C hC]
    have : B ^ 2 / (B ^ 2 / P + s) ≤ C ^ 2 / (C ^ 2 / P + s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : B ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : B ^ 2 * (C ^ 2 / P) = C ^ 2 * (B ^ 2 / P) := by ring
      nlinarith [mul_le_mul_of_nonneg_right h3 hs]
    gcongr
  have p1 : 0 < B - l := by linarith
  have p2 : 0 < C - l := by linarith
  have e1 : q k P s B = K * (1 - B) / (B - l) - t := by field_simp; linarith
  have e2 : q k P s C = K * (1 - C) / (C - l) - t := by field_simp; linarith
  rw [e1, e2] at hm
  have e3 : B ^ 2 * (K * (1 - B) / (B - l) - t) - C ^ 2 * (K * (1 - C) / (C - l) - t)
      = K * ((C - B) * (B * C * (B + C - 1 + l) + l * (B + C) * (1 - (B + C))))
        / ((B - l) * (C - l)) + t * (C ^ 2 - B ^ 2) := by
    field_simp; ring
  have e4 : 0 ≤ K * ((C - B) * (B * C * (B + C - 1 + l) + l * (B + C) * (1 - (B + C))))
        / ((B - l) * (C - l)) := by
    have : 0 ≤ C - B := by linarith
    positivity
  have e5 : 0 < t * (C ^ 2 - B ^ 2) := mul_pos ht (by nlinarith)
  linarith

lemma continuousOn_F {k P s t K l : ℝ} (hP : 0 < P) (hs : 0 ≤ s) :
    ContinuousOn (fun B => K * (1 - B) - (t + q k P s B) * (B - l)) (Ioi 0) := by
  have h1 : ContinuousOn (fun B : ℝ => k * B ^ 2) (Ioi 0) := by fun_prop
  have h2 : ContinuousOn (fun B : ℝ => (B ^ 2 / P + s) ^ 2) (Ioi 0) := by fun_prop
  have h3 : ContinuousOn (q k P s) (Ioi 0) := h1.div h2 (fun B hB => by
    have : (0:ℝ) < B := hB
    positivity)
  exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
    ((continuousOn_const.add h3).mul (continuousOn_id.sub continuousOn_const))

/-- A solution exists. -/
lemma sol_exists {k P s t K l : ℝ} (hk : 0 < k) (hP : 0 < P) (hs : 0 ≤ s) (ht : 0 < t)
    (hK : 0 < K) (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ B, 0 < B ∧ (t + q k P s B) * (B - l) = K * (1 - B) := by
  have hc := (continuousOn_F (k := k) (t := t) (K := K) (l := l) hP hs).mono
    (fun z (hz : z ∈ Icc l 1) => mem_Ioi.2 (hl.trans_le hz.1))
  have hq := q_pos hk hP hs one_pos
  obtain ⟨B, hB, h⟩ := intermediate_value_Icc' hl1 hc (show (0:ℝ) ∈ _ from
    ⟨by simp only [sub_self, mul_zero, zero_sub, neg_nonpos]
        exact mul_nonneg (by linarith) (by linarith),
     by simp only [sub_self, mul_zero, sub_zero]; exact mul_nonneg hK.le (by linarith)⟩)
  exact ⟨B, hl.trans_le hB.1, by simp only at h; linarith⟩

/-- Below `1/9`: parameters with three solutions, for `x² ∈ {0,1}`. -/
lemma three_sol {l y : ℝ} (hl : 0 < l) (hl9 : l < 1 / 9) (hy : 0 ≤ y) :
    ∃ e κ B1 B2 B3 : ℝ, 0 < e ∧ 0 < κ ∧ e * √κ ≤ 1 ∧ 0 < B1 ∧ B1 < B2 ∧ B2 < B3 ∧
      ∀ B ∈ ({B1, B2, B3} : Set ℝ), (e + q κ 1 (y * e) B) * (B - l) = (1 + e) * (1 - B) := by
  set b := (1 + 3 * l) / 4 with hb
  have hlb : l < b := by rw [hb]; linarith
  have hb1 : b < 1 := by rw [hb]; linarith
  have hb0 : 0 < b := by linarith
  set κ := b ^ 2 * (1 - b) / (b - l) with hκ
  have hbl : 0 < b - l := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hκ0 : 0 < κ := by positivity
  set Ph := fun B : ℝ => B * b * (B + b - 1 + l) + l * (B + b) * (1 - (B + b)) with hPh
  have hPb : Ph b < 0 := by
    have : Ph b = b * (2 * b ^ 2 - (1 + 3 * l) * b + 2 * l) := by simp only [hPh]; ring
    rw [this]
    apply mul_neg_of_pos_of_neg hb0
    rw [hb]; nlinarith [mul_pos (by linarith : 0 < 1 - 9 * l) (by linarith : 0 < 1 - l)]
  have hPc : Continuous Ph := by simp only [hPh]; fun_prop
  -- the limit function near b
  have hF0 : ∀ B, l < B → B < 1 → (1 - B) - κ * (B - l) / B ^ 2
      = (b - B) * Ph B / ((b - l) * B ^ 2) := by
    intro B h1 h2
    have : 0 < B := by linarith
    rw [hκ]; simp only [hPh]; field_simp; ring
  have ev : ∀ᶠ B in 𝓝 b, Ph B < 0 ∧ l < B ∧ B < 1 :=
    ((hPc.tendsto b).eventually (gt_mem_nhds hPb)).and ((lt_mem_nhds hlb).and (gt_mem_nhds hb1))
  obtain ⟨c1, ⟨p1, l1, u1⟩, h1⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Iio b))).exists
  obtain ⟨c2, ⟨p2, l2, u2⟩, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi b))).exists
  have h1 : c1 < b := h1
  have h2 : b < c2 := h2
  have c10 : 0 < c1 := by linarith
  have c20 : 0 < c2 := by linarith
  set F := fun e B : ℝ => (1 + e) * (1 - B) - (e + q κ 1 (y * e) B) * (B - l) with hF
  have hF00 : ∀ B, 0 < B → F 0 B = (1 - B) - κ * (B - l) / B ^ 2 := by
    intro B hB; simp only [hF, q]; field_simp; ring
  have n1 : F 0 c1 < 0 := by
    rw [hF00 c1 c10, hF0 c1 l1 u1]
    apply div_neg_of_neg_of_pos _ (by positivity)
    exact mul_neg_of_pos_of_neg (by linarith) p1
  have n2 : 0 < F 0 c2 := by
    rw [hF00 c2 c20, hF0 c2 l2 u2]
    apply div_pos _ (by positivity)
    exact mul_pos_of_neg_of_neg (by linarith) p2
  have hFc : ∀ B, 0 < B → ContinuousAt (fun e => F e B) 0 := by
    intro B hB
    have : (B ^ 2 / 1 + y * 0) ^ 2 ≠ 0 := by positivity
    simp only [hF, q]
    fun_prop (disch := assumption)
  have hsq : ContinuousAt (fun e : ℝ => e * √κ) 0 := by fun_prop
  have E1 := (hFc c1 c10).eventually (gt_mem_nhds n1)
  have E2 := (hFc c2 c20).eventually (lt_mem_nhds n2)
  have E3 := hsq.eventually (gt_mem_nhds (by simp : (0:ℝ) * √κ < 1))
  obtain ⟨e, ⟨⟨m1, m2⟩, m3⟩, he⟩ := ((((E1.and E2).and E3).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have he : 0 < e := he
  have hs : 0 ≤ y * e := by positivity
  have hc := continuousOn_F (k := κ) (t := e) (K := 1 + e) (l := l) one_pos hs
  have hc' : ∀ u v, l ≤ u → ContinuousOn (F e) (Icc u v) := fun u v hu =>
    hc.mono fun z hz => mem_Ioi.2 (by linarith [hz.1])
  have z1 : 0 < F e l := by
    simp only [hF, sub_self, mul_zero, sub_zero]; exact mul_pos (by linarith) (by linarith)
  have z2 : F e 1 < 0 := by
    simp only [hF, sub_self, mul_zero, zero_sub, neg_lt_zero]
    exact mul_pos (add_pos he (q_pos hκ0 one_pos hs one_pos)) (by linarith)
  obtain ⟨B1, r1, s1⟩ := intermediate_value_Ioo' l1.le (hc' l c1 le_rfl)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨m1, z1⟩)
  obtain ⟨B2, r2, s2⟩ := intermediate_value_Ioo (h1.trans h2).le (hc' c1 c2 l1.le)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨m1, m2⟩)
  obtain ⟨B3, r3, s3⟩ := intermediate_value_Ioo' u2.le (hc' c2 1 l2.le)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨z2, m2⟩)
  refine ⟨e, κ, B1, B2, B3, he, hκ0, m3.le, by linarith [r1.1], r1.2.trans r2.1,
    r2.2.trans r3.1, ?_⟩
  rintro B (rfl | rfl | rfl)
  · simp only [hF] at s1; linarith
  · simp only [hF] at s2; linarith
  · simp only [hF] at s3; linarith

open MeasureTheory ProbabilityTheory

/-- Expected CARA utility of a normally distributed wealth. -/
noncomputable def EU (g mean var : ℝ) : ℝ :=
  ∫ w, -Real.exp (-g * w) ∂(gaussianReal mean var.toNNReal)

lemma EU_eq (g mean : ℝ) {var : ℝ} (hv : 0 ≤ var) :
    EU g mean var = -Real.exp (-g * (mean - g * var / 2)) := by
  have h := congrFun (mgf_id_gaussianReal (μ := mean) (v := var.toNNReal)) (-g)
  simp only [mgf, id] at h
  rw [EU, integral_neg, h, Real.coe_toNNReal _ hv]
  congr 2; ring

lemma EU_le {g m1 v1 m2 v2 : ℝ} (hg : 0 < g) (h1 : 0 ≤ v1) (h2 : 0 ≤ v2) :
    EU g m1 v1 ≤ EU g m2 v2 ↔ m1 - g * v1 / 2 ≤ m2 - g * v2 / 2 := by
  rw [EU_eq _ _ h1, EU_eq _ _ h2, neg_le_neg_iff, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

lemma quad_max {A K y0 : ℝ} (hK : 0 < K) :
    (∀ y, A * y - K * y ^ 2 / 2 ≤ A * y0 - K * y0 ^ 2 / 2) ↔ y0 = A / K := by
  constructor
  · intro h
    have h1 := h (A / K)
    have h2 : A * (A / K) - K * (A / K) ^ 2 / 2 - (A * y0 - K * y0 ^ 2 / 2)
        = K / 2 * (y0 - A / K) ^ 2 := by field_simp; ring
    have h3 : (y0 - A / K) ^ 2 ≤ 0 := by
      by_contra h4; push Not at h4
      have : 0 < K / 2 * (y0 - A / K) ^ 2 := by positivity
      linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _))
    linarith
  · rintro rfl y
    have h2 : A * (A / K) - K * (A / K) ^ 2 / 2 - (A * y - K * y ^ 2 / 2)
        = K / 2 * (y - A / K) ^ 2 := by field_simp; ring
    have : 0 ≤ K / 2 * (y - A / K) ^ 2 := by positivity
    linarith

/-- (7), (8): the best demand. -/
lemma spec_opt {g A V d0 : ℝ} (hg : 0 < g) (hV : 0 < V) :
    (∀ d, EU g (A * d) (d ^ 2 * V) ≤ EU g (A * d0) (d0 ^ 2 * V)) ↔ d0 = A / (g * V) := by
  rw [← quad_max (by positivity : 0 < g * V)]
  refine forall_congr' fun d => ?_
  rw [EU_le hg (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-- An affine function of the state that vanishes almost everywhere has zero coefficients. -/
lemma affine_ae_zero {a b c d k : ℝ}
    (H : ∀ᵐ w : ℝ × ℝ × ℝ × ℝ, k + a * w.1 + b * w.2.1 + c * w.2.2.1 + d * w.2.2.2 = 0) :
    k = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h1 : (fun w : ℝ × ℝ × ℝ × ℝ => k + a * w.1 + b * w.2.1 + c * w.2.2.1 + d * w.2.2.2)
      = fun _ => 0 := by
    apply (Continuous.ae_eq_iff_eq volume (by fun_prop) continuous_const).1 H
  have h := fun w => congrFun h1 w
  have a0 := h (0, 0, 0, 0)
  have a1 := h (1, 0, 0, 0)
  have a2 := h (0, 1, 0, 0)
  have a3 := h (0, 0, 1, 0)
  have a4 := h (0, 0, 0, 1)
  simp at a0 a1 a2 a3 a4
  refine ⟨a0, ?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## The market and its linear equilibria (Section 4.1 of the article) -/

/-- The parameters. `x = 1` if the short-term project exists. `l1, l2` are the fractions
informed at dates 1 and 2; `t..` are precisions. -/
structure Market where
  (Vbar Zbar ebar x gam l1 l2 tth tu tz te : ℝ)
  x_eq : x = 0 ∨ x = 1
  gam_pos : 0 < gam
  l1_pos : 0 < l1
  l1_le : l1 ≤ 1
  l2_pos : 0 < l2
  l2_le : l2 ≤ 1
  tth_pos : 0 < tth
  tu_pos : 0 < tu
  tz_pos : 0 < tz
  te_pos : 0 < te

/-- The coefficients of (3), (4): `P1 = A1 + B1 s1`, `P2 = A2 + B2 s2 + C2 s1 + x η`,
`s1 = θ + b1 z1`, `s2 = θ + b2 z2`. -/
@[ext] structure Prices where
  (A1 B1 b1 A2 B2 C2 b2 : ℝ)

namespace Market
variable (e : Market)

/-- A linear equilibrium of the two trading dates, for given fractions informed.
The prices reveal the signals `s1`, `s2` (`B1, B2 ≠ 0`). Uninformed investors forecast `θ` by
`m s1` at date 1 and by `n1 s1 + n2 s2` at date 2; the errors are uncorrelated with the
signals, and `V1`, `V2` are their variances (for normal variables: Bayes' rule).
`w` stands for the public value `x η`. -/
def IsLinearEquilibrium (p : Prices) : Prop :=
  ∃ (X1I X1U : ℝ → ℝ → ℝ → ℝ) (X2I : ℝ → ℝ → ℝ → ℝ) (X2U : ℝ → ℝ → ℝ → ℝ → ℝ)
    (m V1 n1 n2 V2 : ℝ),
    p.B1 ≠ 0 ∧ p.B2 ≠ 0 ∧
    -- beliefs of the uninformed at date 1, (5)
    (1 / e.tth - m * (1 / e.tth + p.b1 ^ 2 / e.tz) = 0 ∧ V1 = 1 / e.tth - m / e.tth) ∧
    -- beliefs of the uninformed at date 2, (6)
    (1 / e.tth - n1 * (1 / e.tth + p.b1 ^ 2 / e.tz) - n2 / e.tth = 0 ∧
      1 / e.tth - n1 / e.tth - n2 * (1 / e.tth + p.b2 ^ 2 / e.tz) = 0 ∧
      V2 = 1 / e.tth - n1 / e.tth - n2 / e.tth) ∧
    -- (7) at date 2: the payoff is `V = Vbar + x η + θ + u`
    (∀ θ w P d, EU e.gam ((e.Vbar + w + θ - P) * d) (d ^ 2 * (1 / e.tu)) ≤
      EU e.gam ((e.Vbar + w + θ - P) * X2I θ w P) (X2I θ w P ^ 2 * (1 / e.tu))) ∧
    (∀ s1 s2 w P d,
      EU e.gam ((e.Vbar + w + (n1 * s1 + n2 * s2) - P) * d) (d ^ 2 * (1 / e.tu + V2)) ≤
      EU e.gam ((e.Vbar + w + (n1 * s1 + n2 * s2) - P) * X2U s1 s2 w P)
        (X2U s1 s2 w P ^ 2 * (1 / e.tu + V2))) ∧
    -- (7) at date 1: the payoff is `P2`
    (∀ θ s1 P d,
      EU e.gam ((p.A2 + p.B2 * θ + p.C2 * s1 + e.x * e.ebar - P) * d)
        (d ^ 2 * (p.B2 ^ 2 * (p.b2 ^ 2 / e.tz) + e.x ^ 2 / e.te)) ≤
      EU e.gam ((p.A2 + p.B2 * θ + p.C2 * s1 + e.x * e.ebar - P) * X1I θ s1 P)
        (X1I θ s1 P ^ 2 * (p.B2 ^ 2 * (p.b2 ^ 2 / e.tz) + e.x ^ 2 / e.te))) ∧
    (∀ s1 r P d,
      EU e.gam ((p.A2 + p.B2 * (m * s1) + p.C2 * s1 + e.x * e.ebar - P) * d)
        (d ^ 2 * (p.B2 ^ 2 * V1 + (p.B2 ^ 2 * (p.b2 ^ 2 / e.tz) + e.x ^ 2 / e.te))) ≤
      EU e.gam ((p.A2 + p.B2 * (m * s1) + p.C2 * s1 + e.x * e.ebar - P) * X1U s1 r P)
        (X1U s1 r P ^ 2 * (p.B2 ^ 2 * V1 + (p.B2 ^ 2 * (p.b2 ^ 2 / e.tz) + e.x ^ 2 / e.te)))) ∧
    -- (12) and (10): both markets clear in almost every state `(θ, z1, z2, η)`
    (∀ᵐ s : ℝ × ℝ × ℝ × ℝ,
      let s1 := s.1 + p.b1 * s.2.1
      let P1 := p.A1 + p.B1 * s1
      e.l1 * X1I s.1 s1 P1 + (1 - e.l1) * X1U s1 0 P1 = e.Zbar + s.2.1) ∧
    (∀ᵐ s : ℝ × ℝ × ℝ × ℝ,
      let s1 := s.1 + p.b1 * s.2.1
      let s2 := s.1 + p.b2 * s.2.2.1
      let P2 := p.A2 + p.B2 * s2 + p.C2 * s1 + e.x * s.2.2.2
      e.l2 * X2I s.1 (e.x * s.2.2.2) P2 + (1 - e.l2) * X2U s1 s2 (e.x * s.2.2.2) P2
        = e.Zbar + s.2.2.1)

/-- The coefficient conditions that clearing gives. -/
def Coef (p : Prices) (m n1 n2 a b c d : ℝ) : Prop :=
  ((c + d) * (p.A2 + e.x * e.ebar - p.A1) = e.gam * e.Zbar ∧
    c * p.B2 + ((c + d) * (p.C2 - p.B1) + d * p.B2 * m) = 0 ∧
    p.b1 * ((c + d) * (p.C2 - p.B1) + d * p.B2 * m) = e.gam) ∧
  ((a + b) * (e.Vbar - p.A2) = e.gam * e.Zbar ∧
    a + (b * n1 - (a + b) * p.C2) + (b * n2 - (a + b) * p.B2) = 0 ∧
    p.b1 * (b * n1 - (a + b) * p.C2) = 0 ∧
    p.b2 * (b * n2 - (a + b) * p.B2) = e.gam)

lemma total1 (p : Prices) (m v vU θ z1 z2 η : ℝ) (hv : 0 < v) (hU : 0 < vU) :
    e.l1 * ((p.A2 + p.B2 * θ + p.C2 * (θ + p.b1 * z1) + e.x * e.ebar
        - (p.A1 + p.B1 * (θ + p.b1 * z1))) / (e.gam * v))
      + (1 - e.l1) * ((p.A2 + p.B2 * (m * (θ + p.b1 * z1)) + p.C2 * (θ + p.b1 * z1)
        + e.x * e.ebar - (p.A1 + p.B1 * (θ + p.b1 * z1))) / (e.gam * vU)) - (e.Zbar + z1)
    = ((e.l1 / v + (1 - e.l1) / vU) * (p.A2 + e.x * e.ebar - p.A1) / e.gam - e.Zbar)
      + (e.l1 / v * p.B2 + ((e.l1 / v + (1 - e.l1) / vU) * (p.C2 - p.B1)
          + (1 - e.l1) / vU * p.B2 * m)) / e.gam * θ
      + (p.b1 * ((e.l1 / v + (1 - e.l1) / vU) * (p.C2 - p.B1)
          + (1 - e.l1) / vU * p.B2 * m) / e.gam - 1) * z1 + 0 * z2 + 0 * η := by
  have := e.gam_pos
  field_simp; ring

lemma total2 (p : Prices) (n1 n2 vU θ z1 z2 η : ℝ) (hU : 0 < vU) :
    e.l2 * ((e.Vbar + e.x * η + θ - (p.A2 + p.B2 * (θ + p.b2 * z2) + p.C2 * (θ + p.b1 * z1)
        + e.x * η)) / (e.gam * (1 / e.tu)))
      + (1 - e.l2) * ((e.Vbar + e.x * η + (n1 * (θ + p.b1 * z1) + n2 * (θ + p.b2 * z2))
        - (p.A2 + p.B2 * (θ + p.b2 * z2) + p.C2 * (θ + p.b1 * z1) + e.x * η)) / (e.gam * vU))
      - (e.Zbar + z2)
    = ((e.l2 * e.tu + (1 - e.l2) / vU) * (e.Vbar - p.A2) / e.gam - e.Zbar)
      + (e.l2 * e.tu + ((1 - e.l2) / vU * n1 - (e.l2 * e.tu + (1 - e.l2) / vU) * p.C2)
          + ((1 - e.l2) / vU * n2 - (e.l2 * e.tu + (1 - e.l2) / vU) * p.B2)) / e.gam * θ
      + (p.b1 * ((1 - e.l2) / vU * n1 - (e.l2 * e.tu + (1 - e.l2) / vU) * p.C2)) / e.gam * z1
      + (p.b2 * ((1 - e.l2) / vU * n2 - (e.l2 * e.tu + (1 - e.l2) / vU) * p.B2) / e.gam - 1)
          * z2 + 0 * η := by
  have := e.gam_pos
  have := e.tu_pos
  field_simp; ring

/-! ## The closed form -/

noncomputable def P : ℝ := e.tz * (e.l2 * e.tu / e.gam) ^ 2
noncomputable def k : ℝ := e.tz * (e.l1 / e.gam) ^ 2
noncomputable def s : ℝ := e.x ^ 2 / e.te
noncomputable def v (B : ℝ) : ℝ := B ^ 2 / e.P + e.s
/-- `τ_p1`. -/
noncomputable def Q (B : ℝ) : ℝ := q e.k e.P e.s B
/-- The equation `H(B2) = 0` in the form `τ_U1 (B2 - λ2) = (λ2 τu + τ_p2)(1 - B2)`. -/
def Sol (B : ℝ) : Prop := (e.tth + e.Q B) * (B - e.l2) = (e.l2 * e.tu + e.P) * (1 - B)

lemma P_pos : 0 < e.P := by
  have := e.tz_pos; have := e.l2_pos; have := e.tu_pos; have := e.gam_pos; unfold P; positivity
lemma k_pos : 0 < e.k := by
  have := e.tz_pos; have := e.l1_pos; have := e.gam_pos; unfold k; positivity
lemma s_nonneg : 0 ≤ e.s := by have := e.te_pos; unfold s; positivity
lemma v_pos {B : ℝ} (hB : 0 < B) : 0 < e.v B := by
  have := e.P_pos; have := e.s_nonneg; unfold v; positivity
lemma Q_pos {B : ℝ} (hB : 0 < B) : 0 < e.Q B := q_pos e.k_pos e.P_pos e.s_nonneg hB

/-- (34): `b1` and `b2`, and `τ_pt = τz / b_t²`. -/
lemma Q_eq {B : ℝ} (hB : 0 < B) : e.Q B = e.tz / (-(e.gam * e.v B / (e.l1 * B))) ^ 2 := by
  have h1 := e.v_pos hB; have := e.gam_pos; have := e.l1_pos
  change e.k * B ^ 2 / (e.v B) ^ 2 = _
  unfold k; field_simp
lemma P_eq : e.P = e.tz / (-(e.gam / (e.l2 * e.tu))) ^ 2 := by
  have := e.gam_pos; have := e.l2_pos; have := e.tu_pos
  unfold P; field_simp

/-- `Sol` is (35) as printed, with `τ_p1`, `τ_p2` from (34) put in, that is `H(B2) = 0`. -/
lemma sol_iff_35 {B : ℝ} (hB : 0 < B) : e.Sol B ↔
    B = (e.l2 * ((e.tth + e.Q B) + e.tu) + e.P) / ((e.tth + e.Q B) + e.l2 * e.tu + e.P) := by
  have := e.Q_pos hB; have := e.P_pos; have := e.tth_pos; have := e.l2_pos; have := e.tu_pos
  rw [eq_div_iff (by positivity)]
  unfold Sol
  constructor <;> intro h <;> linear_combination h

noncomputable def N (B : ℝ) : ℝ := e.tth + e.Q B + e.P
noncomputable def bb (B : ℝ) : ℝ := (1 - e.l2) / (1 / e.tu + 1 / e.N B)
noncomputable def cc (B : ℝ) : ℝ := e.l1 / e.v B
noncomputable def dd (B : ℝ) : ℝ := (1 - e.l1) / (B ^ 2 * (1 / (e.tth + e.Q B)) + e.v B)

/-- The prices that belong to a solution `B`. -/
noncomputable def pricesOf (B : ℝ) : Prices where
  B2 := B
  b2 := -(e.gam / (e.l2 * e.tu))
  b1 := -(e.gam * e.v B / (e.l1 * B))
  C2 := e.bb B * (e.Q B / e.N B) / (e.l2 * e.tu + e.bb B)
  A2 := e.Vbar - e.gam * e.Zbar / (e.l2 * e.tu + e.bb B)
  B1 := e.bb B * (e.Q B / e.N B) / (e.l2 * e.tu + e.bb B)
    + (e.cc B * B + e.dd B * B * (e.Q B / (e.tth + e.Q B))) / (e.cc B + e.dd B)
  A1 := e.Vbar - e.gam * e.Zbar / (e.l2 * e.tu + e.bb B) + e.x * e.ebar
    - e.gam * e.Zbar / (e.cc B + e.dd B)

/-- The beliefs at date 1 in closed form. -/
lemma belief1 {b1 m V1 q1 : ℝ} (hb : b1 ≠ 0) (hq : q1 = e.tz / b1 ^ 2) :
    (1 / e.tth - m * (1 / e.tth + b1 ^ 2 / e.tz) = 0 ∧ V1 = 1 / e.tth - m / e.tth) ↔
      m = q1 / (e.tth + q1) ∧ V1 = 1 / (e.tth + q1) := by
  have h1 := e.tth_pos; have h2 := e.tz_pos
  have hq0 : 0 < q1 := by rw [hq]; positivity
  have hb' : b1 ^ 2 / e.tz = 1 / q1 := by rw [hq]; field_simp
  rw [hb']
  constructor
  · rintro ⟨h, rfl⟩
    have : m = q1 / (e.tth + q1) := by
      rw [eq_div_iff (by positivity)]; field_simp at h; linarith
    refine ⟨this, ?_⟩
    rw [this]; field_simp; ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- The beliefs at date 2 in closed form. -/
lemma belief2 {b1 b2 n1 n2 V2 q1 q2 : ℝ} (hb : b1 ≠ 0) (hb2 : b2 ≠ 0)
    (hq : q1 = e.tz / b1 ^ 2) (hq2 : q2 = e.tz / b2 ^ 2) :
    (1 / e.tth - n1 * (1 / e.tth + b1 ^ 2 / e.tz) - n2 / e.tth = 0 ∧
      1 / e.tth - n1 / e.tth - n2 * (1 / e.tth + b2 ^ 2 / e.tz) = 0 ∧
      V2 = 1 / e.tth - n1 / e.tth - n2 / e.tth) ↔
      n1 = q1 / (e.tth + q1 + q2) ∧ n2 = q2 / (e.tth + q1 + q2) ∧
        V2 = 1 / (e.tth + q1 + q2) := by
  have h1 := e.tth_pos; have h2 := e.tz_pos
  have hq0 : 0 < q1 := by rw [hq]; positivity
  have hq20 : 0 < q2 := by rw [hq2]; positivity
  have hb' : b1 ^ 2 / e.tz = 1 / q1 := by rw [hq]; field_simp
  have hb2' : b2 ^ 2 / e.tz = 1 / q2 := by rw [hq2]; field_simp
  rw [hb', hb2']
  constructor
  · rintro ⟨h, h', rfl⟩
    have r : n1 / q1 = n2 / q2 := by
      have e1 : n1 / q1 = 1 / e.tth - n1 / e.tth - n2 / e.tth := by linear_combination -h
      have e2 : n2 / q2 = 1 / e.tth - n1 / e.tth - n2 / e.tth := by linear_combination -h'
      rw [e1, e2]
    have r1 : n1 = q1 * (n2 / q2) := by rw [← r]; field_simp
    have r2 : n2 = q2 / (e.tth + q1 + q2) := by
      rw [r1] at h'; rw [eq_div_iff (by positivity)]
      field_simp at h'; linarith
    have r3 : n1 = q1 / (e.tth + q1 + q2) := by rw [r1, r2]; field_simp
    refine ⟨r3, r2, ?_⟩
    rw [r3, r2]; field_simp; ring
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end Market

namespace Market
variable (e : Market)

/-- Every solution gives a linear equilibrium. -/
theorem equilibrium_of_sol {B : ℝ} (hB : 0 < B) (H : e.Sol B) :
    e.IsLinearEquilibrium (e.pricesOf B) := by
  have hg := e.gam_pos; have h1 := e.l1_pos; have h1' := e.l1_le; have h2 := e.l2_pos
  have h2' := e.l2_le; have ht := e.tth_pos; have hu := e.tu_pos; have hz := e.tz_pos
  have hQ := e.Q_pos hB; have hP := e.P_pos; have hv := e.v_pos hB
  have hN : 0 < e.N B := by unfold N; positivity
  have hl1 : 0 ≤ 1 - e.l1 := by linarith
  have hl2 : 0 ≤ 1 - e.l2 := by linarith
  have hbb : 0 ≤ e.bb B := by unfold bb; positivity
  have hcc : 0 < e.cc B := by unfold cc; positivity
  have hdd : 0 ≤ e.dd B := by unfold dd; positivity
  have ha : 0 < e.l2 * e.tu := by positivity
  have b1ne : (e.pricesOf B).b1 ≠ 0 := by
    simp only [pricesOf, ne_eq, neg_eq_zero]; positivity
  have b2ne : (e.pricesOf B).b2 ≠ 0 := by
    simp only [pricesOf, ne_eq, neg_eq_zero]; positivity
  have hvv : (e.pricesOf B).B2 ^ 2 * ((e.pricesOf B).b2 ^ 2 / e.tz) + e.x ^ 2 / e.te = e.v B := by
    have := e.P_eq
    simp only [pricesOf]; unfold v s; rw [this]; field_simp
  have hvU : 0 < B ^ 2 * (1 / (e.tth + e.Q B)) + e.v B := by positivity
  have hwU : 0 < 1 / e.tu + 1 / e.N B := by positivity
  set p := e.pricesOf B with hp
  have pB2 : p.B2 = B := rfl
  refine ⟨fun θ s1 P => (p.A2 + p.B2 * θ + p.C2 * s1 + e.x * e.ebar - P) / (e.gam * e.v B),
    fun s1 _ P => (p.A2 + p.B2 * (e.Q B / (e.tth + e.Q B) * s1) + p.C2 * s1 + e.x * e.ebar - P)
      / (e.gam * (B ^ 2 * (1 / (e.tth + e.Q B)) + e.v B)),
    fun θ w P => (e.Vbar + w + θ - P) / (e.gam * (1 / e.tu)),
    fun s1 s2 w P => (e.Vbar + w + (e.Q B / e.N B * s1 + e.P / e.N B * s2) - P)
      / (e.gam * (1 / e.tu + 1 / e.N B)),
    e.Q B / (e.tth + e.Q B), 1 / (e.tth + e.Q B), e.Q B / e.N B, e.P / e.N B, 1 / e.N B,
    ?_, hB.ne', (e.belief1 b1ne (e.Q_eq hB)).2 ⟨rfl, rfl⟩,
    (e.belief2 b1ne b2ne (e.Q_eq hB) e.P_eq).2 ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < p.B1 := by simp only [hp, pricesOf]; positivity
    exact this.ne'
  · intro θ w P; exact (spec_opt hg (by positivity : 0 < 1 / e.tu)).2 rfl
  · intro s1 s2 w P; exact (spec_opt hg hwU).2 rfl
  · intro θ s1 P; rw [hvv]; exact (spec_opt hg hv).2 rfl
  · intro s1 r P; rw [hvv, pB2]; exact (spec_opt hg hvU).2 rfl
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [← sub_eq_zero]
    refine (e.total1 p _ _ _ w.1 w.2.1 w.2.2.1 w.2.2.2 hv hvU).trans ?_
    change ((e.cc B + e.dd B) * _ / _ - _) + (e.cc B * _ + ((e.cc B + e.dd B) * _
      + e.dd B * _ * _)) / _ * _ + (_ * ((e.cc B + e.dd B) * _ + e.dd B * _ * _) / _ - 1) * _ + 0 * _ + 0 * _ = 0
    have k1 : (e.cc B + e.dd B) * (p.C2 - p.B1) + e.dd B * p.B2 * (e.Q B / (e.tth + e.Q B))
        = -(e.cc B * B) := by
      simp only [hp, pricesOf]; field_simp; ring
    have k2 : (e.cc B + e.dd B) * (p.A2 + e.x * e.ebar - p.A1) = e.gam * e.Zbar := by
      simp only [hp, pricesOf]; field_simp; ring
    have k3 : p.b1 * -(e.cc B * B) = e.gam := by
      simp only [hp, pricesOf]; unfold cc; field_simp
    rw [k1, k2, k3, pB2]; field_simp; ring
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [← sub_eq_zero]
    refine (e.total2 p _ _ _ w.1 w.2.1 w.2.2.1 w.2.2.2 hwU).trans ?_
    change ((e.l2 * e.tu + e.bb B) * _ / _ - _) + (_ + (e.bb B * _ - (_ + e.bb B) * _)
      + (e.bb B * _ - (_ + e.bb B) * _)) / _ * _ + (_ * (e.bb B * _ - (_ + e.bb B) * _)) / _ * _
      + (_ * (e.bb B * _ - (_ + e.bb B) * _) / _ - 1) * _ + 0 * _ = 0
    have k1 : (e.l2 * e.tu + e.bb B) * (e.Vbar - p.A2) = e.gam * e.Zbar := by
      simp only [hp, pricesOf]; field_simp; ring
    have k2 : e.bb B * (e.Q B / e.N B) - (e.l2 * e.tu + e.bb B) * p.C2 = 0 := by
      simp only [hp, pricesOf]; field_simp; ring
    have k3 : e.bb B * (e.P / e.N B) - (e.l2 * e.tu + e.bb B) * p.B2 = -(e.l2 * e.tu) := by
      rw [pB2]
      unfold Sol at H
      have hb' : e.bb B = (1 - e.l2) * e.tu * e.N B / (e.N B + e.tu) := by
        unfold bb; field_simp
      have hT : e.tth + e.Q B = e.N B - e.P := by unfold N; ring
      rw [hT] at H; rw [hb']; field_simp
      linear_combination -H
    have k4 : p.b2 * -(e.l2 * e.tu) = e.gam := by
      simp only [hp, pricesOf]; field_simp
    rw [k1, k2, k3, k4]; field_simp; ring

/-- Every linear equilibrium comes from a solution. -/
theorem sol_of_equilibrium {p : Prices} (H : e.IsLinearEquilibrium p) :
    ∃ B, 0 < B ∧ e.Sol B ∧ p = e.pricesOf B := by
  obtain ⟨X1I, X1U, X2I, X2U, m, V1, n1, n2, V2, hB1, hB2, hb1, hb2, o2I, o2U, o1I, o1U, cl1, cl2⟩
    := H
  have hg := e.gam_pos; have h1 := e.l1_pos; have h1' := e.l1_le; have h2 := e.l2_pos
  have h2' := e.l2_le; have ht := e.tth_pos; have hu := e.tu_pos; have hz := e.tz_pos
  have hte := e.te_pos
  have hV2 : 0 ≤ V2 := by
    have : V2 = (1 - n1 - n2) ^ 2 / e.tth + n1 ^ 2 * (p.b1 ^ 2 / e.tz)
        + n2 ^ 2 * (p.b2 ^ 2 / e.tz) := by
      linear_combination hb2.2.2 + n1 * hb2.1 + n2 * hb2.2.1
    rw [this]; positivity
  have hV1 : 0 ≤ V1 := by
    have : V1 = (1 - m) ^ 2 / e.tth + m ^ 2 * (p.b1 ^ 2 / e.tz) := by
      linear_combination hb1.2 + m * hb1.1
    rw [this]; positivity
  have hwU : 0 < 1 / e.tu + V2 := by positivity
  have f2I := fun θ w P => (spec_opt hg (by positivity : 0 < 1 / e.tu)).1 (o2I θ w P)
  have f2U := fun s1 s2 w P => (spec_opt hg hwU).1 (o2U s1 s2 w P)
  -- date 2
  obtain ⟨g1, g2, g3, g4, -⟩ := affine_ae_zero (by
    filter_upwards [cl2] with w hw
    simp only [f2I, f2U] at hw
    rw [← sub_eq_zero] at hw
    exact (e.total2 p n1 n2 _ w.1 w.2.1 w.2.2.1 w.2.2.2 hwU).symm.trans hw)
  have b2ne : p.b2 ≠ 0 := by intro h; rw [h] at g4; simp at g4
  set v := p.B2 ^ 2 * (p.b2 ^ 2 / e.tz) + e.x ^ 2 / e.te with hv
  have hv0 : 0 < v := by positivity
  have hvU : 0 < p.B2 ^ 2 * V1 + v := by positivity
  have f1I := fun θ s1 P => (spec_opt hg hv0).1 (o1I θ s1 P)
  have f1U := fun s1 r P => (spec_opt hg hvU).1 (o1U s1 r P)
  -- date 1
  obtain ⟨j1, j2, j3, -, -⟩ := affine_ae_zero (by
    filter_upwards [cl1] with w hw
    simp only [f1I, f1U] at hw
    rw [← sub_eq_zero] at hw
    exact (e.total1 p m _ _ w.1 w.2.1 w.2.2.1 w.2.2.2 hv0 hvU).symm.trans hw)
  have b1ne : p.b1 ≠ 0 := by intro h; rw [h] at j3; simp at j3
  -- the conditions without denominators
  set a := e.l2 * e.tu with ha
  set b := (1 - e.l2) / (1 / e.tu + V2) with hb
  set c := e.l1 / v with hc
  set d := (1 - e.l1) / (p.B2 ^ 2 * V1 + v) with hd
  have ha0 : 0 < a := by positivity
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hwU.le
  have hc0 : 0 < c := by positivity
  have hd0 : 0 ≤ d := div_nonneg (by linarith) hvU.le
  have G1 : (a + b) * (e.Vbar - p.A2) = e.gam * e.Zbar := by field_simp at g1; linarith
  have G2 : a + (b * n1 - (a + b) * p.C2) + (b * n2 - (a + b) * p.B2) = 0 :=
    (div_eq_zero_iff.1 g2).resolve_right hg.ne'
  have G3 : b * n1 - (a + b) * p.C2 = 0 :=
    (mul_eq_zero.1 ((div_eq_zero_iff.1 g3).resolve_right hg.ne')).resolve_left b1ne
  have G4 : p.b2 * (b * n2 - (a + b) * p.B2) = e.gam := by
    have := sub_eq_zero.1 g4; rwa [div_eq_one_iff_eq hg.ne'] at this
  have J1 : (c + d) * (p.A2 + e.x * e.ebar - p.A1) = e.gam * e.Zbar := by
    field_simp at j1; linarith
  have J2 : c * p.B2 + ((c + d) * (p.C2 - p.B1) + d * p.B2 * m) = 0 :=
    (div_eq_zero_iff.1 j2).resolve_right hg.ne'
  have J3 : p.b1 * ((c + d) * (p.C2 - p.B1) + d * p.B2 * m) = e.gam := by
    have := sub_eq_zero.1 j3; rwa [div_eq_one_iff_eq hg.ne'] at this
  have G5 : b * n2 - (a + b) * p.B2 = -a := by linarith
  have eb2 : p.b2 = -(e.gam / (e.l2 * e.tu)) := by
    rw [G5] at G4; rw [← ha]; field_simp; linarith
  have eP : e.P = e.tz / p.b2 ^ 2 := by rw [eb2]; exact e.P_eq
  have hP := e.P_pos
  have ev : v = e.v p.B2 := by
    rw [hv]; unfold Market.v Market.s; rw [eP]; field_simp
  have eb1 : p.b1 = -(e.gam * e.v p.B2 / (e.l1 * p.B2)) := by
    have : (c + d) * (p.C2 - p.B1) + d * p.B2 * m = -(c * p.B2) := by linarith
    have J4 : p.b1 * -(c * p.B2) = e.gam := by rw [← this]; exact J3
    have J5 : e.l1 = c * v := by rw [hc]; field_simp
    rw [← ev, ← J4, J5]
    clear_value c v
    field_simp
  -- beliefs
  set q1 := e.tz / p.b1 ^ 2 with hq1
  have hq10 : 0 < q1 := by positivity
  obtain ⟨m1, m2⟩ := (e.belief1 b1ne hq1).1 hb1
  obtain ⟨r1, r2, r3⟩ := (e.belief2 b1ne b2ne hq1 eP).1 hb2
  have hB : 0 < p.B2 := by
    have : p.B2 = (a + b * n2) / (a + b) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [this, r2]; positivity
  have eQ : e.Q p.B2 = q1 := by rw [e.Q_eq hB, ← eb1]
  have eN : e.N p.B2 = e.tth + q1 + e.P := by unfold N; rw [eQ]
  have ebb : b = e.bb p.B2 := by rw [hb, r3]; unfold bb; rw [eN]
  have ecc : c = e.cc p.B2 := by rw [hc, ev]; rfl
  have edd : d = e.dd p.B2 := by rw [hd, m2, ev]; unfold dd; rw [eQ]
  refine ⟨p.B2, hB, ?_, ?_⟩
  · unfold Sol
    rw [eQ]
    rw [r2, hb, r3, ha] at G5
    field_simp at G5
    have hne : e.tth + q1 + e.P ≠ 0 := by positivity
    linear_combination -G5
  · have hab : a + b ≠ 0 := by positivity
    have hcd : c + d ≠ 0 := by positivity
    have eC2 : p.C2 = b * (q1 / (e.tth + q1 + e.P)) / (a + b) := by
      rw [eq_div_iff hab, ← r1]; linarith
    have eA2 : p.A2 = e.Vbar - e.gam * e.Zbar / (a + b) := by
      rw [← G1]; field_simp; ring
    ext
    · change p.A1 = _ - e.gam * e.Zbar / (e.l2 * e.tu + e.bb p.B2) + _ - _ / (e.cc p.B2 + e.dd p.B2)
      rw [← ebb, ← ecc, ← edd, ← ha, ← eA2, ← J1]; field_simp; ring
    · change p.B1 = e.bb p.B2 * (e.Q p.B2 / e.N p.B2) / (e.l2 * e.tu + e.bb p.B2)
        + (e.cc p.B2 * p.B2 + e.dd p.B2 * p.B2 * (e.Q p.B2 / (e.tth + e.Q p.B2)))
          / (e.cc p.B2 + e.dd p.B2)
      rw [← ebb, ← ecc, ← edd, eQ, eN, ← ha, ← eC2, ← m1, ← sub_eq_iff_eq_add', eq_div_iff hcd]
      linarith
    · exact eb1
    · change p.A2 = _ - e.gam * e.Zbar / (e.l2 * e.tu + e.bb p.B2)
      rw [← ebb]; exact eA2
    · rfl
    · change p.C2 = e.bb p.B2 * (e.Q p.B2 / e.N p.B2) / (e.l2 * e.tu + e.bb p.B2)
      rw [← ebb, eQ, eN]; exact eC2
    · exact eb2

/-- **Linear equilibria are exactly the solutions of `H(B2) = 0`.** -/
theorem equilibrium_iff (p : Prices) :
    e.IsLinearEquilibrium p ↔ ∃ B, 0 < B ∧ e.Sol B ∧ p = e.pricesOf B :=
  ⟨e.sol_of_equilibrium, by rintro ⟨B, hB, H, rfl⟩; exact e.equilibrium_of_sol hB H⟩

theorem exists_equilibrium : ∃ p, e.IsLinearEquilibrium p := by
  have := e.P_pos; have := e.l2_pos; have := e.tu_pos
  obtain ⟨B, hB, h⟩ := sol_exists e.k_pos e.P_pos e.s_nonneg e.tth_pos
    (by positivity : 0 < e.l2 * e.tu + e.P) e.l2_pos e.l2_le
  exact ⟨_, e.equilibrium_of_sol hB h⟩

/-- **Uniqueness when at least one ninth are informed at date 2.** -/
theorem existsUnique_equilibrium (h : 1 / 9 ≤ e.l2) : ∃! p, e.IsLinearEquilibrium p := by
  obtain ⟨p, hp⟩ := e.exists_equilibrium
  refine ⟨p, hp, fun p' hp' => ?_⟩
  obtain ⟨B, hB, HB, rfl⟩ := e.sol_of_equilibrium hp
  obtain ⟨C, hC, HC, rfl⟩ := e.sol_of_equilibrium hp'
  have hP := e.P_pos; have h2 := e.l2_pos; have hu := e.tu_pos; have ht := e.tth_pos
  have hK : 0 < e.l2 * e.tu + e.P := by positivity
  have : C = B := by
    rcases e.l2_le.eq_or_lt with h1 | h1
    · have one : ∀ X, 0 < X → e.Sol X → X = 1 := by
        intro X hX HX
        have := e.Q_pos hX
        unfold Sol at HX; rw [h1] at HX
        have h3 : (e.tth + e.Q X + (1 * e.tu + e.P)) * (X - 1) = 0 := by linear_combination HX
        have h4 : e.tth + e.Q X + (1 * e.tu + e.P) ≠ 0 := by positivity
        have := (mul_eq_zero.1 h3).resolve_left h4
        linarith
      rw [one B hB HB, one C hC HC]
    · rcases lt_trichotomy B C with h' | h' | h'
      · exact (no_two e.k_pos hP e.s_nonneg ht hK h h1 hB hC HB HC h').elim
      · exact h'.symm
      · exact (no_two e.k_pos hP e.s_nonneg ht hK h h1 hC hB HC HB h').elim
  rw [this]

end Market

/-- **Three equilibria when fewer than one ninth are informed at date 2**, with the project
(`x = 1`) and without it (`x = 0`). -/
theorem three_equilibria {l x : ℝ} (hl : 0 < l) (hl9 : l < 1 / 9) (hx : x = 0 ∨ x = 1) :
    ∃ e : Market, e.l2 = l ∧ e.x = x ∧ ∃ p1 p2 p3 : Prices, p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      e.IsLinearEquilibrium p1 ∧ e.IsLinearEquilibrium p2 ∧ e.IsLinearEquilibrium p3 := by
  obtain ⟨ε, κ, B1, B2, B3, hε, hκ, h1, hB1, h12, h23, hs⟩ := three_sol hl hl9 (sq_nonneg x)
  have hsq : 0 < √κ := Real.sqrt_pos.2 hκ
  let e : Market :=
    { Vbar := 0, Zbar := 0, ebar := 0, x := x, gam := 1, l1 := ε * √κ, l2 := l, tth := ε,
      tu := ε / l, tz := 1 / ε ^ 2, te := 1 / ε,
      x_eq := hx
      gam_pos := one_pos
      l1_pos := by positivity
      l1_le := h1
      l2_pos := hl
      l2_le := by linarith
      tth_pos := hε
      tu_pos := by positivity
      tz_pos := by positivity
      te_pos := by positivity }
  have eP : e.P = 1 := by
    change 1 / ε ^ 2 * (l * (ε / l) / 1) ^ 2 = 1; field_simp
  have ek : e.k = κ := by
    change 1 / ε ^ 2 * (ε * √κ / 1) ^ 2 = κ
    rw [div_one, mul_pow, Real.sq_sqrt hκ.le]; field_simp
  have es : e.s = x ^ 2 * ε := by change x ^ 2 / (1 / ε) = _; field_simp
  have ea : e.l2 * e.tu = ε := by change l * (ε / l) = ε; field_simp
  have sol : ∀ B ∈ ({B1, B2, B3} : Set ℝ), e.Sol B := by
    intro B hB
    have := hs B hB
    unfold Market.Sol Market.Q
    rw [eP, ek, es, ea, add_comm ε 1]; exact this
  have hB2 := hB1.trans h12
  have hB3 := hB2.trans h23
  have ne : ∀ {B C : ℝ}, B < C → e.pricesOf B ≠ e.pricesOf C := by
    intro B C h h'
    have : B = C := congrArg Prices.B2 h'
    exact h.ne this
  exact ⟨e, rfl, rfl, _, _, _, ne h12, ne (h12.trans h23), ne h23,
    e.equilibrium_of_sol hB1 (sol _ (by simp)), e.equilibrium_of_sol hB2 (sol _ (by simp)),
    e.equilibrium_of_sol hB3 (sol _ (by simp))⟩

/-- **The exact answer.** For a given fraction `l` informed at date 2, with or without the
project, the linear equilibrium is unique for all values of the other parameters if and only
if `l ≥ 1/9`. -/
theorem unique_iff {l x : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hx : x = 0 ∨ x = 1) :
    (∀ e : Market, e.l2 = l → e.x = x → ∃! p, e.IsLinearEquilibrium p) ↔ 1 / 9 ≤ l := by
  constructor
  · intro H
    by_contra h; push Not at h
    obtain ⟨e, h1, h2, p1, p2, _, h12, -, -, e1, e2, -⟩ := three_equilibria hl h hx
    exact h12 ((H e h1 h2).unique e1 e2)
  · rintro h e rfl -
    exact e.existsUnique_equilibrium h

end RedundantInfo

#print axioms RedundantInfo.Market.equilibrium_iff
#print axioms RedundantInfo.three_equilibria
#print axioms RedundantInfo.unique_iff
