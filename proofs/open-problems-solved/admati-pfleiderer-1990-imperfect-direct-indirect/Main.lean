import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Admati and Pfleiderer (Econometrica 1990), Footnote 18 (p. 916)

Anat R. Admati and Paul Pfleiderer, "Direct and Indirect Sale of Information",
Econometrica 58(4), 1990, pp. 901-928, Proposition 6.3 and Footnote 18.

Question: does Proposition 6.3 (do not offer both direct and indirect sale) extend
to an imperfectly informed seller (`t = sigma_theta^2 > 0`)?

Answer: no.

* `split_counterexample_t1_z_half`: an exact economy (`t = 1`, `z = 1/2`) in which a
  share of traders buys only the direct signal and the rest only the fund. Both groups
  are optimal among all four choices and the market clears. The seller earns more than
  with any pure indirect sale and any pure direct sale.
* `admati_pfleiderer_1990_interior_share` and `..._interior_share_of_max`: the result
  does survive, for every share of buyers, when the buyers of the signal also hold
  fund shares.
* `admati_pfleiderer_1990_footnote18`: the case where every trader buys both
  (the case of the printed proof, pp. 925-926); `concrete_instance_footnote18` is an instance.

That a trader's expected utility is the determinant formula `Δ` (the Gaussian-CARA
integral) is proved on paper (PROOF.md), not here. No split gain was found numerically
at `t = 0`, but that is not proved.
-/

namespace AP1990

noncomputable section

/-- Regression coefficient of payoff `F` on seller signal `S = F + θ`. -/
def α (t : ℝ) : ℝ := 1 / (1 + t)

/-- Conditional variance `Var(F | S) = t / (1 + t)`. -/
def Vη (t : ℝ) : ℝ := t / (1 + t)

/-- Conditional variance `Var(S | P̃)` where `P̃ = r S - Z`. -/
def Vξ (t z r : ℝ) : ℝ := z * (1 + t) / (r ^ 2 * (1 + t) + z)

/-- The quadratic factor `2 α u - Vη u²` appearing in `Δ₀`. -/
def q (t u : ℝ) : ℝ := 2 * α t * u - Vη t * u ^ 2

/-- Uninformed determinant factor `Δ₀(u; r) = 1 + q(u) Vξ(r)`. -/
def Δ₀ (t z r u : ℝ) : ℝ := 1 + q t u * Vξ t z r

/-- Informed determinant factor `Δ(x, v; p, r)`. -/
def Δ (t z p r x v : ℝ) : ℝ :=
  Δ₀ t z r (x + v) - (v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r)

/-- Signal-weight proportionality factor `K = Vξ / (Vη + α² Vξ)`. -/
def K (t z r : ℝ) : ℝ := Vξ t z r / (Vη t + (α t) ^ 2 * Vξ t z r)

/-- Marginal value function `g(u; r) = (α - Vη u) Vξ(r) / Δ₀(u; r)`. -/
def g (t z r u : ℝ) : ℝ := (α t - Vη t * u) * Vξ t z r / Δ₀ t z r u

/-- Pure-indirect profit (`p = 0`) when each trader holds `x` fund shares. -/
def piInd (t z x : ℝ) : ℝ := x * g t z x x

/-- Total seller profit when selling fund shares `x` at price `δ` and direct signal at fee `φ`. -/
def piMix (δ x φ : ℝ) : ℝ := x * δ + φ

/-! ### Basic positivity and monotonicity lemmas -/

lemma α_pos {t : ℝ} (ht : 0 ≤ t) : 0 < α t := by
  unfold α; positivity

lemma Vη_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Vη t := by
  unfold Vη; positivity

lemma Vη_pos {t : ℝ} (ht : 0 < t) : 0 < Vη t := by
  unfold Vη; positivity

lemma Vξ_pos {t z r : ℝ} (ht : 0 ≤ t) (hz : 0 < z) : 0 < Vξ t z r := by
  unfold Vξ
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < r ^ 2 * (1 + t) + z := by positivity
  positivity

lemma Vξ_strictAnti_of_nonneg {t z r₁ r₂ : ℝ} (ht : 0 ≤ t) (hz : 0 < z)
    (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) : Vξ t z r₂ < Vξ t z r₁ := by
  unfold Vξ
  have ht1 : 0 < 1 + t := by linarith
  have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith
  have hd1 : 0 < r₁ ^ 2 * (1 + t) + z := by positivity
  have hd2 : 0 < r₂ ^ 2 * (1 + t) + z := by positivity
  exact div_lt_div_of_pos_left (by positivity) hd1 (by nlinarith)

lemma K_pos {t z r : ℝ} (ht : 0 ≤ t) (hz : 0 < z) : 0 < K t z r := by
  unfold K
  have hα : 0 < α t := α_pos ht
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hd : 0 < Vη t + (α t) ^ 2 * Vξ t z r := by positivity
  positivity

lemma α_sub_Vη_mul {t u : ℝ} (ht : 0 ≤ t) :
    α t - Vη t * u = (1 - t * u) / (1 + t) := by
  unfold α Vη
  have h1 : (1 + t) ≠ 0 := by linarith
  field_simp

lemma α_sub_Vη_pos {t u : ℝ} (ht : 0 ≤ t) (hu : t * u < 1) :
    0 < α t - Vη t * u := by
  rw [α_sub_Vη_mul ht]
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t * u := by linarith
  positivity

lemma q_eq {t u : ℝ} (ht : 0 ≤ t) :
    q t u = u * (2 - t * u) / (1 + t) := by
  unfold q α Vη
  have h1 : (1 + t) ≠ 0 := by linarith
  field_simp

lemma q_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu0 : 0 ≤ u) (hut : t * u < 1) :
    0 ≤ q t u := by
  rw [q_eq ht]
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 ≤ 2 - t * u := by linarith
  positivity

lemma q_pos {t u : ℝ} (ht : 0 ≤ t) (hu0 : 0 < u) (hut : t * u < 1) :
    0 < q t u := by
  rw [q_eq ht]
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 - t * u := by linarith
  positivity

lemma q_strictMono {t u₁ u₂ : ℝ} (ht : 0 ≤ t) (h12 : u₁ < u₂) (h2t : t * u₂ ≤ 1) :
    q t u₁ < q t u₂ := by
  have hdiff : q t u₂ - q t u₁ = (u₂ - u₁) * (2 - t * (u₁ + u₂)) / (1 + t) := by
    rw [q_eq ht, q_eq ht]
    have h1 : (1 + t) ≠ 0 := by linarith
    field_simp
    ring
  have h1t : t * u₁ < 1 := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      nlinarith
  have hpos : 0 < 2 - t * (u₁ + u₂) := by linarith
  have hden : 0 < 1 + t := by linarith
  linarith [div_pos (mul_pos (sub_pos.mpr h12) hpos) hden]

lemma Δ₀_pos {t z r u : ℝ} (ht : 0 ≤ t) (hz : 0 < z) (hu0 : 0 ≤ u) (hut : t * u < 1) :
    0 < Δ₀ t z r u := by
  unfold Δ₀
  have hq : 0 ≤ q t u := q_nonneg ht hu0 hut
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  linarith [mul_nonneg hq (le_of_lt hVξ)]

lemma g_strictAnti {t z r u₁ u₂ : ℝ} (ht : 0 ≤ t) (hz : 0 < z)
    (hu₁ : 0 ≤ u₁) (h12 : u₁ < u₂) (h2t : t * u₂ < 1) :
    g t z r u₂ < g t z r u₁ := by
  unfold g
  have h1t : t * u₁ < 1 := by nlinarith
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hΔ₁ : 0 < Δ₀ t z r u₁ := Δ₀_pos ht hz hu₁ h1t
  have hΔ₂ : 0 < Δ₀ t z r u₂ := Δ₀_pos ht hz (by linarith) h2t
  have hnum₁ : 0 < (α t - Vη t * u₁) * Vξ t z r := mul_pos (α_sub_Vη_pos ht h1t) hVξ
  have hnum_le : (α t - Vη t * u₂) * Vξ t z r ≤ (α t - Vη t * u₁) * Vξ t z r := by
    have hVη : 0 ≤ Vη t := Vη_nonneg ht
    have h1 : α t - Vη t * u₂ ≤ α t - Vη t * u₁ := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (le_of_lt hVξ)
  have hΔ_lt : Δ₀ t z r u₁ < Δ₀ t z r u₂ := by
    unfold Δ₀
    have hq_lt : q t u₁ < q t u₂ := q_strictMono ht h12 (le_of_lt h2t)
    nlinarith
  calc (α t - Vη t * u₂) * Vξ t z r / Δ₀ t z r u₂
      ≤ (α t - Vη t * u₁) * Vξ t z r / Δ₀ t z r u₂ :=
        div_le_div_of_nonneg_right hnum_le (le_of_lt hΔ₂)
    _ < (α t - Vη t * u₁) * Vξ t z r / Δ₀ t z r u₁ :=
        div_lt_div_of_pos_left hnum₁ hΔ₁ hΔ_lt

/-! ### Exact 3×3 Gaussian–CARA determinant and Schur complement reduction -/

/-- Exact identity reducing the 2×2 submatrix determinant `det(Q₀ A₀)` to `Δ(x, v; p, r)`. -/
theorem det_QA0_eq_Δ {t z p r x v : ℝ} (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p) :
    let R := x + v
    let vxi := Vξ t z r
    let veta := Vη t
    let a := α t
    let a11 := 1 / vxi + 2 * a * R - veta * R ^ 2
    let a12 := a * v - veta * R * v
    let a22 := p - veta * v ^ 2
    (vxi / p) * (a11 * a22 - a12 ^ 2) = Δ t z p r x v := by
  dsimp only
  have hvxi : Vξ t z r ≠ 0 := ne_of_gt (Vξ_pos ht hz)
  have hp0 : p ≠ 0 := ne_of_gt hp
  unfold Δ Δ₀ q
  field_simp
  ring

/-- Exact Schur complement maximization over the own-account price loading `c₁`.
For every `c₁ : ℝ`, the Schur complement of `A₀` in `A = Q⁻¹ + M` is bounded above by
`1 / V_P + c₂² / (Vη + α² Vξ)`, which is independent of `(x, v, p)`. -/
theorem schur_le_max {t z p r x v c2 V_P c1 : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p) (hΔ : 0 < Δ t z p r x v) :
    let R := x + v
    let vxi := Vξ t z r
    let veta := Vη t
    let a := α t
    let a11 := 1 / vxi + 2 * a * R - veta * R ^ 2
    let a12 := a * v - veta * R * v
    let a22 := p - veta * v ^ 2
    let detA0 := a11 * a22 - a12 ^ 2
    let m1 := c2 * R + (a - veta * R) * c1
    let m2 := c2 * v - veta * v * c1
    let q0 := 1 / V_P + 2 * c1 * c2 - veta * c1 ^ 2
    let schur := q0 - (a22 * m1 ^ 2 - 2 * a12 * m1 * m2 + a11 * m2 ^ 2) / detA0
    schur ≤ 1 / V_P + c2 ^ 2 / (veta + a ^ 2 * vxi) := by
  dsimp only
  have hvxi_pos : 0 < Vξ t z r := Vξ_pos ht hz
  have hvxi : Vξ t z r ≠ 0 := ne_of_gt hvxi_pos
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hden_pos : 0 < Vη t + (α t) ^ 2 * Vξ t z r := by
    have hα := α_pos ht
    have hVη := Vη_nonneg ht
    positivity
  have hden : Vη t + (α t) ^ 2 * Vξ t z r ≠ 0 := ne_of_gt hden_pos
  have hdet_eq : (Vξ t z r / p) *
      ((1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
        (α t * v - Vη t * (x + v) * v) ^ 2) = Δ t z p r x v :=
    det_QA0_eq_Δ ht hz hp
  have hdet_pos : 0 < (1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) *
      (p - Vη t * v ^ 2) - (α t * v - Vη t * (x + v) * v) ^ 2 := by
    have hfactor : 0 < Vξ t z r / p := div_pos hvxi_pos hp
    nlinarith
  have hdet : (1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
      (α t * v - Vη t * (x + v) * v) ^ 2 ≠ 0 := ne_of_gt hdet_pos
  suffices hsq : 0 ≤ (1 / V_P + c2 ^ 2 / (Vη t + (α t) ^ 2 * Vξ t z r)) -
      (1 / V_P + 2 * c1 * c2 - Vη t * c1 ^ 2 -
        ((p - Vη t * v ^ 2) * (c2 * (x + v) + (α t - Vη t * (x + v)) * c1) ^ 2 -
          2 * (α t * v - Vη t * (x + v) * v) *
            (c2 * (x + v) + (α t - Vη t * (x + v)) * c1) * (c2 * v - Vη t * v * c1) +
          (1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) *
            (c2 * v - Vη t * v * c1) ^ 2) /
          ((1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
            (α t * v - Vη t * (x + v) * v) ^ 2)) by linarith
  have hnum_id :
      (1 / V_P + c2 ^ 2 / (Vη t + (α t) ^ 2 * Vξ t z r)) -
      (1 / V_P + 2 * c1 * c2 - Vη t * c1 ^ 2 -
        ((p - Vη t * v ^ 2) * (c2 * (x + v) + (α t - Vη t * (x + v)) * c1) ^ 2 -
          2 * (α t * v - Vη t * (x + v) * v) *
            (c2 * (x + v) + (α t - Vη t * (x + v)) * c1) * (c2 * v - Vη t * v * c1) +
          (1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) *
            (c2 * v - Vη t * v * c1) ^ 2) /
          ((1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
            (α t * v - Vη t * (x + v) * v) ^ 2))
      =
      (c1 * (Vη t + (α t) ^ 2 * Vξ t z r) - c2 * (1 + α t * (x + v) * Vξ t z r)) ^ 2 /
        (Δ t z p r x v * (Vη t + (α t) ^ 2 * Vξ t z r)) := by
    have hΔ0 : Δ t z p r x v ≠ 0 := ne_of_gt hΔ
    have hΔ_poly : p * Δ t z p r x v =
        p * (1 + (2 * α t * (x + v) - Vη t * (x + v) ^ 2) * Vξ t z r) -
          v ^ 2 * (Vη t + (α t) ^ 2 * Vξ t z r) := by
      unfold Δ Δ₀ q; field_simp
    have hdet_poly : Vξ t z r *
        ((1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
          (α t * v - Vη t * (x + v) * v) ^ 2) = p * Δ t z p r x v := by
      rw [← hdet_eq]; field_simp
    have hden' : Vξ t z r * (α t) ^ 2 + Vη t ≠ 0 := by linarith
    have hP_ne : p * Δ t z p r x v ≠ 0 := mul_ne_zero hp0 hΔ0
    rw [show Δ t z p r x v * (Vη t + (α t) ^ 2 * Vξ t z r) =
        (p * Δ t z p r x v) * (Vη t + (α t) ^ 2 * Vξ t z r) / p by field_simp]
    rw [show (1 / Vξ t z r + 2 * α t * (x + v) - Vη t * (x + v) ^ 2) * (p - Vη t * v ^ 2) -
          (α t * v - Vη t * (x + v) * v) ^ 2 =
        (p * Δ t z p r x v) / Vξ t z r by rw [← hdet_poly]; field_simp]
    field_simp [hP_ne, hden, hden', hvxi, hp0]
    simp only [mul_assoc, hΔ_poly]
    ring
  rw [hnum_id]; positivity

/-! ### Exact formula for `Δ` at the informed trader's optimal direct-signal weight `v` -/

lemma Δ_at_opt_v {t z p r x v : ℝ} (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hr : r = x + v) (hv : v = p * K t z r * (α t - Vη t * r)) :
    Δ t z p r x v = Δ₀ t z r r - v * (α t - Vη t * r) * Vξ t z r := by
  unfold Δ
  rw [← hr]
  have hden : Vη t + (α t) ^ 2 * Vξ t z r ≠ 0 := by
    have hα := α_pos ht
    have hVη := Vη_nonneg ht
    have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
    positivity
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hv2 : (v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r) =
      v * (α t - Vη t * r) * Vξ t z r := by
    calc (v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r)
        = (v / p) * (Vη t + (α t) ^ 2 * Vξ t z r) * v := by ring
      _ = (K t z r * (α t - Vη t * r)) * (Vη t + (α t) ^ 2 * Vξ t z r) * v := by
            rw [hv]; field_simp
      _ = v * (α t - Vη t * r) * Vξ t z r := by
            have hden' : Vξ t z r * (α t) ^ 2 + Vη t ≠ 0 := by
              intro h; apply hden; rw [← h]; ring
            unfold K
            rw [show Vη t + (α t) ^ 2 * Vξ t z r = Vξ t z r * (α t) ^ 2 + Vη t by ring]
            field_simp [hden']
  linarith

lemma Δ_at_opt_v_alt {t z p r x v : ℝ} (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hr : r = x + v) (hv : v = p * K t z r * (α t - Vη t * r)) :
    Δ t z p r x v = Δ₀ t z r x + v * (α t - Vη t * x) * Vξ t z r := by
  rw [Δ_at_opt_v ht hz hp hr hv]
  unfold Δ₀ q
  rw [hr]
  ring

lemma Δ_at_opt_v_pos {t z p r x v : ℝ} (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hx : 0 ≤ x) (hxt : t * x < 1)
    (hr : r = x + v) (hv : v = p * K t z r * (α t - Vη t * r)) :
    0 < v ∧ x < r ∧ t * r < 1 ∧ 0 < Δ t z p r x v := by
  have hK : 0 < K t z r := K_pos ht hz
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hlin : (1 + p * K t z r * Vη t) * v = p * K t z r * (α t - Vη t * x) := by
    have h1 : v = p * K t z r * (α t - Vη t * (x + v)) := by
      calc v = p * K t z r * (α t - Vη t * r) := hv
        _ = p * K t z r * (α t - Vη t * (x + v)) := by rw [hr]
    linarith
  have hfac_pos : 0 < 1 + p * K t z r * Vη t := by positivity
  have ha0_pos : 0 < α t - Vη t * x := α_sub_Vη_pos ht hxt
  have hv_pos : 0 < v := by
    have hrhs : 0 < p * K t z r * (α t - Vη t * x) := by positivity
    nlinarith
  have hxr : x < r := by linarith
  have hrt : t * r < 1 := by
    have hαr : 0 < α t - Vη t * r := by
      have hpos : 0 < p * K t z r * (α t - Vη t * r) := by linarith [hv]
      nlinarith
    rw [α_sub_Vη_mul ht] at hαr
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - t * r := by
      exact (div_pos_iff_of_pos_right h1).mp hαr
    linarith
  have hΔ_pos : 0 < Δ t z p r x v := by
    rw [Δ_at_opt_v_alt ht hz hp hr hv]
    have hΔ₀x : 0 < Δ₀ t z r x := Δ₀_pos ht hz hx hxt
    have hterm : 0 < v * (α t - Vη t * x) * Vξ t z r := by positivity
    linarith
  exact ⟨hv_pos, hxr, hrt, hΔ_pos⟩

/-! ### Main Theorem: Footnote 18 of Admati and Pfleiderer (1990) -/

/-- **Main Theorem (Admati & Pfleiderer 1990, Footnote 18 & Proposition 6.3).**

For every `t ≥ 0` (`t = σ_θ²`), `z > 0` (`z = σ_Z²`), `p > 0` (`p = 1/σ_ε²`),
and `x ≥ 0` with `t * x < 1`, in any symmetric linear-pricing equilibrium
`(v, r, x_u, δ, φ)` where traders hold `x` fund shares at price `δ` and buy
the direct signal `S + ε` at fixed fee `φ` (while an uninformed trader may
choose any `x_u ≥ 0` fund shares at price `δ`), we have:
1. `x_u < r` (the uninformed trader holds strictly fewer fund shares than the
   equilibrium market-clearing ratio `r = x + v`),
2. `Δ / Δ₀(x_u; r) ≤ 1` (strictly `< 1` whenever `t > 0`),
3. Whenever `x_u > 0`, `piMix δ x φ < piInd t z x_u`,
4. Whenever `x_u = 0` and `t > 0`, `piMix δ x φ < 0 < piInd t z (1 / (2 * t))`.

In particular, selling exclusively indirectly (`p = 0`) strictly dominates
offering both direct and indirect information under linear fund pricing for
all `t > 0` (and for all `t ≥ 0` whenever `x_u > 0`). -/
theorem admati_pfleiderer_1990_footnote18
    {t z p x v r x_u δ φ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hx : 0 ≤ x) (hxt : t * x < 1)
    -- Informed trader's optimal direct-signal weight `v`:
    (hv : v = p * K t z r * (α t - Vη t * r))
    -- Asset-market clearing `a/b = x + v`:
    (hr : r = x + v)
    -- Linear fund pricing (informed trader's FOC for `x`):
    (hδ : δ = (α t - Vη t * r) * Vξ t z r / Δ t z p r x v)
    -- Uninformed trader's feasibility and KKT optimality for `x_u ≥ 0`:
    (hxu0 : 0 ≤ x_u) (hxut : t * x_u < 1)
    (hxu_kkt : g t z r x_u ≤ δ)
    (hxu_int : 0 < x_u → g t z r x_u = δ)
    -- Direct-sale fixed fee extracting the exact value of `Y = S + ε`:
    (hφ : φ = (1 / 2) * Real.log (Δ t z p r x v / Δ₀ t z r x_u) - δ * (x - x_u)) :
    x_u < r ∧
    Δ t z p r x v / Δ₀ t z r x_u ≤ 1 ∧
    (0 < t → Δ t z p r x v / Δ₀ t z r x_u < 1) ∧
    (0 < x_u → piMix δ x φ < piInd t z x_u) ∧
    (0 < t → ∃ x' : ℝ, 0 ≤ x' ∧ t * x' < 1 ∧ piMix δ x φ < piInd t z x') := by
  -- Step 1: Positivity of v, x < r, t * r < 1, Δ > 0.
  obtain ⟨hv_pos, hxr, hrt, hΔ_pos⟩ := Δ_at_opt_v_pos ht hz hp hx hxt hr hv
  have hVξ_r : 0 < Vξ t z r := Vξ_pos ht hz
  have hαr_pos : 0 < α t - Vη t * r := α_sub_Vη_pos ht hrt
  have hΔ₀r_pos : 0 < Δ₀ t z r r := Δ₀_pos ht hz (by linarith) hrt
  have hΔ₀u_pos : 0 < Δ₀ t z r x_u := Δ₀_pos ht hz hxu0 hxut
  -- Step 2: Δ < Δ₀(r; r), so g(r; r) < δ, hence x_u < r.
  have hΔ_lt_Δ₀r : Δ t z p r x v < Δ₀ t z r r := by
    rw [Δ_at_opt_v ht hz hp hr hv]
    have hpos : 0 < v * (α t - Vη t * r) * Vξ t z r := by positivity
    linarith
  have hg_r_lt_δ : g t z r r < δ := by
    rw [hδ]; unfold g
    exact div_lt_div_of_pos_left (mul_pos hαr_pos hVξ_r) hΔ_pos hΔ_lt_Δ₀r
  have hxu_lt_r : x_u < r := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq
      linarith [hxu_int (by linarith)]
    · have hg_le : g t z r x_u < g t z r r :=
        g_strictAnti ht hz (by linarith) hlt hxut
      linarith [hxu_int (by linarith)]
  -- Step 3: From KKT, Δ / Δ₀(x_u; r) ≤ (α - Vη r) / (α - Vη x_u) ≤ 1 (strict if t > 0).
  have hαu_pos : 0 < α t - Vη t * x_u := α_sub_Vη_pos ht hxut
  have hratio_le : Δ t z p r x v / Δ₀ t z r x_u ≤ (α t - Vη t * r) / (α t - Vη t * x_u) := by
    have hk : (α t - Vη t * x_u) * Vξ t z r / Δ₀ t z r x_u ≤
        (α t - Vη t * r) * Vξ t z r / Δ t z p r x v := by
      simpa only [g, hδ] using hxu_kkt
    rw [div_le_div_iff₀ hΔ₀u_pos hΔ_pos] at hk
    rw [div_le_div_iff₀ hΔ₀u_pos hαu_pos]
    nlinarith
  have hfrac_le_one : (α t - Vη t * r) / (α t - Vη t * x_u) ≤ 1 := by
    rw [div_le_one hαu_pos]
    have hVη := Vη_nonneg ht
    nlinarith
  have hfrac_lt_one : 0 < t → (α t - Vη t * r) / (α t - Vη t * x_u) < 1 := by
    intro htpos
    rw [div_lt_one hαu_pos]
    have hVη := Vη_pos htpos
    nlinarith
  have hratio_le_one : Δ t z p r x v / Δ₀ t z r x_u ≤ 1 := hratio_le.trans hfrac_le_one
  have hratio_lt_one : 0 < t → Δ t z p r x v / Δ₀ t z r x_u < 1 :=
    fun htpos => hratio_le.trans_lt (hfrac_lt_one htpos)
  -- Step 4: Simplify piMix = x_u * δ + (1/2) * log (Δ / Δ₀(x_u; r)).
  have hpiMix_eq : piMix δ x φ =
      x_u * δ + (1 / 2) * Real.log (Δ t z p r x v / Δ₀ t z r x_u) := by
    unfold piMix; rw [hφ]; ring
  have hlog_nonpos : Real.log (Δ t z p r x v / Δ₀ t z r x_u) ≤ 0 :=
    Real.log_nonpos (le_of_lt (div_pos hΔ_pos hΔ₀u_pos)) hratio_le_one
  -- Step 5: When x_u > 0, strict domination piMix < piInd(x_u).
  have hdom_pos : 0 < x_u → piMix δ x φ < piInd t z x_u := by
    intro hxu_pos
    have hVξ_lt : Vξ t z r < Vξ t z x_u :=
      Vξ_strictAnti_of_nonneg ht hz hxu0 hxu_lt_r
    have hq_u_pos : 0 < q t x_u := q_pos ht hxu_pos hxut
    have hVξ_u : 0 < Vξ t z x_u := Vξ_pos ht hz
    have hfrac_inc : Vξ t z r / (1 + q t x_u * Vξ t z r) <
        Vξ t z x_u / (1 + q t x_u * Vξ t z x_u) := by
      have hd1 : 0 < 1 + q t x_u * Vξ t z r := by positivity
      have hd2 : 0 < 1 + q t x_u * Vξ t z x_u := by positivity
      rw [div_lt_div_iff₀ hd1 hd2]
      linarith
    have hxu_δ_lt : x_u * δ < piInd t z x_u := by
      rw [← hxu_int hxu_pos]
      unfold piInd g Δ₀
      have hfac_pos : 0 < x_u * (α t - Vη t * x_u) := mul_pos hxu_pos hαu_pos
      calc x_u * ((α t - Vη t * x_u) * Vξ t z r / (1 + q t x_u * Vξ t z r))
          = (x_u * (α t - Vη t * x_u)) * (Vξ t z r / (1 + q t x_u * Vξ t z r)) := by ring
        _ < (x_u * (α t - Vη t * x_u)) * (Vξ t z x_u / (1 + q t x_u * Vξ t z x_u)) :=
            mul_lt_mul_of_pos_left hfrac_inc hfac_pos
        _ = x_u * ((α t - Vη t * x_u) * Vξ t z x_u / (1 + q t x_u * Vξ t z x_u)) := by ring
    linarith [hpiMix_eq, hlog_nonpos, hxu_δ_lt]
  -- Step 6: For all t > 0 (covering both x_u > 0 and x_u = 0).
  have hdom_all : 0 < t → ∃ x' : ℝ, 0 ≤ x' ∧ t * x' < 1 ∧ piMix δ x φ < piInd t z x' := by
    intro htpos
    by_cases hxu_pos : 0 < x_u
    · exact ⟨x_u, hxu0, hxut, hdom_pos hxu_pos⟩
    · have hxu_zero : x_u = 0 := le_antisymm (not_lt.mp hxu_pos) hxu0
      have hlog_neg : Real.log (Δ t z p r x v / Δ₀ t z r x_u) < 0 :=
        Real.log_neg (div_pos hΔ_pos hΔ₀u_pos) (hratio_lt_one htpos)
      have hpi_neg : piMix δ x φ < 0 := by
        rw [hpiMix_eq, hxu_zero]
        rw [hxu_zero] at hlog_neg
        linarith
      refine ⟨1 / (2 * t), by positivity, ?_, ?_⟩
      · have ht0 : t ≠ 0 := ne_of_gt htpos
        field_simp; linarith
      · have hpos : 0 < piInd t z (1 / (2 * t)) := by
          unfold piInd g
          have hx'0 : 0 < 1 / (2 * t) := by positivity
          have hx't : t * (1 / (2 * t)) < 1 := by
            have ht0 : t ≠ 0 := ne_of_gt htpos
            field_simp; linarith
          have hα' : 0 < α t - Vη t * (1 / (2 * t)) := α_sub_Vη_pos ht hx't
          have hVξ' : 0 < Vξ t z (1 / (2 * t)) := Vξ_pos ht hz
          have hΔ₀' : 0 < Δ₀ t z (1 / (2 * t)) (1 / (2 * t)) :=
            Δ₀_pos ht hz (le_of_lt hx'0) hx't
          positivity
        linarith
  exact ⟨hxu_lt_r, hratio_le_one, hratio_lt_one, hdom_pos, hdom_all⟩

/-! ### Necessity of `t * x < 1` from `δ > 0` and `Δ > 0` -/

/-- The bound `t * x < 1` (i.e. `x < ρ / σ_θ²` with `ρ = 1`) is not an extra
restriction: it is equivalent to `δ > 0` (Admati & Pfleiderer 1990, p. 909)
whenever the expected-utility integral converges (`Δ > 0`, Footnote 12 p. 910). -/
lemma t_mul_x_lt_one_of_δ_pos
    {t z p x v r δ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hv : v = p * K t z r * (α t - Vη t * r))
    (hr : r = x + v)
    (hδ : δ = (α t - Vη t * r) * Vξ t z r / Δ t z p r x v)
    (hΔ_pos : 0 < Δ t z p r x v) (hδ_pos : 0 < δ) :
    t * x < 1 := by
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hK : 0 < K t z r := K_pos ht hz
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hαr_pos : 0 < α t - Vη t * r := by
    have hnum_pos : 0 < (α t - Vη t * r) * Vξ t z r := by
      rw [hδ] at hδ_pos
      exact (div_pos_iff_of_pos_right hΔ_pos).mp hδ_pos
    nlinarith
  have hlin : (1 + p * K t z r * Vη t) * (α t - Vη t * r) = α t - Vη t * x := by
    calc (1 + p * K t z r * Vη t) * (α t - Vη t * r)
        = (α t - Vη t * r) + Vη t * (p * K t z r * (α t - Vη t * r)) := by ring
      _ = (α t - Vη t * r) + Vη t * v := by rw [← hv]
      _ = α t - Vη t * x := by rw [hr]; ring
  have hfac : 0 < 1 + p * K t z r * Vη t := by positivity
  have hαx_pos : 0 < α t - Vη t * x := by nlinarith
  rw [α_sub_Vη_mul ht] at hαx_pos
  have ht1 : 0 < 1 + t := by linarith
  have hsub : 0 < 1 - t * x := (div_pos_iff_of_pos_right ht1).mp hαx_pos
  linarith

/-! ### Concrete instance satisfying every hypothesis of `admati_pfleiderer_1990_footnote18` -/

/-- Explicit rational equilibrium witness with `t > 0`, `x > 0`, `v > 0`, and `x_u > 0`:
`t = 1`, `z = 1/2`, `p = 93/95`, `x = 33/190`, `v = 31/95`, `r = 1/2`,
`x_u = 9/19`, `δ = 190/983`, giving `Δ / Δ₀(x_u; r) = 19/20 < 1` and
`piMix δ x φ < piInd 1 (1/2) (9/19)`. -/
theorem concrete_instance_footnote18 :
    let t : ℝ := 1
    let z : ℝ := 1 / 2
    let p : ℝ := 93 / 95
    let x : ℝ := 33 / 190
    let v : ℝ := 31 / 95
    let r : ℝ := 1 / 2
    let x_u : ℝ := 9 / 19
    let δ : ℝ := 190 / 983
    let φ : ℝ := (1 / 2) * Real.log (Δ t z p r x v / Δ₀ t z r x_u) - δ * (x - x_u)
    -- Every hypothesis holds:
    (0 < t ∧ 0 < z ∧ 0 < p ∧ 0 < x ∧ t * x < 1 ∧ 0 < v ∧ 0 < x_u ∧
     v = p * K t z r * (α t - Vη t * r) ∧
     r = x + v ∧
     δ = (α t - Vη t * r) * Vξ t z r / Δ t z p r x v ∧
     t * x_u < 1 ∧
     g t z r x_u = δ) ∧
    -- And the conclusion of the main theorem applies directly:
    (x_u < r ∧
     Δ t z p r x v / Δ₀ t z r x_u = 19 / 20 ∧
     piMix δ x φ < piInd t z x_u) := by
  dsimp only
  have hα : α 1 = 1 / 2 := by unfold α; norm_num
  have hVη : Vη 1 = 1 / 2 := by unfold Vη; norm_num
  have hVξ : Vξ 1 (1 / 2) (1 / 2) = 1 := by unfold Vξ; norm_num
  have hK : K 1 (1 / 2) (1 / 2) = 4 / 3 := by unfold K; rw [hVξ, hVη, hα]; norm_num
  have hΔ : Δ 1 (1 / 2) (93 / 95) (1 / 2) (33 / 190) (31 / 95) = 983 / 760 := by
    unfold Δ Δ₀ q; rw [hVξ, hVη, hα]; norm_num
  have hΔ₀u : Δ₀ 1 (1 / 2) (1 / 2) (9 / 19) = 983 / 722 := by
    unfold Δ₀ q; rw [hVξ, hVη, hα]; norm_num
  have hratio : Δ 1 (1 / 2) (93 / 95) (1 / 2) (33 / 190) (31 / 95) /
      Δ₀ 1 (1 / 2) (1 / 2) (9 / 19) = 19 / 20 := by
    rw [hΔ, hΔ₀u]; norm_num
  have hv_eq : (31 / 95 : ℝ) = (93 / 95) * K 1 (1 / 2) (1 / 2) * (α 1 - Vη 1 * (1 / 2)) := by
    rw [hK, hα, hVη]; norm_num
  have hr_eq : (1 / 2 : ℝ) = 33 / 190 + 31 / 95 := by norm_num
  have hδ_eq : (190 / 983 : ℝ) =
      (α 1 - Vη 1 * (1 / 2)) * Vξ 1 (1 / 2) (1 / 2) /
        Δ 1 (1 / 2) (93 / 95) (1 / 2) (33 / 190) (31 / 95) := by
    rw [hα, hVη, hVξ, hΔ]; norm_num
  have hg_eq : g 1 (1 / 2) (1 / 2) (9 / 19) = 190 / 983 := by
    unfold g; rw [hα, hVη, hVξ, hΔ₀u]; norm_num
  have hmain := admati_pfleiderer_1990_footnote18
    (t := 1) (z := 1 / 2) (p := 93 / 95) (x := 33 / 190) (v := 31 / 95) (r := 1 / 2)
    (x_u := 9 / 19) (δ := 190 / 983)
    (φ := (1 / 2) * Real.log (Δ 1 (1 / 2) (93 / 95) (1 / 2) (33 / 190) (31 / 95) /
      Δ₀ 1 (1 / 2) (1 / 2) (9 / 19)) - (190 / 983) * (33 / 190 - 9 / 19))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hv_eq hr_eq hδ_eq (by norm_num) (by norm_num)
    (le_of_eq hg_eq) (fun _ => hg_eq) rfl
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, hv_eq, hr_eq, hδ_eq, by norm_num, hg_eq⟩,
          hmain.1, hratio, hmain.2.2.2.1 (by norm_num)⟩

/-! ### Part 2: Pure direct profit, arbitrary share `L` interior theorem, and split counterexample -/

/-- Elementary lower bound on `Real.log`: for `y ≥ 1`, `2 * (y - 1) / (y + 1) ≤ Real.log y`. -/
lemma two_mul_sub_one_div_add_one_le_log {y : ℝ} (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let f : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hf_diff : ∀ x ∈ Set.Icc (1 : ℝ) y, DifferentiableAt ℝ f x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    exact (Real.differentiableAt_log hx0).sub
      (((differentiableAt_id.sub_const 1).const_mul 2).div (differentiableAt_id.add_const 1) hx1)
  have hf_deriv : ∀ x ∈ Set.Icc (1 : ℝ) y, 0 ≤ deriv f x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => Real.log x) x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
    have h2 : HasDerivAt (fun x : ℝ => 2 * (x - 1) / (x + 1)) (4 / (x + 1) ^ 2) x := by
      have hn : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
      have hd : HasDerivAt (fun x : ℝ => x + 1) 1 x := by
        simpa using (hasDerivAt_id x).add_const 1
      convert hn.div hd hx1 using 1
      field_simp [hx1]; ring
    have hf' : HasDerivAt f (x⁻¹ - 4 / (x + 1) ^ 2) x := h1.sub h2
    rw [hf'.deriv]
    have heq : x⁻¹ - 4 / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
      field_simp [ne_of_gt hx0, hx1]; ring
    rw [heq]; positivity
  have hmono : MonotoneOn f (Set.Icc 1 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
      (fun x hx => (hf_diff x hx).continuousAt.continuousWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact (hf_diff x (Set.Ioo_subset_Icc_self hx)).differentiableWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact hf_deriv x (Set.Ioo_subset_Icc_self hx))
  have h0 : f 1 ≤ f y := hmono ⟨le_refl 1, hy⟩ ⟨hy, le_refl y⟩ hy
  have hf1 : f 1 = 0 := by simp [f]
  linarith

/-- Elementary strict upper bound on `Real.log`: for `y > 1`, `Real.log y < (y ^ 2 - 1) / (2 * y)`. -/
lemma log_lt_sq_sub_one_div_two {y : ℝ} (hy : 1 < y) :
    Real.log y < (y ^ 2 - 1) / (2 * y) := by
  let f : ℝ → ℝ := fun x => (x ^ 2 - 1) / (2 * x) - Real.log x
  have hf_diff : ∀ x ∈ Set.Icc (1 : ℝ) y, DifferentiableAt ℝ f x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have h2x : 2 * x ≠ 0 := by linarith [hx.1]
    exact ((((differentiableAt_id.pow 2).sub_const 1).div (differentiableAt_id.const_mul 2) h2x)).sub
      (Real.differentiableAt_log hx0)
  have hf_deriv : ∀ x ∈ Set.Ioo (1 : ℝ) y, 0 < deriv f x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h2x : 2 * x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) / (2 * x)) ((x ^ 2 + 1) / (2 * x ^ 2)) x := by
      have hn : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const 1
      have hd : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      convert hn.div hd h2x using 1
      field_simp [ne_of_gt hx0]; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.log x) x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx0)
    have hf' : HasDerivAt f ((x ^ 2 + 1) / (2 * x ^ 2) - x⁻¹) x := h1.sub h2
    rw [hf'.deriv]
    have heq : (x ^ 2 + 1) / (2 * x ^ 2) - x⁻¹ = (x - 1) ^ 2 / (2 * x ^ 2) := by
      field_simp [ne_of_gt hx0]; ring
    rw [heq]
    have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx.1)
    positivity
  have hmono : StrictMonoOn f (Set.Icc 1 y) :=
    strictMonoOn_of_deriv_pos (convex_Icc 1 y)
      (fun x hx => (hf_diff x hx).continuousAt.continuousWithinAt)
      (by intro x hx; rw [interior_Icc] at hx; exact hf_deriv x hx)
  have h0 : f 1 < f y := hmono ⟨le_refl 1, le_of_lt hy⟩ ⟨le_of_lt hy, le_refl y⟩ hy
  have hf1 : f 1 = 0 := by simp [f]
  linarith

/-- Pure direct-sale profit (no fund offered) when a fraction `lam ∈ [0, 1]` of traders
buy the personalized direct signal with effective weight `v ≥ 0` (where `r = lam * v`). -/
def piDir (t z lam v : ℝ) : ℝ :=
  (lam / 2) * Real.log (1 + v * z / (lam ^ 2 * v ^ 2 * (1 + t) + z))

/-- Global upper bound on pure direct-sale profit over all `lam ∈ [0, 1]` and all `v ≥ 0`
(i.e. all buyer fractions and all direct-signal noise levels, including noiseless `s = 0`). -/
theorem piDir_le_amgm {t z lam v : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hv0 : 0 ≤ v) :
    piDir t z lam v ≤ (1 / 2) * Real.log (1 + Real.sqrt z / (2 * Real.sqrt (1 + t))) := by
  have ht1 : 0 < 1 + t := by linarith
  have hs1 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr ht1
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
  have hC_pos : 0 < Real.sqrt z / (2 * Real.sqrt (1 + t)) := by positivity
  by_cases hlamz : lam = 0
  · subst hlamz
    simp only [piDir, zero_div, zero_mul]
    have hlog : 0 ≤ Real.log (1 + Real.sqrt z / (2 * Real.sqrt (1 + t))) :=
      Real.log_nonneg (by linarith)
    linarith
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlamz)
    set C := Real.sqrt z / (2 * Real.sqrt (1 + t))
    -- Step 1: AM–GM gives v * z / (lam^2 * v^2 * (1 + t) + z) ≤ C / lam.
    have hamgm : 2 * lam * v * Real.sqrt (1 + t) * Real.sqrt z ≤
        lam ^ 2 * v ^ 2 * (1 + t) + z := by
      have hsq : 0 ≤ (lam * v * Real.sqrt (1 + t) - Real.sqrt z) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt (le_of_lt ht1)
      have h2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt (le_of_lt hz)
      have hexp : (lam * v * Real.sqrt (1 + t) - Real.sqrt z) ^ 2 =
          lam ^ 2 * v ^ 2 * (1 + t) + z - 2 * lam * v * Real.sqrt (1 + t) * Real.sqrt z := by
        calc (lam * v * Real.sqrt (1 + t) - Real.sqrt z) ^ 2
            = lam ^ 2 * v ^ 2 * Real.sqrt (1 + t) ^ 2 + Real.sqrt z ^ 2 -
                2 * lam * v * Real.sqrt (1 + t) * Real.sqrt z := by ring
          _ = lam ^ 2 * v ^ 2 * (1 + t) + z - 2 * lam * v * Real.sqrt (1 + t) * Real.sqrt z := by
                rw [h1, h2]
      linarith
    have hden_pos : 0 < lam ^ 2 * v ^ 2 * (1 + t) + z := by positivity
    have harg_le : v * z / (lam ^ 2 * v ^ 2 * (1 + t) + z) ≤ C / lam := by
      rw [div_le_div_iff₀ hden_pos hlam_pos]
      have hC_eq : C * (lam ^ 2 * v ^ 2 * (1 + t) + z) =
          (Real.sqrt z / (2 * Real.sqrt (1 + t))) * (lam ^ 2 * v ^ 2 * (1 + t) + z) := rfl
      rw [hC_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hsz2 : Real.sqrt z ^ 2 = z := Real.sq_sqrt (le_of_lt hz)
      nlinarith [hamgm]
    have hlog_le : Real.log (1 + v * z / (lam ^ 2 * v ^ 2 * (1 + t) + z)) ≤
        Real.log (1 + C / lam) :=
      Real.log_le_log (by positivity) (by linarith)
    -- Step 2: lam * log (1 + C / lam) ≤ log (1 + C) by log(y) ≤ y - 1 applied to (1+C)/(1+C/lam).
    have hconc : lam * Real.log (1 + C / lam) ≤ Real.log (1 + C) := by
      have hA_pos : 0 < 1 + C / lam := by positivity
      have hB_pos : 0 < 1 + C := by positivity
      have hlog_inv : Real.log ((1 + C / lam) / (1 + C)) ≤ (1 + C / lam) / (1 + C) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hA_pos hB_pos)
      have hlog_neg : Real.log (1 / (1 + C)) ≤ 1 / (1 + C) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos one_pos hB_pos)
      rw [Real.log_div (ne_of_gt hA_pos) (ne_of_gt hB_pos)] at hlog_inv
      rw [Real.log_div one_ne_zero (ne_of_gt hB_pos), Real.log_one] at hlog_neg
      have hcomb : lam * (Real.log (1 + C / lam) - Real.log (1 + C)) +
          (1 - lam) * (0 - Real.log (1 + C)) ≤
          lam * ((1 + C / lam) / (1 + C) - 1) + (1 - lam) * (1 / (1 + C) - 1) := by
        nlinarith
      have hrhs : lam * ((1 + C / lam) / (1 + C) - 1) + (1 - lam) * (1 / (1 + C) - 1) = 0 := by
        field_simp [ne_of_gt hlam_pos, ne_of_gt hB_pos]; ring
      linarith
    unfold piDir
    nlinarith

/-- Positive half for an arbitrary share `L ∈ (0, 1]` of direct-signal buyers:
if every direct-signal buyer holds fund shares `x_i ≥ 0` at an interior optimum
(so `δ = (α - Vη * R) * Vξ(r) / Δ(x_i, v; p, r)` with `R = x_i + v`), while the
remaining share `1 - L` buys only the fund (`x_u ≥ 0`), then selling only
indirectly (`p = 0`) strictly dominates for all `t > 0` (and for all `t ≥ 0`
whenever `x_u > 0`). -/
theorem admati_pfleiderer_1990_interior_share
    {t z p L x_i v R x_u r δ φ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hL0 : 0 < L) (_hL1 : L ≤ 1)
    (hxi : 0 ≤ x_i) (hxit : t * x_i < 1)
    (hv : v = p * K t z r * (α t - Vη t * R))
    (hR : R = x_i + v)
    (hr : r = L * R + (1 - L) * x_u)
    (hδ : δ = (α t - Vη t * R) * Vξ t z r / Δ t z p r x_i v)
    (hxu0 : 0 ≤ x_u) (hxut : t * x_u < 1)
    (hxu_kkt : g t z r x_u ≤ δ)
    (hxu_int : 0 < x_u → g t z r x_u = δ)
    (hφ : φ = (1 / 2) * Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) - δ * (x_i - x_u)) :
    let piMixL := L * (x_i * δ + φ) + (1 - L) * (x_u * δ)
    x_u < r ∧
    Δ t z p r x_i v / Δ₀ t z r x_u ≤ 1 ∧
    (0 < t → Δ t z p r x_i v / Δ₀ t z r x_u < 1) ∧
    (0 < x_u → piMixL < piInd t z x_u) ∧
    (0 < t → ∃ x' : ℝ, 0 ≤ x' ∧ t * x' < 1 ∧ piMixL < piInd t z x') := by
  dsimp only
  -- Re-use Δ_at_opt_v with r := R? Here Vξ depends on r, not R, so prove directly.
  have hK : 0 < K t z r := K_pos ht hz
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hVξ_r : 0 < Vξ t z r := Vξ_pos ht hz
  have hlin : (1 + p * K t z r * Vη t) * v = p * K t z r * (α t - Vη t * x_i) := by
    have h1 : v = p * K t z r * (α t - Vη t * (x_i + v)) := by
      calc v = p * K t z r * (α t - Vη t * R) := hv
        _ = p * K t z r * (α t - Vη t * (x_i + v)) := by rw [hR]
    linarith
  have hv_pos : 0 < v := by
    have hfac : 0 < 1 + p * K t z r * Vη t := by positivity
    have ha0 : 0 < α t - Vη t * x_i := α_sub_Vη_pos ht hxit
    have hrhs : 0 < p * K t z r * (α t - Vη t * x_i) := by positivity
    nlinarith
  have hαR_pos : 0 < α t - Vη t * R := by
    have h1 : 0 < p * K t z r * (α t - Vη t * R) := by linarith [hv]
    have hpk : 0 < p * K t z r := mul_pos hp hK
    nlinarith
  have hRt : t * R < 1 := by
    rw [α_sub_Vη_mul ht] at hαR_pos
    have h1 : 0 < 1 + t := by linarith
    have h2 : 0 < 1 - t * R := (div_pos_iff_of_pos_right h1).mp hαR_pos
    linarith
  have hden_ne : Vη t + (α t) ^ 2 * Vξ t z r ≠ 0 := by
    have hα := α_pos ht; positivity
  have hden'_ne : Vξ t z r * (α t) ^ 2 + Vη t ≠ 0 := by
    intro h; apply hden_ne; rw [← h]; ring
  have hv2 : (v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r) =
      v * (α t - Vη t * R) * Vξ t z r := by
    have hp0 : p ≠ 0 := ne_of_gt hp
    calc (v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r)
        = (v / p) * (Vη t + (α t) ^ 2 * Vξ t z r) * v := by ring
      _ = (K t z r * (α t - Vη t * R)) * (Vη t + (α t) ^ 2 * Vξ t z r) * v := by
            rw [hv]; field_simp
      _ = v * (α t - Vη t * R) * Vξ t z r := by
            unfold K
            rw [show Vη t + (α t) ^ 2 * Vξ t z r = Vξ t z r * (α t) ^ 2 + Vη t by ring]
            field_simp [hden'_ne]
  have hΔ_eq_R : Δ t z p r x_i v = Δ₀ t z r R - v * (α t - Vη t * R) * Vξ t z r := by
    unfold Δ; rw [← hR]; linarith
  have hΔ_eq_xi : Δ t z p r x_i v = Δ₀ t z r x_i + v * (α t - Vη t * x_i) * Vξ t z r := by
    rw [hΔ_eq_R]; unfold Δ₀ q; rw [hR]; ring
  have hΔ_pos : 0 < Δ t z p r x_i v := by
    rw [hΔ_eq_xi]
    have h1 : 0 < Δ₀ t z r x_i := Δ₀_pos ht hz hxi hxit
    have h2 : 0 < α t - Vη t * x_i := α_sub_Vη_pos ht hxit
    linarith [show 0 < v * (α t - Vη t * x_i) * Vξ t z r by positivity]
  have hΔ₀R_pos : 0 < Δ₀ t z r R := Δ₀_pos ht hz (by linarith) hRt
  have hΔ₀u_pos : 0 < Δ₀ t z r x_u := Δ₀_pos ht hz hxu0 hxut
  have hΔ_lt_Δ₀R : Δ t z p r x_i v < Δ₀ t z r R := by
    rw [hΔ_eq_R]; linarith [show 0 < v * (α t - Vη t * R) * Vξ t z r by positivity]
  have hg_R_lt_δ : g t z r R < δ := by
    rw [hδ]; unfold g
    exact div_lt_div_of_pos_left (mul_pos hαR_pos hVξ_r) hΔ_pos hΔ_lt_Δ₀R
  have hxu_lt_R : x_u < R := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with heq | hlt
    · subst heq; linarith [hxu_int (by linarith)]
    · have hg_le := g_strictAnti (r := r) ht hz (by linarith) hlt hxut
      linarith [hxu_int (by linarith)]
  have hxu_lt_r : x_u < r := by
    have hdiff : r - x_u = L * (R - x_u) := by rw [hr]; ring
    linarith [mul_pos hL0 (sub_pos.mpr hxu_lt_R)]
  have hαu_pos : 0 < α t - Vη t * x_u := α_sub_Vη_pos ht hxut
  have hratio_le : Δ t z p r x_i v / Δ₀ t z r x_u ≤ (α t - Vη t * R) / (α t - Vη t * x_u) := by
    have hk : (α t - Vη t * x_u) * Vξ t z r / Δ₀ t z r x_u ≤
        (α t - Vη t * R) * Vξ t z r / Δ t z p r x_i v := by
      simpa only [g, hδ] using hxu_kkt
    rw [div_le_div_iff₀ hΔ₀u_pos hΔ_pos] at hk
    rw [div_le_div_iff₀ hΔ₀u_pos hαu_pos]
    nlinarith
  have hratio_le_one : Δ t z p r x_i v / Δ₀ t z r x_u ≤ 1 :=
    hratio_le.trans ((div_le_one hαu_pos).mpr (by
      have := mul_le_mul_of_nonneg_left (le_of_lt hxu_lt_R) hVη; linarith))
  have hratio_lt_one : 0 < t → Δ t z p r x_i v / Δ₀ t z r x_u < 1 := by
    intro htpos
    exact hratio_le.trans_lt ((div_lt_one hαu_pos).mpr (by
      have := mul_lt_mul_of_pos_left hxu_lt_R (Vη_pos htpos); linarith))
  have hpiMixL_eq : L * (x_i * δ + φ) + (1 - L) * (x_u * δ) =
      x_u * δ + (L / 2) * Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) := by
    rw [hφ]; ring
  have hlog_nonpos : Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) ≤ 0 :=
    Real.log_nonpos (le_of_lt (div_pos hΔ_pos hΔ₀u_pos)) hratio_le_one
  have hdom_pos : 0 < x_u → L * (x_i * δ + φ) + (1 - L) * (x_u * δ) < piInd t z x_u := by
    intro hxu_pos
    have hVξ_lt : Vξ t z r < Vξ t z x_u := Vξ_strictAnti_of_nonneg ht hz hxu0 hxu_lt_r
    have hq_u_pos : 0 < q t x_u := q_pos ht hxu_pos hxut
    have hVξ_u : 0 < Vξ t z x_u := Vξ_pos ht hz
    have hfrac_inc : Vξ t z r / (1 + q t x_u * Vξ t z r) <
        Vξ t z x_u / (1 + q t x_u * Vξ t z x_u) := by
      have hd1 : 0 < 1 + q t x_u * Vξ t z r := by positivity
      have hd2 : 0 < 1 + q t x_u * Vξ t z x_u := by positivity
      rw [div_lt_div_iff₀ hd1 hd2]; linarith
    have hxu_δ_lt : x_u * δ < piInd t z x_u := by
      rw [← hxu_int hxu_pos]
      unfold piInd g Δ₀
      have hfac_pos : 0 < x_u * (α t - Vη t * x_u) := mul_pos hxu_pos hαu_pos
      calc x_u * ((α t - Vη t * x_u) * Vξ t z r / (1 + q t x_u * Vξ t z r))
          = (x_u * (α t - Vη t * x_u)) * (Vξ t z r / (1 + q t x_u * Vξ t z r)) := by ring
        _ < (x_u * (α t - Vη t * x_u)) * (Vξ t z x_u / (1 + q t x_u * Vξ t z x_u)) :=
            mul_lt_mul_of_pos_left hfrac_inc hfac_pos
        _ = x_u * ((α t - Vη t * x_u) * Vξ t z x_u / (1 + q t x_u * Vξ t z x_u)) := by ring
    have hterm : (L / 2) * Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog_nonpos
    linarith [hpiMixL_eq, hterm, hxu_δ_lt]
  have hdom_all : 0 < t → ∃ x' : ℝ, 0 ≤ x' ∧ t * x' < 1 ∧
      L * (x_i * δ + φ) + (1 - L) * (x_u * δ) < piInd t z x' := by
    intro htpos
    by_cases hxu_pos : 0 < x_u
    · exact ⟨x_u, hxu0, hxut, hdom_pos hxu_pos⟩
    · have hxu_zero : x_u = 0 := le_antisymm (not_lt.mp hxu_pos) hxu0
      have hlog_neg : Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) < 0 :=
        Real.log_neg (div_pos hΔ_pos hΔ₀u_pos) (hratio_lt_one htpos)
      have hpi_neg : L * (x_i * δ + φ) + (1 - L) * (x_u * δ) < 0 := by
        rw [hpiMixL_eq, hxu_zero]; rw [hxu_zero] at hlog_neg
        have hterm : (L / 2) * Real.log (Δ t z p r x_i v / Δ₀ t z r 0) < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hlog_neg
        linarith
      refine ⟨1 / (2 * t), by positivity, ?_, ?_⟩
      · have ht0 : t ≠ 0 := ne_of_gt htpos; field_simp; linarith
      · have hpos : 0 < piInd t z (1 / (2 * t)) := by
          unfold piInd g
          have hx'0 : 0 < 1 / (2 * t) := by positivity
          have hx't : t * (1 / (2 * t)) < 1 := by
            have ht0 : t ≠ 0 := ne_of_gt htpos; field_simp; linarith
          have hα' := α_sub_Vη_pos ht hx't
          have hVξ' : 0 < Vξ t z (1 / (2 * t)) := Vξ_pos ht hz
          have hΔ₀' : 0 < Δ₀ t z (1 / (2 * t)) (1 / (2 * t)) :=
            Δ₀_pos ht hz (le_of_lt hx'0) hx't
          positivity
        linarith
  exact ⟨hxu_lt_r, hratio_le_one, hratio_lt_one, hdom_pos, hdom_all⟩

/-! ### Global optimality lemmas for the split equilibrium -/

/-- For a non-buyer of the direct signal facing `δ = g(u; r)`, holding `u` fund shares
globally maximizes `(1/2) * log (Δ₀(x; r)) - δ * x` over all `x` with `Δ₀(x; r) > 0`. -/
lemma fund_only_global_opt {t z r u x : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hu0 : 0 ≤ u) (hut : t * u < 1)
    (hΔx : 0 < Δ₀ t z r x) :
    (1 / 2) * Real.log (Δ₀ t z r x) - g t z r u * x ≤
      (1 / 2) * Real.log (Δ₀ t z r u) - g t z r u * u := by
  have hΔu : 0 < Δ₀ t z r u := Δ₀_pos ht hz hu0 hut
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hlog : Real.log (Δ₀ t z r x / Δ₀ t z r u) ≤ Δ₀ t z r x / Δ₀ t z r u - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hΔx hΔu)
  rw [Real.log_div (ne_of_gt hΔx) (ne_of_gt hΔu)] at hlog
  have hquad : Δ₀ t z r x - Δ₀ t z r u ≤ 2 * (α t - Vη t * u) * Vξ t z r * (x - u) := by
    have : Δ₀ t z r x - Δ₀ t z r u =
        2 * (α t - Vη t * u) * Vξ t z r * (x - u) - Vη t * Vξ t z r * (x - u) ^ 2 := by
      unfold Δ₀ q; ring
    linarith [show 0 ≤ Vη t * Vξ t z r * (x - u) ^ 2 by positivity]
  have hdiv : Δ₀ t z r x / Δ₀ t z r u - 1 ≤ 2 * g t z r u * (x - u) := by
    unfold g
    have : Δ₀ t z r x / Δ₀ t z r u - 1 = (Δ₀ t z r x - Δ₀ t z r u) / Δ₀ t z r u := by
      field_simp [ne_of_gt hΔu]
    rw [this]
    have h2 : (Δ₀ t z r x - Δ₀ t z r u) / Δ₀ t z r u ≤
        2 * (α t - Vη t * u) * Vξ t z r * (x - u) / Δ₀ t z r u :=
      div_le_div_of_nonneg_right hquad (le_of_lt hΔu)
    linarith [show 2 * (α t - Vη t * u) * Vξ t z r * (x - u) / Δ₀ t z r u =
      2 * ((α t - Vη t * u) * Vξ t z r / Δ₀ t z r u) * (x - u) by ring]
  linarith

/-- For a buyer of the direct signal facing `δ` and `φ`, if `v = p * K(r) * (α - Vη * v)`
and `(α - Vη * v) * Vξ(r) / Δ(0, v; p, r) ≤ δ`, then `(x = 0, v)` globally maximizes
`(1/2) * log (Δ(x, w; p, r)) - δ * x - φ` over ALL `x ≥ 0` and ALL `w : ℝ` with `Δ > 0`. -/
lemma signal_only_global_opt {t z p r v δ φ x w : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hv : v = p * K t z r * (α t - Vη t * v))
    (hΔv : 0 < Δ t z p r 0 v)
    (hkkt : (α t - Vη t * v) * Vξ t z r / Δ t z p r 0 v ≤ δ)
    (hx : 0 ≤ x) (hΔxw : 0 < Δ t z p r x w) :
    (1 / 2) * Real.log (Δ t z p r x w) - δ * x - φ ≤
      (1 / 2) * Real.log (Δ t z p r 0 v) - φ := by
  have hVξ : 0 < Vξ t z r := Vξ_pos ht hz
  have hVη : 0 ≤ Vη t := Vη_nonneg ht
  have hden_ne : Vη t + (α t) ^ 2 * Vξ t z r ≠ 0 := by
    have hα := α_pos ht; positivity
  have hden'_ne : Vξ t z r * (α t) ^ 2 + Vη t ≠ 0 := by
    intro h; apply hden_ne; rw [← h]; ring
  have hlog : Real.log (Δ t z p r x w / Δ t z p r 0 v) ≤
      Δ t z p r x w / Δ t z p r 0 v - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hΔxw hΔv)
  rw [Real.log_div (ne_of_gt hΔxw) (ne_of_gt hΔv)] at hlog
  have hfv : v / p * (Vη t + (α t) ^ 2 * Vξ t z r) = (α t - Vη t * v) * Vξ t z r := by
    have hp0 : p ≠ 0 := ne_of_gt hp
    conv_lhs => rw [hv]
    unfold K
    rw [show Vη t + (α t) ^ 2 * Vξ t z r = Vξ t z r * (α t) ^ 2 + Vη t by ring]
    field_simp [hp0, hden'_ne]
  have hquad : Δ t z p r x w - Δ t z p r 0 v ≤ 2 * (α t - Vη t * v) * Vξ t z r * x := by
    have hid : Δ t z p r x w - Δ t z p r 0 v =
        2 * (α t - Vη t * v) * Vξ t z r * x +
        2 * ((α t - Vη t * v) * Vξ t z r - (v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) * (w - v) -
        Vη t * Vξ t z r * (x + (w - v)) ^ 2 -
        (1 / p) * (Vη t + (α t) ^ 2 * Vξ t z r) * (w - v) ^ 2 := by
      unfold Δ Δ₀ q; ring
    rw [hfv] at hid
    have hneg1 : 0 ≤ Vη t * Vξ t z r * (x + (w - v)) ^ 2 := by positivity
    have hneg2 : 0 ≤ (1 / p) * (Vη t + (α t) ^ 2 * Vξ t z r) * (w - v) ^ 2 := by
      have hα := α_pos ht; positivity
    linarith
  have hdiv : Δ t z p r x w / Δ t z p r 0 v - 1 ≤ 2 * δ * x := by
    have h1 : Δ t z p r x w / Δ t z p r 0 v - 1 =
        (Δ t z p r x w - Δ t z p r 0 v) / Δ t z p r 0 v := by
      field_simp [ne_of_gt hΔv]
    rw [h1]
    have h2 : (Δ t z p r x w - Δ t z p r 0 v) / Δ t z p r 0 v ≤
        2 * (α t - Vη t * v) * Vξ t z r * x / Δ t z p r 0 v :=
      div_le_div_of_nonneg_right hquad (le_of_lt hΔv)
    have h3 : 2 * ((α t - Vη t * v) * Vξ t z r / Δ t z p r 0 v) * x ≤ 2 * δ * x := by
      nlinarith
    linarith [show 2 * (α t - Vη t * v) * Vξ t z r * x / Δ t z p r 0 v =
      2 * ((α t - Vη t * v) * Vξ t z r / Δ t z p r 0 v) * x by ring]
  linarith

/-! ### Exact rational counterexample to the full (split-equilibrium) reading of Footnote 18 -/

/-- **Counterexample to the full (split-equilibrium) reading of Admati & Pfleiderer (1990),
Footnote 18 (p. 916).**

With `t = σ_θ² = 1`, `z = σ_Z² = 1/2`, `ρ = 1`, and strictly noisy direct signal
(`s = 1/p = 25/297 ≈ 0.0842 > 0`, so `p = 297/25`), the split equilibrium where
- fraction `L = 2/7` of traders buy **only** the direct signal (`x_i = 0`, `v = 9/10`)
  at fixed fee `φ = 2/25 + (1/2) * log (127/100) > 0`, and
- fraction `1 - L = 5/7` buy **only** the fund (`u = 1/5`, `v_u = 0`)
  at linear price `δ = 2/5 > 0`,
- with equilibrium price `P = (15/17) * ((2/5) * S - Z)` (`r = 2/5`, `b = 15/17 > 0`),

satisfies:
1. Full market clearing (`L * v + (1 - L) * u = r` and `L * k_i + (1 - L) * k_u = 1 / b`, `b > 0`).
2. Global optimality of every trader among `{nothing, fund only, signal only, both}`,
   with signal-only and fund-only tied at a strictly positive certainty equivalent (`> 0`).
3. Seller profit `piSplit = (1 - L) * u * δ + L * φ > 9 / 80`.
4. Pure-indirect profit `piInd 1 (1/2) x < 9 / 80` for **every** `x : ℝ`.
5. Pure-direct profit `piDir 1 (1/2) lam w < 9 / 80` for **every** `lam ∈ [0, 1]` and `w ≥ 0`. -/
theorem split_counterexample_t1_z_half :
    let t : ℝ := 1
    let z : ℝ := 1 / 2
    let p : ℝ := 297 / 25
    let r : ℝ := 2 / 5
    let u : ℝ := 1 / 5
    let v : ℝ := 9 / 10
    let L : ℝ := 2 / 7
    let b : ℝ := 15 / 17
    let δ : ℝ := 2 / 5
    let φ : ℝ := 2 / 25 + (1 / 2) * Real.log (127 / 100)
    let piSplit : ℝ := (1 - L) * (u * δ) + L * φ
    let VP : ℝ := r ^ 2 * (1 + t) + z
    let β : ℝ := r * (1 + t) / VP
    let kOpt : ℝ → ℝ := fun R =>
      (R * β - (α t * β - b) * (1 + α t * R * Vξ t z r) / (Vη t + (α t) ^ 2 * Vξ t z r)) / b
    -- (1) Market clearing and positive parameters (including strictly noisy signal s = 1/p > 0):
    (0 < t ∧ 0 < z ∧ 0 < p ∧ 0 < 1 / p ∧ 0 < L ∧ L < 1 ∧ 0 < u ∧ 0 < v ∧ 0 < b ∧ 0 < δ ∧ 0 < φ ∧
     L * v + (1 - L) * u = r ∧
     L * kOpt v + (1 - L) * kOpt u = 1 / b) ∧
    -- (2) Equilibrium optimality (all four options) and indifference:
    (v = p * K t z r * (α t - Vη t * v) ∧
     g t z r u = δ ∧
     0 < (1 / 2) * Real.log (Δ₀ t z r u) - δ * u ∧
     (1 / 2) * Real.log (Δ t z p r 0 v) - φ = (1 / 2) * Real.log (Δ₀ t z r u) - δ * u ∧
     (∀ x : ℝ, 0 < Δ₀ t z r x →
       (1 / 2) * Real.log (Δ₀ t z r x) - δ * x ≤ (1 / 2) * Real.log (Δ₀ t z r u) - δ * u) ∧
     (∀ x w : ℝ, 0 ≤ x → 0 < Δ t z p r x w →
       (1 / 2) * Real.log (Δ t z p r x w) - δ * x - φ ≤ (1 / 2) * Real.log (Δ t z p r 0 v) - φ)) ∧
    -- (3) Strict domination over ALL pure-indirect and ALL pure-direct strategies:
    (9 / 80 < piSplit ∧
     (∀ x : ℝ, piInd t z x < 9 / 80 ∧ piInd t z x < piSplit) ∧
     (∀ lam w : ℝ, 0 ≤ lam → lam ≤ 1 → 0 ≤ w → piDir t z lam w < 9 / 80 ∧ piDir t z lam w < piSplit)) := by
  dsimp only
  have hα : α 1 = 1 / 2 := by unfold α; norm_num
  have hVη : Vη 1 = 1 / 2 := by unfold Vη; norm_num
  have hVξ : Vξ 1 (1 / 2) (2 / 5) = 50 / 41 := by unfold Vξ; norm_num
  have hK : K 1 (1 / 2) (2 / 5) = 100 / 66 := by unfold K; rw [hVξ, hVη, hα]; norm_num
  have hΔu : Δ₀ 1 (1 / 2) (2 / 5) (1 / 5) = 50 / 41 := by unfold Δ₀ q; rw [hVξ, hVη, hα]; norm_num
  have hΔi : Δ 1 (1 / 2) (297 / 25) (2 / 5) 0 (9 / 10) = 127 / 82 := by
    unfold Δ Δ₀ q; rw [hVξ, hVη, hα]; norm_num
  have hratio : Δ 1 (1 / 2) (297 / 25) (2 / 5) 0 (9 / 10) /
      Δ₀ 1 (1 / 2) (2 / 5) (1 / 5) = 127 / 100 := by
    rw [hΔi, hΔu]; norm_num
  have hv_eq : (9 / 10 : ℝ) = (297 / 25) * K 1 (1 / 2) (2 / 5) * (α 1 - Vη 1 * (9 / 10)) := by
    rw [hK, hα, hVη]; norm_num
  have hg_eq : g 1 (1 / 2) (2 / 5) (1 / 5) = 2 / 5 := by
    unfold g; rw [hα, hVη, hVξ, hΔu]; norm_num
  have hkkt_i : (α 1 - Vη 1 * (9 / 10)) * Vξ 1 (1 / 2) (2 / 5) /
      Δ 1 (1 / 2) (297 / 25) (2 / 5) 0 (9 / 10) ≤ 2 / 5 := by
    rw [hα, hVη, hVξ, hΔi]; norm_num
  have hlog_127 : 54 / 227 ≤ Real.log (127 / 100) := by
    have h := two_mul_sub_one_div_add_one_le_log (y := 127 / 100) (by norm_num)
    linarith [show 2 * ((127 / 100 : ℝ) - 1) / (127 / 100 + 1) = 54 / 227 by norm_num]
  have hlog_50_41 : 18 / 91 ≤ Real.log (50 / 41) := by
    have h := two_mul_sub_one_div_add_one_le_log (y := 50 / 41) (by norm_num)
    linarith [show 2 * ((50 / 41 : ℝ) - 1) / (50 / 41 + 1) = 18 / 91 by norm_num]
  have hφ_pos : 0 < (2 / 25 : ℝ) + (1 / 2) * Real.log (127 / 100) := by linarith
  have hU_pos : 0 < (1 / 2 : ℝ) * Real.log (Δ₀ 1 (1 / 2) (2 / 5) (1 / 5)) - (2 / 5) * (1 / 5) := by
    rw [hΔu]; linarith
  have hindiff : (1 / 2 : ℝ) * Real.log (Δ 1 (1 / 2) (297 / 25) (2 / 5) 0 (9 / 10)) -
      (2 / 25 + (1 / 2) * Real.log (127 / 100)) =
      (1 / 2 : ℝ) * Real.log (Δ₀ 1 (1 / 2) (2 / 5) (1 / 5)) - (2 / 5) * (1 / 5) := by
    rw [← hratio, Real.log_div (by rw [hΔi]; norm_num) (by rw [hΔu]; norm_num)]
    ring
  have hmc_k : (2 / 7 : ℝ) *
        (((9 / 10) * (2 / 5 * (1 + 1) / ((2 / 5) ^ 2 * (1 + 1) + 1 / 2)) -
          (α 1 * (2 / 5 * (1 + 1) / ((2 / 5) ^ 2 * (1 + 1) + 1 / 2)) - 15 / 17) *
            (1 + α 1 * (9 / 10) * Vξ 1 (1 / 2) (2 / 5)) /
            (Vη 1 + α 1 ^ 2 * Vξ 1 (1 / 2) (2 / 5))) / (15 / 17)) +
      (1 - 2 / 7) *
        (((1 / 5) * (2 / 5 * (1 + 1) / ((2 / 5) ^ 2 * (1 + 1) + 1 / 2)) -
          (α 1 * (2 / 5 * (1 + 1) / ((2 / 5) ^ 2 * (1 + 1) + 1 / 2)) - 15 / 17) *
            (1 + α 1 * (1 / 5) * Vξ 1 (1 / 2) (2 / 5)) /
            (Vη 1 + α 1 ^ 2 * Vξ 1 (1 / 2) (2 / 5))) / (15 / 17)) = 1 / (15 / 17) := by
    rw [hα, hVη, hVξ]; norm_num
  have hpi_gt : (9 / 80 : ℝ) < (1 - 2 / 7) * (1 / 5 * (2 / 5)) +
      2 / 7 * (2 / 25 + 1 / 2 * Real.log (127 / 100)) := by linarith
  have hpiInd_lt : ∀ x : ℝ, piInd 1 (1 / 2) x < 9 / 80 := by
    intro x
    have hden1 : 0 < x ^ 2 * (1 + 1) + 1 / 2 := by positivity
    have hden2 : 0 < 3 * x ^ 2 + 2 * x + 1 := by nlinarith [sq_nonneg (3 * x + 1)]
    have heq : piInd 1 (1 / 2) x = x * (1 - x) / (3 * x ^ 2 + 2 * x + 1) := by
      unfold piInd g Δ₀ q α Vη Vξ
      field_simp [ne_of_gt hden1, ne_of_gt hden2]
      ring
    rw [heq, div_lt_iff₀ hden2]
    have hid : 9 / 80 * (3 * x ^ 2 + 2 * x + 1) - x * (1 - x) =
        (107 / 80) * (x - 31 / 107) ^ 2 + 1 / 4280 := by ring
    linarith [show 0 ≤ (107 / 80 : ℝ) * (x - 31 / 107) ^ 2 by positivity]
  have hpiDir_lt : ∀ lam w : ℝ, 0 ≤ lam → lam ≤ 1 → 0 ≤ w → piDir 1 (1 / 2) lam w < 9 / 80 := by
    intro lam w hlam0 hlam1 hw0
    have hbound := piDir_le_amgm (t := 1) (z := 1 / 2) (lam := lam) (v := w)
      (by norm_num) (by norm_num) hlam0 hlam1 hw0
    have hsqrt_eq : Real.sqrt (1 / 2 : ℝ) / (2 * Real.sqrt (1 + 1)) = 1 / 4 := by
      have h1 : Real.sqrt (1 + 1 : ℝ) = Real.sqrt 2 := by norm_num
      have h2 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      rw [h1, h2]
      field_simp [hsq2]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsqrt_eq] at hbound
    have hlog_5_4 : Real.log (5 / 4 : ℝ) < 9 / 40 := by
      have h := log_lt_sq_sub_one_div_two (y := 5 / 4) (by norm_num)
      linarith [show ((5 / 4 : ℝ) ^ 2 - 1) / (2 * (5 / 4)) = 9 / 40 by norm_num]
    have h54 : (1 + 1 / 4 : ℝ) = 5 / 4 := by norm_num
    rw [h54] at hbound
    linarith
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
           by norm_num, by norm_num, by norm_num, by norm_num, hφ_pos, by norm_num, hmc_k⟩,
          ⟨hv_eq, hg_eq, hU_pos, hindiff,
           fun x hΔx => ?_,
           fun x w hx hΔxw => ?_⟩,
          hpi_gt,
          fun x => ⟨hpiInd_lt x, (hpiInd_lt x).trans hpi_gt⟩,
          fun lam w hlam0 hlam1 hw0 =>
            ⟨hpiDir_lt lam w hlam0 hlam1 hw0, (hpiDir_lt lam w hlam0 hlam1 hw0).trans hpi_gt⟩⟩
  · have hfg := fund_only_global_opt (t := 1) (z := 1 / 2) (r := 2 / 5) (u := 1 / 5) (x := x)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΔx
    rwa [hg_eq] at hfg
  · exact signal_only_global_opt (t := 1) (z := 1 / 2) (p := 297 / 25) (r := 2 / 5)
      (v := 9 / 10) (δ := 2 / 5) (φ := 2 / 25 + (1 / 2) * Real.log (127 / 100)) (x := x) (w := w)
      (by norm_num) (by norm_num) (by norm_num) hv_eq
      (by rw [hΔi]; norm_num) hkkt_i hx hΔxw

/-! ### Deriving `hv`, `hδ`, and `hxu_int` directly from trader maximization -/

/-- The informed trader's optimal direct-signal weight `v = p * K * (α - Vη * (x_i + v))`
follows from local maximization of `(1/2) * log (Δ(x_i, w; p, r)) - δ * x_i - φ` over `w`. -/
lemma foc_v_of_max {t z p r x_i v δ φ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hΔ : 0 < Δ t z p r x_i v)
    (hmax : IsLocalMax (fun w => (1 / 2) * Real.log (Δ t z p r x_i w) - δ * x_i - φ) v) :
    v = p * K t z r * (α t - Vη t * (x_i + v)) := by
  have hden_pos : 0 < Vη t + (α t) ^ 2 * Vξ t z r := by
    have hα := α_pos ht; have hVη := Vη_nonneg ht; have hVξ : 0 < Vξ t z r := Vξ_pos ht hz; positivity
  have hden_ne : Vη t + (α t) ^ 2 * Vξ t z r ≠ 0 := ne_of_gt hden_pos
  have hden'_ne : Vξ t z r * (α t) ^ 2 + Vη t ≠ 0 := by
    intro h; apply hden_ne; rw [← h]; ring
  have hdΔ : HasDerivAt (fun w => Δ t z p r x_i w)
      (2 * (α t - Vη t * (x_i + v)) * Vξ t z r - (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) v := by
    unfold Δ Δ₀ q
    have h1 : HasDerivAt (fun w : ℝ => x_i + w) 1 v := by
      simpa using (hasDerivAt_id v).const_add x_i
    have h2 : HasDerivAt (fun w : ℝ => (x_i + w) ^ 2) (2 * (x_i + v)) v := by
      convert h1.pow 2 using 1
      ring
    have h3 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v := by
      simpa using hasDerivAt_pow 2 v
    have h4 := (((h1.const_mul (2 * α t)).sub (h2.const_mul (Vη t))).mul_const (Vξ t z r)).const_add 1
    have h5 := (h3.div_const p).mul_const (Vη t + (α t) ^ 2 * Vξ t z r)
    convert h4.sub h5 using 1
    ring
  have hd : HasDerivAt (fun w => (1 / 2) * Real.log (Δ t z p r x_i w) - δ * x_i - φ)
      ((1 / 2) * ((2 * (α t - Vη t * (x_i + v)) * Vξ t z r -
        (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) / Δ t z p r x_i v)) v := by
    have hlog := hdΔ.log (ne_of_gt hΔ)
    exact ((hlog.const_mul (1 / 2)).sub_const (δ * x_i)).sub_const φ
  have hzero : (1 / 2) * ((2 * (α t - Vη t * (x_i + v)) * Vξ t z r -
      (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) / Δ t z p r x_i v) = 0 :=
    hmax.hasDerivAt_eq_zero hd
  have hnum0 : 2 * (α t - Vη t * (x_i + v)) * Vξ t z r -
      (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r) = 0 := by
    have h1 : (2 * (α t - Vη t * (x_i + v)) * Vξ t z r -
        (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) / Δ t z p r x_i v = 0 := by linarith
    exact (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hΔ)
  unfold K
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hv_rel : v * (Vη t + (α t) ^ 2 * Vξ t z r) = p * Vξ t z r * (α t - Vη t * (x_i + v)) := by
    have hmul : p * (2 * (α t - Vη t * (x_i + v)) * Vξ t z r -
        (2 * v / p) * (Vη t + (α t) ^ 2 * Vξ t z r)) = 0 := by rw [hnum0]; ring
    field_simp [hp0] at hmul
    linarith
  rw [show p * (Vξ t z r / (Vη t + (α t) ^ 2 * Vξ t z r)) * (α t - Vη t * (x_i + v)) =
      p * Vξ t z r * (α t - Vη t * (x_i + v)) / (Vη t + (α t) ^ 2 * Vξ t z r) by ring]
  rw [eq_div_iff hden_ne]
  exact hv_rel

/-- The linear fund price `δ = (α - Vη * (x_i + v)) * Vξ / Δ(x_i, v; p, r)` follows from
interior local maximization of `(1/2) * log (Δ(x, v; p, r)) - δ * x - φ` over `x`. -/
lemma foc_x_of_max {t z p r x_i v δ φ : ℝ}
    (hΔ : 0 < Δ t z p r x_i v)
    (hmax : IsLocalMax (fun x => (1 / 2) * Real.log (Δ t z p r x v) - δ * x - φ) x_i) :
    δ = (α t - Vη t * (x_i + v)) * Vξ t z r / Δ t z p r x_i v := by
  have hdΔ : HasDerivAt (fun x => Δ t z p r x v)
      (2 * (α t - Vη t * (x_i + v)) * Vξ t z r) x_i := by
    unfold Δ Δ₀ q
    have h1 : HasDerivAt (fun x : ℝ => x + v) 1 x_i := by
      simpa using (hasDerivAt_id x_i).add_const v
    have h2 : HasDerivAt (fun x : ℝ => (x + v) ^ 2) (2 * (x_i + v)) x_i := by
      convert h1.pow 2 using 1
      ring
    have h3 := ((((h1.const_mul (2 * α t)).sub (h2.const_mul (Vη t))).mul_const (Vξ t z r)).const_add 1).sub_const
      ((v ^ 2 / p) * (Vη t + (α t) ^ 2 * Vξ t z r))
    convert h3 using 1
    ring
  have hd : HasDerivAt (fun x => (1 / 2) * Real.log (Δ t z p r x v) - δ * x - φ)
      ((α t - Vη t * (x_i + v)) * Vξ t z r / Δ t z p r x_i v - δ) x_i := by
    have hlog := (hdΔ.log (ne_of_gt hΔ)).const_mul (1 / 2)
    have hlin : HasDerivAt (fun x : ℝ => δ * x) δ x_i := by
      simpa using (hasDerivAt_id x_i).const_mul δ
    convert (hlog.sub hlin).sub_const φ using 1
    ring
  have hzero := hmax.hasDerivAt_eq_zero hd
  linarith

/-- The uninformed trader's interior FOC `g(x_u; r) = δ` follows from local maximization
of `(1/2) * log (Δ₀(x; r)) - δ * x` over `x`. -/
lemma foc_xu_of_max {t z r x_u δ : ℝ}
    (hΔ : 0 < Δ₀ t z r x_u)
    (hmax : IsLocalMax (fun x => (1 / 2) * Real.log (Δ₀ t z r x) - δ * x) x_u) :
    g t z r x_u = δ := by
  have hdΔ : HasDerivAt (fun x => Δ₀ t z r x) (2 * (α t - Vη t * x_u) * Vξ t z r) x_u := by
    unfold Δ₀ q
    have h1 : HasDerivAt (fun x : ℝ => x) 1 x_u := hasDerivAt_id x_u
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x_u) x_u := by
      simpa using hasDerivAt_pow 2 x_u
    have h3 := (((h1.const_mul (2 * α t)).sub (h2.const_mul (Vη t))).mul_const (Vξ t z r)).const_add 1
    convert h3 using 1
    ring
  have hd : HasDerivAt (fun x => (1 / 2) * Real.log (Δ₀ t z r x) - δ * x)
      (g t z r x_u - δ) x_u := by
    have hlog := (hdΔ.log (ne_of_gt hΔ)).const_mul (1 / 2)
    have hlin : HasDerivAt (fun x : ℝ => δ * x) δ x_u := by
      simpa using (hasDerivAt_id x_u).const_mul δ
    convert hlog.sub hlin using 1
    unfold g; ring
  have hzero := hmax.hasDerivAt_eq_zero hd
  linarith

/-- **Interior-share theorem stated directly in terms of trader maximization:**
`hv`, `hδ`, and `hxu_int` are derived inside Lean rather than assumed. -/
theorem admati_pfleiderer_1990_interior_share_of_max
    {t z p L x_i v R x_u r δ φ : ℝ}
    (ht : 0 ≤ t) (hz : 0 < z) (hp : 0 < p)
    (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hxi : 0 ≤ x_i) (hxit : t * x_i < 1)
    (hR : R = x_i + v)
    (hr : r = L * R + (1 - L) * x_u)
    (hΔ_pos : 0 < Δ t z p r x_i v)
    (hmax_v : IsLocalMax (fun w => (1 / 2) * Real.log (Δ t z p r x_i w) - δ * x_i - φ) v)
    (hmax_x : IsLocalMax (fun x => (1 / 2) * Real.log (Δ t z p r x v) - δ * x - φ) x_i)
    (hxu0 : 0 ≤ x_u) (hxut : t * x_u < 1)
    (hxu_kkt : g t z r x_u ≤ δ)
    (hmax_xu : 0 < x_u → IsLocalMax (fun x => (1 / 2) * Real.log (Δ₀ t z r x) - δ * x) x_u)
    (hφ : φ = (1 / 2) * Real.log (Δ t z p r x_i v / Δ₀ t z r x_u) - δ * (x_i - x_u)) :
    let piMixL := L * (x_i * δ + φ) + (1 - L) * (x_u * δ)
    x_u < r ∧
    Δ t z p r x_i v / Δ₀ t z r x_u ≤ 1 ∧
    (0 < t → Δ t z p r x_i v / Δ₀ t z r x_u < 1) ∧
    (0 < x_u → piMixL < piInd t z x_u) ∧
    (0 < t → ∃ x' : ℝ, 0 ≤ x' ∧ t * x' < 1 ∧ piMixL < piInd t z x') := by
  have hv : v = p * K t z r * (α t - Vη t * R) := by
    rw [hR]; exact foc_v_of_max ht hz hp hΔ_pos hmax_v
  have hδ : δ = (α t - Vη t * R) * Vξ t z r / Δ t z p r x_i v := by
    rw [hR]; exact foc_x_of_max hΔ_pos hmax_x
  have hxu_int : 0 < x_u → g t z r x_u = δ := fun hpos =>
    foc_xu_of_max (Δ₀_pos ht hz hxu0 hxut) (hmax_xu hpos)
  exact admati_pfleiderer_1990_interior_share ht hz hp hL0 hL1 hxi hxit hv hR hr hδ
    hxu0 hxut hxu_kkt hxu_int hφ

end

end AP1990

#print axioms AP1990.split_counterexample_t1_z_half
#print axioms AP1990.admati_pfleiderer_1990_interior_share
#print axioms AP1990.admati_pfleiderer_1990_interior_share_of_max
#print axioms AP1990.admati_pfleiderer_1990_footnote18
#print axioms AP1990.concrete_instance_footnote18
#print axioms AP1990.piDir_le_amgm
